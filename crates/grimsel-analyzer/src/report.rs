use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

use grimsel_symcc::{
    CheckOutcome, Error as SymccError, ProofScope, ProviderModelTier, RequestEnvSummary, TierLevel,
    TraceWitness, map_to_greenlight_verdict,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::sa::AccessSummaryResult;

/// 静态缺陷严重级别（区分规则级/全覆盖高危缺陷与单环境/部分豁免提示）。
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Severity {
    High,
    Medium,
    Info,
}

impl fmt::Display for Severity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::High => f.write_str("HIGH"),
            Self::Medium => f.write_str("MEDIUM"),
            Self::Info => f.write_str("INFO"),
        }
    }
}

/// 6 类 Dogwood 专属静态缺陷 + 前端校验错误。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum DefectKind {
    ValidationError,
    UnsatisfiableTemporalGuard,
    RedundantTemporalGuard,
    CrossPartitionStateBleed,
    UnconditionalPermitBypassingTemporalGuard,
    ShadowedForbid,
    ResponseBasedRateLimitRace,
}

impl fmt::Display for DefectKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            Self::ValidationError => "ValidationError",
            Self::UnsatisfiableTemporalGuard => "UnsatisfiableTemporalGuard",
            Self::RedundantTemporalGuard => "RedundantTemporalGuard",
            Self::CrossPartitionStateBleed => "CrossPartitionStateBleed",
            Self::UnconditionalPermitBypassingTemporalGuard => {
                "UnconditionalPermitBypassingTemporalGuard"
            }
            Self::ShadowedForbid => "ShadowedForbid",
            Self::ResponseBasedRateLimitRace => "ResponseBasedRateLimitRace",
        };
        f.write_str(name)
    }
}

/// Source span in the analyzed `.dw` policy text using 1-based lines and 1-based UTF-8 character columns.
///
/// When a verification bundle provides `document_spans`, `document_id`, `document_name`, and
/// `document_line` identify the originating policy document and 1-based line inside that document.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SourceSpan {
    pub start_byte: usize,
    pub end_byte: usize,
    pub start_line: usize,
    pub start_col: usize,
    pub end_line: usize,
    pub end_col: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub document_id: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub document_name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub document_line: Option<usize>,
}

/// Precomputed line-start byte offset index for safely mapping byte ranges to [`SourceSpan`].
#[derive(Debug, Clone)]
pub struct SourceLineIndex {
    source: String,
    line_starts: Vec<usize>,
}

impl SourceLineIndex {
    pub fn new(source: &str) -> Self {
        let mut line_starts = Vec::new();
        line_starts.push(0);
        for (idx, b) in source.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self {
            source: source.to_string(),
            line_starts,
        }
    }

    /// Convert `[start_byte, end_byte)` in `source` into 1-based line and 1-based UTF-8 char column [`SourceSpan`].
    ///
    /// Returns `None` if `start_byte > end_byte`, either offset exceeds `source.len()`, or either
    /// offset does not lie on a UTF-8 character boundary.
    pub fn span_for_byte_range(&self, start_byte: usize, end_byte: usize) -> Option<SourceSpan> {
        if start_byte > end_byte
            || start_byte > self.source.len()
            || end_byte > self.source.len()
            || !self.source.is_char_boundary(start_byte)
            || !self.source.is_char_boundary(end_byte)
        {
            return None;
        }
        let (start_line, start_col) = self.byte_to_line_col(start_byte)?;
        let (end_line, end_col) = self.byte_to_line_col(end_byte)?;
        Some(SourceSpan {
            start_byte,
            end_byte,
            start_line,
            start_col,
            end_line,
            end_col,
            document_id: None,
            document_name: None,
            document_line: None,
        })
    }

    fn byte_to_line_col(&self, offset: usize) -> Option<(usize, usize)> {
        let idx = self
            .line_starts
            .partition_point(|&start| start <= offset)
            .checked_sub(1)?;
        let line_start = *self.line_starts.get(idx)?;
        let prefix = self.source.get(line_start..offset)?;
        let col = prefix.chars().count().checked_add(1)?;
        let line = idx.checked_add(1)?;
        Some((line, col))
    }
}

fn update_len_prefixed_str(hasher: &mut Sha256, value: &str) {
    hasher.update((value.len() as u64).to_be_bytes());
    hasher.update(value.as_bytes());
}

fn update_opt_str(hasher: &mut Sha256, value: Option<&str>) {
    match value {
        Some(s) => {
            hasher.update([1u8]);
            update_len_prefixed_str(hasher, s);
        }
        None => {
            hasher.update([0u8]);
        }
    }
}

fn finalize_sha256_hex(hasher: Sha256) -> String {
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for byte in digest {
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}

/// Compute a deterministic 64-character lowercase hex SHA-256 digest using collision-free
/// v2 length-prefixed framing over `"v2:defect"`, `kind`, `policy_id`, `leaf_id`,
/// `discriminator`, and sorted deduplicated `(env.principal, env.action, env.resource)`.
pub fn compute_finding_hash_with_discriminator(
    kind: DefectKind,
    policy_id: Option<&str>,
    leaf_id: Option<&str>,
    envs: &[RequestEnvSummary],
    discriminator: Option<&str>,
) -> String {
    let mut hasher = Sha256::new();
    update_len_prefixed_str(&mut hasher, "v2:defect");
    update_len_prefixed_str(&mut hasher, &kind.to_string());
    update_opt_str(&mut hasher, policy_id);
    update_opt_str(&mut hasher, leaf_id);
    update_opt_str(&mut hasher, discriminator);

    let unique_envs: BTreeSet<(&str, &str, &str)> = envs
        .iter()
        .map(|e| (e.principal.as_str(), e.action.as_str(), e.resource.as_str()))
        .collect();
    hasher.update((unique_envs.len() as u64).to_be_bytes());
    for (principal, action, resource) in unique_envs {
        update_len_prefixed_str(&mut hasher, principal);
        update_len_prefixed_str(&mut hasher, action);
        update_len_prefixed_str(&mut hasher, resource);
    }

    finalize_sha256_hex(hasher)
}

/// Compute a deterministic 64-character lowercase hex SHA-256 digest using collision-free
/// v2 length-prefixed framing over `kind`, `policy_id`, `leaf_id`, and sorted deduplicated
/// `(env.principal, env.action, env.resource)` with `discriminator = None`.
pub fn compute_finding_hash(
    kind: DefectKind,
    policy_id: Option<&str>,
    leaf_id: Option<&str>,
    envs: &[RequestEnvSummary],
) -> String {
    compute_finding_hash_with_discriminator(kind, policy_id, leaf_id, envs, None)
}

/// Normalize a frontend validation error key for canonical `ValidationError` finding hashes.
fn normalize_validation_error_key(variant: &str, detail: &str) -> String {
    let normalized = detail.split_whitespace().collect::<Vec<_>>().join(" ");
    format!("{variant}:{normalized}")
}

/// Construct a canonical `DefectKind::ValidationError` finding shared across CLI and Service so
/// both entrypoints produce identical `discriminator` and `finding_hash` values.
pub fn validation_error_finding(
    variant: &str,
    leaf_id: Option<String>,
    message: String,
) -> DefectFinding {
    let discriminator = Some(format!(
        "validation:{}",
        normalize_validation_error_key(variant, &message)
    ));
    let finding_hash = compute_finding_hash_with_discriminator(
        DefectKind::ValidationError,
        None,
        leaf_id.as_deref(),
        &[],
        discriminator.as_deref(),
    );
    DefectFinding {
        kind: DefectKind::ValidationError,
        severity: Severity::High,
        policy_id: None,
        leaf_id,
        envs: Vec::new(),
        message,
        proof_scope: None,
        witnesses: Vec::new(),
        span: None,
        discriminator,
        finding_hash,
    }
}

/// Map frontend validation or invalid-window errors from `CompiledDogwoodBundle::from_source`
/// into a canonical `ValidateReport` with consistent `finding_hash` across CLI and Service.
pub fn map_validation_entry_error(
    err: SymccError,
) -> std::result::Result<ValidateReport, SymccError> {
    match err {
        SymccError::DogwoodValidation { errors } => {
            let findings = errors
                .into_iter()
                .map(|message| validation_error_finding("dogwood_validation", None, message))
                .collect();
            Ok(ValidateReport::from_findings(findings, Vec::new()))
        }
        SymccError::InvalidTemporalWindow { leaf_id, detail } => {
            let finding =
                validation_error_finding("invalid_temporal_window", Some(leaf_id), detail);
            Ok(ValidateReport::from_findings(vec![finding], Vec::new()))
        }
        other => Err(other),
    }
}

/// 单条静态缺陷发现。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DefectFinding {
    pub kind: DefectKind,
    pub severity: Severity,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub policy_id: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub leaf_id: Option<String>,
    /// 命中的 `RequestEnv` 列表；规则级跨环境缺陷汇总全部适用环境。
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub envs: Vec<RequestEnvSummary>,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<ProofScope>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witnesses: Vec<TraceWitness>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub discriminator: Option<String>,
    #[serde(default)]
    pub finding_hash: String,
}

impl DefectFinding {
    pub fn compute_hash(&self) -> String {
        compute_finding_hash_with_discriminator(
            self.kind,
            self.policy_id.as_deref(),
            self.leaf_id.as_deref(),
            &self.envs,
            self.discriminator.as_deref(),
        )
    }
}

impl fmt::Display for DefectFinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}][{}]", self.severity, self.kind)?;
        if let Some(pid) = &self.policy_id {
            write!(f, " policy={pid}")?;
        }
        if let Some(lid) = &self.leaf_id {
            write!(f, " leaf={lid}")?;
        }
        if let Some(span) = &self.span {
            if let (Some(doc_id), Some(doc_line)) = (&span.document_id, span.document_line) {
                write!(
                    f,
                    " at {doc_id}:{doc_line}:{} (assembled line {})",
                    span.start_col, span.start_line
                )?;
            } else {
                write!(f, " at line {}:{}", span.start_line, span.start_col)?;
            }
        }
        writeln!(f, ": {}", self.message)?;
        write_scope_narrowing_note(f, self.proof_scope.as_ref())?;
        for w in &self.witnesses {
            write!(f, "{w}")?;
        }
        Ok(())
    }
}

/// 四维 Agentic Data Perimeter 维度标识。
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum PerimeterDimension {
    Identity,
    Resource,
    Network,
    Flow,
}

impl fmt::Display for PerimeterDimension {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Identity => f.write_str("identity"),
            Self::Resource => f.write_str("resource"),
            Self::Network => f.write_str("network"),
            Self::Flow => f.write_str("flow"),
        }
    }
}

/// Single perimeter violation evidence record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PerimeterViolation {
    pub dimension: PerimeterDimension,
    pub env: RequestEnvSummary,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub check_id: Option<String>,
    pub message: String,
    pub outcome: CheckOutcome,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
}

/// Compute a deterministic 64-character lowercase hex SHA-256 digest using collision-free
/// v2 length-prefixed framing over `"v2:perimeter"`, `v.dimension`, `v.env`, and
/// `v.check_id.as_deref().unwrap_or(v.message.as_str())`.
pub fn compute_perimeter_violation_hash(v: &PerimeterViolation) -> String {
    let mut hasher = Sha256::new();
    update_len_prefixed_str(&mut hasher, "v2:perimeter");
    update_len_prefixed_str(&mut hasher, &v.dimension.to_string());
    update_len_prefixed_str(&mut hasher, &v.env.principal);
    update_len_prefixed_str(&mut hasher, &v.env.action);
    update_len_prefixed_str(&mut hasher, &v.env.resource);
    update_len_prefixed_str(
        &mut hasher,
        v.check_id.as_deref().unwrap_or(v.message.as_str()),
    );
    finalize_sha256_hex(hasher)
}

/// 四维 Agentic Data Perimeter 检查报告。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PerimeterReport {
    pub clean: bool,
    pub violations: Vec<PerimeterViolation>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub dimension_scopes: BTreeMap<String, ProofScope>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

impl PerimeterReport {
    /// 若周界完全干净，或全部未决项均为无域窄化且非 `ContractOverApprox` 的有界/无界证明，则返回 `true`。
    pub fn all_proved_allowing_bounded(&self) -> bool {
        self.clean
            || (!self.violations.is_empty()
                && self.violations.iter().all(|v| match &v.outcome {
                    CheckOutcome::Proved { scope } => {
                        scope.is_bounded_or_unbounded_proof_without_narrowing()
                    }
                    _ => false,
                }))
    }
}

fn format_tier_level(tier: TierLevel) -> String {
    match tier {
        TierLevel::Tier0ZeroHistory => "tier0-zero-history".to_string(),
        TierLevel::Tier1AbstractOver => "tier1-abstract-over".to_string(),
        TierLevel::Tier2ExactDecidable => "tier2-exact".to_string(),
        TierLevel::Tier3BoundedK(k) => format!("tier3-bounded(k={k})"),
    }
}

fn format_proof_scope_summary(scope: &ProofScope) -> String {
    format!(
        "tier={}, engine={}, domain={}",
        format_tier_level(scope.tier_used),
        scope.engine_mode,
        scope.domain
    )
}

fn write_indented_witness(
    f: &mut fmt::Formatter<'_>,
    witness: &TraceWitness,
    indent: &str,
) -> fmt::Result {
    let rendered = witness.to_string();
    for line in rendered.lines() {
        writeln!(f, "{indent}{line}")?;
    }
    Ok(())
}

impl fmt::Display for PerimeterReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let status = if self.clean {
            "PASS"
        } else if !self.violations.is_empty()
            && self
                .violations
                .iter()
                .all(|v| matches!(v.outcome, CheckOutcome::Proved { .. }))
        {
            "INCONCLUSIVE"
        } else {
            "FAIL"
        };
        writeln!(
            f,
            "PerimeterCheck: {status} ({} violation(s))",
            self.violations.len()
        )?;
        for v in &self.violations {
            let verdict = outcome_greenlight_verdict(&v.outcome, false, false);
            write!(f, "  - [{}]", v.dimension)?;
            if let Some(check_id) = &v.check_id {
                write!(f, "[{check_id}]")?;
            }
            write!(f, " {} [{verdict}]", v.env)?;
            if let Some(span) = &v.span {
                if let (Some(doc_id), Some(doc_line)) = (&span.document_id, span.document_line) {
                    write!(
                        f,
                        " at {doc_id}:{doc_line}:{} (assembled line {})",
                        span.start_col, span.start_line
                    )?;
                } else {
                    write!(f, " at line {}:{}", span.start_line, span.start_col)?;
                }
            }
            writeln!(f, ": {}", v.message)?;
            match &v.outcome {
                CheckOutcome::Counterexample { witness } => {
                    write_indented_witness(f, witness, "  ")?;
                }
                CheckOutcome::SymbolicSat {
                    scope,
                    required_len,
                    reason,
                    witness,
                } => {
                    writeln!(
                        f,
                        "    symbolic-sat (required_len={required_len}, {}): {reason}",
                        format_proof_scope_summary(scope)
                    )?;
                    if let Some(w) = witness {
                        write_indented_witness(f, w, "  ")?;
                    }
                }
                CheckOutcome::Unknown { reason } => {
                    writeln!(f, "    unknown: {reason}")?;
                }
                CheckOutcome::Proved { scope } => {
                    writeln!(f, "    proved ({})", format_proof_scope_summary(scope))?;
                }
            }
        }
        for (dim, scope) in &self.dimension_scopes {
            if let Some(requested) = scope.requested_domain {
                writeln!(
                    f,
                    "  note: [{dim}] domain narrowed from {requested} to {}",
                    scope.domain
                )?;
            }
        }
        for w in &self.warnings {
            writeln!(f, "  ! {w}")?;
        }
        Ok(())
    }
}

/// `validate` 子命令输出报告。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ValidateReport {
    pub clean: bool,
    pub findings: Vec<DefectFinding>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

impl ValidateReport {
    /// 依据阻断级别（`High`/`Medium`）构造验证报告；仅有 `Info` 提示项时保持 `clean = true`。
    pub fn from_findings(findings: Vec<DefectFinding>, warnings: Vec<String>) -> Self {
        let clean = !findings
            .iter()
            .any(|f| matches!(f.severity, Severity::High | Severity::Medium));
        Self {
            clean,
            findings,
            warnings,
        }
    }
}

impl fmt::Display for ValidateReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.clean {
            if self.findings.is_empty() {
                writeln!(f, "Validate: PASS (0 findings)")?;
            } else {
                writeln!(
                    f,
                    "Validate: PASS (0 blocking findings, {} info)",
                    self.findings.len()
                )?;
                for finding in &self.findings {
                    write!(f, "- {finding}")?;
                }
            }
        } else {
            writeln!(f, "Validate: FAIL ({} finding(s))", self.findings.len())?;
            for finding in &self.findings {
                write!(f, "- {finding}")?;
            }
        }
        for w in &self.warnings {
            writeln!(f, "warning: {w}")?;
        }
        Ok(())
    }
}

/// `analyze` 子命令输出报告（含 $\Sigma_{\rm zero} / \Sigma_{\rm may} / \Sigma_{\rm cond}$ 及可选周界报告）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AnalyzeReport {
    pub summaries: Vec<AccessSummaryResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub perimeter: Option<PerimeterReport>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

impl fmt::Display for AnalyzeReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for summary in &self.summaries {
            write!(f, "{summary}")?;
            write_scope_narrowing_note(f, summary.proof_scope.as_ref())?;
        }
        if let Some(p) = &self.perimeter {
            write!(f, "{p}")?;
        }
        for w in &self.warnings {
            writeln!(f, "warning: {w}")?;
        }
        Ok(())
    }
}

pub use grimsel_symcc::{
    ComparisonKind, ComparisonReport, EnvComparisonOutcome, GreenlightVerdict,
};

fn scope_has_assumptions(scope: &ProofScope) -> bool {
    scope.requested_domain.is_some()
        || matches!(
            scope.provider_tier,
            ProviderModelTier::UninterpretedCongruence
                | ProviderModelTier::PointRefined
                | ProviderModelTier::ContractOverApprox
        )
        || scope.platform_contract.is_any_enabled()
}

fn write_scope_narrowing_note(
    f: &mut fmt::Formatter<'_>,
    scope: Option<&ProofScope>,
) -> fmt::Result {
    if let Some(s) = scope
        && let Some(requested) = s.requested_domain
    {
        writeln!(
            f,
            "  note: domain narrowed from {requested} to {}",
            s.domain
        )?;
    }
    Ok(())
}

/// 将单条 [`CheckOutcome`] 映射为 AWS Greenlight 6 态验证结论。
///
/// 当证明域发生窄化（`scope.requested_domain.is_some()`）、Provider 使用过近似抽象
/// （`UninterpretedCongruence` / `PointRefined` / `ContractOverApprox`）或启用了平台事件契约公理
/// （`scope.platform_contract.is_any_enabled()`）时，自动标记 `has_assumptions = true`。
pub fn outcome_greenlight_verdict(
    outcome: &CheckOutcome,
    is_existential: bool,
    spelling_sensitive: bool,
) -> GreenlightVerdict {
    let has_assumptions = match outcome {
        CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => {
            scope_has_assumptions(scope)
        }
        CheckOutcome::Counterexample { .. } | CheckOutcome::Unknown { .. } => false,
    };
    map_to_greenlight_verdict(outcome, is_existential, has_assumptions, spelling_sensitive)
}

/// 为双策略比较报告中的每个 `RequestEnv` 计算 `(env_display, GreenlightVerdict)` 列表。
pub fn comparison_greenlight_verdicts(
    report: &ComparisonReport,
    spelling_sensitive: bool,
) -> Vec<(String, GreenlightVerdict)> {
    report
        .env_outcomes
        .iter()
        .map(|entry| {
            let verdict = outcome_greenlight_verdict(&entry.outcome, false, spelling_sensitive);
            (entry.env.to_string(), verdict)
        })
        .collect()
}

/// 将 [`ComparisonReport`] 格式化为包含 AWS Greenlight 结论与域窄化提示的人类可读文本。
pub fn format_comparison_text(report: &ComparisonReport, spelling_sensitive: bool) -> String {
    struct DisplayWrapper<'a> {
        report: &'a ComparisonReport,
        spelling_sensitive: bool,
    }
    impl fmt::Display for DisplayWrapper<'_> {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            let status = if self.report.passed {
                "PASS"
            } else if self.report.inconclusive {
                "INCONCLUSIVE"
            } else {
                "FAIL"
            };
            writeln!(f, "{}: {status}", self.report.kind)?;
            let verdicts = comparison_greenlight_verdicts(self.report, self.spelling_sensitive);
            for (entry, (env_label, verdict)) in self.report.env_outcomes.iter().zip(verdicts) {
                match &entry.outcome {
                    CheckOutcome::Proved { scope } => {
                        writeln!(
                            f,
                            "- {env_label} [{verdict}]: proved ({})",
                            format_proof_scope_summary(scope)
                        )?;
                        write_scope_narrowing_note(f, Some(scope))?;
                    }
                    CheckOutcome::Counterexample { witness } => {
                        writeln!(
                            f,
                            "- {env_label} [{verdict}]: counterexample ({} event(s))",
                            witness.events.len()
                        )?;
                        write_indented_witness(f, witness, "")?;
                    }
                    CheckOutcome::SymbolicSat {
                        scope,
                        required_len,
                        reason,
                        witness,
                    } => {
                        writeln!(
                            f,
                            "- {env_label} [{verdict}]: symbolic-sat (required_len={required_len}, {}): {reason}",
                            format_proof_scope_summary(scope)
                        )?;
                        write_scope_narrowing_note(f, Some(scope))?;
                        if let Some(w) = witness {
                            write_indented_witness(f, w, "")?;
                        }
                    }
                    CheckOutcome::Unknown { reason } => {
                        writeln!(f, "- {env_label} [{verdict}]: unknown ({reason})")?;
                    }
                }
            }
            Ok(())
        }
    }
    DisplayWrapper {
        report,
        spelling_sensitive,
    }
    .to_string()
}

#[cfg(test)]
mod tests {
    use grimsel_symcc::{AnalysisConfig, PlatformContractConfig, TierLevel};

    use super::*;

    #[test]
    fn outcome_greenlight_verdict_marks_provider_tiers_and_platform_contract_as_assuming() {
        let cfg = AnalysisConfig::default();

        for exact_tier in [ProviderModelTier::None, ProviderModelTier::ExactKnown] {
            let scope = ProofScope::from_config(&cfg, exact_tier, TierLevel::Tier2ExactDecidable);
            assert_eq!(
                outcome_greenlight_verdict(&CheckOutcome::Proved { scope }, false, false),
                GreenlightVerdict::Verified
            );
        }

        for approx_tier in [
            ProviderModelTier::PointRefined,
            ProviderModelTier::ContractOverApprox,
            ProviderModelTier::UninterpretedCongruence,
        ] {
            let scope = ProofScope::from_config(&cfg, approx_tier, TierLevel::Tier2ExactDecidable);
            assert_eq!(
                outcome_greenlight_verdict(&CheckOutcome::Proved { scope }, false, false),
                GreenlightVerdict::VerifiedAssuming
            );
        }

        let mut contract_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        contract_scope.platform_contract = PlatformContractConfig {
            require_unique_request_key: true,
            ..PlatformContractConfig::default()
        };
        assert_eq!(
            outcome_greenlight_verdict(
                &CheckOutcome::Proved {
                    scope: contract_scope,
                },
                false,
                false,
            ),
            GreenlightVerdict::VerifiedAssuming
        );
    }

    #[test]
    fn format_comparison_text_renders_inconclusive_instead_of_pass() {
        use grimsel_symcc::QueryDomain;

        let env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Transfer""#.into(),
            resource: "Demo::Account".into(),
        };
        let cfg = AnalysisConfig::default();

        let bounded_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(4));
        let bounded_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: bounded_scope,
                },
            }],
        );
        assert!(!bounded_report.passed);
        assert!(bounded_report.inconclusive);
        let bounded_text = format_comparison_text(&bounded_report, false);
        assert!(
            bounded_text.contains("INCONCLUSIVE") && !bounded_text.contains(": PASS"),
            "有界比较结果不得输出 PASS: {bounded_text}"
        );

        let narrowed_cfg = AnalysisConfig {
            domain: QueryDomain::RequestDomain,
            ..AnalysisConfig::default()
        };
        let narrowed_scope = ProofScope::from_config(
            &narrowed_cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let narrowed_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Equivalent,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: narrowed_scope,
                },
            }],
        );
        assert!(!narrowed_report.passed);
        assert!(narrowed_report.inconclusive);
        let narrowed_text = format_comparison_text(&narrowed_report, false);
        assert!(
            narrowed_text.contains("INCONCLUSIVE") && !narrowed_text.contains(": PASS"),
            "域窄化比较结果不得输出 PASS: {narrowed_text}"
        );

        let global_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let global_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: global_scope,
                },
            }],
        );
        assert!(global_report.passed);
        assert!(!global_report.inconclusive);
        let global_text = format_comparison_text(&global_report, false);
        assert!(global_text.contains(": PASS"), "global_text={global_text}");

        let perim_bounded = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Flow,
                env,
                check_id: None,
                message: "Inconclusive bounded proof".into(),
                outcome: CheckOutcome::Proved {
                    scope: ProofScope::from_config(
                        &cfg,
                        ProviderModelTier::None,
                        TierLevel::Tier3BoundedK(4),
                    ),
                },
                span: None,
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert!(perim_bounded.all_proved_allowing_bounded());
        let perim_text = perim_bounded.to_string();
        assert!(
            perim_text.starts_with("PerimeterCheck: INCONCLUSIVE"),
            "perim_text={perim_text}"
        );
    }

    #[test]
    fn source_line_index_maps_utf8_and_rejects_invalid_ranges() {
        let src = "line1\na中b\r\npermit(p, a, r);\n";
        let idx = SourceLineIndex::new(src);

        // Single-line ASCII slice on line 1.
        let s1 = idx.span_for_byte_range(0, 5).expect("valid line 1 span");
        assert_eq!(
            s1,
            SourceSpan {
                start_byte: 0,
                end_byte: 5,
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 6,
                document_id: None,
                document_name: None,
                document_line: None,
            }
        );

        // Multi-byte UTF-8 character on line 2: 'a' (1B) + '中' (3B) + 'b' (1B).
        let mid_start = "line1\n".len() + 1;
        let mid_end = mid_start + "中".len();
        let s2 = idx
            .span_for_byte_range(mid_start, mid_end)
            .expect("valid UTF-8 char span");
        assert_eq!(s2.start_line, 2);
        assert_eq!(s2.start_col, 2);
        assert_eq!(s2.end_line, 2);
        assert_eq!(s2.end_col, 3);
        assert_eq!(&src[s2.start_byte..s2.end_byte], "中");

        // Line 3 after CRLF.
        let l3_start = src.find("permit").expect("permit present");
        let l3_end = l3_start + "permit(p, a, r);".len();
        let s3 = idx
            .span_for_byte_range(l3_start, l3_end)
            .expect("valid line 3 span");
        assert_eq!(s3.start_line, 3);
        assert_eq!(s3.start_col, 1);
        assert_eq!(s3.end_line, 3);
        assert_eq!(s3.end_col, 17);

        // Invalid ranges must return None without panicking.
        assert_eq!(idx.span_for_byte_range(5, 4), None);
        assert_eq!(idx.span_for_byte_range(src.len() + 1, src.len() + 2), None);
        assert_eq!(idx.span_for_byte_range(0, src.len() + 1), None);
        assert_eq!(idx.span_for_byte_range(mid_start + 1, mid_end), None);
        assert_eq!(idx.span_for_byte_range(mid_start, mid_start + 2), None);
    }

    #[test]
    fn finding_hash_is_deterministic_deduplicated_and_json_backward_compatible() {
        let env_a = RequestEnvSummary {
            principal: "Box::Agent".into(),
            action: r#"Box::Action::"shell:spawn""#.into(),
            resource: "Box::Resource".into(),
        };
        let env_b = RequestEnvSummary {
            principal: "Box::Agent".into(),
            action: r#"Box::Action::"http:request""#.into(),
            resource: "Box::Resource".into(),
        };

        let h1 = compute_finding_hash(
            DefectKind::UnconditionalPermitBypassingTemporalGuard,
            Some("policy_0"),
            None,
            &[env_a.clone(), env_b.clone(), env_a.clone()],
        );
        let h2 = compute_finding_hash(
            DefectKind::UnconditionalPermitBypassingTemporalGuard,
            Some("policy_0"),
            None,
            &[env_b.clone(), env_a.clone()],
        );
        assert_eq!(h1.len(), 64);
        assert!(h1.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        assert_eq!(h1, h2);

        // Framing distinguishes None vs Some("") and different splits.
        let h_none = compute_finding_hash(DefectKind::ShadowedForbid, None, None, &[]);
        let h_empty = compute_finding_hash(DefectKind::ShadowedForbid, Some(""), None, &[]);
        assert_ne!(h_none, h_empty);

        let h_split_a =
            compute_finding_hash(DefectKind::ShadowedForbid, Some("ab"), Some("c"), &[]);
        let h_split_b =
            compute_finding_hash(DefectKind::ShadowedForbid, Some("a"), Some("bc"), &[]);
        assert_ne!(h_split_a, h_split_b);

        // Backward-compatible JSON deserialization without span/finding_hash.
        let legacy_json = r#"{
            "kind": "ShadowedForbid",
            "severity": "medium",
            "policy_id": "policy_2",
            "message": "legacy finding"
        }"#;
        let legacy: DefectFinding =
            serde_json::from_str(legacy_json).expect("legacy DefectFinding JSON must deserialize");
        assert_eq!(legacy.span, None);
        assert_eq!(legacy.discriminator, None);
        assert_eq!(legacy.finding_hash, "");

        let reserialized = serde_json::to_string(&legacy).expect("serialize DefectFinding");
        assert!(!reserialized.contains("\"span\""));
        assert!(!reserialized.contains("\"discriminator\""));

        let mut with_span = legacy;
        with_span.finding_hash = with_span.compute_hash();
        with_span.span = Some(SourceSpan {
            start_byte: 0,
            end_byte: 10,
            start_line: 18,
            start_col: 1,
            end_line: 18,
            end_col: 11,
            document_id: None,
            document_name: None,
            document_line: None,
        });
        let rendered = with_span.to_string();
        assert!(rendered.starts_with("[MEDIUM][ShadowedForbid]"));
        assert!(rendered.contains("at line 18:1"));

        // v2 discriminator distinguishes otherwise identical defect findings.
        let h_disc_none = compute_finding_hash_with_discriminator(
            DefectKind::UnconditionalPermitBypassingTemporalGuard,
            Some("policy_0"),
            None,
            std::slice::from_ref(&env_a),
            None,
        );
        let h_disc_empty = compute_finding_hash_with_discriminator(
            DefectKind::UnconditionalPermitBypassingTemporalGuard,
            Some("policy_0"),
            None,
            std::slice::from_ref(&env_a),
            Some(""),
        );
        let h_disc_a = compute_finding_hash_with_discriminator(
            DefectKind::UnconditionalPermitBypassingTemporalGuard,
            Some("policy_0"),
            None,
            std::slice::from_ref(&env_a),
            Some("bypass:policy_1"),
        );
        let h_disc_b = compute_finding_hash_with_discriminator(
            DefectKind::UnconditionalPermitBypassingTemporalGuard,
            Some("policy_0"),
            None,
            std::slice::from_ref(&env_a),
            Some("bypass:policy_2"),
        );
        assert_eq!(
            h_disc_none,
            compute_finding_hash(
                DefectKind::UnconditionalPermitBypassingTemporalGuard,
                Some("policy_0"),
                None,
                std::slice::from_ref(&env_a),
            )
        );
        assert_ne!(h_disc_none, h_disc_empty);
        assert_ne!(h_disc_a, h_disc_b);
        assert_ne!(h_disc_none, h_disc_a);

        let mut with_disc = with_span;
        with_disc.discriminator = Some("shadowed_forbid".to_string());
        assert_ne!(with_disc.compute_hash(), with_disc.finding_hash);

        // PerimeterViolation v2 hash distinguishes distinct check_ids on the same (dimension, env)
        // and maintains backward-compatible JSON deserialization when check_id is omitted.
        let v_a = PerimeterViolation {
            dimension: PerimeterDimension::Identity,
            env: env_a.clone(),
            check_id: Some("identity:delegation_in_scope".to_string()),
            message: "out of scope".to_string(),
            outcome: CheckOutcome::Unknown {
                reason: "test".to_string(),
            },
            span: None,
        };
        let v_b = PerimeterViolation {
            dimension: PerimeterDimension::Identity,
            env: env_a.clone(),
            check_id: Some("identity:max_risk".to_string()),
            message: "risk exceeded".to_string(),
            outcome: CheckOutcome::Unknown {
                reason: "test".to_string(),
            },
            span: None,
        };
        let v_fallback = PerimeterViolation {
            dimension: PerimeterDimension::Identity,
            env: env_a,
            check_id: None,
            message: "identity:max_risk".to_string(),
            outcome: CheckOutcome::Unknown {
                reason: "test".to_string(),
            },
            span: None,
        };
        let pv_a = compute_perimeter_violation_hash(&v_a);
        let pv_b = compute_perimeter_violation_hash(&v_b);
        let pv_fb = compute_perimeter_violation_hash(&v_fallback);
        assert_eq!(pv_a.len(), 64);
        assert!(pv_a.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        assert_ne!(pv_a, pv_b);
        assert_eq!(pv_b, pv_fb);

        let pv_json = serde_json::to_string(&v_fallback).expect("serialize PerimeterViolation");
        assert!(!pv_json.contains("\"check_id\""));
        let pv_back: PerimeterViolation =
            serde_json::from_str(&pv_json).expect("deserialize PerimeterViolation");
        assert_eq!(pv_back.check_id, None);
    }

    #[test]
    fn perimeter_report_and_comparison_text_render_check_id_and_witness_without_debug_dumps() {
        use grimsel_symcc::{
            DecisionKind, DeploymentSchedule, SideReplayVerdict, WitnessEvent, WitnessStatus,
        };

        let env = RequestEnvSummary {
            principal: "Box::Agent".into(),
            action: r#"Box::Action::"fs:read""#.into(),
            resource: "Box::Resource".into(),
        };
        let witness = TraceWitness {
            status: WitnessStatus::VerifiedReplay,
            schedule: DeploymentSchedule::ColdStart,
            events: vec![WitnessEvent {
                index: 0,
                timestamp: 100,
                action: r#"Box::Action::"fs:read""#.into(),
                kind: "request".into(),
                principal: Some(r#"Box::Agent::"coder""#.into()),
                resource: Some(r#"Box::Resource::"workspace""#.into()),
                logged: serde_json::json!({}),
                request_context: serde_json::json!({}),
            }],
            entities: Vec::new(),
            provider_observations: BTreeMap::new(),
            verdicts: vec![SideReplayVerdict {
                label: "policy".into(),
                ingested_mask: vec![true],
                decision: DecisionKind::Allow,
                determining_rules: vec!["fs_read".into()],
                errors: Vec::new(),
            }],
        };

        let perim = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Resource,
                env: env.clone(),
                check_id: Some("resource:sensitive_path:*/.ssh/*".into()),
                message: "policy allows sensitive path pattern `*/.ssh/*`".into(),
                outcome: CheckOutcome::Counterexample {
                    witness: witness.clone(),
                },
                span: Some(SourceSpan {
                    start_byte: 0,
                    end_byte: 24,
                    start_line: 15,
                    start_col: 1,
                    end_line: 15,
                    end_col: 25,
                    document_id: Some("10-role-coder.dw".into()),
                    document_name: Some("Role Coder".into()),
                    document_line: Some(4),
                }),
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: vec![
                "Inconclusive defect check [UnsatisfiableTemporalGuard] policy=p0 @ (Box::Agent, Box::Action::\"fs:read\", Box::Resource): solver returned unknown".into(),
            ],
        };
        let perim_text = perim.to_string();
        assert!(
            perim_text.contains("[resource][resource:sensitive_path:*/.ssh/*]"),
            "PerimeterReport text must include check_id: {perim_text}"
        );
        assert!(
            perim_text.contains("at 10-role-coder.dw:4:1 (assembled line 15)"),
            "PerimeterReport text must surface document attribution when span is present: {perim_text}"
        );
        assert!(
            perim_text.contains("status: verified-replay")
                && perim_text.contains("events (1):")
                && perim_text.contains(r#"principal=Box::Agent::"coder""#)
                && perim_text.contains("replay[policy]: Allow"),
            "PerimeterReport text must include structured counterexample witness trace: {perim_text}"
        );
        assert!(
            !perim_text.contains("Some(") && !perim_text.contains("VerifiedReplay"),
            "PerimeterReport text must not leak raw Rust Debug output: {perim_text}"
        );

        let cmp_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env,
                outcome: CheckOutcome::Counterexample { witness },
            }],
        );
        let cmp_text = format_comparison_text(&cmp_report, false);
        assert!(
            cmp_text.contains("counterexample (1 event(s))")
                && cmp_text.contains("status: verified-replay"),
            "format_comparison_text must format counterexample cleanly: {cmp_text}"
        );
        assert!(
            !cmp_text.contains("Counterexample {") && !cmp_text.contains("TraceWitness {"),
            "format_comparison_text must not dump raw Debug structs: {cmp_text}"
        );
    }

    #[test]
    fn defect_finding_display_includes_document_span_attribution_and_canonical_validation_hash() {
        let mut finding = validation_error_finding(
            "dogwood_validation",
            None,
            "unknown   action   reference".into(),
        );
        let finding_normalized = validation_error_finding(
            "dogwood_validation",
            None,
            "unknown action reference".into(),
        );
        assert_eq!(finding.finding_hash, finding_normalized.finding_hash);
        assert_eq!(
            finding.discriminator.as_deref(),
            Some("validation:dogwood_validation:unknown action reference")
        );

        finding.span = Some(SourceSpan {
            start_byte: 0,
            end_byte: 10,
            start_line: 42,
            start_col: 3,
            end_line: 42,
            end_col: 13,
            document_id: Some("10-workspace.dw".into()),
            document_name: Some("Workspace Rules".into()),
            document_line: Some(7),
        });
        let text = finding.to_string();
        assert!(
            text.contains("at 10-workspace.dw:7:3 (assembled line 42)"),
            "DefectFinding Display must surface document attribution when present: {text}"
        );
    }

    fn contains_cjk_or_fullwidth(text: &str) -> bool {
        text.chars().any(|c| {
            ('\u{3000}'..='\u{303F}').contains(&c)
                || ('\u{4E00}'..='\u{9FFF}').contains(&c)
                || ('\u{FF00}'..='\u{FFEF}').contains(&c)
        })
    }

    #[test]
    fn reports_with_warnings_and_witnesses_render_single_english_locale_and_stable_check_ids() {
        use grimsel_symcc::{
            DecisionKind, DeploymentSchedule, SideReplayVerdict, WitnessEvent, WitnessStatus,
        };

        let env = RequestEnvSummary {
            principal: "Box::Agent".into(),
            action: r#"Box::Action::"fs:read""#.into(),
            resource: "Box::Resource".into(),
        };
        let witness = TraceWitness {
            status: WitnessStatus::VerifiedReplay,
            schedule: DeploymentSchedule::ColdStart,
            events: vec![WitnessEvent {
                index: 0,
                timestamp: 100,
                action: r#"Box::Action::"fs:read""#.into(),
                kind: "request".into(),
                principal: Some(r#"Box::Agent::"coder-1""#.into()),
                resource: Some(r#"Box::Resource::"workspace""#.into()),
                logged: serde_json::json!({}),
                request_context: serde_json::json!({}),
            }],
            entities: Vec::new(),
            provider_observations: BTreeMap::new(),
            verdicts: vec![SideReplayVerdict {
                label: "policy".into(),
                ingested_mask: vec![true],
                decision: DecisionKind::Allow,
                determining_rules: vec!["allow_read".into()],
                errors: Vec::new(),
            }],
        };

        let finding = DefectFinding {
            kind: DefectKind::UnsatisfiableTemporalGuard,
            severity: Severity::High,
            policy_id: Some("allow_read".into()),
            leaf_id: Some("leaf_0".into()),
            envs: vec![env.clone()],
            message: "Temporal guard is unsatisfiable across all applicable environments".into(),
            proof_scope: None,
            witnesses: vec![witness.clone()],
            span: Some(SourceSpan {
                start_byte: 0,
                end_byte: 18,
                start_line: 12,
                start_col: 1,
                end_line: 12,
                end_col: 19,
                document_id: Some("10-role-coder.dw".into()),
                document_name: Some("Role Coder".into()),
                document_line: Some(3),
            }),
            discriminator: Some("unsat_leaf:leaf_0".into()),
            finding_hash: compute_finding_hash_with_discriminator(
                DefectKind::UnsatisfiableTemporalGuard,
                Some("allow_read"),
                Some("leaf_0"),
                std::slice::from_ref(&env),
                Some("unsat_leaf:leaf_0"),
            ),
        };
        let validate_report = ValidateReport::from_findings(
            vec![finding],
            vec![
                "Inconclusive defect check [UnsatisfiableTemporalGuard] policy=allow_read @ (Box::Agent, Box::Action::\"fs:read\", Box::Resource): static reachability check returned unknown: cvc5 returned unknown (possible --tlimit-per timeout)".into(),
                "Inconclusive defect check [ShadowedForbid] policy=forbid_0: missing source context, skipped conservatively".into(),
            ],
        );

        let perim_report = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Resource,
                env: env.clone(),
                check_id: Some("resource:sensitive_path".into()),
                message: "Policy permits reading sensitive credential path".into(),
                outcome: CheckOutcome::Counterexample {
                    witness: witness.clone(),
                },
                span: Some(SourceSpan {
                    start_byte: 0,
                    end_byte: 18,
                    start_line: 12,
                    start_col: 1,
                    end_line: 12,
                    end_col: 19,
                    document_id: Some("10-role-coder.dw".into()),
                    document_name: Some("Role Coder".into()),
                    document_line: Some(3),
                }),
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: vec![
                "Bounded proof warning: perimeter dimension `flow` was checked in bounded scope"
                    .into(),
            ],
        };

        let analyze_report = AnalyzeReport {
            summaries: Vec::new(),
            perimeter: Some(perim_report.clone()),
            warnings: vec![
                "Summary truncation warning: Sigma_cond reached max_queries; retained as sound over-approximation".into(),
            ],
        };

        let cmp_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env,
                outcome: CheckOutcome::Counterexample { witness },
            }],
        );

        let validate_text = validate_report.to_string();
        let validate_json = serde_json::to_string_pretty(&validate_report).expect("validate json");
        let perim_text = perim_report.to_string();
        let perim_json = serde_json::to_string_pretty(&perim_report).expect("perimeter json");
        let analyze_text = analyze_report.to_string();
        let analyze_json = serde_json::to_string_pretty(&analyze_report).expect("analyze json");
        let cmp_text = format_comparison_text(&cmp_report, false);
        let cmp_json = serde_json::to_string_pretty(&cmp_report).expect("comparison json");

        for (label, rendered) in [
            ("validate_text", &validate_text),
            ("validate_json", &validate_json),
            ("perim_text", &perim_text),
            ("perim_json", &perim_json),
            ("analyze_text", &analyze_text),
            ("analyze_json", &analyze_json),
            ("cmp_text", &cmp_text),
            ("cmp_json", &cmp_json),
        ] {
            assert!(
                !contains_cjk_or_fullwidth(rendered),
                "{label} must use a single consistent English locale with zero CJK characters:\n{rendered}"
            );
        }

        // Preserve stable check IDs, headers, attribution, and witness structure.
        assert!(validate_text.starts_with("Validate: FAIL (1 finding(s))"));
        assert!(validate_text.contains("[HIGH][UnsatisfiableTemporalGuard]"));
        assert!(validate_text.contains("at 10-role-coder.dw:3:1 (assembled line 12)"));
        assert!(
            validate_text
                .contains("warning: Inconclusive defect check [UnsatisfiableTemporalGuard]")
        );
        assert!(validate_text.contains("status: verified-replay"));
        assert!(perim_text.starts_with("PerimeterCheck: FAIL (1 violation(s))"));
        assert!(perim_text.contains("[resource][resource:sensitive_path]"));
        assert!(perim_text.contains("at 10-role-coder.dw:3:1 (assembled line 12)"));
        assert!(perim_json.contains("\"check_id\": \"resource:sensitive_path\""));
        assert!(perim_json.contains("\"document_id\": \"10-role-coder.dw\""));
        assert!(cmp_text.contains("counterexample (1 event(s))"));
    }
}
