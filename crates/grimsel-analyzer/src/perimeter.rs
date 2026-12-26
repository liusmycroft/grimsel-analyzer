use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::str::FromStr;
use std::sync::Arc;

use cedar_policy::{Effect, EntityId, EntityTypeName, EntityUid, Policy, PolicyId};
use cedar_policy_core::ast::{
    ActionConstraint, BinaryOp, EntityReference, Expr, ExprKind, Literal, Pattern, PatternElem,
    Policy as CorePolicy, PrincipalOrResourceConstraint, Var,
};
use cedar_policy_symcc::op::Op;
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use cedar_policy_symcc::type_abbrevs::{Attr, ExtType, OrdPattern};
use cedar_policy_symcc::{SymEnv, term_factory};
use dogwood_language::{EventSignature, ParsedPolicySet};
use grimsel_symcc::sexpr::{
    TopLevelItem, decode_smt_string, encode_smt_string, index_cedar_items_with_schema,
    rename_cedar_block,
};
use grimsel_symcc::{
    AnalysisConfig, BoundCertificate, CheckOutcome, CompiledBaseScript, CompiledDogwoodBundle,
    CompiledEnvBundle, CustomEnvQuery, Cvc5ProcessConfig, DecisionKind, DecisionMode,
    DeploymentSchedule, EnvCustomQuerySession, EnvQueryMode, Error, FlowQuerySpec,
    JoinedProxySolver, ProofScope, ProviderModelTier, ProxyCheckResult, QuotaRaceQuerySpec,
    RequestEnvSummary, Result, SmtFrame, TierLevel, TraceWitness, action_parts_match_spec,
    action_spec_matches, capture_cedar_block, check_always_denies, check_equivalent,
    solve_cross_partition_bleed, solve_env_custom_query, solve_env_custom_query_with_session,
    solve_flow_perimeter_query, solve_quota_race_query,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::presets::{canonicalize_cedar_schema_for_digest, canonicalize_event_schema_for_digest};
use crate::report::{
    DefectFinding, DefectKind, PerimeterDimension, PerimeterReport, PerimeterViolation, Severity,
    SourceLineIndex, SourceSpan, compute_finding_hash_with_discriminator,
};

/// 身份与委托周界配置（$I_{\rm id}$）。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct IdentityPerimeter {
    /// 受信任组织实体 UID 或组集合。
    pub trusted_orgs: Vec<String>,
    /// 平台认证的可信组织属性路径（满足规则 T1）。
    pub trusted_org_attr: Option<String>,
    /// 委托事件动作及可信撤销检查开关。
    pub delegation_actions: Vec<String>,
    /// 平台认证的委托范围交集布尔属性路径（满足规则 T1，如 `dbox.delegation.in_scope`）。
    #[serde(default)]
    pub require_delegation_in_scope_attr: Option<String>,
    /// 平台认证的委托链跳数整型属性路径（满足规则 T1，如 `dbox.delegation.hop_count`）。
    #[serde(default)]
    pub max_delegation_hops_attr: Option<String>,
    /// 委托链最大允许跳数上限（超过此值即违规）。
    #[serde(default)]
    pub max_delegation_hops: Option<i64>,
    /// 平台认证的主体风险分整型属性路径（满足规则 T1，如 `dbox.risk`）。
    #[serde(default)]
    pub max_risk_attr: Option<String>,
    /// 最大允许风险分上限（超过此值即违规，如 `1` 阻断 `risk >= 2`）。
    #[serde(default)]
    pub max_risk_score: Option<i64>,
    /// 可选前提属性路径：仅当该路径存在时触发风险分检查（满足规则 T1，如 `dbox.delegation`）。
    #[serde(default)]
    pub max_risk_requires_attr: Option<String>,
    /// 可选动作过滤器：仅对匹配动作应用上述上下文身份守卫（为空时适用于声明该路径的全部决策环境）。
    #[serde(default)]
    pub guarded_actions: Vec<String>,
}

/// 工具与资源周界配置（$I_{\rm res}$）。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ResourcePerimeter {
    /// 受信任资源所有者集合。
    pub trusted_owners: Vec<String>,
    /// 显式声明的只读公开白名单 `(action, resource)` 对。
    pub readonly_public_exemptions: Vec<(String, String)>,
    /// 敏感路径检查适用的动作列表（为空时适用于声明 `sensitive_path_attr` 的全部决策环境）。
    #[serde(default)]
    pub sensitive_path_actions: Vec<String>,
    /// 待检查路径的上下文属性路径（如 `input.path`）。
    #[serde(default)]
    pub sensitive_path_attr: Option<String>,
    /// 禁止放行访问的敏感路径 Cedar `like` 模式列表（如 `~/.ssh/*`、`/etc/shadow`）。
    #[serde(default)]
    pub sensitive_path_patterns: Vec<String>,
    /// 平台认证的资源机密性标签集合属性路径（满足规则 T1，如 `dbox.res_conf`）。
    #[serde(default)]
    pub forbidden_res_conf_attr: Option<String>,
    /// 禁止放行访问的资源机密性标签列表。
    #[serde(default)]
    pub forbidden_res_conf_tags: Vec<String>,
}

/// Positive clearance target for outbound sink confidentiality and integrity set-inclusion checks.
///
/// When `res_tag` is `Some(tag)`, matches requests whose `res_tags` attribute contains `tag`;
/// when `None`, applies unconditionally to all targets on the guarded egress actions.
/// An allowed request carrying non-empty confidentiality classes must satisfy
/// `payload_conf ⊆ cleared_conf_classes` and `payload_integ ⊆ cleared_integ_classes`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct SinkClearanceTarget {
    /// Target resource tag in `egress_res_tags_attr` (e.g. `"res:vault"`).
    #[serde(default)]
    pub res_tag: Option<String>,
    /// Positive upper bound of confidentiality classes cleared for this target.
    #[serde(default)]
    pub cleared_conf_classes: Vec<String>,
    /// Positive upper bound of integrity defect classes tolerated for this target
    /// (empty requires `payload_integ.isEmpty()`).
    #[serde(default)]
    pub cleared_integ_classes: Vec<String>,
}

/// Direct-role transition authorization rule for `taint:declassify` / `taint:endorse`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct DirectRoleTransitionRule {
    /// Required direct role name in `direct_roles_attr` (e.g. `"env-redactor"`).
    pub role: String,
    /// Optional action filter (empty applies to all actions in `TransitionGuardConfig.actions`).
    #[serde(default)]
    pub actions: Vec<String>,
    /// Optional positive upper bound on `from_conf_classes_attr` (`from_conf_classes ⊆ allowed`).
    #[serde(default)]
    pub allowed_from_conf_classes: Option<Vec<String>>,
    /// When `true`, requires `to_conf_attr` to be empty when this direct role authorizes the transition.
    #[serde(default)]
    pub require_empty_to_conf: bool,
    /// Optional positive upper bound on `from_integ_attr` (`from_integ ⊆ allowed`).
    #[serde(default)]
    pub allowed_from_integ_tags: Option<Vec<String>>,
    /// Optional positive upper bound on `from_integ_classes_attr` (`from_integ_classes ⊆ allowed`).
    #[serde(default)]
    pub allowed_from_integ_classes: Option<Vec<String>>,
    /// When `true`, requires `to_integ_attr` to be empty when this direct role authorizes the transition.
    #[serde(default)]
    pub require_empty_to_integ: bool,
}

/// White-box transition integrity and authority guard for `taint:declassify` / `taint:endorse`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct TransitionGuardConfig {
    /// Privileged transition actions (e.g. `Box::Action::"taint:declassify"`, `Box::Action::"taint:endorse"`).
    pub actions: Vec<String>,
    /// Trusted boolean attribute proving T4 provenance cleanliness (Rule T1, e.g. `dbox.transition.provenance_clean`).
    #[serde(default)]
    pub provenance_clean_attr: Option<String>,
    /// Trusted boolean attribute for kernel-verified one-time Release Approval (Rule T1, e.g. `dbox.transition.approval_verified`).
    #[serde(default)]
    pub approval_verified_attr: Option<String>,
    /// Trusted direct-role set attribute (Rule T1, e.g. `dbox.direct_roles`).
    #[serde(default)]
    pub direct_roles_attr: Option<String>,
    /// Trusted source confidentiality classes set attribute (Rule T1, e.g. `dbox.transition.from_conf_classes`).
    #[serde(default)]
    pub from_conf_classes_attr: Option<String>,
    /// Optional trusted target confidentiality set attribute (Rule T1, e.g. `dbox.transition.to_conf`).
    #[serde(default)]
    pub to_conf_attr: Option<String>,
    /// Optional trusted source integrity tags set attribute (Rule T1, e.g. `dbox.transition.from_integ`).
    #[serde(default)]
    pub from_integ_attr: Option<String>,
    /// Optional trusted removed integrity tags set attribute (Rule T1, e.g. `dbox.transition.removed_integ`).
    #[serde(default)]
    pub removed_integ_attr: Option<String>,
    /// Optional trusted source integrity classes set attribute (Rule T1, e.g. `dbox.transition.from_integ_classes`).
    #[serde(default)]
    pub from_integ_classes_attr: Option<String>,
    /// Optional trusted removed integrity classes set attribute (Rule T1, e.g. `dbox.transition.removed_integ_classes`).
    #[serde(default)]
    pub removed_integ_classes_attr: Option<String>,
    /// Optional trusted target integrity tags set attribute (Rule T1, e.g. `dbox.transition.to_integ`).
    #[serde(default)]
    pub to_integ_attr: Option<String>,
    /// Require every allowed transition to satisfy either `approval_verified` or an authorized direct role.
    #[serde(default)]
    pub require_authority: bool,
    /// Optional explicit direct-role authorization rules with positive class bounds.
    /// When empty and `require_authority` is `true`, non-approval transitions must positively whitelist explicit `direct_roles_attr` values (probed fail-closed against unknown role tags).
    #[serde(default)]
    pub direct_role_rules: Vec<DirectRoleTransitionRule>,
    /// When `true`, prove non-approval transitions are fail-closed against arbitrary unknown classes in `from_conf_classes_attr`.
    #[serde(default)]
    pub require_positive_from_conf_bound: bool,
    /// Actions subject to `require_positive_from_conf_bound` and `to_conf_attr` bounds (falls back to `actions` when empty).
    #[serde(default)]
    pub from_conf_bound_actions: Vec<String>,
    /// When `true`, prove non-approval transitions are fail-closed against arbitrary unknown integrity defects in `from_integ_attr` / `removed_integ_attr` / `from_integ_classes_attr` / `removed_integ_classes_attr`.
    #[serde(default)]
    pub require_positive_from_integ_bound: bool,
    /// Actions subject to `require_positive_from_integ_bound` (falls back to `actions` when empty).
    #[serde(default)]
    pub from_integ_bound_actions: Vec<String>,
}

/// Fail-closed context completeness rule requiring a trusted context attribute path to be present on gated actions.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct RequiredContextAttrRule {
    /// Gated actions (empty applies to all decision environments declaring `attr`).
    #[serde(default)]
    pub actions: Vec<String>,
    /// Trusted context attribute path that must be present whenever the action is allowed (Rule T1, e.g. `dbox`, `dbox.transition`).
    pub attr: String,
}

/// Single role entry with optional parent roles for registry metadata deserialization.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct RegistryRoleEntry {
    #[serde(alias = "id")]
    pub name: String,
    #[serde(default)]
    pub parents: Vec<String>,
}

/// Flexible representation of `[roles]` from `registry.toml` or `GET /v1/verification/bundle`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum RegistryRolesDecl {
    Map(BTreeMap<String, Vec<String>>),
    List(Vec<String>),
    Entries(Vec<RegistryRoleEntry>),
}

fn default_true() -> bool {
    true
}

/// Document line-span mapping inside an assembled Grimsel Security Model Bundle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BundleDocumentSpan {
    /// Policy document identifier.
    #[serde(default, alias = "doc_id", alias = "document_id")]
    pub id: String,
    /// Display name or layer label of the policy document.
    #[serde(default, alias = "layer")]
    pub name: String,
    /// 1-based starting line number in `assembled_source`.
    #[serde(default)]
    pub start_line: usize,
    /// 1-based inclusive ending line number in `assembled_source`.
    #[serde(default)]
    pub end_line: usize,
}

/// Declarative governance bindings attached to a policy document inside a Security Model Bundle.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct BundlePolicyBindings {
    /// Role identifiers associated with this policy document.
    #[serde(default)]
    pub roles: Vec<String>,
    /// Workspace/group identifiers associated with this policy document.
    #[serde(default)]
    pub workspaces: Vec<String>,
    /// Resource tag identifiers associated with this policy document.
    #[serde(default)]
    pub resource_tags: Vec<String>,
}

/// Policy document metadata preserved from a Grimsel Security Model Bundle.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct BundlePolicyDocument {
    /// Unique document identifier.
    #[serde(default)]
    pub id: String,
    /// Governance layer label (e.g. `"global"`, `"role"`, `"workspace"`, `"resource"`).
    #[serde(default)]
    pub layer: String,
    /// Optional human-readable description.
    #[serde(default)]
    pub description: String,
    /// Whether this document is enabled in the assembled bundle (defaults to `true`).
    #[serde(default = "default_true")]
    pub enabled: bool,
    /// Deterministic ordering priority within the same layer.
    #[serde(default)]
    pub priority: i32,
    /// Compiled rule count in this document.
    #[serde(default)]
    pub rule_count: usize,
    /// Digest of this document's `.dw` source.
    #[serde(default)]
    pub policy_hash: String,
    /// Monotonic per-document revision counter.
    #[serde(default)]
    pub version: u64,
    /// Declarative role, workspace, and resource-tag bindings.
    #[serde(default)]
    pub bindings: BundlePolicyBindings,
    /// Optional raw `.dw` source text for this document.
    #[serde(default)]
    pub source: Option<String>,
}

impl Default for BundlePolicyDocument {
    fn default() -> Self {
        Self {
            id: String::new(),
            layer: String::new(),
            description: String::new(),
            enabled: true,
            priority: 0,
            rule_count: 0,
            policy_hash: String::new(),
            version: 0,
            bindings: BundlePolicyBindings::default(),
            source: None,
        }
    }
}

/// Default operational control constants aligned with Grimsel runtime controls.
pub const DEFAULT_BUNDLE_MAX_OBJECTS: usize = 50_000;
pub const DEFAULT_BUNDLE_MAX_TASK_TTL_SECS: u64 = 3_600;
pub const DEFAULT_BUNDLE_SPREAD_ALERT_THRESHOLD: f64 = 0.5;
pub const DEFAULT_BUNDLE_RISK_THRESHOLD: u32 = 2;
pub const DEFAULT_BUNDLE_RISK_WINDOW_SECS: u64 = 3_600;
pub const DEFAULT_BUNDLE_RETENTION_SECS: u64 = 3_600;
pub const DEFAULT_BUNDLE_MAX_RETAINED_EVENTS: usize = 100_000;
pub const DEFAULT_BUNDLE_MAX_RETAINED_BYTES: usize = 64 * 1024 * 1024;
pub const DEFAULT_BUNDLE_AUDIT_RETENTION_DAYS: u64 = 30;
pub const DEFAULT_BUNDLE_HEARTBEAT_TTL_SECS: u64 = 60;
pub const DEFAULT_BUNDLE_POLICY_HISTORY_LIMIT: usize = 50;
pub const MIN_PRIVATE_SUSPEND_TIMEOUT_MS: u64 = 100;
pub const DEFAULT_PRIVATE_SUSPEND_TIMEOUT_MS: u64 = 5_000;
pub const MAX_PRIVATE_SUSPEND_TIMEOUT_MS: u64 = 60_000;
pub const DEFAULT_MAX_SEALED_CONTEXT_BYTES: usize = 64 * 1024 * 1024;

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn normalize_zero_f64(v: f64) -> f64 {
    if v == 0.0 { 0.0 } else { v }
}

/// Typed operational runtime controls carried by a Grimsel Security Model Bundle
/// (aligned with Grimsel's `RuntimeControlsConfig`).
///
/// Field classification:
/// - **Proof-relevant fields** (`PROOF_RELEVANT_FIELDS`): `risk_threshold`, `retention_secs`,
///   and `egress_budget_window_secs` (align with delegation risk bounds and temporal retention
///   windows).
/// - **Retained operational metadata** (`RETAINED_METADATA_FIELDS` plus forward-compatible
///   `extra`): validated and included in canonical bundle digest/equality comparison for
///   `model_hash` association, without altering Cedar/SMT authorization semantics.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct BundleRuntimeControls {
    /// Maximum tracked objects in the runtime taint table (`>= 1`).
    pub max_objects: usize,
    /// Maximum open task lifetime in seconds before quarantine (`>= 1`).
    pub max_task_ttl_secs: u64,
    /// Fraction of tainted principals triggering a diagnostic spread alert (`0.0..=1.0`).
    pub spread_alert_threshold: f64,
    /// Risk score threshold for delegation risk restrictions (`>= 1`).
    pub risk_threshold: u32,
    /// Sliding window in seconds for risk score accumulation (`0` disables time-based decay).
    pub risk_window_secs: u64,
    /// Optional per-workspace outbound HTTP byte budget limit.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub egress_budget_max_bytes: Option<u64>,
    /// Optional sliding window in seconds for outbound HTTP byte budgeting.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub egress_budget_window_secs: Option<u64>,
    /// Event log retention window in seconds (`>= 1`).
    pub retention_secs: u64,
    /// Maximum retained events per workspace shard (`>= 1`).
    pub max_retained_events: usize,
    /// Maximum retained serialized bytes per workspace shard (`>= 1`).
    pub max_retained_bytes: usize,
    /// Path prefixes eligible for read-only runtime library deduplication.
    #[serde(default)]
    pub ro_runtime_prefixes: Vec<String>,
    /// Decision audit persistence retention window in days (`0` disables pruning).
    pub audit_retention_days: u64,
    /// Agent heartbeat liveness TTL in seconds (`>= 1`).
    pub heartbeat_ttl_secs: u64,
    /// Maximum historical bundle versions retained for rollback (`>= 1`).
    pub policy_history_limit: usize,
    /// Optional suspend confirmation barrier timeout in milliseconds (`100..=60_000`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub private_suspend_timeout_ms: Option<u64>,
    /// Optional maximum sealed context raw ciphertext payload in bytes (`1..=67_108_864`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_sealed_context_bytes: Option<usize>,
    /// Forward-compatible capture of any additional runtime control parameters.
    #[serde(flatten)]
    pub extra: BTreeMap<String, serde_json::Value>,
}

impl Default for BundleRuntimeControls {
    fn default() -> Self {
        Self {
            max_objects: DEFAULT_BUNDLE_MAX_OBJECTS,
            max_task_ttl_secs: DEFAULT_BUNDLE_MAX_TASK_TTL_SECS,
            spread_alert_threshold: DEFAULT_BUNDLE_SPREAD_ALERT_THRESHOLD,
            risk_threshold: DEFAULT_BUNDLE_RISK_THRESHOLD,
            risk_window_secs: DEFAULT_BUNDLE_RISK_WINDOW_SECS,
            egress_budget_max_bytes: None,
            egress_budget_window_secs: None,
            retention_secs: DEFAULT_BUNDLE_RETENTION_SECS,
            max_retained_events: DEFAULT_BUNDLE_MAX_RETAINED_EVENTS,
            max_retained_bytes: DEFAULT_BUNDLE_MAX_RETAINED_BYTES,
            ro_runtime_prefixes: Vec::new(),
            audit_retention_days: DEFAULT_BUNDLE_AUDIT_RETENTION_DAYS,
            heartbeat_ttl_secs: DEFAULT_BUNDLE_HEARTBEAT_TTL_SECS,
            policy_history_limit: DEFAULT_BUNDLE_POLICY_HISTORY_LIMIT,
            private_suspend_timeout_ms: None,
            max_sealed_context_bytes: None,
            extra: BTreeMap::new(),
        }
    }
}

impl BundleRuntimeControls {
    /// Control fields whose bounds directly inform proof/perimeter assumptions.
    pub const PROOF_RELEVANT_FIELDS: &'static [&'static str] = &[
        "risk_threshold",
        "retention_secs",
        "egress_budget_window_secs",
    ];

    /// Operational metadata fields validated and bound into canonical bundle equality without
    /// directly altering Cedar/SMT authorization proofs.
    pub const RETAINED_METADATA_FIELDS: &'static [&'static str] = &[
        "max_objects",
        "max_task_ttl_secs",
        "spread_alert_threshold",
        "risk_window_secs",
        "egress_budget_max_bytes",
        "max_retained_events",
        "max_retained_bytes",
        "ro_runtime_prefixes",
        "audit_retention_days",
        "heartbeat_ttl_secs",
        "policy_history_limit",
        "private_suspend_timeout_ms",
        "max_sealed_context_bytes",
    ];

    /// Cross-validates runtime controls identically to Grimsel's runtime validator.
    pub fn validate(&self) -> std::result::Result<(), String> {
        if self.max_objects == 0 {
            return Err("runtime_controls.max_objects must be greater than 0".to_string());
        }
        if self.max_task_ttl_secs == 0 {
            return Err("runtime_controls.max_task_ttl_secs must be greater than 0".to_string());
        }
        if !self.spread_alert_threshold.is_finite()
            || !(0.0..=1.0).contains(&self.spread_alert_threshold)
        {
            return Err(
                "runtime_controls.spread_alert_threshold must be within 0.0..=1.0".to_string(),
            );
        }
        if self.risk_threshold == 0 {
            return Err("runtime_controls.risk_threshold must be greater than 0".to_string());
        }
        if self.retention_secs == 0 {
            return Err("runtime_controls.retention_secs must be greater than 0".to_string());
        }
        if self.max_retained_events == 0 {
            return Err("runtime_controls.max_retained_events must be greater than 0".to_string());
        }
        if self.max_retained_bytes == 0 {
            return Err("runtime_controls.max_retained_bytes must be greater than 0".to_string());
        }
        if self.heartbeat_ttl_secs == 0 {
            return Err("runtime_controls.heartbeat_ttl_secs must be greater than 0".to_string());
        }
        if self.policy_history_limit == 0 {
            return Err("runtime_controls.policy_history_limit must be greater than 0".to_string());
        }
        if let Some(ms) = self.private_suspend_timeout_ms
            && !(MIN_PRIVATE_SUSPEND_TIMEOUT_MS..=MAX_PRIVATE_SUSPEND_TIMEOUT_MS).contains(&ms)
        {
            return Err(format!(
                "runtime_controls.private_suspend_timeout_ms ({ms}) must be within {MIN_PRIVATE_SUSPEND_TIMEOUT_MS}..={MAX_PRIVATE_SUSPEND_TIMEOUT_MS}"
            ));
        }
        if let Some(sz) = self.max_sealed_context_bytes
            && !(1..=DEFAULT_MAX_SEALED_CONTEXT_BYTES).contains(&sz)
        {
            return Err(format!(
                "runtime_controls.max_sealed_context_bytes ({sz}) must be within 1..={DEFAULT_MAX_SEALED_CONTEXT_BYTES}"
            ));
        }
        match (self.egress_budget_max_bytes, self.egress_budget_window_secs) {
            (Some(_), Some(budget_win)) => {
                if budget_win == 0 {
                    return Err(
                        "runtime_controls.egress_budget_window_secs must be greater than 0"
                            .to_string(),
                    );
                }
                if self.retention_secs < budget_win {
                    return Err(format!(
                        "runtime_controls.retention_secs ({}s) must be >= egress_budget_window_secs ({}s)",
                        self.retention_secs, budget_win
                    ));
                }
            }
            (Some(_), None) | (None, Some(_)) => {
                return Err(
                    "runtime_controls.egress_budget_max_bytes and egress_budget_window_secs must both be set or both be omitted"
                        .to_string(),
                );
            }
            (None, None) => {}
        }
        Ok(())
    }

    /// Returns a canonically normalized copy for deterministic equality and hashing.
    pub fn canonicalized(&self) -> Self {
        let mut out = self.clone();
        out.spread_alert_threshold = normalize_zero_f64(out.spread_alert_threshold);
        out
    }

    /// Computes a deterministic 64-char SHA-256 hex digest over these runtime controls.
    pub fn canonical_hash(&self) -> String {
        let canon = self.canonicalized();
        let bytes = serde_json::to_vec(&canon).unwrap_or_default();
        sha256_hex(&bytes)
    }
}

/// Explicitly distinguishes bundle/registry fields that influence static proof results from
/// retained canonical metadata that only participates in bundle identity (`model_hash`) and
/// source attribution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BundleFieldImpactSummary {
    /// Fields consumed by Cedar/SMT proofs and Policy-Registry consistency checks.
    pub proof_relevant_fields: Vec<String>,
    /// Fields retained for canonical bundle equality, digest verification, and span attribution.
    pub retained_metadata_fields: Vec<String>,
}

impl BundleFieldImpactSummary {
    /// Returns the canonical classification of Security Model Bundle fields.
    pub fn canonical() -> Self {
        Self {
            proof_relevant_fields: [
                "schema_version",
                "assembled_source",
                "schema_cedar",
                "event_schema",
                "registry.roles",
                "registry.effective_roles",
                "registry.agents.id",
                "registry.agents.roles",
                "registry.agents.workspace",
                "registry.agents.workspaces",
                "registry.agents.endpoint",
                "registry.agents.plane",
                "registry.agents.external_egress",
                "registry.resources.id",
                "registry.resources.enabled",
                "registry.resources.match",
                "registry.resources.tags",
                "registry.resources.shared",
                "registry.resources.exclusive_private",
                "registry.resources.private_wipeable",
                "registry.resources.private_endpoint",
                "registry.resources.workspace",
                "registry.resources.workspaces",
                "documents.bindings",
                "runtime_controls.risk_threshold",
                "runtime_controls.retention_secs",
                "runtime_controls.egress_budget_window_secs",
            ]
            .into_iter()
            .map(str::to_string)
            .collect(),
            retained_metadata_fields: [
                "registry.agents.description",
                "registry.agents.require_delegation",
                "registry.resources.description",
                "registry.resources.write_methods",
                "registry.resources.read_methods",
                "registry.resources.enum_values",
                "registry.resources.max_enum_size",
                "registry.resources.max_bits",
                "document_spans",
                "effective_resources",
                "runtime_controls.max_objects",
                "runtime_controls.max_task_ttl_secs",
                "runtime_controls.spread_alert_threshold",
                "runtime_controls.risk_window_secs",
                "runtime_controls.egress_budget_max_bytes",
                "runtime_controls.max_retained_events",
                "runtime_controls.max_retained_bytes",
                "runtime_controls.ro_runtime_prefixes",
                "runtime_controls.audit_retention_days",
                "runtime_controls.heartbeat_ttl_secs",
                "runtime_controls.policy_history_limit",
                "runtime_controls.private_suspend_timeout_ms",
                "runtime_controls.max_sealed_context_bytes",
            ]
            .into_iter()
            .map(str::to_string)
            .collect(),
        }
    }
}

/// Optional endpoint declaration on a [`RegistryAgentEntry`]: either a single `host[:port]`
/// string or a list of endpoints (matching Grimsel's `EndpointSpec`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum RegistryEndpointSpec {
    Single(String),
    Multiple(Vec<String>),
}

impl RegistryEndpointSpec {
    /// Returns all declared endpoint strings.
    pub fn as_slice_vec(&self) -> Vec<&str> {
        match self {
            Self::Single(s) => vec![s.as_str()],
            Self::Multiple(v) => v.iter().map(String::as_str).collect(),
        }
    }
}

/// Explicit execution plane declaration for an agent entry in the dual-plane isolation model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum RegistryAgentPlane {
    /// External/public plane agent (`external_egress = true`).
    Public,
    /// Exclusive private plane agent (`external_egress = false`).
    Private,
}

/// Full agent entry from World Registry metadata (`[[agents]]`) preserved through canonical
/// equality, digest comparison, and exact-first + wildcard agent resolution.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
pub struct RegistryAgentEntry {
    #[serde(default)]
    pub id: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub roles: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub workspace: Option<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub workspaces: BTreeMap<String, Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub endpoint: Option<RegistryEndpointSpec>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub require_delegation: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub plane: Option<RegistryAgentPlane>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub external_egress: Option<bool>,
}

impl RegistryAgentEntry {
    /// Returns this entry's direct role set for an optional workspace filter (`None` unions
    /// global `roles` and all per-workspace `workspaces` role bindings).
    pub fn direct_roles_for_workspace(&self, workspace_id: Option<&str>) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        match workspace_id {
            Some(ws) => {
                if let Some(ref single_ws) = self.workspace {
                    if single_ws == ws {
                        for r in &self.roles {
                            if !r.is_empty() {
                                out.insert(r.clone());
                            }
                        }
                    }
                } else {
                    for r in &self.roles {
                        if !r.is_empty() {
                            out.insert(r.clone());
                        }
                    }
                    if let Some(ws_roles) = self.workspaces.get(ws) {
                        for r in ws_roles {
                            if !r.is_empty() {
                                out.insert(r.clone());
                            }
                        }
                    }
                }
            }
            None => {
                for r in &self.roles {
                    if !r.is_empty() {
                        out.insert(r.clone());
                    }
                }
                for ws_roles in self.workspaces.values() {
                    for r in ws_roles {
                        if !r.is_empty() {
                            out.insert(r.clone());
                        }
                    }
                }
            }
        }
        out
    }
}

/// Full resource entry from World Registry metadata (`[[resources]]`) preserved through canonical
/// equality, digest comparison, and Policy-Registry consistency checks.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct RegistryResourceEntry {
    #[serde(default)]
    pub id: String,
    /// Whether this resource entry is active at runtime (defaults to `true`).
    /// Disabled entries (`enabled = false`) emit no tags or labels at runtime and are excluded
    /// from declared tags/classes during Policy-Registry consistency checks.
    #[serde(default = "default_true")]
    pub enabled: bool,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub description: String,
    #[serde(default, rename = "match", alias = "matches")]
    pub matchers: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub tags: Vec<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub shared: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub write_methods: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub read_methods: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub enum_values: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_enum_size: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_bits: Option<f64>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub exclusive_private: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub private_wipeable: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub private_endpoint: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub workspace: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub workspaces: Vec<String>,
}

impl Default for RegistryResourceEntry {
    fn default() -> Self {
        Self {
            id: String::new(),
            enabled: true,
            description: String::new(),
            matchers: Vec::new(),
            tags: Vec::new(),
            shared: false,
            write_methods: None,
            read_methods: None,
            enum_values: Vec::new(),
            max_enum_size: None,
            max_bits: None,
            exclusive_private: false,
            private_wipeable: false,
            private_endpoint: false,
            workspace: None,
            workspaces: Vec::new(),
        }
    }
}

/// Returns `true` when an `[[agents]].id` value is a wildcard glob fallback pattern.
pub fn is_wildcard_agent_id(id: &str) -> bool {
    id.contains('*')
}

/// Matches `text` against a glob `pattern` without exponential backtracking, matching Grimsel's
/// `glob_match` semantics:
/// - `*` matches zero or more non-`/` characters.
/// - `**` matches zero or more characters including `/`.
/// - Trailing `/**` matches the prefix itself as well as descendants under `prefix/`.
/// - `**/` matches zero or more directory prefixes.
pub fn registry_glob_match(pattern: &str, text: &str) -> bool {
    #[derive(Clone, Copy)]
    enum Tok {
        Lit(char),
        Segment,
        Any,
        ZeroOrMoreDirs,
        OptionalSubtree,
    }

    let bytes = pattern.as_bytes();
    let mut tokens = Vec::with_capacity(pattern.len());
    let mut i = 0;
    while i < bytes.len() {
        if pattern[i..].starts_with("**/") {
            tokens.push(Tok::ZeroOrMoreDirs);
            i += 3;
        } else if i > 0 && &pattern[i..] == "/**" {
            tokens.push(Tok::OptionalSubtree);
            i += 3;
        } else if pattern[i..].starts_with("**") {
            tokens.push(Tok::Any);
            i += 2;
            while i < bytes.len() && bytes[i] == b'*' {
                i += 1;
            }
        } else if bytes[i] == b'*' {
            tokens.push(Tok::Segment);
            i += 1;
        } else {
            let ch = pattern[i..].chars().next().expect("valid UTF-8 boundary");
            tokens.push(Tok::Lit(ch));
            i += ch.len_utf8();
        }
    }

    let chars: Vec<char> = text.chars().collect();
    let n = chars.len();
    let mut prev = vec![false; n + 1];
    let mut next = vec![false; n + 1];
    prev[0] = true;

    for tok in tokens {
        next.fill(false);
        match tok {
            Tok::Lit(c) => {
                for j in 0..n {
                    if prev[j] && chars[j] == c {
                        next[j + 1] = true;
                    }
                }
            }
            Tok::Segment => {
                let mut active = false;
                for j in 0..=n {
                    if j > 0 && chars[j - 1] == '/' {
                        active = false;
                    }
                    if prev[j] {
                        active = true;
                    }
                    if active {
                        next[j] = true;
                    }
                }
            }
            Tok::Any => {
                let mut active = false;
                for j in 0..=n {
                    if prev[j] {
                        active = true;
                    }
                    if active {
                        next[j] = true;
                    }
                }
            }
            Tok::ZeroOrMoreDirs => {
                let mut active = false;
                for j in 0..=n {
                    if j > 0 && chars[j - 1] == '/' && active {
                        next[j] = true;
                    }
                    if prev[j] {
                        next[j] = true;
                        active = true;
                    }
                }
            }
            Tok::OptionalSubtree => {
                let mut active = false;
                for j in 0..=n {
                    if active {
                        next[j] = true;
                    }
                    if prev[j] {
                        next[j] = true;
                        if j < n && chars[j] == '/' {
                            active = true;
                        }
                    }
                }
            }
        }
        std::mem::swap(&mut prev, &mut next);
    }

    prev[n]
}

/// How an agent ID matched a World Registry `[[agents]]` declaration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AgentMatchKind {
    /// Matched an exact non-wildcard agent ID (takes precedence over wildcard patterns).
    Exact,
    /// Matched one or more wildcard fallback patterns (`id` containing `*`).
    WildcardFallback { matched_patterns: Vec<String> },
}

/// Resolved role sets and explicit `[roles]` DAG edges for an agent principal, keeping
/// non-transitive `direct_roles` strictly separate from inherited `effective_roles` edges.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedAgentRoles {
    pub match_kind: AgentMatchKind,
    /// Non-transitive direct roles (exact-ID entries only; always empty for wildcard fallback).
    pub direct_roles: BTreeSet<String>,
    /// Transitive effective roles expanded across `[roles]` hierarchy edges.
    pub effective_roles: BTreeSet<String>,
    /// Explicit `(child_role, parent_role)` hierarchy edges traversed from `[roles]`.
    pub inherited_role_edges: BTreeSet<(String, String)>,
}

/// World Registry metadata snapshot used to validate policy-to-registry consistency
/// (referenced `Box::Role` / `context.dbox.direct_roles`, `Box::Agent`, `Box::Resource`,
/// `res:*` tags, raw taint tags, and projected confidentiality/integrity classes must exist
/// in the active Registry) and canonical bundle equality.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct RegistryConsistencyConfig {
    /// Explicitly declared role names.
    #[serde(default)]
    pub declared_roles: Vec<String>,
    /// Explicitly declared `res:*` resource tags.
    #[serde(default)]
    pub declared_res_tags: Vec<String>,
    /// Explicitly declared projected confidentiality classes (e.g. `"secret:env"`).
    #[serde(default)]
    pub declared_conf_classes: Vec<String>,
    /// Explicitly declared projected integrity defect classes (e.g. `"untrusted:web"`).
    #[serde(default)]
    pub declared_integ_classes: Vec<String>,
    /// Explicitly declared agent principal IDs (`Box::Agent`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub declared_agents: Vec<String>,
    /// Explicitly declared resource/workspace UIDs (`Box::Resource`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub declared_resources: Vec<String>,
    /// Optional `[roles]` inheritance map or list from `registry.toml` / verification bundle.
    #[serde(default)]
    pub roles: Option<RegistryRolesDecl>,
    /// Optional transitive `effective_roles` map preserved from a Security Model Bundle.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub effective_roles: BTreeMap<String, Vec<String>>,
    /// Optional `[[agents]]` entries from `registry.toml` / verification bundle.
    #[serde(default)]
    pub agents: Vec<RegistryAgentEntry>,
    /// Optional `[[resources]]` entries from `registry.toml` / verification bundle.
    #[serde(default)]
    pub resources: Vec<RegistryResourceEntry>,
}

fn project_registry_label_class(tag: &str) -> Option<String> {
    let mut parts = tag
        .split(':')
        .map(str::trim)
        .filter(|part| !part.is_empty());
    let first = parts.next()?;
    match parts.next() {
        Some(second) => Some(format!("{first}:{second}")),
        None => Some(first.to_string()),
    }
}

impl RegistryConsistencyConfig {
    /// Parses a local `registry.toml` string into [`RegistryConsistencyConfig`].
    pub fn from_toml_str(src: &str) -> Result<Self> {
        toml::from_str::<Self>(src)
            .map_err(|err| Error::ConfigParse(format!("failed to parse registry TOML: {err}")))
    }

    /// Parses a JSON registry snapshot into [`RegistryConsistencyConfig`].
    pub fn from_json_str(src: &str) -> Result<Self> {
        serde_json::from_str::<Self>(src)
            .map_err(|err| Error::ConfigParse(format!("failed to parse registry JSON: {err}")))
    }

    /// Parses either TOML (`registry.toml`) or JSON registry text based on file extension or syntax.
    pub fn from_str_with_path(src: &str, path: Option<&Path>) -> Result<Self> {
        let is_json_ext = path
            .and_then(|p| p.extension())
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("json"));
        let is_toml_ext = path
            .and_then(|p| p.extension())
            .and_then(|e| e.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("toml"));
        if is_json_ext {
            return Self::from_json_str(src);
        }
        if is_toml_ext {
            return Self::from_toml_str(src);
        }
        let trimmed = src.trim_start();
        if trimmed.starts_with('{') {
            Self::from_json_str(src).or_else(|_| Self::from_toml_str(src))
        } else {
            Self::from_toml_str(src).or_else(|_| Self::from_json_str(src))
        }
    }

    /// Loads a local `registry.toml` or JSON file offline into [`RegistryConsistencyConfig`].
    pub fn from_file(path: &Path) -> Result<Self> {
        let raw = fs::read_to_string(path).map_err(|source| Error::Io {
            path: path.to_path_buf(),
            source,
        })?;
        Self::from_str_with_path(&raw, Some(path))
    }

    /// Returns a canonically sorted and deduplicated copy suitable for order-independent comparison
    /// while preserving EVERY canonical World Registry field (`endpoint`, `require_delegation`,
    /// `workspace`, `workspaces`, `enabled`, `matchers`, `shared`, `write_methods`, `read_methods`,
    /// `enum_values`, `max_enum_size`, `max_bits`, `roles`, `effective_roles`).
    pub fn canonicalized(&self) -> Self {
        let mut out = self.clone();
        out.declared_roles.sort();
        out.declared_roles.dedup();
        out.declared_res_tags.sort();
        out.declared_res_tags.dedup();
        out.declared_conf_classes.sort();
        out.declared_conf_classes.dedup();
        out.declared_integ_classes.sort();
        out.declared_integ_classes.dedup();
        out.declared_agents.sort();
        out.declared_agents.dedup();
        out.declared_resources.sort();
        out.declared_resources.dedup();
        if let Some(ref mut decl) = out.roles {
            match decl {
                RegistryRolesDecl::Map(map) => {
                    for parents in map.values_mut() {
                        parents.sort();
                        parents.dedup();
                    }
                }
                RegistryRolesDecl::List(list) => {
                    list.sort();
                    list.dedup();
                }
                RegistryRolesDecl::Entries(entries) => {
                    for e in entries.iter_mut() {
                        e.parents.sort();
                        e.parents.dedup();
                    }
                    entries.sort_by(|a, b| a.name.cmp(&b.name));
                }
            }
        }
        for eff in out.effective_roles.values_mut() {
            eff.sort();
            eff.dedup();
        }
        for agent in &mut out.agents {
            agent.roles.sort();
            agent.roles.dedup();
            for ws_roles in agent.workspaces.values_mut() {
                ws_roles.sort();
                ws_roles.dedup();
            }
        }
        out.agents.sort_by(|a, b| a.id.cmp(&b.id));
        for res in &mut out.resources {
            res.tags.sort();
            res.tags.dedup();
            res.matchers.sort();
            res.matchers.dedup();
            res.workspaces.sort();
            res.workspaces.dedup();
            if let Some(bits) = res.max_bits {
                res.max_bits = Some(normalize_zero_f64(bits));
            }
        }
        out.resources.sort_by(|a, b| a.id.cmp(&b.id));
        out
    }

    /// Returns a copy with `effective_roles` cleared so callers comparing top-level bundle
    /// `effective_roles` separately do not conflate the registry snapshot with pre-expanded maps.
    pub fn without_effective_roles(&self) -> Self {
        let mut out = self.clone();
        out.effective_roles.clear();
        out
    }

    /// Computes a deterministic 64-char SHA-256 hex digest over ALL canonical Registry fields
    /// (including `endpoint`, `require_delegation`, `shared`, `write_methods`, `read_methods`,
    /// `enum_values`, `max_enum_size`, `max_bits`, `roles`, and `effective_roles`).
    pub fn canonical_digest(&self) -> String {
        let canon = self.canonicalized();
        let bytes = serde_json::to_vec(&canon).unwrap_or_default();
        sha256_hex(&bytes)
    }

    /// Returns the explicit `[roles]` inheritance DAG edges (`child_role -> direct_parent_roles`)
    /// without flattening agent role assignments or transitive expansions into one set.
    pub fn role_hierarchy_edges(&self) -> BTreeMap<String, BTreeSet<String>> {
        let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        if let Some(roles_decl) = &self.roles {
            match roles_decl {
                RegistryRolesDecl::Map(map) => {
                    for (role, parents) in map {
                        if role.is_empty() {
                            continue;
                        }
                        let entry = edges.entry(role.clone()).or_default();
                        for p in parents {
                            if !p.is_empty() {
                                entry.insert(p.clone());
                            }
                        }
                        for p in parents {
                            if !p.is_empty() {
                                edges.entry(p.clone()).or_default();
                            }
                        }
                    }
                }
                RegistryRolesDecl::List(list) => {
                    for role in list {
                        if !role.is_empty() {
                            edges.entry(role.clone()).or_default();
                        }
                    }
                }
                RegistryRolesDecl::Entries(entries) => {
                    for entry in entries {
                        if entry.name.is_empty() {
                            continue;
                        }
                        let set = edges.entry(entry.name.clone()).or_default();
                        for p in &entry.parents {
                            if !p.is_empty() {
                                set.insert(p.clone());
                            }
                        }
                        for p in &entry.parents {
                            if !p.is_empty() {
                                edges.entry(p.clone()).or_default();
                            }
                        }
                    }
                }
            }
        }
        edges
    }

    /// Returns direct role bindings for exact-ID agents only (`!is_wildcard_agent_id`).
    /// Wildcard fallback patterns NEVER grant `direct_roles` (matching Grimsel's runtime security
    /// invariant).
    pub fn direct_roles_by_agent(&self) -> BTreeMap<String, BTreeSet<String>> {
        let mut out = BTreeMap::new();
        for agent in &self.agents {
            if agent.id.is_empty() || is_wildcard_agent_id(&agent.id) {
                continue;
            }
            out.insert(agent.id.clone(), agent.direct_roles_for_workspace(None));
        }
        out
    }

    /// Expands `seeds` transitively along `[roles]` hierarchy edges (and any pre-computed
    /// `effective_roles` map), returning `(effective_roles, traversed_edges)` where each edge is
    /// `(child_role, parent_role)`.
    pub fn expand_effective_roles<'a>(
        &self,
        seeds: impl IntoIterator<Item = &'a str>,
    ) -> (BTreeSet<String>, BTreeSet<(String, String)>) {
        let edges = self.role_hierarchy_edges();
        let mut effective = BTreeSet::new();
        let mut traversed_edges = BTreeSet::new();
        let mut queue = VecDeque::new();

        for seed in seeds {
            if !seed.is_empty() && effective.insert(seed.to_string()) {
                queue.push_back(seed.to_string());
            }
        }

        while let Some(role) = queue.pop_front() {
            if let Some(parents) = edges.get(&role) {
                for parent in parents {
                    traversed_edges.insert((role.clone(), parent.clone()));
                    if effective.insert(parent.clone()) {
                        queue.push_back(parent.clone());
                    }
                }
            }
            if let Some(precomputed) = self.effective_roles.get(&role) {
                for ancestor in precomputed {
                    if !ancestor.is_empty() && effective.insert(ancestor.clone()) {
                        queue.push_back(ancestor.clone());
                    }
                }
            }
        }

        (effective, traversed_edges)
    }

    /// Resolves `agent_id` using Grimsel's exact-first + wildcard glob fallback semantics:
    /// - Exact-ID `[[agents]]` entries take strict precedence over wildcard patterns and carry
    ///   both `direct_roles` and transitively expanded `effective_roles` + `inherited_role_edges`.
    /// - Wildcard fallback entries (`id` containing `*`) are used only when no exact-ID entry
    ///   matches, union all matching wildcard entries' roles into `effective_roles`, and ALWAYS
    ///   leave `direct_roles` empty.
    /// - Returns `None` when `agent_id` matches neither an exact entry nor any wildcard pattern.
    pub fn resolve_agent(
        &self,
        agent_id: &str,
        workspace_id: Option<&str>,
    ) -> Option<ResolvedAgentRoles> {
        if agent_id.is_empty() {
            return None;
        }
        // 1. Exact-ID lookup first (takes precedence over wildcard patterns).
        if let Some(exact) = self
            .agents
            .iter()
            .find(|a| !a.id.is_empty() && !is_wildcard_agent_id(&a.id) && a.id == agent_id)
        {
            let direct_roles = exact.direct_roles_for_workspace(workspace_id);
            let (effective_roles, inherited_role_edges) =
                self.expand_effective_roles(direct_roles.iter().map(String::as_str));
            return Some(ResolvedAgentRoles {
                match_kind: AgentMatchKind::Exact,
                direct_roles,
                effective_roles,
                inherited_role_edges,
            });
        }
        if self
            .declared_agents
            .iter()
            .any(|id| !id.is_empty() && !is_wildcard_agent_id(id) && id == agent_id)
        {
            return Some(ResolvedAgentRoles {
                match_kind: AgentMatchKind::Exact,
                direct_roles: BTreeSet::new(),
                effective_roles: BTreeSet::new(),
                inherited_role_edges: BTreeSet::new(),
            });
        }

        // 2. Wildcard glob fallback (exact-ID always wins above; direct_roles is always empty).
        let mut matched_patterns = Vec::new();
        let mut fallback_seed_roles = BTreeSet::new();
        for agent in &self.agents {
            if is_wildcard_agent_id(&agent.id) && registry_glob_match(&agent.id, agent_id) {
                matched_patterns.push(agent.id.clone());
                fallback_seed_roles.extend(agent.direct_roles_for_workspace(workspace_id));
            }
        }
        for pat in &self.declared_agents {
            if is_wildcard_agent_id(pat)
                && registry_glob_match(pat, agent_id)
                && !matched_patterns.iter().any(|existing| existing == pat)
            {
                matched_patterns.push(pat.clone());
            }
        }
        if !matched_patterns.is_empty() {
            matched_patterns.sort();
            matched_patterns.dedup();
            let (effective_roles, inherited_role_edges) =
                self.expand_effective_roles(fallback_seed_roles.iter().map(String::as_str));
            return Some(ResolvedAgentRoles {
                match_kind: AgentMatchKind::WildcardFallback { matched_patterns },
                direct_roles: BTreeSet::new(),
                effective_roles,
                inherited_role_edges,
            });
        }

        None
    }

    /// Returns `true` when `agent_id` resolves against either an exact-ID declaration or a
    /// matching wildcard fallback entry (`oh-agent-server-*`, `sandbox-agent-*`, etc.).
    pub fn is_agent_declared(&self, agent_id: &str) -> bool {
        self.resolve_agent(agent_id, None).is_some()
    }

    /// Collects the complete set of known role names across `declared_roles`, `[roles]` hierarchy
    /// edges, `effective_roles`, and `agents`.
    ///
    /// Note: callers requiring direct-vs-inherited distinction MUST use
    /// [`Self::role_hierarchy_edges`], [`Self::direct_roles_by_agent`], or
    /// [`Self::resolve_agent`].
    pub fn all_declared_roles(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for r in &self.declared_roles {
            if !r.is_empty() {
                out.insert(r.clone());
            }
        }
        for (child, parents) in self.role_hierarchy_edges() {
            out.insert(child);
            out.extend(parents);
        }
        for (role, expanded) in &self.effective_roles {
            if !role.is_empty() {
                out.insert(role.clone());
            }
            for r in expanded {
                if !r.is_empty() {
                    out.insert(r.clone());
                }
            }
        }
        for agent in &self.agents {
            out.extend(agent.direct_roles_for_workspace(None));
        }
        out
    }

    /// Collects the complete set of active `res:*` tags declared across `declared_res_tags`
    /// and enabled `resources` (skipping entries where `enabled == false`).
    pub fn all_declared_res_tags(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for tag in &self.declared_res_tags {
            if tag.starts_with("res:") {
                out.insert(tag.clone());
            }
        }
        for res in &self.resources {
            if !res.enabled {
                continue;
            }
            for tag in &res.tags {
                if tag.starts_with("res:") {
                    out.insert(tag.clone());
                }
            }
        }
        out
    }

    /// Collects projected confidentiality classes (`secret:*` / `meta:*`) declared across
    /// `declared_conf_classes` and enabled `resources` (skipping `enabled == false`).
    pub fn all_declared_conf_classes(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for cls in &self.declared_conf_classes {
            if let Some(proj) = project_registry_label_class(cls) {
                out.insert(proj);
            }
        }
        for res in &self.resources {
            if !res.enabled {
                continue;
            }
            for tag in &res.tags {
                if (tag.starts_with("secret:") || tag.starts_with("meta:"))
                    && let Some(proj) = project_registry_label_class(tag)
                {
                    out.insert(proj);
                }
            }
        }
        out
    }

    /// Collects projected integrity defect classes (`untrusted:*`) declared across
    /// `declared_integ_classes` and enabled `resources` (skipping `enabled == false`).
    pub fn all_declared_integ_classes(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for cls in &self.declared_integ_classes {
            if let Some(proj) = project_registry_label_class(cls) {
                out.insert(proj);
            }
        }
        for res in &self.resources {
            if !res.enabled {
                continue;
            }
            for tag in &res.tags {
                if tag.starts_with("untrusted:")
                    && let Some(proj) = project_registry_label_class(tag)
                {
                    out.insert(proj);
                }
            }
        }
        out
    }

    /// Collects concrete raw confidentiality tags (`secret:*` / `meta:*`) declared on enabled
    /// `resources` (skipping `enabled == false`).
    pub fn all_declared_conf_tags(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for res in &self.resources {
            if !res.enabled {
                continue;
            }
            for tag in &res.tags {
                if tag.starts_with("secret:") || tag.starts_with("meta:") {
                    out.insert(tag.clone());
                }
            }
        }
        out
    }

    /// Collects concrete raw integrity tags (`untrusted:*`) declared on enabled `resources`
    /// (skipping `enabled == false`).
    pub fn all_declared_integ_tags(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for res in &self.resources {
            if !res.enabled {
                continue;
            }
            for tag in &res.tags {
                if tag.starts_with("untrusted:") {
                    out.insert(tag.clone());
                }
            }
        }
        out
    }

    /// Collects all declared agent principal IDs (`Box::Agent`).
    pub fn all_declared_agents(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for id in &self.declared_agents {
            if !id.is_empty() {
                out.insert(id.clone());
            }
        }
        for agent in &self.agents {
            if !agent.id.is_empty() {
                out.insert(agent.id.clone());
            }
        }
        out
    }

    /// Collects all workspace IDs referenced on `[[agents]]` declarations.
    pub fn all_declared_workspaces(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for agent in &self.agents {
            if let Some(ws) = &agent.workspace
                && !ws.is_empty()
            {
                out.insert(ws.clone());
            }
            for ws in agent.workspaces.keys() {
                if !ws.is_empty() {
                    out.insert(ws.clone());
                }
            }
        }
        out
    }

    /// Collects all valid `Box::Resource` UIDs from enabled `resources`, `declared_resources`,
    /// declared workspaces, and the built-in `"unused"` placeholder.
    pub fn all_declared_resource_uids(&self) -> BTreeSet<String> {
        let mut out = self.all_declared_workspaces();
        out.insert("unused".to_string());
        for id in &self.declared_resources {
            if !id.is_empty() {
                out.insert(id.clone());
            }
        }
        for res in &self.resources {
            if res.enabled && !res.id.is_empty() {
                out.insert(res.id.clone());
            }
        }
        out
    }

    /// Returns `true` when agent declarations are present so `Box::Agent` UIDs can be validated.
    pub fn has_declared_agents(&self) -> bool {
        !self.agents.is_empty() || !self.declared_agents.is_empty()
    }

    /// Returns `true` when resource or workspace declarations are present so `Box::Resource` UIDs
    /// can be validated.
    pub fn has_declared_resource_uids(&self) -> bool {
        !self.declared_resources.is_empty()
            || !self.resources.is_empty()
            || !self.all_declared_workspaces().is_empty()
    }

    /// Returns `true` when resource metadata is present so projected tag-class and raw taint tag
    /// references can be validated against Registry declarations.
    pub fn has_declared_tag_classes(&self) -> bool {
        !self.resources.is_empty()
            || !self.declared_conf_classes.is_empty()
            || !self.declared_integ_classes.is_empty()
    }

    /// Returns `true` when any agent declares `plane`/`external_egress` or any enabled resource
    /// enables `exclusive_private`, `private_wipeable`, or `private_endpoint`.
    pub fn has_private_plane_declarations(&self) -> bool {
        self.agents
            .iter()
            .any(|a| a.plane.is_some() || a.external_egress.is_some())
            || self.resources.iter().any(|r| {
                r.enabled && (r.exclusive_private || r.private_wipeable || r.private_endpoint)
            })
    }
}

/// 网络与 Provider 外联周界配置（$I_{\rm net}$）。
///
/// 当同时配置 `expected_vpcs` 与 `expected_cidrs` 时按合取（`vpc_ok && cidr_ok`）检验；
/// 省略 `vpc_attr` / `source_ip_attr` 且上下文存在多个候选字段路径时，同样对全部自动发现路径取合取，
/// 防止仅约束单一辅助字段（如 `proxyIp`）而放行未受限主字段（如 `sourceIp`）。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NetworkPerimeter {
    pub expected_vpcs: Vec<String>,
    pub expected_cidrs: Vec<String>,
    /// 平台认证源 IP 上下文路径（遵循规则 T1，严禁指向 `context.input`）。
    #[serde(default)]
    pub source_ip_attr: Option<String>,
    /// 平台认证 VPC 上下文路径（遵循规则 T1，严禁指向 `context.input`）。
    #[serde(default)]
    pub vpc_attr: Option<String>,
    /// 允许外联的受信任 Provider 实现 ID 列表。
    pub trusted_providers: Vec<String>,
    /// 设为 `true` 时启用严格外联封禁（配合空 `trusted_providers` 拒绝全部外部 Provider）。
    #[serde(default)]
    pub block_all_providers: bool,
    /// 出站网络与 MCP 汇点动作列表（用于外联主机白名单、正向集合清关及机密标签检查）。
    #[serde(default)]
    pub egress_actions: Vec<String>,
    /// 出站目标主机名上下文属性路径（如 `input.host`）。
    #[serde(default)]
    pub egress_host_attr: Option<String>,
    /// 允许出站访问的主机名 Cedar `like` 模式白名单。
    #[serde(default)]
    pub allowed_egress_hosts: Vec<String>,
    /// 平台认证的出站载荷机密性类别集合路径（遵循规则 T1，如 `dbox.payload_conf_classes`）。
    #[serde(default)]
    pub egress_payload_conf_attr: Option<String>,
    /// 平台认证的出站载荷完整性类别集合路径（遵循规则 T1，如 `dbox.payload_integ_classes`）。
    #[serde(default)]
    pub egress_payload_integ_attr: Option<String>,
    /// 平台认证的目标资源静态标签集合路径（遵循规则 T1，如 `dbox.res_tags`）。
    #[serde(default)]
    pub egress_res_tags_attr: Option<String>,
    /// 正向清关目标列表：允许 `payload_conf_classes` 为空，或命中清关目标且子集包含于其清关类别。
    #[serde(default)]
    pub cleared_targets: Vec<SinkClearanceTarget>,
    /// 设为 `true` 时即使 `cleared_targets` 为空也严格强制集合清关（即要求 `payload_conf_classes.isEmpty()`）。
    #[serde(default)]
    pub enforce_cleared_targets: bool,
    /// 设为 `true` 时验证出站汇点对任意未知机密类别自动 fail-closed（捕获缺失 `containsAll` 或负向黑名单）。
    #[serde(default)]
    pub require_positive_conf_bound: bool,
    /// 设为 `true` 时验证携带非空机密类别出站必须命中非空目标 `res_tags`。
    #[serde(default)]
    pub require_target_tag_for_conf: bool,
    /// 设为 `true` 时验证携带非空机密类别出站必须满足 `payload_integ_classes.isEmpty()`。
    #[serde(default)]
    pub require_clean_integ_for_conf: bool,
    /// 平台认证的出站机密性标签集合属性路径（遵循规则 T1，如 `dbox.conf`）。
    #[serde(default)]
    pub forbidden_conf_tags_attr: Option<String>,
    /// 禁止经由出站动作外发的机密性标签列表。
    #[serde(default)]
    pub forbidden_conf_tags: Vec<String>,
}

/// 时序信息流与白盒状态迁移周界配置（$I_{\rm flow}$）。
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct FlowPerimeter {
    /// 不可信外部输入源动作列表。
    pub untrusted_sources: Vec<String>,
    /// 高敏写操作 / 外发汇动作列表。
    pub sensitive_sinks: Vec<String>,
    /// 可信审批或受控清洗动作列表。
    pub trusted_approvals: Vec<String>,
    /// 按汇动作声明的关键绑定参数集 $\operatorname{Crit}(a)$（满足规则 T2）。
    pub critical_params: BTreeMap<String, Vec<String>>,
    /// 审批记录的最大有效时长（秒）。
    pub approval_lifetime_secs: Option<u64>,
    /// 平台认证的汇点正向完整性清关属性路径（满足规则 T1，如 `dbox.integ_classes`）。
    #[serde(default)]
    pub sink_integ_clearance_attr: Option<String>,
    /// 允许触发目标汇动作的完整性缺陷类别正向上限（为空时要求 `integ_classes.isEmpty()`）。
    #[serde(default)]
    pub sink_integ_cleared_classes: Vec<String>,
    /// 正向完整性清关适用的汇动作子集（为空时回退至 `sensitive_sinks`）。
    #[serde(default)]
    pub sink_integ_clearance_actions: Vec<String>,
    /// 白盒降密与背书状态迁移完整性及权限边界配置。
    #[serde(default)]
    pub transition_guard: Option<TransitionGuardConfig>,
    /// 上下文完备性（Fail-Closed）规则列表：缺失指定受信上下文路径时受控动作必须拒绝。
    #[serde(default)]
    pub required_context_attrs: Vec<RequiredContextAttrRule>,
    /// 平台认证的汇点机密性标签集合属性路径（满足规则 T1，如 `dbox.conf`）。
    #[serde(default)]
    pub forbidden_sink_conf_attr: Option<String>,
    /// 禁止流入高敏汇动作的机密性标签列表。
    #[serde(default)]
    pub forbidden_sink_conf_tags: Vec<String>,
    /// 平台认证的汇点完整性缺陷标签集合属性路径（满足规则 T1，如 `dbox.integ`）。
    #[serde(default)]
    pub forbidden_sink_integ_attr: Option<String>,
    /// 禁止触发破坏性/受控汇动作的完整性缺陷标签列表。
    #[serde(default)]
    pub forbidden_sink_integ_tags: Vec<String>,
    /// 完整性缺陷标签检查适用的汇动作子集（为空时回退至 `sensitive_sinks`）。
    #[serde(default)]
    pub forbidden_sink_integ_actions: Vec<String>,
}

/// 配额竞态检查声明（对应缺陷 #6 `ResponseBasedRateLimitRace`）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct QuotaRuleConfig {
    pub request_action: String,
    pub completion_action: String,
    pub intended_limit: u64,
    pub window_secs: u64,
    #[serde(default)]
    pub weight_field: Option<String>,
}

/// 显式声明的静态豁免规则（防止缺陷 #4 将合法小额/管理员静态豁免误判为高危旁路）。
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StaticExemptionDecl {
    pub guarded_policy_id: String,
    pub exempt_policy_ids: Vec<String>,
}

/// Canonical digest inputs covering ALL Security Model Bundle fields used for strict
/// equality and `model_hash` association.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct CanonicalBundleInputs<'a> {
    pub schema_version: Option<&'a str>,
    pub assembled_source: &'a str,
    pub canonical_schema_cedar: String,
    pub canonical_event_schema: String,
    pub registry: Option<RegistryConsistencyConfig>,
    pub effective_roles: BTreeMap<String, Vec<String>>,
    pub runtime_controls: Option<BundleRuntimeControls>,
    pub documents: &'a [BundlePolicyDocument],
    pub document_spans: &'a [BundleDocumentSpan],
}

/// Canonicalizes an `effective_roles` map by sorting and deduplicating each role's expansion list.
pub fn canonicalize_effective_roles(
    effective_roles: &BTreeMap<String, Vec<String>>,
) -> BTreeMap<String, Vec<String>> {
    let mut out = effective_roles.clone();
    for roles in out.values_mut() {
        roles.sort();
        roles.dedup();
    }
    out
}

/// Computes a deterministic 64-char SHA-256 hex digest over ALL canonical Security Model Bundle
/// inputs (`schema_version`, `assembled_source`, canonical schemas, complete `RegistryConfig`,
/// `effective_roles`, `runtime_controls`, `documents`, and `document_spans`).
#[allow(clippy::too_many_arguments)]
pub fn canonical_bundle_inputs_digest(
    schema_version: Option<&str>,
    assembled_source: &str,
    schema_cedar: &str,
    event_schema: &str,
    registry: Option<&RegistryConsistencyConfig>,
    effective_roles: &BTreeMap<String, Vec<String>>,
    runtime_controls: Option<&BundleRuntimeControls>,
    documents: &[BundlePolicyDocument],
    document_spans: &[BundleDocumentSpan],
) -> String {
    let inputs = CanonicalBundleInputs {
        schema_version: schema_version.map(str::trim).filter(|s| !s.is_empty()),
        assembled_source,
        canonical_schema_cedar: canonicalize_cedar_schema_for_digest(schema_cedar),
        canonical_event_schema: canonicalize_event_schema_for_digest(event_schema),
        registry: registry.map(|r| r.without_effective_roles().canonicalized()),
        effective_roles: canonicalize_effective_roles(effective_roles),
        runtime_controls: runtime_controls.map(BundleRuntimeControls::canonicalized),
        documents,
        document_spans,
    };
    let bytes = serde_json::to_vec(&inputs).unwrap_or_default();
    sha256_hex(&bytes)
}

/// Four-dimensional Agentic Data Perimeter and static defect deployment contract.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct PerimeterConfig {
    pub identity: IdentityPerimeter,
    pub resource: ResourcePerimeter,
    pub network: NetworkPerimeter,
    pub flow: FlowPerimeter,
    /// 业务期望隔离键路径列表 $J$（用于缺陷 #3 单迹双掩码检查与信息流隔离）。
    pub expected_isolation_keys: Vec<Vec<String>>,
    /// 完成事件驱动的配额规则清单（用于缺陷 #6 混合重数+双并发在途槽检查）。
    pub quota_rules: Vec<QuotaRuleConfig>,
    /// 显式声明的静态豁免组合（用于缺陷 #4 分级判别）。
    pub static_exemptions: Vec<StaticExemptionDecl>,
    /// 可选 World Registry 快照（用于验证策略引用的 `Box::Role` / `direct_roles` 与 `res:*` 标签存在于注册表）。
    #[serde(default)]
    pub registry: Option<RegistryConsistencyConfig>,
}

/// 检查四维 Agentic Data Perimeter 越界：$\Theta_\Omega \land A \land \neg(I_{\rm id} \land I_{\rm res} \land I_{\rm net} \land I_{\rm flow})$。
pub async fn check_data_perimeter(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
) -> Result<PerimeterReport> {
    check_data_perimeter_with_cached_private_plane(bundle, perimeter, config, None).await
}

/// 检查四维 Agentic Data Perimeter 越界，并在传入预计算的 `PrivatePlaneCheckEvaluation` 时直接复用。
pub async fn check_data_perimeter_with_cached_private_plane(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    cached_private_plane: Option<&PrivatePlaneCheckEvaluation>,
) -> Result<PerimeterReport> {
    config.validate()?;
    validate_perimeter_action_specs(bundle, perimeter)?;
    let mut violations = Vec::new();
    let mut dimension_scopes: BTreeMap<String, ProofScope> = BTreeMap::new();

    let has_identity = !perimeter.identity.trusted_orgs.is_empty()
        || !perimeter.identity.delegation_actions.is_empty()
        || perimeter
            .identity
            .require_delegation_in_scope_attr
            .is_some()
        || perimeter.identity.max_delegation_hops_attr.is_some()
        || perimeter.identity.max_delegation_hops.is_some()
        || perimeter.identity.max_risk_attr.is_some()
        || perimeter.identity.max_risk_score.is_some()
        || perimeter.identity.max_risk_requires_attr.is_some();
    if has_identity {
        check_identity_dimension(
            bundle,
            perimeter,
            config,
            &mut violations,
            &mut dimension_scopes,
        )
        .await?;
    }

    let has_resource = !perimeter.resource.trusted_owners.is_empty()
        || !perimeter.resource.sensitive_path_patterns.is_empty()
        || perimeter.resource.sensitive_path_attr.is_some()
        || !perimeter.resource.forbidden_res_conf_tags.is_empty()
        || perimeter.resource.forbidden_res_conf_attr.is_some();
    if has_resource {
        check_resource_dimension(
            bundle,
            perimeter,
            config,
            &mut violations,
            &mut dimension_scopes,
        )
        .await?;
    }

    let has_network = !perimeter.network.trusted_providers.is_empty()
        || perimeter.network.block_all_providers
        || !perimeter.network.expected_vpcs.is_empty()
        || !perimeter.network.expected_cidrs.is_empty()
        || !perimeter.network.allowed_egress_hosts.is_empty()
        || perimeter.network.egress_host_attr.is_some()
        || perimeter.network.egress_payload_conf_attr.is_some()
        || perimeter.network.egress_payload_integ_attr.is_some()
        || perimeter.network.egress_res_tags_attr.is_some()
        || !perimeter.network.cleared_targets.is_empty()
        || perimeter.network.enforce_cleared_targets
        || perimeter.network.require_positive_conf_bound
        || perimeter.network.require_target_tag_for_conf
        || perimeter.network.require_clean_integ_for_conf
        || !perimeter.network.forbidden_conf_tags.is_empty()
        || perimeter.network.forbidden_conf_tags_attr.is_some();
    if has_network {
        check_network_dimension(
            bundle,
            perimeter,
            config,
            &mut violations,
            &mut dimension_scopes,
        )
        .await?;
    }

    let has_temporal_flow = !perimeter.flow.trusted_approvals.is_empty()
        || !perimeter.flow.untrusted_sources.is_empty();
    let has_context_flow = perimeter.flow.sink_integ_clearance_attr.is_some()
        || !perimeter.flow.sink_integ_cleared_classes.is_empty()
        || perimeter.flow.transition_guard.is_some()
        || !perimeter.flow.required_context_attrs.is_empty()
        || !perimeter.flow.forbidden_sink_conf_tags.is_empty()
        || perimeter.flow.forbidden_sink_conf_attr.is_some()
        || !perimeter.flow.forbidden_sink_integ_tags.is_empty()
        || perimeter.flow.forbidden_sink_integ_attr.is_some();
    if (!perimeter.flow.sensitive_sinks.is_empty() && has_temporal_flow) || has_context_flow {
        check_flow_dimension(
            bundle,
            perimeter,
            config,
            &mut violations,
            &mut dimension_scopes,
        )
        .await?;
    }

    let mut extra_warnings = Vec::new();
    if let Some(reg) = &perimeter.registry {
        check_policy_registry_consistency_into_perimeter(
            bundle,
            reg,
            config,
            &mut violations,
            &mut dimension_scopes,
        );
        if reg.has_private_plane_declarations() {
            if let Some(cached) = cached_private_plane {
                violations.extend(cached.violations.iter().cloned());
                dimension_scopes.extend(cached.dimension_scopes.clone());
                extra_warnings.extend(cached.warnings.iter().cloned());
            } else {
                let eval = evaluate_private_plane_consistency_with_exemptions(
                    bundle,
                    reg,
                    &perimeter.static_exemptions,
                    config,
                )
                .await?;
                violations.extend(eval.violations);
                dimension_scopes.extend(eval.dimension_scopes);
                extra_warnings.extend(eval.warnings);
            }
        }
    }

    for violation in &mut violations {
        if violation.span.is_none() {
            violation.span = resolve_violation_span_from_outcome(bundle, &violation.outcome);
        }
    }

    let mut warnings = extra_warnings;
    for (dim, scope) in &dimension_scopes {
        if let TierLevel::Tier3BoundedK(k) = scope.tier_used {
            warnings.push(format!(
                "Bounded proof warning: perimeter dimension `{dim}` was checked in bounded scope {:?} (K={k}); absence of violations is proved only for histories of length <= {k}.",
                scope.tier_used
            ));
        } else if scope
            .bound_certificate
            .as_ref()
            .is_some_and(|c| !c.is_unbounded_complete())
        {
            warnings.push(format!(
                "Bounded proof warning: perimeter dimension `{dim}` obtained a non-unbounded certificate {:?} (K={:?}).",
                scope.bound_certificate, scope.history_bound
            ));
        }
        if let Some(requested) = scope.requested_domain {
            warnings.push(format!(
                "Domain narrowing warning: perimeter dimension `{dim}` narrowed requested domain {requested} to {}; global pass cannot be certified.",
                scope.domain
            ));
        }
        if scope.is_phys_history_restricted() {
            warnings.push(format!(
                "History cap warning: perimeter dimension `{dim}` used restricted max_phys_history={:?} (below DEFAULT_MAX_PHYS_HISTORY); unbounded global pass cannot be certified.",
                scope.max_phys_history
            ));
        }
        if scope.provider_tier == ProviderModelTier::ContractOverApprox {
            warnings.push(format!(
                "Provider over-approximation warning: perimeter dimension `{dim}` relies on ContractOverApprox abstraction; unconditional pass cannot be certified."
            ));
        }
    }

    Ok(PerimeterReport {
        clean: violations.is_empty(),
        violations,
        dimension_scopes,
        warnings,
    })
}

/// 运行 6 类 Dogwood 专属静态缺陷全量诊断。
pub async fn run_static_defect_checks(
    bundle: &CompiledDogwoodBundle,
    perimeter: Option<&PerimeterConfig>,
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let (findings, _) = run_static_defect_checks_with_warnings(bundle, perimeter, config).await?;
    Ok(findings)
}

/// 运行 6 类 Dogwood 专属静态缺陷全量诊断，并收集求解 `Unknown` / 有界未决告警。
pub async fn run_static_defect_checks_with_warnings(
    bundle: &CompiledDogwoodBundle,
    perimeter: Option<&PerimeterConfig>,
    config: &AnalysisConfig,
) -> Result<(Vec<DefectFinding>, Vec<String>)> {
    run_static_defect_checks_with_cached_private_plane(bundle, perimeter, config, None).await
}

/// 运行 6 类 Dogwood 专属静态缺陷全量诊断，并在传入预计算的 `PrivatePlaneCheckEvaluation` 时直接复用。
pub async fn run_static_defect_checks_with_cached_private_plane(
    bundle: &CompiledDogwoodBundle,
    perimeter: Option<&PerimeterConfig>,
    config: &AnalysisConfig,
    cached_private_plane: Option<&PrivatePlaneCheckEvaluation>,
) -> Result<(Vec<DefectFinding>, Vec<String>)> {
    config.validate()?;
    let mut findings = Vec::new();
    let mut warnings = Vec::new();
    findings.extend(check_temporal_guard_degeneracy_into(bundle, config, &mut warnings).await?);

    if let Some(p) = perimeter
        && !p.expected_isolation_keys.is_empty()
    {
        findings.extend(
            check_cross_partition_state_bleed_into(
                bundle,
                &p.expected_isolation_keys,
                config,
                &mut warnings,
            )
            .await?,
        );
    }

    let exemptions = perimeter
        .map(|p| p.static_exemptions.as_slice())
        .unwrap_or(&[]);
    findings.extend(
        check_unconditional_permit_bypass_into(bundle, exemptions, config, &mut warnings).await?,
    );
    findings.extend(check_shadowed_forbid_into(bundle, config, &mut warnings).await?);

    if let Some(p) = perimeter
        && !p.quota_rules.is_empty()
    {
        findings.extend(
            check_response_based_rate_limit_race_with_keys(
                bundle,
                &p.quota_rules,
                &p.expected_isolation_keys,
                config,
                &mut warnings,
            )
            .await?,
        );
    }
    if let Some(p) = perimeter
        && let Some(reg) = &p.registry
    {
        findings.extend(check_policy_registry_consistency_findings(bundle, reg));
        if reg.has_private_plane_declarations() {
            if let Some(cached) = cached_private_plane {
                findings.extend(cached.findings.iter().cloned());
                warnings.extend(cached.warnings.iter().cloned());
            } else {
                let eval = evaluate_private_plane_consistency_with_exemptions(
                    bundle,
                    reg,
                    &p.static_exemptions,
                    config,
                )
                .await?;
                findings.extend(eval.findings);
                warnings.extend(eval.warnings);
            }
        }
    }
    let default_transition_actions = [
        r#"Box::Action::"taint:declassify""#.to_string(),
        r#"Box::Action::"taint:endorse""#.to_string(),
    ];
    let transition_actions: &[String] = perimeter
        .and_then(|p| p.flow.transition_guard.as_ref())
        .filter(|tg| !tg.actions.is_empty())
        .map(|tg| tg.actions.as_slice())
        .unwrap_or(&default_transition_actions);
    findings.extend(check_transition_inherited_role_findings(
        bundle,
        transition_actions,
    ));
    Ok((findings, warnings))
}

/// 缺陷 #1/#2：跨全部可达 `RequestEnv` 检查不可满足或恒真冗余时序守卫。
pub async fn check_temporal_guard_degeneracy(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let mut warnings = Vec::new();
    check_temporal_guard_degeneracy_into(bundle, config, &mut warnings).await
}

#[derive(Default)]
struct LeafDegeneracyAcc {
    reachable_envs: Vec<RequestEnvSummary>,
    unsat_true_envs: Vec<RequestEnvSummary>,
    unsat_false_envs: Vec<RequestEnvSummary>,
    has_unknown_reach_env: bool,
    true_scope: Option<ProofScope>,
    false_scope: Option<ProofScope>,
    leaf_warnings: Vec<String>,
}

#[derive(Default)]
struct RuleDegeneracyAcc {
    static_reach_envs: Vec<RequestEnvSummary>,
    rule_unsat_envs: Vec<RequestEnvSummary>,
    has_unknown_env: bool,
    rule_scope: Option<ProofScope>,
    rule_warnings: Vec<String>,
    leaves: Vec<LeafDegeneracyAcc>,
}

struct PreparedDegeneracyRule {
    rule_idx: usize,
    m_r: Term,
    proj: Option<LinearLeafProjection>,
    leaves: Vec<(usize, Term, Term)>,
}

async fn check_temporal_guard_degeneracy_into(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    if bundle.executable_leaves().is_empty() {
        return Ok(Vec::new());
    }
    let leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();

    let mut target_rules: Vec<(String, Vec<String>)> = Vec::new();
    for policy in bundle.lowered().as_cedar().policies() {
        let referenced = collect_referenced_leaves(policy, &leaf_ids);
        if !referenced.is_empty() {
            target_rules.push((policy.id().to_string(), referenced));
        }
    }
    if target_rules.is_empty() {
        return Ok(Vec::new());
    }

    let mut active_env_counts = vec![0usize; target_rules.len()];
    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        for (rule_idx, (pid, _)) in target_rules.iter().enumerate() {
            if env_bundle
                .rule_match_term(pid)
                .is_some_and(|m| m != Term::from(false))
            {
                active_env_counts[rule_idx] += 1;
            }
        }
    }

    let mut accs: Vec<RuleDegeneracyAcc> = target_rules
        .iter()
        .map(|(_, referenced)| RuleDegeneracyAcc {
            leaves: (0..referenced.len())
                .map(|_| LeafDegeneracyAcc::default())
                .collect(),
            ..RuleDegeneracyAcc::default()
        })
        .collect();

    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        let ctx_term = &env_bundle.symenv().request.context;
        let ctx_ty = ctx_term.type_of();
        let ctx_rty = match &ctx_ty {
            TermType::Record { rty } => Some(rty),
            _ => None,
        };

        let mut prepared: Vec<PreparedDegeneracyRule> = Vec::new();
        let mut registered: Vec<Term> = Vec::new();
        let mut seen_reg: BTreeSet<Term> = BTreeSet::new();

        for (rule_idx, (pid, referenced)) in target_rules.iter().enumerate() {
            let Some(m_r) = env_bundle.rule_match_term(pid) else {
                continue;
            };
            if m_r == Term::from(false) {
                continue;
            }
            let proj = if referenced.len() >= 2 {
                let p = project_leaves_linear(
                    &m_r,
                    ctx_term,
                    referenced,
                    &format!("__dw_deg_r{rule_idx}_"),
                );
                push_unique_bool_term(&mut registered, &mut seen_reg, m_r.clone());
                push_unique_bool_term(&mut registered, &mut seen_reg, p.term.clone());
                for (_, var_term) in &p.free_vars {
                    push_unique_bool_term(&mut registered, &mut seen_reg, var_term.clone());
                }
                Some(p)
            } else {
                None
            };

            let mut leaf_items: Vec<(usize, Term, Term)> = Vec::new();
            if let Some(rty) = ctx_rty {
                for (leaf_idx, leaf_id) in referenced.iter().enumerate() {
                    if !rty.contains_key(leaf_id.as_str()) {
                        continue;
                    }
                    // 在编译期 Term 上通过 Shannon 余因子求精确位置读取前件 Read_{r,l} = M_r[T] XOR M_r[F]。
                    let read_term = leaf_pivot_read_term(&m_r, ctx_term, leaf_id);
                    if read_term == Term::from(false) {
                        continue;
                    }
                    let leaf_term = term_factory::record_get(ctx_term.clone(), &Attr::new(leaf_id));
                    push_unique_bool_term(&mut registered, &mut seen_reg, read_term.clone());
                    push_unique_bool_term(&mut registered, &mut seen_reg, leaf_term.clone());
                    leaf_items.push((leaf_idx, read_term, leaf_term));
                }
            }

            if proj.is_some() || !leaf_items.is_empty() {
                prepared.push(PreparedDegeneracyRule {
                    rule_idx,
                    m_r,
                    proj,
                    leaves: leaf_items,
                });
            }
        }

        if prepared.is_empty() {
            continue;
        }

        let env_sum = env_bundle.env_summary().clone();
        let mut session = Box::pin(EnvCustomQuerySession::new(
            bundle,
            env_bundle,
            &registered,
            config,
        ))
        .await?;
        let env_res: Result<()> = async {
            for item in prepared {
                let (pid, referenced) = &target_rules[item.rule_idx];
                let acc = &mut accs[item.rule_idx];
                let mut rule_unsat_this_env = false;

                // 多叶规则先检验整体时序可满足性，捕获跨 when/unless 块同体异窗矛盾。
                if let Some(proj) = item.proj {
                    let static_sat = if proj.term == Term::from(false) {
                        TermSat::Unsat
                    } else if proj.free_vars.is_empty() {
                        static_term_satisfiable_with_session(
                            &mut session,
                            bundle,
                            env_bundle,
                            &proj.term,
                            config,
                        )
                        .await?
                    } else {
                        match term_satisfiable_in_mode_with_session(
                            &mut session,
                            bundle,
                            env_bundle,
                            &proj.term,
                            EnvQueryMode::OverApproxTier1,
                            false,
                            config,
                        )
                        .await?
                        {
                            TermSat::Unknown(reason)
                                if reason.contains("Tier-1 over-approximation satisfiable") =>
                            {
                                TermSat::Sat
                            }
                            other => other,
                        }
                    };
                    match static_sat {
                        TermSat::Unsat => {}
                        TermSat::Unknown(reason) => {
                            acc.has_unknown_env = true;
                            acc.rule_warnings.push(format!(
                                "Inconclusive defect check [UnsatisfiableTemporalGuard] policy={pid} @ {env_sum}: static reachability check returned unknown: {reason}"
                            ));
                        }
                        TermSat::Sat => {
                            acc.static_reach_envs.push(env_sum.clone());
                            let q_rule = CustomEnvQuery {
                                target_terms: vec![item.m_r],
                                mode: EnvQueryMode::ExactOrBounded,
                                expected_decision: None,
                                expect_error: false,
                                expected_leaves: BTreeMap::new(),
                            };
                            match run_session_query(
                                &mut session,
                                bundle,
                                env_bundle,
                                &q_rule,
                                &[],
                                config,
                            )
                            .await
                            {
                                Ok(CheckOutcome::Proved { scope }) if is_global_proof(&scope) => {
                                    rule_unsat_this_env = true;
                                    acc.rule_unsat_envs.push(env_sum.clone());
                                    ProofScope::merge_into(&mut acc.rule_scope, scope);
                                }
                                Ok(CheckOutcome::Proved { scope }) => {
                                    acc.has_unknown_env = true;
                                    acc.rule_warnings.push(format!(
                                        "Inconclusive defect check [UnsatisfiableTemporalGuard] policy={pid} @ {env_sum}: {}, cannot globally prove unsatisfiability",
                                        format_non_global_scope_reason(&scope)
                                    ));
                                }
                                Ok(
                                    CheckOutcome::Counterexample { .. }
                                    | CheckOutcome::SymbolicSat { .. },
                                ) => {}
                                Ok(CheckOutcome::Unknown { reason }) => {
                                    acc.has_unknown_env = true;
                                    acc.rule_warnings.push(format!(
                                        "Inconclusive defect check [UnsatisfiableTemporalGuard] policy={pid} @ {env_sum}: {reason}"
                                    ));
                                }
                                Err(Error::ReplayMismatch { step, detail }) => {
                                    acc.has_unknown_env = true;
                                    acc.rule_warnings.push(format!(
                                        "Inconclusive defect check [UnsatisfiableTemporalGuard] policy={pid} @ {env_sum}: replay mismatch (step={step}): {detail}"
                                    ));
                                }
                                Err(err) => return Err(err),
                            }
                        }
                    }
                }

                if rule_unsat_this_env && active_env_counts[item.rule_idx] == 1 {
                    continue;
                }

                for (leaf_idx, read_term, leaf_term) in item.leaves {
                    let leaf_id = &referenced[leaf_idx];
                    let lacc = &mut acc.leaves[leaf_idx];
                    let read_sat = if referenced.len() == 1 {
                        static_term_satisfiable_with_session(
                            &mut session,
                            bundle,
                            env_bundle,
                            &read_term,
                            config,
                        )
                        .await?
                    } else {
                        match term_satisfiable_in_mode_with_session(
                            &mut session,
                            bundle,
                            env_bundle,
                            &read_term,
                            EnvQueryMode::ZeroHistory,
                            false,
                            config,
                        )
                        .await?
                        {
                            TermSat::Sat => TermSat::Sat,
                            TermSat::Unsat => TermSat::Unsat,
                            TermSat::Unknown(zero_reason)
                                if zero_reason.starts_with(BOUNDED_PROOF_REASON_PREFIX) =>
                            {
                                term_satisfiable_in_mode_with_session(
                                    &mut session,
                                    bundle,
                                    env_bundle,
                                    &read_term,
                                    EnvQueryMode::ExactOrBounded,
                                    false,
                                    config,
                                )
                                .await?
                            }
                            TermSat::Unknown(zero_reason) => TermSat::Unknown(zero_reason),
                        }
                    };
                    match read_sat {
                        TermSat::Unsat => continue,
                        TermSat::Unknown(reason) => {
                            lacc.has_unknown_reach_env = true;
                            lacc.leaf_warnings.push(format!(
                                "Inconclusive defect check [TemporalGuardDegeneracy] policy={pid} leaf={leaf_id} @ {env_sum}: read-antecedent reachability check returned unknown: {reason}"
                            ));
                            continue;
                        }
                        TermSat::Sat => {}
                    }

                    lacc.reachable_envs.push(env_sum.clone());

                    let q_true = CustomEnvQuery {
                        target_terms: vec![read_term.clone(), leaf_term.clone()],
                        mode: EnvQueryMode::ExactOrBounded,
                        expected_decision: None,
                        expect_error: false,
                        expected_leaves: BTreeMap::from([(leaf_id.clone(), true)]),
                    };
                    match run_session_query(
                        &mut session,
                        bundle,
                        env_bundle,
                        &q_true,
                        &[],
                        config,
                    )
                    .await?
                    {
                        CheckOutcome::Proved { scope } if is_global_proof(&scope) => {
                            lacc.unsat_true_envs.push(env_sum.clone());
                            ProofScope::merge_into(&mut lacc.true_scope, scope);
                        }
                        CheckOutcome::Proved { scope } => {
                            lacc.leaf_warnings.push(format!(
                                "Inconclusive defect check [UnsatisfiableTemporalGuard] policy={pid} leaf={leaf_id} @ {env_sum}: {}, cannot globally prove unsatisfiability",
                                format_non_global_scope_reason(&scope)
                            ));
                        }
                        CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. } => {}
                        CheckOutcome::Unknown { reason } => {
                            lacc.leaf_warnings.push(format!(
                                "Inconclusive defect check [UnsatisfiableTemporalGuard] policy={pid} leaf={leaf_id} @ {env_sum}: {reason}"
                            ));
                        }
                    }

                    let q_false = CustomEnvQuery {
                        target_terms: vec![read_term, term_factory::not(leaf_term)],
                        mode: EnvQueryMode::ExactOrBounded,
                        expected_decision: None,
                        expect_error: false,
                        expected_leaves: BTreeMap::from([(leaf_id.clone(), false)]),
                    };
                    match run_session_query(
                        &mut session,
                        bundle,
                        env_bundle,
                        &q_false,
                        &[],
                        config,
                    )
                    .await?
                    {
                        CheckOutcome::Proved { scope } if is_global_proof(&scope) => {
                            lacc.unsat_false_envs.push(env_sum.clone());
                            ProofScope::merge_into(&mut lacc.false_scope, scope);
                        }
                        CheckOutcome::Proved { scope } => {
                            lacc.leaf_warnings.push(format!(
                                "Inconclusive defect check [RedundantTemporalGuard] policy={pid} leaf={leaf_id} @ {env_sum}: {}, cannot globally prove tautology",
                                format_non_global_scope_reason(&scope)
                            ));
                        }
                        CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. } => {}
                        CheckOutcome::Unknown { reason } => {
                            lacc.leaf_warnings.push(format!(
                                "Inconclusive defect check [RedundantTemporalGuard] policy={pid} leaf={leaf_id} @ {env_sum}: {reason}"
                            ));
                        }
                    }
                }
            }
            Ok(())
        }
        .await;
        session.shutdown().await;
        env_res?;
    }

    let mut findings = Vec::new();
    for ((pid, referenced), acc) in target_rules.into_iter().zip(accs) {
        warnings.extend(acc.rule_warnings);
        if referenced.len() >= 2 && !acc.rule_unsat_envs.is_empty() {
            let all_envs =
                !acc.has_unknown_env && acc.rule_unsat_envs.len() == acc.static_reach_envs.len();
            let envs = acc.rule_unsat_envs;
            let span = resolve_defect_span(bundle, Some(&pid), None);
            let discriminator = Some("rule_unsat".to_string());
            let finding_hash = compute_finding_hash_with_discriminator(
                DefectKind::UnsatisfiableTemporalGuard,
                Some(&pid),
                None,
                &envs,
                discriminator.as_deref(),
            );
            findings.push(DefectFinding {
                kind: DefectKind::UnsatisfiableTemporalGuard,
                severity: if all_envs {
                    Severity::High
                } else {
                    Severity::Info
                },
                policy_id: Some(pid.clone()),
                leaf_id: None,
                envs,
                message: if all_envs {
                    format!(
                        "Conjunction of temporal guards in policy `{pid}` is unsatisfiable in all reachable request environments"
                    )
                } else {
                    format!(
                        "Conjunction of temporal guards in policy `{pid}` is unsatisfiable in some reachable request environments"
                    )
                },
                proof_scope: acc.rule_scope,
                witnesses: Vec::new(),
                span,
                discriminator,
                finding_hash,
            });
            if all_envs {
                continue;
            }
        }

        for (leaf_id, lacc) in referenced.into_iter().zip(acc.leaves) {
            warnings.extend(lacc.leaf_warnings);
            if !lacc.unsat_true_envs.is_empty() {
                let all_envs = !lacc.has_unknown_reach_env
                    && lacc.unsat_true_envs.len() == lacc.reachable_envs.len();
                let envs = lacc.unsat_true_envs;
                let span = resolve_defect_span(bundle, Some(&pid), Some(&leaf_id));
                let discriminator = Some("leaf_unsat".to_string());
                let finding_hash = compute_finding_hash_with_discriminator(
                    DefectKind::UnsatisfiableTemporalGuard,
                    Some(&pid),
                    Some(&leaf_id),
                    &envs,
                    discriminator.as_deref(),
                );
                findings.push(DefectFinding {
                    kind: DefectKind::UnsatisfiableTemporalGuard,
                    severity: if all_envs {
                        Severity::High
                    } else {
                        Severity::Info
                    },
                    policy_id: Some(pid.clone()),
                    leaf_id: Some(leaf_id.clone()),
                    envs,
                    message: if all_envs {
                        format!(
                            "Temporal guard `{leaf_id}` in policy `{pid}` is unsatisfiable in all reachable request environments"
                        )
                    } else {
                        format!(
                            "Temporal guard `{leaf_id}` in policy `{pid}` is unsatisfiable in some reachable request environments"
                        )
                    },
                    proof_scope: lacc.true_scope,
                    witnesses: Vec::new(),
                    span,
                    discriminator,
                    finding_hash,
                });
            }
            if !lacc.unsat_false_envs.is_empty() {
                let all_envs = !lacc.has_unknown_reach_env
                    && lacc.unsat_false_envs.len() == lacc.reachable_envs.len();
                let envs = lacc.unsat_false_envs;
                let span = resolve_defect_span(bundle, Some(&pid), Some(&leaf_id));
                let discriminator = Some("leaf_redundant".to_string());
                let finding_hash = compute_finding_hash_with_discriminator(
                    DefectKind::RedundantTemporalGuard,
                    Some(&pid),
                    Some(&leaf_id),
                    &envs,
                    discriminator.as_deref(),
                );
                findings.push(DefectFinding {
                    kind: DefectKind::RedundantTemporalGuard,
                    severity: if all_envs {
                        Severity::High
                    } else {
                        Severity::Info
                    },
                    policy_id: Some(pid.clone()),
                    leaf_id: Some(leaf_id.clone()),
                    envs,
                    message: if all_envs {
                        format!(
                            "Temporal guard `{leaf_id}` in policy `{pid}` is always true (redundant) in all reachable request environments"
                        )
                    } else {
                        format!(
                            "Temporal guard `{leaf_id}` in policy `{pid}` is always true in some reachable request environments"
                        )
                    },
                    proof_scope: lacc.false_scope,
                    witnesses: Vec::new(),
                    span,
                    discriminator,
                    finding_hash,
                });
            }
        }
    }
    Ok(findings)
}

/// 缺陷 #3：采用单迹双掩码差分编码检查跨分区状态泄漏。
pub async fn check_cross_partition_state_bleed(
    bundle: &CompiledDogwoodBundle,
    expected_keys: &[Vec<String>],
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let mut warnings = Vec::new();
    check_cross_partition_state_bleed_into(bundle, expected_keys, config, &mut warnings).await
}

async fn check_cross_partition_state_bleed_into(
    bundle: &CompiledDogwoodBundle,
    expected_keys: &[Vec<String>],
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    if expected_keys.is_empty() || bundle.executable_leaves().is_empty() {
        return Ok(Vec::new());
    }
    let key_desc: Vec<String> = expected_keys.iter().map(|k| k.join(".")).collect();
    let mut sorted_keys = key_desc.clone();
    sorted_keys.sort();
    sorted_keys.dedup();
    let bleed_discriminator = format!("bleed:{}", sorted_keys.join(","));
    let mut findings = Vec::new();
    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        match solve_cross_partition_bleed(bundle, env_bundle, expected_keys, config).await? {
            CheckOutcome::Proved { scope } if is_global_proof(&scope) => {}
            CheckOutcome::Proved { scope } => {
                warnings.push(format!(
                    "Inconclusive defect check [CrossPartitionStateBleed] @ {} (expected isolation keys [{}]): {}; cannot globally rule out cross-partition state bleed",
                    env_bundle.env_summary(),
                    key_desc.join(", "),
                    format_non_global_scope_reason(&scope),
                ));
            }
            CheckOutcome::Counterexample { witness } => {
                let envs = vec![env_bundle.env_summary().clone()];
                let span = resolve_env_temporal_leaf_span(bundle, env_bundle, Some(&witness), None);
                let discriminator = Some(bleed_discriminator.clone());
                let finding_hash = compute_finding_hash_with_discriminator(
                    DefectKind::CrossPartitionStateBleed,
                    None,
                    None,
                    &envs,
                    discriminator.as_deref(),
                );
                findings.push(DefectFinding {
                    kind: DefectKind::CrossPartitionStateBleed,
                    severity: Severity::High,
                    policy_id: None,
                    leaf_id: None,
                    envs,
                    message: format!(
                        "Cross-partition state bleed in {}: history events across expected isolation keys [{}] alter the final authorization decision",
                        env_bundle.env_summary(),
                        key_desc.join(", ")
                    ),
                    proof_scope: None,
                    witnesses: vec![witness],
                    span,
                    discriminator,
                    finding_hash,
                });
            }
            CheckOutcome::SymbolicSat {
                scope,
                required_len,
                witness,
                ..
            } => {
                let envs = vec![env_bundle.env_summary().clone()];
                let span =
                    resolve_env_temporal_leaf_span(bundle, env_bundle, witness.as_ref(), None);
                let discriminator = Some(bleed_discriminator.clone());
                let finding_hash = compute_finding_hash_with_discriminator(
                    DefectKind::CrossPartitionStateBleed,
                    None,
                    None,
                    &envs,
                    discriminator.as_deref(),
                );
                findings.push(DefectFinding {
                    kind: DefectKind::CrossPartitionStateBleed,
                    severity: Severity::High,
                    policy_id: None,
                    leaf_id: None,
                    envs,
                    message: format!(
                        "Symbolic model shows cross-partition state bleed in {} (expected isolation keys [{}], required trace length {required_len})",
                        env_bundle.env_summary(),
                        key_desc.join(", ")
                    ),
                    proof_scope: Some(scope),
                    witnesses: witness.into_iter().collect(),
                    span,
                    discriminator,
                    finding_hash,
                });
            }
            CheckOutcome::Unknown { reason } => {
                warnings.push(format!(
                    "Inconclusive defect check [CrossPartitionStateBleed] @ {} (expected isolation keys [{}]): {reason}",
                    env_bundle.env_summary(),
                    key_desc.join(", ")
                ));
            }
        }
    }
    Ok(findings)
}

/// 缺陷 #4：检查无条件 `permit` 旁路时序护栏，区分全覆盖遮蔽与局部无状态旁路。
pub async fn check_unconditional_permit_bypass(
    bundle: &CompiledDogwoodBundle,
    exemptions: &[StaticExemptionDecl],
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let mut warnings = Vec::new();
    check_unconditional_permit_bypass_into(bundle, exemptions, config, &mut warnings).await
}

struct PreparedBypassRule<'a> {
    rg_idx: usize,
    r_g: &'a Policy,
    rg_id: String,
    m_g: Term,
    proj: LinearLeafProjection,
    has_exemptions: bool,
    exempt_disj: Term,
}

async fn check_unconditional_permit_bypass_into(
    bundle: &CompiledDogwoodBundle,
    exemptions: &[StaticExemptionDecl],
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    if bundle.executable_leaves().is_empty() {
        return Ok(Vec::new());
    }
    let leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();

    let mut guarded_permits: Vec<(&Policy, String, Vec<String>)> = Vec::new();
    let mut guarded_ids: BTreeSet<String> = BTreeSet::new();
    let mut unconditional_permits: Vec<(&Policy, String)> = Vec::new();
    for p in bundle.lowered().as_cedar().policies() {
        if p.effect() != Effect::Permit {
            continue;
        }
        let pid = p.id().to_string();
        let leaves = collect_referenced_leaves(p, &leaf_ids);
        if leaves.is_empty() {
            unconditional_permits.push((p, pid));
        } else {
            guarded_ids.insert(pid.clone());
            guarded_permits.push((p, pid, leaves));
        }
    }
    if guarded_permits.is_empty() || unconditional_permits.is_empty() {
        return Ok(Vec::new());
    }

    let mut per_rule_findings: Vec<Vec<DefectFinding>> = vec![Vec::new(); guarded_permits.len()];
    let mut per_rule_warnings: Vec<Vec<String>> = vec![Vec::new(); guarded_permits.len()];

    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        let applicable_uncond: Vec<(&Policy, &str, Term)> = unconditional_permits
            .iter()
            .filter_map(|(p, pid)| {
                let m = env_bundle.rule_match_term(pid)?;
                (m != Term::from(false)).then_some((*p, pid.as_str(), m))
            })
            .collect();
        if applicable_uncond.is_empty() {
            continue;
        }

        // 对比集剥离全部读取时序叶的 permit 规则（保留全部 forbid 与纯静态 permit），
        // 且按 RequestEnv 外提一次构造决策 Term。
        let rule_entries = collect_compiled_rule_entries(env_bundle);
        let a_static = subset_decision_term_from_entries(
            &rule_entries,
            |id| !guarded_ids.contains(id),
            config.decision_mode,
        );
        let a_static_has_leaf = term_mentions_temporal_leaf(&a_static, env_bundle, bundle);
        let a_p = env_bundle.decision_term(config.decision_mode).clone();
        let ctx_term = &env_bundle.symenv().request.context;

        let mut prepared: Vec<PreparedBypassRule<'_>> = Vec::new();
        let mut registered: Vec<Term> = Vec::new();
        let mut seen_reg: BTreeSet<Term> = BTreeSet::new();
        push_unique_bool_term(&mut registered, &mut seen_reg, a_static.clone());
        push_unique_bool_term(&mut registered, &mut seen_reg, a_p.clone());
        for (_, _, m_b) in &applicable_uncond {
            push_unique_bool_term(&mut registered, &mut seen_reg, m_b.clone());
        }

        for (rg_idx, (r_g, rg_id, rg_leaves)) in guarded_permits.iter().enumerate() {
            let Some(m_g) = env_bundle.rule_match_term(rg_id) else {
                continue;
            };
            if m_g == Term::from(false) {
                continue;
            }
            // 以线性 O(|M_r|) 记忆化 DAG 节点访问（辅以 BTreeSet/BTreeMap 的 O(k log k) 有序查找与叶名字符串比较）完成极性消元与自由布尔 Term::Var 替换（废除 O(2^k) 复制与 6 叶硬截断）。
            let proj =
                project_leaves_linear(&m_g, ctx_term, rg_leaves, &format!("__dw_byp_r{rg_idx}_"));
            if proj.term == Term::from(false) {
                continue;
            }
            let mut has_exemptions = false;
            let mut exempt_disj = Term::from(false);
            for (r_b, rb_id, m_b) in &applicable_uncond {
                if is_exemption_declared(exemptions, rg_id, rb_id, r_g, r_b) {
                    has_exemptions = true;
                    exempt_disj = term_factory::or(exempt_disj, m_b.clone());
                }
            }
            push_unique_bool_term(&mut registered, &mut seen_reg, m_g.clone());
            push_unique_bool_term(&mut registered, &mut seen_reg, proj.term.clone());
            for (_, var_term) in &proj.free_vars {
                push_unique_bool_term(&mut registered, &mut seen_reg, var_term.clone());
            }
            prepared.push(PreparedBypassRule {
                rg_idx,
                r_g,
                rg_id: rg_id.clone(),
                m_g,
                proj,
                has_exemptions,
                exempt_disj,
            });
        }

        if prepared.is_empty() {
            continue;
        }

        let env_sum = env_bundle.env_summary().clone();
        let uncond_ids: Vec<&str> = applicable_uncond.iter().map(|(_, id, _)| *id).collect();
        let mut session = Box::pin(EnvCustomQuerySession::new(
            bundle,
            env_bundle,
            &registered,
            config,
        ))
        .await?;
        let env_res: Result<()> = async {
            for item in prepared {
                let rg_findings = &mut per_rule_findings[item.rg_idx];
                let rg_warnings = &mut per_rule_warnings[item.rg_idx];
                let not_mg = term_factory::not(item.m_g.clone());

                // 1. 检查全覆盖遮蔽：S_g && !M_g && !A_static 全局 UNSAT；
                //    命中后仍须扣除 static_exemptions 白名单谓词。
                let full_shadow_mode = if item.proj.free_vars.is_empty() && a_static_has_leaf {
                    EnvQueryMode::ExactOrBounded
                } else {
                    EnvQueryMode::OverApproxTier1
                };
                let full_shadow_q = CustomEnvQuery {
                    target_terms: vec![
                        item.proj.term.clone(),
                        not_mg.clone(),
                        term_factory::not(a_static.clone()),
                    ],
                    mode: full_shadow_mode,
                    expected_decision: None,
                    expect_error: false,
                    expected_leaves: BTreeMap::new(),
                };
                let full_shadow_scope = match run_session_query(
                    &mut session,
                    bundle,
                    env_bundle,
                    &full_shadow_q,
                    &[],
                    config,
                )
                .await
                {
                    Ok(CheckOutcome::Proved { scope }) if is_global_proof(&scope) => Some(scope),
                    Ok(_) | Err(Error::ReplayMismatch { .. }) => None,
                    Err(err) => return Err(err),
                };

                if let Some(scope) = full_shadow_scope {
                    if item.has_exemptions {
                        let unexempted_base = [
                            not_mg.clone(),
                            term_factory::not(item.exempt_disj.clone()),
                            a_p.clone(),
                        ];
                        let unexempted_outcome = solve_projected_witness_with_session(
                            &mut session,
                            bundle,
                            env_bundle,
                            &item.proj,
                            &unexempted_base,
                            Some(DecisionKind::Allow),
                            config,
                        )
                        .await?;
                        match classify_full_shadow_bypass_outcome(
                            &item.rg_id,
                            &uncond_ids,
                            env_sum.clone(),
                            scope.clone(),
                            unexempted_outcome,
                        ) {
                            FullShadowOutcome::Bypass(mut finding) => {
                                finding.span = resolve_full_shadow_bypass_span(
                                    bundle,
                                    &item.rg_id,
                                    &uncond_ids,
                                    &finding.witnesses,
                                );
                                rg_findings.push(*finding);
                                continue;
                            }
                            FullShadowOutcome::Inconclusive(warning) => {
                                rg_warnings.push(warning);
                                continue;
                            }
                            FullShadowOutcome::NoBypass => {
                                // 全部被遮蔽请求均命中 static_exemptions 显式白名单：验证可达后降级为 Info。
                                let full_base = [not_mg.clone(), a_p.clone()];
                                let full_outcome = solve_projected_witness_with_session(
                                    &mut session,
                                    bundle,
                                    env_bundle,
                                    &item.proj,
                                    &full_base,
                                    Some(DecisionKind::Allow),
                                    config,
                                )
                                .await?;
                                match classify_full_shadow_bypass_outcome_with_exemption(
                                    &item.rg_id,
                                    &uncond_ids,
                                    env_sum.clone(),
                                    scope,
                                    full_outcome,
                                    true,
                                ) {
                                    FullShadowOutcome::Bypass(mut finding) => {
                                        finding.span = resolve_full_shadow_bypass_span(
                                            bundle,
                                            &item.rg_id,
                                            &uncond_ids,
                                            &finding.witnesses,
                                        );
                                        rg_findings.push(*finding);
                                        continue;
                                    }
                                    FullShadowOutcome::Inconclusive(warning) => {
                                        rg_warnings.push(warning);
                                        continue;
                                    }
                                    FullShadowOutcome::NoBypass => continue,
                                }
                            }
                        }
                    }

                    let full_base = [not_mg.clone(), a_p.clone()];
                    let outcome = solve_projected_witness_with_session(
                        &mut session,
                        bundle,
                        env_bundle,
                        &item.proj,
                        &full_base,
                        Some(DecisionKind::Allow),
                        config,
                    )
                    .await?;
                    match classify_full_shadow_bypass_outcome(
                        &item.rg_id,
                        &uncond_ids,
                        env_sum.clone(),
                        scope,
                        outcome,
                    ) {
                        FullShadowOutcome::Bypass(mut finding) => {
                            finding.span = resolve_full_shadow_bypass_span(
                                bundle,
                                &item.rg_id,
                                &uncond_ids,
                                &finding.witnesses,
                            );
                            rg_findings.push(*finding);
                            continue;
                        }
                        FullShadowOutcome::Inconclusive(warning) => {
                            rg_warnings.push(warning);
                            continue;
                        }
                        FullShadowOutcome::NoBypass => continue,
                    }
                }

                // 2. 检查局部无状态旁路：逐条无条件 permit 复用当前环境持久化会话检查 S_g && !M_g && M_bypass && A_static && A_P。
                for (r_bypass, rb_id, m_bypass) in &applicable_uncond {
                    let base_terms = [
                        not_mg.clone(),
                        m_bypass.clone(),
                        a_static.clone(),
                        a_p.clone(),
                    ];
                    let outcome = solve_projected_witness_with_session(
                        &mut session,
                        bundle,
                        env_bundle,
                        &item.proj,
                        &base_terms,
                        Some(DecisionKind::Allow),
                        config,
                    )
                    .await?;
                    match outcome {
                        CheckOutcome::Counterexample { witness } => {
                            let exempted = is_exemption_declared(
                                exemptions,
                                &item.rg_id,
                                rb_id,
                                item.r_g,
                                r_bypass,
                            );
                            let envs = vec![env_sum.clone()];
                            let span = resolve_defect_span(bundle, Some(rb_id), None);
                            let discriminator = Some(format!("bypass:{rb_id}"));
                            let finding_hash = compute_finding_hash_with_discriminator(
                                DefectKind::UnconditionalPermitBypassingTemporalGuard,
                                Some(&item.rg_id),
                                None,
                                &envs,
                                discriminator.as_deref(),
                            );
                            rg_findings.push(DefectFinding {
                                kind: DefectKind::UnconditionalPermitBypassingTemporalGuard,
                                severity: if exempted {
                                    Severity::Info
                                } else {
                                    Severity::Medium
                                },
                                policy_id: Some(item.rg_id.clone()),
                                leaf_id: None,
                                envs,
                                message: if exempted {
                                    format!(
                                        "Unconditional permit `{rb_id}` partially bypasses temporally guarded policy `{}` (explicitly exempted in static_exemptions)",
                                        item.rg_id
                                    )
                                } else {
                                    format!(
                                        "Unconditional permit `{rb_id}` partially bypasses temporally guarded policy `{}` without a static_exemptions declaration",
                                        item.rg_id
                                    )
                                },
                                proof_scope: None,
                                witnesses: vec![witness],
                                span,
                                discriminator,
                                finding_hash,
                            });
                        }
                        CheckOutcome::SymbolicSat { scope, witness, .. } => {
                            let exempted = is_exemption_declared(
                                exemptions,
                                &item.rg_id,
                                rb_id,
                                item.r_g,
                                r_bypass,
                            );
                            let envs = vec![env_sum.clone()];
                            let span = resolve_defect_span(bundle, Some(rb_id), None);
                            let discriminator = Some(format!("bypass:{rb_id}"));
                            let finding_hash = compute_finding_hash_with_discriminator(
                                DefectKind::UnconditionalPermitBypassingTemporalGuard,
                                Some(&item.rg_id),
                                None,
                                &envs,
                                discriminator.as_deref(),
                            );
                            rg_findings.push(DefectFinding {
                                kind: DefectKind::UnconditionalPermitBypassingTemporalGuard,
                                severity: if exempted {
                                    Severity::Info
                                } else {
                                    Severity::Medium
                                },
                                policy_id: Some(item.rg_id.clone()),
                                leaf_id: None,
                                envs,
                                message: format!(
                                    "Unconditional permit `{rb_id}` has a symbolic bypass model over temporally guarded policy `{}`",
                                    item.rg_id
                                ),
                                proof_scope: Some(scope),
                                witnesses: witness.into_iter().collect(),
                                span,
                                discriminator,
                                finding_hash,
                            });
                        }
                        CheckOutcome::Proved { scope } if is_global_proof(&scope) => {}
                        CheckOutcome::Proved { scope } => {
                            rg_warnings.push(format!(
                                "Inconclusive defect check [UnconditionalPermitBypassingTemporalGuard] policy={} bypass={rb_id} @ {env_sum}: {}",
                                item.rg_id,
                                format_non_global_scope_reason(&scope)
                            ));
                        }
                        CheckOutcome::Unknown { reason } => {
                            rg_warnings.push(format!(
                                "Inconclusive defect check [UnconditionalPermitBypassingTemporalGuard] policy={} bypass={rb_id} @ {env_sum}: {reason}",
                                item.rg_id
                            ));
                        }
                    }
                }
            }
            Ok(())
        }
        .await;
        session.shutdown().await;
        env_res?;
    }

    let mut findings = Vec::new();
    for (rf, rw) in per_rule_findings.into_iter().zip(per_rule_warnings) {
        findings.extend(rf);
        warnings.extend(rw);
    }
    Ok(findings)
}

struct ForbidCheckState {
    id: String,
    alive: bool,
    has_unique_non_opt: bool,
    best_scope: Option<ProofScope>,
}

/// 缺陷 #5：直接对比已编译决策项 $A_P$ 与 $A_{P \setminus \{f\}}$ 验证被遮蔽 `forbid`（复用单环境持久化会话）。
pub async fn check_shadowed_forbid(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let mut warnings = Vec::new();
    check_shadowed_forbid_into(bundle, config, &mut warnings).await
}

async fn check_shadowed_forbid_into(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    let forbids: Vec<&Policy> = bundle
        .lowered()
        .as_cedar()
        .policies()
        .filter(|p| p.effect() == Effect::Forbid)
        .collect();
    if forbids.is_empty() {
        return Ok(Vec::new());
    }

    let has_source_ctx = bundle.source_context().is_some();
    let mut states: Vec<ForbidCheckState> = Vec::with_capacity(forbids.len());
    for f_pol in &forbids {
        let f_id = f_pol.id().to_string();
        let unique_non_opt = forbid_unique_non_optional_providers(bundle, &f_id);
        let has_unique_non_opt = !unique_non_opt.is_empty();
        let alive = if has_unique_non_opt && !has_source_ctx {
            warnings.push(format!(
                "Inconclusive defect check [ShadowedForbid] policy={f_id}: missing source context, and removing this forbid eliminates unique non-optional provider(s) [{}] whose pre-Cedar fail-closed errors could alter authorization; skipped conservatively",
                unique_non_opt.join(", ")
            ));
            false
        } else {
            true
        };
        states.push(ForbidCheckState {
            id: f_id,
            alive,
            has_unique_non_opt,
            best_scope: None,
        });
    }

    let zero_scope =
        ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
            .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
    let zero_scope_is_global = is_global_proof(&zero_scope);

    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        if !states.iter().any(|s| s.alive) {
            break;
        }
        let rule_entries = collect_compiled_rule_entries(env_bundle);
        let a_orig = env_bundle.decision_term(config.decision_mode).clone();

        let mut pending: Vec<(usize, Term)> = Vec::new();
        let mut registered: Vec<Term> = Vec::new();
        let mut seen_reg: BTreeSet<Term> = BTreeSet::new();

        for (idx, state) in states.iter_mut().enumerate() {
            if !state.alive {
                continue;
            }
            let f_active = rule_entries
                .iter()
                .find(|(id, _, _, _)| *id == state.id.as_str())
                .is_some_and(|(_, _, m_f, err_f)| {
                    *m_f != Term::from(false)
                        || (config.decision_mode == DecisionMode::HostStrict
                            && *err_f != Term::from(false))
                });
            if !f_active {
                if zero_scope_is_global {
                    ProofScope::merge_into(&mut state.best_scope, zero_scope.clone());
                } else {
                    state.alive = false;
                }
                continue;
            }
            let a_without = subset_decision_term_from_entries(
                &rule_entries,
                |id| id != state.id.as_str(),
                config.decision_mode,
            );
            let xor_term = term_factory::not(term_factory::eq(a_orig.clone(), a_without));
            if xor_term == Term::from(false) {
                if zero_scope_is_global {
                    ProofScope::merge_into(&mut state.best_scope, zero_scope.clone());
                } else {
                    state.alive = false;
                }
                continue;
            }
            push_unique_bool_term(&mut registered, &mut seen_reg, xor_term.clone());
            pending.push((idx, xor_term));
        }

        if pending.is_empty() {
            continue;
        }

        let env_sum = env_bundle.env_summary().clone();
        let mut session = Box::pin(EnvCustomQuerySession::new(
            bundle,
            env_bundle,
            &registered,
            config,
        ))
        .await?;
        let env_res: Result<()> = async {
            for (idx, xor_term) in pending {
                let q = CustomEnvQuery {
                    target_terms: vec![xor_term],
                    mode: EnvQueryMode::ExactOrBounded,
                    expected_decision: None,
                    expect_error: false,
                    expected_leaves: BTreeMap::new(),
                };
                match run_session_query(&mut session, bundle, env_bundle, &q, &[], config).await {
                    Ok(CheckOutcome::Proved { scope }) if is_global_proof(&scope) => {
                        ProofScope::merge_into(&mut states[idx].best_scope, scope);
                    }
                    Ok(_) => {
                        states[idx].alive = false;
                    }
                    Err(Error::ReplayMismatch { step, detail }) => {
                        states[idx].alive = false;
                        warnings.push(format!(
                            "Inconclusive defect check [ShadowedForbid] policy={} @ {env_sum}: replay mismatch (step={step}): {detail}",
                            states[idx].id
                        ));
                    }
                    Err(err) => return Err(err),
                }
            }
            Ok(())
        }
        .await;
        session.shutdown().await;
        env_res?;
    }

    let mut findings = Vec::new();
    for (f_pol, mut state) in forbids.into_iter().zip(states) {
        if !state.alive {
            continue;
        }
        let Some(mut scope) = state.best_scope.take() else {
            continue;
        };
        if state.has_unique_non_opt {
            // 仅当该 forbid 持有独有非可选 Provider 且所有适用环境决策项均等价时，
            // 才通过源码重 lowering 复核 pre-Cedar fail-closed 报错差异。
            let Some(src_scope) =
                check_single_forbid_shadowed_with_source(bundle, &state.id, config).await?
            else {
                continue;
            };
            scope = src_scope;
        }
        let scope_only = synthesize_scope_only_policy(f_pol)?;
        let mut envs: Vec<RequestEnvSummary> = Vec::new();
        for e in bundle.envs() {
            if !bundle.env_has_decision_sig(e) {
                continue;
            }
            if bundle.compile_policy_match_term(&scope_only, e.env())? != Term::from(false) {
                envs.push(e.env_summary().clone());
            }
        }
        let span = resolve_defect_span(bundle, Some(&state.id), None);
        let discriminator = Some("shadowed_forbid".to_string());
        let finding_hash = compute_finding_hash_with_discriminator(
            DefectKind::ShadowedForbid,
            Some(&state.id),
            None,
            &envs,
            discriminator.as_deref(),
        );
        findings.push(DefectFinding {
            kind: DefectKind::ShadowedForbid,
            severity: Severity::Medium,
            policy_id: Some(state.id.clone()),
            leaf_id: None,
            envs,
            message: format!(
                "Forbid policy `{}` is shadowed or unreachable: removing it leaves the policy set authorization-equivalent across all applicable environments",
                state.id
            ),
            proof_scope: Some(scope),
            witnesses: Vec::new(),
            span,
            discriminator,
            finding_hash,
        });
    }
    Ok(findings)
}

/// 缺陷 #6：以“Tier-2 闭合历史重数槽 + 末端双并发在途槽”检查完成事件配额竞态。
pub async fn check_response_based_rate_limit_race(
    bundle: &CompiledDogwoodBundle,
    quota_rules: &[QuotaRuleConfig],
    config: &AnalysisConfig,
) -> Result<Vec<DefectFinding>> {
    let default_keys: Vec<Vec<String>> = bundle
        .lowered()
        .partition_keys()
        .iter()
        .map(|pk| pk.field_path.clone())
        .collect();
    let mut warnings = Vec::new();
    check_response_based_rate_limit_race_with_keys(
        bundle,
        quota_rules,
        &default_keys,
        config,
        &mut warnings,
    )
    .await
}

async fn check_response_based_rate_limit_race_with_keys(
    bundle: &CompiledDogwoodBundle,
    quota_rules: &[QuotaRuleConfig],
    isolation_keys: &[Vec<String>],
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<Vec<DefectFinding>> {
    config.validate()?;
    if quota_rules.is_empty() {
        return Ok(Vec::new());
    }
    validate_quota_rule_actions(bundle, quota_rules)?;
    let mut findings = Vec::new();
    for rule in quota_rules {
        for env_bundle in bundle.envs() {
            if !action_spec_matches(&env_bundle.env_summary().action, &rule.request_action) {
                continue;
            }
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let weight_field = match rule.weight_field.as_deref() {
                Some(wf) => Some(resolve_quota_weight_field(wf, bundle, env_bundle)?),
                None => None,
            };
            let spec = QuotaRaceQuerySpec {
                completion_action: rule.completion_action.clone(),
                intended_limit: rule.intended_limit,
                window_secs: rule.window_secs,
                weight_field,
                isolation_keys: isolation_keys.to_vec(),
            };
            match solve_quota_race_query(bundle, env_bundle, &spec, config).await? {
                CheckOutcome::Proved { scope } if is_global_proof(&scope) => {}
                CheckOutcome::Proved { scope } => {
                    warnings.push(format!(
                        "Inconclusive defect check [ResponseBasedRateLimitRace] action=`{}` @ {} (limit {}, window {}s): {}; cannot globally rule out rate-limit race",
                        rule.request_action,
                        env_bundle.env_summary(),
                        rule.intended_limit,
                        rule.window_secs,
                        format_non_global_scope_reason(&scope),
                    ));
                }
                CheckOutcome::Counterexample { witness } => {
                    let envs = vec![env_bundle.env_summary().clone()];
                    let span = resolve_env_temporal_leaf_span(
                        bundle,
                        env_bundle,
                        Some(&witness),
                        Some(&rule.completion_action),
                    );
                    let discriminator = Some(format!(
                        "quota:{}|{}|{}|{}|{}",
                        rule.request_action,
                        rule.completion_action,
                        rule.intended_limit,
                        rule.window_secs,
                        rule.weight_field.as_deref().unwrap_or("")
                    ));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ResponseBasedRateLimitRace,
                        None,
                        None,
                        &envs,
                        discriminator.as_deref(),
                    );
                    findings.push(DefectFinding {
                        kind: DefectKind::ResponseBasedRateLimitRace,
                        severity: Severity::High,
                        policy_id: None,
                        leaf_id: None,
                        envs,
                        message: format!(
                            "Action `{}` has a response-based rate-limit race: concurrent in-flight requests bypass limit {} (window {}s) before `{}` completion events are recorded",
                            rule.request_action,
                            rule.intended_limit,
                            rule.window_secs,
                            rule.completion_action
                        ),
                        proof_scope: None,
                        witnesses: vec![witness],
                        span,
                        discriminator,
                        finding_hash,
                    });
                }
                CheckOutcome::SymbolicSat {
                    scope,
                    required_len,
                    witness,
                    ..
                } => {
                    let envs = vec![env_bundle.env_summary().clone()];
                    let span = resolve_env_temporal_leaf_span(
                        bundle,
                        env_bundle,
                        witness.as_ref(),
                        Some(&rule.completion_action),
                    );
                    let discriminator = Some(format!(
                        "quota:{}|{}|{}|{}|{}",
                        rule.request_action,
                        rule.completion_action,
                        rule.intended_limit,
                        rule.window_secs,
                        rule.weight_field.as_deref().unwrap_or("")
                    ));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ResponseBasedRateLimitRace,
                        None,
                        None,
                        &envs,
                        discriminator.as_deref(),
                    );
                    findings.push(DefectFinding {
                        kind: DefectKind::ResponseBasedRateLimitRace,
                        severity: Severity::High,
                        policy_id: None,
                        leaf_id: None,
                        envs,
                        message: format!(
                            "Action `{}` has a symbolic response-based rate-limit race model (limit {}, window {}s, required events {required_len} exceeds replay budget)",
                            rule.request_action, rule.intended_limit, rule.window_secs
                        ),
                        proof_scope: Some(scope),
                        witnesses: witness.into_iter().collect(),
                        span,
                        discriminator,
                        finding_hash,
                    });
                }
                CheckOutcome::Unknown { reason } => {
                    warnings.push(format!(
                        "Inconclusive defect check [ResponseBasedRateLimitRace] action=`{}` @ {} (limit {}, window {}s): {reason}",
                        rule.request_action,
                        env_bundle.env_summary(),
                        rule.intended_limit,
                        rule.window_secs
                    ));
                }
            }
        }
    }
    Ok(findings)
}

// ---------------------------------------------------------------------------
// 四维 Agentic Data Perimeter 逐维检查实现
// ---------------------------------------------------------------------------

fn env_matches_action_filter(env_action: &str, actions: &[String]) -> bool {
    actions.is_empty() || actions.iter().any(|a| action_spec_matches(env_action, a))
}

fn is_i64_bitvec_type(ty: &TermType) -> bool {
    matches!(ty, TermType::Bitvec { n } if n.get() == 64)
}

fn is_string_set_type(ty: &TermType) -> bool {
    matches!(ty, TermType::Set { ty: elem } if **elem == TermType::String)
}

fn guard_with_presence(pres: Option<Term>, cond: Term) -> Term {
    match pres {
        Some(p) => term_factory::and(p, cond),
        None => cond,
    }
}

fn build_any_tag_member_term(set_term: &Term, tags: &[String]) -> Term {
    let mut any_tag = Term::from(false);
    for tag in tags {
        any_tag = term_factory::or(
            any_tag,
            term_factory::set_member(Term::from(Attr::new(tag)), set_term.clone()),
        );
    }
    any_tag
}

fn build_string_set_literal(tags: &[String]) -> Term {
    term_factory::set_of(
        tags.iter().map(|tag| Term::from(Attr::new(tag))),
        TermType::String,
    )
}

fn build_string_set_is_empty_term(set_term: Term) -> Term {
    term_factory::eq(
        set_term,
        term_factory::set_of(std::iter::empty(), TermType::String),
    )
}

fn collect_policy_string_literals(bundle: &CompiledDogwoodBundle) -> BTreeSet<String> {
    let mut literals = BTreeSet::new();
    for policy in bundle.lowered().as_cedar().policies() {
        let core: &CorePolicy = policy.as_ref();
        if let Some(expr) = core.non_scope_constraints() {
            for sub in expr.subexpressions() {
                if let ExprKind::Lit(Literal::String(s)) = sub.expr_kind() {
                    literals.insert(s.to_string());
                }
            }
        }
    }
    literals
}

/// Synthesizes a fresh class tag sentinel guaranteed absent from every string literal in `bundle`,
/// proving fail-closed behavior against arbitrary unknown classification labels.
fn fresh_unknown_class_probe(bundle: &CompiledDogwoodBundle, prefix: &str) -> String {
    let literals = collect_policy_string_literals(bundle);
    let base = format!("{prefix}__unclassified_probe__");
    if !literals.contains(&base) {
        return base;
    }
    for idx in 1u64.. {
        let cand = format!("{prefix}__unclassified_probe_{idx}__");
        if !literals.contains(&cand) {
            return cand;
        }
    }
    unreachable!("unbounded counter always finds fresh probe string")
}

fn is_role_entity_type(ty: &cedar_policy_core::ast::EntityType) -> bool {
    let rendered = ty.to_string();
    rendered == "Role" || rendered.ends_with("::Role")
}

fn is_agent_entity_type(ty: &cedar_policy_core::ast::EntityType) -> bool {
    let rendered = ty.to_string();
    rendered == "Agent" || rendered.ends_with("::Agent")
}

fn is_resource_entity_type(ty: &cedar_policy_core::ast::EntityType) -> bool {
    let rendered = ty.to_string();
    rendered == "Resource" || rendered.ends_with("::Resource")
}

fn is_context_dbox_field(expr: &Expr, field: &str) -> bool {
    matches!(
        expr.expr_kind(),
        ExprKind::GetAttr { expr: base, attr }
            if attr.as_str() == field
                && matches!(
                    base.expr_kind(),
                    ExprKind::GetAttr { expr: ctx_var, attr: dbox_attr }
                        if dbox_attr.as_str() == "dbox"
                            && matches!(ctx_var.expr_kind(), ExprKind::Var(Var::Context))
                )
    )
}

fn is_context_dbox_transition_field(expr: &Expr, field: &str) -> bool {
    matches!(
        expr.expr_kind(),
        ExprKind::GetAttr { expr: base, attr }
            if attr.as_str() == field && is_context_dbox_field(base, "transition")
    )
}

fn extract_expr_string_literals(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::String(s)) => {
            out.insert(s.to_string());
        }
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                extract_expr_string_literals(elem, out);
            }
        }
        _ => {}
    }
}

fn extract_role_euids_from_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr.expr_kind() {
        ExprKind::Lit(Literal::EntityUID(euid)) if is_role_entity_type(euid.entity_type()) => {
            out.insert(AsRef::<str>::as_ref(euid.eid()).to_string());
        }
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                extract_role_euids_from_expr(elem, out);
            }
        }
        _ => {}
    }
}

#[derive(Default)]
struct PolicyRegistryRefs {
    /// Roles referenced through non-transitive `context.dbox.direct_roles`.
    direct_roles: BTreeSet<String>,
    /// Roles referenced through Cedar entity hierarchy (`Box::Role::"<id>"`).
    inherited_roles: BTreeSet<String>,
    agents: BTreeSet<String>,
    resource_uids: BTreeSet<String>,
    res_tags: BTreeSet<String>,
    conf_classes: BTreeSet<String>,
    integ_classes: BTreeSet<String>,
    raw_conf_tags: BTreeSet<String>,
    raw_integ_tags: BTreeSet<String>,
}

fn collect_dbox_binary_refs(lhs: &Expr, rhs: &Expr, refs: &mut PolicyRegistryRefs) {
    if is_context_dbox_field(lhs, "direct_roles") {
        extract_expr_string_literals(rhs, &mut refs.direct_roles);
    }
    if is_context_dbox_field(lhs, "res_tags") {
        extract_expr_string_literals(rhs, &mut refs.res_tags);
    }
    if is_context_dbox_field(lhs, "conf_classes")
        || is_context_dbox_field(lhs, "payload_conf_classes")
        || is_context_dbox_transition_field(lhs, "from_conf_classes")
        || is_context_dbox_transition_field(lhs, "removed_conf_classes")
    {
        extract_expr_string_literals(rhs, &mut refs.conf_classes);
    }
    if is_context_dbox_field(lhs, "integ_classes")
        || is_context_dbox_field(lhs, "payload_integ_classes")
        || is_context_dbox_transition_field(lhs, "from_integ_classes")
        || is_context_dbox_transition_field(lhs, "removed_integ_classes")
    {
        extract_expr_string_literals(rhs, &mut refs.integ_classes);
    }
    if is_context_dbox_field(lhs, "conf")
        || is_context_dbox_field(lhs, "payload_conf")
        || is_context_dbox_field(lhs, "res_conf")
        || is_context_dbox_transition_field(lhs, "from_conf")
        || is_context_dbox_transition_field(lhs, "to_conf")
        || is_context_dbox_transition_field(lhs, "removed_conf")
    {
        extract_expr_string_literals(rhs, &mut refs.raw_conf_tags);
    }
    if is_context_dbox_field(lhs, "integ")
        || is_context_dbox_field(lhs, "payload_integ")
        || is_context_dbox_field(lhs, "res_integ")
        || is_context_dbox_transition_field(lhs, "from_integ")
        || is_context_dbox_transition_field(lhs, "to_integ")
        || is_context_dbox_transition_field(lhs, "removed_integ")
    {
        extract_expr_string_literals(rhs, &mut refs.raw_integ_tags);
    }
}

fn record_entity_uid_ref(euid: &cedar_policy_core::ast::EntityUID, refs: &mut PolicyRegistryRefs) {
    let id = AsRef::<str>::as_ref(euid.eid()).to_string();
    if is_role_entity_type(euid.entity_type()) {
        refs.inherited_roles.insert(id);
    } else if is_agent_entity_type(euid.entity_type()) {
        refs.agents.insert(id);
    } else if is_resource_entity_type(euid.entity_type()) {
        refs.resource_uids.insert(id);
    }
}

fn extract_policy_registry_refs(policy: &Policy) -> PolicyRegistryRefs {
    let mut refs = PolicyRegistryRefs::default();
    let core: &CorePolicy = policy.as_ref();

    match core.principal_constraint().as_inner() {
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(euid))
        | PrincipalOrResourceConstraint::In(EntityReference::EUID(euid))
        | PrincipalOrResourceConstraint::IsIn(_, EntityReference::EUID(euid)) => {
            record_entity_uid_ref(euid, &mut refs);
        }
        _ => {}
    }

    match core.resource_constraint().as_inner() {
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(euid))
        | PrincipalOrResourceConstraint::In(EntityReference::EUID(euid))
        | PrincipalOrResourceConstraint::IsIn(_, EntityReference::EUID(euid)) => {
            record_entity_uid_ref(euid, &mut refs);
        }
        _ => {}
    }

    if let Some(expr) = core.non_scope_constraints() {
        for sub in expr.subexpressions() {
            match sub.expr_kind() {
                ExprKind::Lit(Literal::EntityUID(euid)) => {
                    record_entity_uid_ref(euid, &mut refs);
                }
                ExprKind::BinaryApp {
                    op:
                        BinaryOp::Contains
                        | BinaryOp::ContainsAll
                        | BinaryOp::ContainsAny
                        | BinaryOp::Eq,
                    arg1,
                    arg2,
                } => {
                    collect_dbox_binary_refs(arg1, arg2, &mut refs);
                    collect_dbox_binary_refs(arg2, arg1, &mut refs);
                }
                _ => {}
            }
        }
    }

    refs
}

fn policy_matches_transition_action(
    bundle: &CompiledDogwoodBundle,
    core: &CorePolicy,
    transition_actions: &[String],
) -> bool {
    if transition_actions.is_empty() {
        return false;
    }
    match core.action_constraint() {
        ActionConstraint::Any => bundle.envs().iter().any(|e| {
            bundle.env_has_decision_sig(e)
                && transition_actions
                    .iter()
                    .any(|a| action_spec_matches(&e.env_summary().action, a))
        }),
        ActionConstraint::Eq(uid) => {
            let rendered = uid.to_string();
            transition_actions
                .iter()
                .any(|a| action_spec_matches(&rendered, a))
        }
        ActionConstraint::In(uids) => uids.iter().any(|uid| {
            let rendered = uid.to_string();
            transition_actions
                .iter()
                .any(|a| action_spec_matches(&rendered, a))
        }),
    }
}

fn extract_policy_inherited_roles(policy: &Policy) -> BTreeSet<String> {
    let mut roles = BTreeSet::new();
    let core: &CorePolicy = policy.as_ref();
    match core.principal_constraint().as_inner() {
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(euid))
        | PrincipalOrResourceConstraint::In(EntityReference::EUID(euid))
        | PrincipalOrResourceConstraint::IsIn(_, EntityReference::EUID(euid))
            if is_role_entity_type(euid.entity_type()) =>
        {
            roles.insert(AsRef::<str>::as_ref(euid.eid()).to_string());
        }
        _ => {}
    }
    if let Some(expr) = core.non_scope_constraints() {
        for sub in expr.subexpressions() {
            if let ExprKind::BinaryApp {
                op: BinaryOp::In,
                arg1,
                arg2,
            } = sub.expr_kind()
                && matches!(arg1.expr_kind(), ExprKind::Var(Var::Principal))
            {
                extract_role_euids_from_expr(arg2, &mut roles);
            }
        }
    }
    roles
}

fn check_transition_inherited_role_findings(
    bundle: &CompiledDogwoodBundle,
    transition_actions: &[String],
) -> Vec<DefectFinding> {
    let mut findings = Vec::new();
    for policy in bundle.lowered().as_cedar().policies() {
        if policy.effect() != Effect::Permit {
            continue;
        }
        let core: &CorePolicy = policy.as_ref();
        if !policy_matches_transition_action(bundle, core, transition_actions) {
            continue;
        }
        let inherited_roles = extract_policy_inherited_roles(policy);
        if inherited_roles.is_empty() {
            continue;
        }
        let pid = policy.id().to_string();
        let span = resolve_defect_span(bundle, Some(&pid), None);
        for role in inherited_roles {
            let discriminator = Some(format!("transition:inherited_role:{role}"));
            let finding_hash = compute_finding_hash_with_discriminator(
                DefectKind::ValidationError,
                Some(&pid),
                None,
                &[],
                discriminator.as_deref(),
            );
            findings.push(DefectFinding {
                kind: DefectKind::ValidationError,
                severity: Severity::High,
                policy_id: Some(pid.clone()),
                leaf_id: None,
                envs: Vec::new(),
                message: format!(
                    "Transition permit policy `{pid}` relies on inherited `principal in Box::Role::\"{role}\"` instead of non-transitive `context.dbox.direct_roles` or `approval_verified`"
                ),
                proof_scope: None,
                witnesses: Vec::new(),
                span: span.clone(),
                discriminator,
                finding_hash,
            });
        }
    }
    findings
}

fn check_transition_inherited_role_into_perimeter(
    bundle: &CompiledDogwoodBundle,
    transition_actions: &[String],
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    best_scope: &mut Option<ProofScope>,
) {
    let scope =
        ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory);
    let transition_env = RequestEnvSummary {
        principal: "Box::Agent".to_string(),
        action: "transition:direct_role_binding".to_string(),
        resource: "Box::Resource".to_string(),
    };
    let mut checked = false;
    for policy in bundle.lowered().as_cedar().policies() {
        if policy.effect() != Effect::Permit {
            continue;
        }
        let core: &CorePolicy = policy.as_ref();
        if !policy_matches_transition_action(bundle, core, transition_actions) {
            continue;
        }
        checked = true;
        let pid = policy.id().to_string();
        let span = resolve_defect_span(bundle, Some(&pid), None);
        for role in extract_policy_inherited_roles(policy) {
            let msg = format!(
                "Transition permit policy `{pid}` relies on transitive role inheritance `principal in Box::Role::\"{role}\"`; use non-transitive `context.dbox.direct_roles` or `approval_verified` instead"
            );
            violations.push(PerimeterViolation {
                dimension: PerimeterDimension::Flow,
                env: transition_env.clone(),
                check_id: Some(format!("flow:transition_inherited_role:{pid}:{role}")),
                message: msg.clone(),
                outcome: CheckOutcome::SymbolicSat {
                    scope: scope.clone(),
                    required_len: 0,
                    reason: msg,
                    witness: None,
                },
                span: span.clone(),
            });
        }
    }
    if checked {
        ProofScope::merge_into(best_scope, scope);
    }
}

/// Enriches a single [`SourceSpan`] with bundle document attribution (`document_id`,
/// `document_name`, and 1-based `document_line`) using `document_spans`.
pub fn annotate_span_with_document_spans(
    span: &mut SourceSpan,
    document_spans: &[BundleDocumentSpan],
) {
    if document_spans.is_empty() {
        return;
    }
    if let Some(doc) = document_spans.iter().find(|d| {
        d.start_line > 0 && d.start_line <= span.start_line && span.start_line <= d.end_line
    }) {
        span.document_id = (!doc.id.is_empty()).then(|| doc.id.clone());
        span.document_name = (!doc.name.is_empty()).then(|| doc.name.clone());
        span.document_line = Some(span.start_line - doc.start_line + 1);
    }
}

/// Enriches [`DefectFinding::span`] values with bundle document attribution (`document_id`,
/// `document_name`, and 1-based `document_line`) using `document_spans` from a Security Model Bundle.
pub fn annotate_findings_with_document_spans(
    findings: &mut [DefectFinding],
    document_spans: &[BundleDocumentSpan],
) {
    if document_spans.is_empty() {
        return;
    }
    for finding in findings.iter_mut() {
        if let Some(ref mut span) = finding.span {
            annotate_span_with_document_spans(span, document_spans);
        }
    }
}

/// Enriches [`PerimeterViolation::span`] values inside a [`PerimeterReport`] with bundle document
/// attribution (`document_id`, `document_name`, and 1-based `document_line`) using
/// `document_spans` from a Security Model Bundle.
pub fn annotate_perimeter_report_with_document_spans(
    report: &mut PerimeterReport,
    document_spans: &[BundleDocumentSpan],
) {
    if document_spans.is_empty() {
        return;
    }
    for violation in &mut report.violations {
        if let Some(ref mut span) = violation.span {
            annotate_span_with_document_spans(span, document_spans);
        }
    }
}

fn resolve_violation_span_from_outcome(
    bundle: &CompiledDogwoodBundle,
    outcome: &CheckOutcome,
) -> Option<SourceSpan> {
    let witness = match outcome {
        CheckOutcome::Counterexample { witness } => Some(witness),
        CheckOutcome::SymbolicSat { witness, .. } => witness.as_ref(),
        CheckOutcome::Proved { .. } | CheckOutcome::Unknown { .. } => None,
    }?;
    let rule_id = witness
        .verdicts
        .iter()
        .filter(|v| v.decision == DecisionKind::Allow)
        .flat_map(|v| v.determining_rules.iter())
        .next()
        .or_else(|| {
            witness
                .verdicts
                .iter()
                .flat_map(|v| v.determining_rules.iter())
                .next()
        })?;
    resolve_defect_span(bundle, Some(rule_id), None)
}

fn raw_taint_tag_is_declared(
    tag: &str,
    declared_raw_tags: &BTreeSet<String>,
    declared_classes: &BTreeSet<String>,
    has_resources: bool,
    has_explicit_classes: bool,
) -> bool {
    let Some(projected) = project_registry_label_class(tag) else {
        return false;
    };
    if has_resources && (!declared_raw_tags.is_empty() || !has_explicit_classes) {
        declared_raw_tags.contains(tag) && declared_classes.contains(&projected)
    } else {
        declared_classes.contains(&projected)
    }
}

/// Validates declarative [`BundlePolicyDocument::bindings`] (roles, workspaces, resource_tags)
/// against active World Registry declarations, returning static validation findings for drift.
pub fn check_policy_bindings_consistency_findings(
    documents: &[BundlePolicyDocument],
    document_spans: &[BundleDocumentSpan],
    registry: &RegistryConsistencyConfig,
) -> Vec<DefectFinding> {
    let declared_roles = registry.all_declared_roles();
    let declared_res_tags = registry.all_declared_res_tags();
    let declared_conf_classes = registry.all_declared_conf_classes();
    let declared_integ_classes = registry.all_declared_integ_classes();
    let declared_raw_conf_tags = registry.all_declared_conf_tags();
    let declared_raw_integ_tags = registry.all_declared_integ_tags();
    let declared_workspaces = registry.all_declared_workspaces();
    let has_resources = !registry.resources.is_empty();
    let has_explicit_conf_classes = !registry.declared_conf_classes.is_empty();
    let has_explicit_integ_classes = !registry.declared_integ_classes.is_empty();
    let mut findings = Vec::new();

    for doc in documents {
        if !doc.enabled {
            continue;
        }
        let doc_id = if doc.id.is_empty() {
            "<unnamed-doc>"
        } else {
            doc.id.as_str()
        };
        let doc_span = document_spans
            .iter()
            .find(|s| !doc.id.is_empty() && s.id == doc.id)
            .map(|s| SourceSpan {
                start_byte: 0,
                end_byte: 0,
                start_line: s.start_line.max(1),
                start_col: 1,
                end_line: s.end_line.max(s.start_line.max(1)),
                end_col: 1,
                document_id: Some(s.id.clone()),
                document_name: (!s.name.is_empty()).then(|| s.name.clone()),
                document_line: Some(1),
            });

        for role in &doc.bindings.roles {
            if !role.is_empty() && !declared_roles.contains(role) {
                let discriminator = Some(format!("registry:binding_unknown_role:{doc_id}:{role}"));
                let finding_hash = compute_finding_hash_with_discriminator(
                    DefectKind::ValidationError,
                    Some(doc_id),
                    None,
                    &[],
                    discriminator.as_deref(),
                );
                findings.push(DefectFinding {
                    kind: DefectKind::ValidationError,
                    severity: Severity::High,
                    policy_id: Some(doc_id.to_string()),
                    leaf_id: None,
                    envs: Vec::new(),
                    message: format!(
                        "Policy document `{doc_id}` binding references undeclared Registry role `{role}`"
                    ),
                    proof_scope: None,
                    witnesses: Vec::new(),
                    span: doc_span.clone(),
                    discriminator,
                    finding_hash,
                });
            }
        }

        if !declared_workspaces.is_empty() {
            for ws in &doc.bindings.workspaces {
                if !ws.is_empty() && ws != "unused" && !declared_workspaces.contains(ws) {
                    let discriminator =
                        Some(format!("registry:binding_unknown_workspace:{doc_id}:{ws}"));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ValidationError,
                        Some(doc_id),
                        None,
                        &[],
                        discriminator.as_deref(),
                    );
                    findings.push(DefectFinding {
                        kind: DefectKind::ValidationError,
                        severity: Severity::High,
                        policy_id: Some(doc_id.to_string()),
                        leaf_id: None,
                        envs: Vec::new(),
                        message: format!(
                            "Policy document `{doc_id}` binding references undeclared Registry workspace `{ws}`"
                        ),
                        proof_scope: None,
                        witnesses: Vec::new(),
                        span: doc_span.clone(),
                        discriminator,
                        finding_hash,
                    });
                }
            }
        }

        for tag in &doc.bindings.resource_tags {
            if tag.is_empty() {
                continue;
            }
            let declared = if tag.starts_with("secret:") || tag.starts_with("meta:") {
                raw_taint_tag_is_declared(
                    tag,
                    &declared_raw_conf_tags,
                    &declared_conf_classes,
                    has_resources,
                    has_explicit_conf_classes,
                )
            } else if tag.starts_with("untrusted:") {
                raw_taint_tag_is_declared(
                    tag,
                    &declared_raw_integ_tags,
                    &declared_integ_classes,
                    has_resources,
                    has_explicit_integ_classes,
                )
            } else {
                declared_res_tags.contains(tag)
            };
            if !declared {
                let discriminator =
                    Some(format!("registry:binding_unknown_res_tag:{doc_id}:{tag}"));
                let finding_hash = compute_finding_hash_with_discriminator(
                    DefectKind::ValidationError,
                    Some(doc_id),
                    None,
                    &[],
                    discriminator.as_deref(),
                );
                findings.push(DefectFinding {
                    kind: DefectKind::ValidationError,
                    severity: Severity::High,
                    policy_id: Some(doc_id.to_string()),
                    leaf_id: None,
                    envs: Vec::new(),
                    message: format!(
                        "Policy document `{doc_id}` binding references undeclared or disabled Registry resource tag `{tag}`"
                    ),
                    proof_scope: None,
                    witnesses: Vec::new(),
                    span: doc_span.clone(),
                    discriminator,
                    finding_hash,
                });
            }
        }
    }

    findings
}

/// Validates declarative [`BundlePolicyDocument::bindings`] into a [`PerimeterReport`],
/// preserving `document_spans` attribution on every emitted violation.
pub fn check_policy_bindings_consistency_into_perimeter(
    documents: &[BundlePolicyDocument],
    document_spans: &[BundleDocumentSpan],
    registry: &RegistryConsistencyConfig,
    config: &AnalysisConfig,
    report: &mut PerimeterReport,
) {
    let findings = check_policy_bindings_consistency_findings(documents, document_spans, registry);
    if findings.is_empty() {
        return;
    }
    let scope =
        ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory);
    let registry_env = RequestEnvSummary {
        principal: "Box::Agent".to_string(),
        action: "registry:policy_bindings".to_string(),
        resource: "Box::Resource".to_string(),
    };
    for finding in findings {
        let is_role = finding
            .discriminator
            .as_deref()
            .is_some_and(|d| d.contains("binding_unknown_role"));
        let dimension = if is_role {
            PerimeterDimension::Identity
        } else {
            PerimeterDimension::Resource
        };
        let check_id = finding
            .discriminator
            .as_deref()
            .map(|d| format!("{dimension}:{d}"));
        report.violations.push(PerimeterViolation {
            dimension,
            env: registry_env.clone(),
            check_id,
            message: finding.message.clone(),
            outcome: CheckOutcome::SymbolicSat {
                scope: scope.clone(),
                required_len: 0,
                reason: finding.message,
                witness: None,
            },
            span: finding.span,
        });
        report
            .dimension_scopes
            .entry(dimension.to_string())
            .or_insert_with(|| scope.clone());
    }
    report.clean = report.violations.is_empty();
}

/// Validates that all `Box::Role` / `context.dbox.direct_roles`, `Box::Agent` (using exact-first
/// and wildcard glob fallback resolution), `Box::Resource`, `res_tags`, raw taint tags, and
/// projected confidentiality/integrity classes referenced by policies in `bundle` exist in
/// `registry` (excluding disabled `enabled = false` resources), returning static validation
/// findings for mismatches.
pub fn check_policy_registry_consistency_findings(
    bundle: &CompiledDogwoodBundle,
    registry: &RegistryConsistencyConfig,
) -> Vec<DefectFinding> {
    let declared_roles = registry.all_declared_roles();
    let declared_res_tags = registry.all_declared_res_tags();
    let check_tag_classes = registry.has_declared_tag_classes();
    let declared_conf_classes = registry.all_declared_conf_classes();
    let declared_integ_classes = registry.all_declared_integ_classes();
    let declared_raw_conf_tags = registry.all_declared_conf_tags();
    let declared_raw_integ_tags = registry.all_declared_integ_tags();
    let check_agents = registry.has_declared_agents();
    let check_resources = registry.has_declared_resource_uids();
    let declared_resource_uids = registry.all_declared_resource_uids();
    let has_resources = !registry.resources.is_empty();
    let has_explicit_conf_classes = !registry.declared_conf_classes.is_empty();
    let has_explicit_integ_classes = !registry.declared_integ_classes.is_empty();
    let mut findings = Vec::new();

    for policy in bundle.lowered().as_cedar().policies() {
        let pid = policy.id().to_string();
        let refs = extract_policy_registry_refs(policy);
        let span = resolve_defect_span(bundle, Some(&pid), None);

        for role in refs.inherited_roles.union(&refs.direct_roles) {
            if !declared_roles.contains(role) {
                let is_direct_only =
                    refs.direct_roles.contains(role) && !refs.inherited_roles.contains(role);
                let discriminator = Some(format!("registry:unknown_role:{role}"));
                let finding_hash = compute_finding_hash_with_discriminator(
                    DefectKind::ValidationError,
                    Some(&pid),
                    None,
                    &[],
                    discriminator.as_deref(),
                );
                let message = if is_direct_only {
                    format!("Policy `{pid}` references undeclared Registry direct role `{role}`")
                } else {
                    format!("Policy `{pid}` references undeclared Registry role `{role}`")
                };
                findings.push(DefectFinding {
                    kind: DefectKind::ValidationError,
                    severity: Severity::High,
                    policy_id: Some(pid.clone()),
                    leaf_id: None,
                    envs: Vec::new(),
                    message,
                    proof_scope: None,
                    witnesses: Vec::new(),
                    span: span.clone(),
                    discriminator,
                    finding_hash,
                });
            }
        }

        if check_agents {
            for agent_id in refs.agents {
                if !registry.is_agent_declared(&agent_id) {
                    let discriminator = Some(format!("registry:unknown_agent:{agent_id}"));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ValidationError,
                        Some(&pid),
                        None,
                        &[],
                        discriminator.as_deref(),
                    );
                    findings.push(DefectFinding {
                        kind: DefectKind::ValidationError,
                        severity: Severity::High,
                        policy_id: Some(pid.clone()),
                        leaf_id: None,
                        envs: Vec::new(),
                        message: format!(
                            "Policy `{pid}` references undeclared Registry agent `Box::Agent::\"{agent_id}\"`"
                        ),
                        proof_scope: None,
                        witnesses: Vec::new(),
                        span: span.clone(),
                        discriminator,
                        finding_hash,
                    });
                }
            }
        }

        if check_resources {
            for res_uid in refs.resource_uids {
                if !declared_resource_uids.contains(&res_uid) {
                    let discriminator = Some(format!("registry:unknown_resource:{res_uid}"));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ValidationError,
                        Some(&pid),
                        None,
                        &[],
                        discriminator.as_deref(),
                    );
                    findings.push(DefectFinding {
                        kind: DefectKind::ValidationError,
                        severity: Severity::High,
                        policy_id: Some(pid.clone()),
                        leaf_id: None,
                        envs: Vec::new(),
                        message: format!(
                            "Policy `{pid}` references undeclared or disabled Registry resource/workspace `Box::Resource::\"{res_uid}\"`"
                        ),
                        proof_scope: None,
                        witnesses: Vec::new(),
                        span: span.clone(),
                        discriminator,
                        finding_hash,
                    });
                }
            }
        }

        for tag in refs.res_tags {
            if !declared_res_tags.contains(&tag) {
                let discriminator = Some(format!("registry:unknown_res_tag:{tag}"));
                let finding_hash = compute_finding_hash_with_discriminator(
                    DefectKind::ValidationError,
                    Some(&pid),
                    None,
                    &[],
                    discriminator.as_deref(),
                );
                findings.push(DefectFinding {
                    kind: DefectKind::ValidationError,
                    severity: Severity::High,
                    policy_id: Some(pid.clone()),
                    leaf_id: None,
                    envs: Vec::new(),
                    message: format!(
                        "Policy `{pid}` references undeclared or disabled Registry resource tag `{tag}`"
                    ),
                    proof_scope: None,
                    witnesses: Vec::new(),
                    span: span.clone(),
                    discriminator,
                    finding_hash,
                });
            }
        }

        if check_tag_classes {
            for cls in refs.conf_classes {
                if !declared_conf_classes.contains(&cls) {
                    let discriminator = Some(format!("registry:unknown_conf_class:{cls}"));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ValidationError,
                        Some(&pid),
                        None,
                        &[],
                        discriminator.as_deref(),
                    );
                    findings.push(DefectFinding {
                        kind: DefectKind::ValidationError,
                        severity: Severity::High,
                        policy_id: Some(pid.clone()),
                        leaf_id: None,
                        envs: Vec::new(),
                        message: format!(
                            "Policy `{pid}` references undeclared or disabled Registry confidentiality class `{cls}`"
                        ),
                        proof_scope: None,
                        witnesses: Vec::new(),
                        span: span.clone(),
                        discriminator,
                        finding_hash,
                    });
                }
            }

            for cls in refs.integ_classes {
                if !declared_integ_classes.contains(&cls) {
                    let discriminator = Some(format!("registry:unknown_integ_class:{cls}"));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ValidationError,
                        Some(&pid),
                        None,
                        &[],
                        discriminator.as_deref(),
                    );
                    findings.push(DefectFinding {
                        kind: DefectKind::ValidationError,
                        severity: Severity::High,
                        policy_id: Some(pid.clone()),
                        leaf_id: None,
                        envs: Vec::new(),
                        message: format!(
                            "Policy `{pid}` references undeclared or disabled Registry integrity class `{cls}`"
                        ),
                        proof_scope: None,
                        witnesses: Vec::new(),
                        span: span.clone(),
                        discriminator,
                        finding_hash,
                    });
                }
            }

            for tag in refs.raw_conf_tags {
                if !raw_taint_tag_is_declared(
                    &tag,
                    &declared_raw_conf_tags,
                    &declared_conf_classes,
                    has_resources,
                    has_explicit_conf_classes,
                ) {
                    let discriminator = Some(format!("registry:unknown_conf_tag:{tag}"));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ValidationError,
                        Some(&pid),
                        None,
                        &[],
                        discriminator.as_deref(),
                    );
                    let proj = project_registry_label_class(&tag).unwrap_or_default();
                    findings.push(DefectFinding {
                        kind: DefectKind::ValidationError,
                        severity: Severity::High,
                        policy_id: Some(pid.clone()),
                        leaf_id: None,
                        envs: Vec::new(),
                        message: format!(
                            "Policy `{pid}` references undeclared or disabled Registry confidentiality tag `{tag}` (projected class `{proj}`)"
                        ),
                        proof_scope: None,
                        witnesses: Vec::new(),
                        span: span.clone(),
                        discriminator,
                        finding_hash,
                    });
                }
            }

            for tag in refs.raw_integ_tags {
                if !raw_taint_tag_is_declared(
                    &tag,
                    &declared_raw_integ_tags,
                    &declared_integ_classes,
                    has_resources,
                    has_explicit_integ_classes,
                ) {
                    let discriminator = Some(format!("registry:unknown_integ_tag:{tag}"));
                    let finding_hash = compute_finding_hash_with_discriminator(
                        DefectKind::ValidationError,
                        Some(&pid),
                        None,
                        &[],
                        discriminator.as_deref(),
                    );
                    let proj = project_registry_label_class(&tag).unwrap_or_default();
                    findings.push(DefectFinding {
                        kind: DefectKind::ValidationError,
                        severity: Severity::High,
                        policy_id: Some(pid.clone()),
                        leaf_id: None,
                        envs: Vec::new(),
                        message: format!(
                            "Policy `{pid}` references undeclared or disabled Registry integrity tag `{tag}` (projected class `{proj}`)"
                        ),
                        proof_scope: None,
                        witnesses: Vec::new(),
                        span: span.clone(),
                        discriminator,
                        finding_hash,
                    });
                }
            }
        }
    }

    findings
}

fn check_policy_registry_consistency_into_perimeter(
    bundle: &CompiledDogwoodBundle,
    registry: &RegistryConsistencyConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) {
    let declared_roles = registry.all_declared_roles();
    let declared_res_tags = registry.all_declared_res_tags();
    let check_tag_classes = registry.has_declared_tag_classes();
    let declared_conf_classes = registry.all_declared_conf_classes();
    let declared_integ_classes = registry.all_declared_integ_classes();
    let declared_raw_conf_tags = registry.all_declared_conf_tags();
    let declared_raw_integ_tags = registry.all_declared_integ_tags();
    let check_agents = registry.has_declared_agents();
    let check_resources = registry.has_declared_resource_uids();
    let declared_resource_uids = registry.all_declared_resource_uids();
    let has_resources = !registry.resources.is_empty();
    let has_explicit_conf_classes = !registry.declared_conf_classes.is_empty();
    let has_explicit_integ_classes = !registry.declared_integ_classes.is_empty();
    let scope =
        ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory);
    let registry_env = RequestEnvSummary {
        principal: "Box::Agent".to_string(),
        action: "registry:consistency".to_string(),
        resource: "Box::Resource".to_string(),
    };

    let mut checked_identity = false;
    let mut checked_resource = false;

    for policy in bundle.lowered().as_cedar().policies() {
        let pid = policy.id().to_string();
        let refs = extract_policy_registry_refs(policy);
        let span = resolve_defect_span(bundle, Some(&pid), None);
        if !refs.inherited_roles.is_empty()
            || !refs.direct_roles.is_empty()
            || (check_agents && !refs.agents.is_empty())
        {
            checked_identity = true;
        }
        if !refs.res_tags.is_empty()
            || (check_resources && !refs.resource_uids.is_empty())
            || (check_tag_classes
                && (!refs.conf_classes.is_empty()
                    || !refs.integ_classes.is_empty()
                    || !refs.raw_conf_tags.is_empty()
                    || !refs.raw_integ_tags.is_empty()))
        {
            checked_resource = true;
        }
        for role in refs.inherited_roles.union(&refs.direct_roles) {
            if !declared_roles.contains(role) {
                let is_direct_only =
                    refs.direct_roles.contains(role) && !refs.inherited_roles.contains(role);
                let msg = if is_direct_only {
                    format!(
                        "Policy `{pid}` references direct role `{role}` not declared in World Registry"
                    )
                } else {
                    format!(
                        "Policy `{pid}` references role `{role}` not declared in World Registry"
                    )
                };
                violations.push(PerimeterViolation {
                    dimension: PerimeterDimension::Identity,
                    env: registry_env.clone(),
                    check_id: Some(format!("identity:registry_unknown_role:{pid}:{role}")),
                    message: msg.clone(),
                    outcome: CheckOutcome::SymbolicSat {
                        scope: scope.clone(),
                        required_len: 0,
                        reason: msg,
                        witness: None,
                    },
                    span: span.clone(),
                });
            }
        }
        if check_agents {
            for agent_id in refs.agents {
                if !registry.is_agent_declared(&agent_id) {
                    let msg = format!(
                        "Policy `{pid}` references agent `Box::Agent::\"{agent_id}\"` not declared in World Registry"
                    );
                    violations.push(PerimeterViolation {
                        dimension: PerimeterDimension::Identity,
                        env: registry_env.clone(),
                        check_id: Some(format!("identity:registry_unknown_agent:{pid}:{agent_id}")),
                        message: msg.clone(),
                        outcome: CheckOutcome::SymbolicSat {
                            scope: scope.clone(),
                            required_len: 0,
                            reason: msg,
                            witness: None,
                        },
                        span: span.clone(),
                    });
                }
            }
        }
        if check_resources {
            for res_uid in refs.resource_uids {
                if !declared_resource_uids.contains(&res_uid) {
                    let msg = format!(
                        "Policy `{pid}` references resource/workspace `Box::Resource::\"{res_uid}\"` not declared or disabled in World Registry"
                    );
                    violations.push(PerimeterViolation {
                        dimension: PerimeterDimension::Resource,
                        env: registry_env.clone(),
                        check_id: Some(format!(
                            "resource:registry_unknown_resource:{pid}:{res_uid}"
                        )),
                        message: msg.clone(),
                        outcome: CheckOutcome::SymbolicSat {
                            scope: scope.clone(),
                            required_len: 0,
                            reason: msg,
                            witness: None,
                        },
                        span: span.clone(),
                    });
                }
            }
        }
        for tag in refs.res_tags {
            if !declared_res_tags.contains(&tag) {
                let msg = format!(
                    "Policy `{pid}` references resource tag `{tag}` not declared or disabled in World Registry"
                );
                violations.push(PerimeterViolation {
                    dimension: PerimeterDimension::Resource,
                    env: registry_env.clone(),
                    check_id: Some(format!("resource:registry_unknown_res_tag:{pid}:{tag}")),
                    message: msg.clone(),
                    outcome: CheckOutcome::SymbolicSat {
                        scope: scope.clone(),
                        required_len: 0,
                        reason: msg,
                        witness: None,
                    },
                    span: span.clone(),
                });
            }
        }
        if check_tag_classes {
            for cls in refs.conf_classes {
                if !declared_conf_classes.contains(&cls) {
                    let msg = format!(
                        "Policy `{pid}` references confidentiality class `{cls}` not declared or disabled in World Registry"
                    );
                    violations.push(PerimeterViolation {
                        dimension: PerimeterDimension::Resource,
                        env: registry_env.clone(),
                        check_id: Some(format!("resource:registry_unknown_conf_class:{pid}:{cls}")),
                        message: msg.clone(),
                        outcome: CheckOutcome::SymbolicSat {
                            scope: scope.clone(),
                            required_len: 0,
                            reason: msg,
                            witness: None,
                        },
                        span: span.clone(),
                    });
                }
            }
            for cls in refs.integ_classes {
                if !declared_integ_classes.contains(&cls) {
                    let msg = format!(
                        "Policy `{pid}` references integrity class `{cls}` not declared or disabled in World Registry"
                    );
                    violations.push(PerimeterViolation {
                        dimension: PerimeterDimension::Resource,
                        env: registry_env.clone(),
                        check_id: Some(format!(
                            "resource:registry_unknown_integ_class:{pid}:{cls}"
                        )),
                        message: msg.clone(),
                        outcome: CheckOutcome::SymbolicSat {
                            scope: scope.clone(),
                            required_len: 0,
                            reason: msg,
                            witness: None,
                        },
                        span: span.clone(),
                    });
                }
            }
            for tag in refs.raw_conf_tags {
                if !raw_taint_tag_is_declared(
                    &tag,
                    &declared_raw_conf_tags,
                    &declared_conf_classes,
                    has_resources,
                    has_explicit_conf_classes,
                ) {
                    let proj = project_registry_label_class(&tag).unwrap_or_default();
                    let msg = format!(
                        "Policy `{pid}` references confidentiality tag `{tag}` (projected class `{proj}`) not declared or disabled in World Registry"
                    );
                    violations.push(PerimeterViolation {
                        dimension: PerimeterDimension::Resource,
                        env: registry_env.clone(),
                        check_id: Some(format!("resource:registry_unknown_conf_tag:{pid}:{tag}")),
                        message: msg.clone(),
                        outcome: CheckOutcome::SymbolicSat {
                            scope: scope.clone(),
                            required_len: 0,
                            reason: msg,
                            witness: None,
                        },
                        span: span.clone(),
                    });
                }
            }
            for tag in refs.raw_integ_tags {
                if !raw_taint_tag_is_declared(
                    &tag,
                    &declared_raw_integ_tags,
                    &declared_integ_classes,
                    has_resources,
                    has_explicit_integ_classes,
                ) {
                    let proj = project_registry_label_class(&tag).unwrap_or_default();
                    let msg = format!(
                        "Policy `{pid}` references integrity tag `{tag}` (projected class `{proj}`) not declared or disabled in World Registry"
                    );
                    violations.push(PerimeterViolation {
                        dimension: PerimeterDimension::Resource,
                        env: registry_env.clone(),
                        check_id: Some(format!("resource:registry_unknown_integ_tag:{pid}:{tag}")),
                        message: msg.clone(),
                        outcome: CheckOutcome::SymbolicSat {
                            scope: scope.clone(),
                            required_len: 0,
                            reason: msg,
                            witness: None,
                        },
                        span: span.clone(),
                    });
                }
            }
        }
    }

    if checked_identity || !declared_roles.is_empty() || check_agents {
        dimension_scopes
            .entry(PerimeterDimension::Identity.to_string())
            .or_insert_with(|| scope.clone());
    }
    if checked_resource || !declared_res_tags.is_empty() || check_tag_classes || check_resources {
        dimension_scopes
            .entry(PerimeterDimension::Resource.to_string())
            .or_insert(scope);
    }
}

fn build_any_pattern_match_term(str_term: &Term, patterns: &[OrdPattern]) -> Term {
    let mut any_pat = Term::from(false);
    for pat in patterns {
        any_pat = term_factory::or(
            any_pat,
            term_factory::string_like(str_term.clone(), pat.clone()),
        );
    }
    any_pat
}

async fn solve_allow_violation_query(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    cond: Term,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let dec = env_bundle.decision_term(config.decision_mode);
    if *dec == Term::from(false) || cond == Term::from(false) {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(
                config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )
            .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
        });
    }
    let viol = term_factory::and(dec.clone(), cond);
    let q = CustomEnvQuery {
        target_terms: vec![viol],
        mode: EnvQueryMode::ExactOrBounded,
        expected_decision: Some(DecisionKind::Allow),
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };
    solve_env_custom_query(bundle, env_bundle, &q, config).await
}

struct PendingAllowViolation {
    cond: Term,
    rule_id: String,
    message: String,
}

#[allow(clippy::too_many_arguments)]
async fn run_allow_violation_batch(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    dimension: PerimeterDimension,
    pending: Vec<PendingAllowViolation>,
    config: &AnalysisConfig,
    best_scope: &mut Option<ProofScope>,
    violations: &mut Vec<PerimeterViolation>,
) -> Result<()> {
    if pending.is_empty() {
        return Ok(());
    }
    let env_sum = env_bundle.env_summary();
    let dec = env_bundle.decision_term(config.decision_mode);
    let zero_proved = || CheckOutcome::Proved {
        scope: ProofScope::from_config(
            config,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        )
        .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
    };
    if *dec == Term::from(false) {
        for item in pending {
            record_perimeter_outcome(
                dimension,
                env_sum.clone(),
                zero_proved(),
                item.rule_id,
                item.message,
                best_scope,
                violations,
            );
        }
        return Ok(());
    }

    let mut live: Vec<(Term, PendingAllowViolation)> = Vec::with_capacity(pending.len());
    for item in pending {
        if item.cond == Term::from(false) {
            record_perimeter_outcome(
                dimension,
                env_sum.clone(),
                zero_proved(),
                item.rule_id,
                item.message,
                best_scope,
                violations,
            );
        } else {
            let viol = term_factory::and(dec.clone(), item.cond.clone());
            live.push((viol, item));
        }
    }
    if live.is_empty() {
        return Ok(());
    }
    if live.len() == 1 {
        let (_, item) = live.pop().unwrap();
        let outcome = solve_allow_violation_query(bundle, env_bundle, item.cond, config).await?;
        record_perimeter_outcome(
            dimension,
            env_sum.clone(),
            outcome,
            item.rule_id,
            item.message,
            best_scope,
            violations,
        );
        return Ok(());
    }

    let mut registered: Vec<Term> = Vec::with_capacity(live.len());
    let mut seen_reg: BTreeSet<Term> = BTreeSet::new();
    for (viol, _) in &live {
        push_unique_bool_term(&mut registered, &mut seen_reg, viol.clone());
    }
    let mut session = Box::pin(EnvCustomQuerySession::new(
        bundle,
        env_bundle,
        &registered,
        config,
    ))
    .await?;
    let batch_res: Result<()> = async {
        for (viol, item) in live {
            let q = CustomEnvQuery {
                target_terms: vec![viol],
                mode: EnvQueryMode::ExactOrBounded,
                expected_decision: Some(DecisionKind::Allow),
                expect_error: false,
                expected_leaves: BTreeMap::new(),
            };
            let out = solve_env_custom_query_with_session(
                &mut session,
                bundle,
                env_bundle,
                &q,
                &[],
                false,
                config,
            )
            .await?;
            record_perimeter_outcome(
                dimension,
                env_sum.clone(),
                out.outcome,
                item.rule_id,
                item.message,
                best_scope,
                violations,
            );
        }
        Ok(())
    }
    .await;
    session.shutdown().await;
    batch_res
}

fn all_matching_envs_have_attr(
    bundle: &CompiledDogwoodBundle,
    actions: &[String],
    path: &[String],
    type_ok: impl Fn(&TermType) -> bool,
) -> bool {
    let mut matching = bundle
        .envs()
        .iter()
        .filter(|e| {
            bundle.env_has_decision_sig(e)
                && env_matches_action_filter(&e.env_summary().action, actions)
        })
        .peekable();
    matching.peek().is_some()
        && matching.all(|e| {
            resolve_record_path_term(e.symenv().request.context.clone(), path, e.symenv())
                .is_some_and(|(t, _)| type_ok(&t.type_of()))
        })
}

async fn check_identity_dimension(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) -> Result<()> {
    let mut best_scope: Option<ProofScope> = None;
    let id_cfg = &perimeter.identity;

    // 0. 校验上下文身份守卫配置对完整性与规则 T1。
    if id_cfg.max_delegation_hops_attr.is_some() != id_cfg.max_delegation_hops.is_some() {
        return Err(Error::ConfigParse(
            "IdentityPerimeter.max_delegation_hops_attr and max_delegation_hops must be configured together".into(),
        ));
    }
    if id_cfg.max_risk_attr.is_some() != id_cfg.max_risk_score.is_some() {
        return Err(Error::ConfigParse(
            "IdentityPerimeter.max_risk_attr and max_risk_score must be configured together".into(),
        ));
    }
    if id_cfg.max_risk_requires_attr.is_some() && id_cfg.max_risk_attr.is_none() {
        return Err(Error::ConfigParse(
            "IdentityPerimeter.max_risk_requires_attr requires max_risk_attr and max_risk_score"
                .into(),
        ));
    }

    let in_scope_path = id_cfg
        .require_delegation_in_scope_attr
        .as_deref()
        .map(|raw| {
            parse_trusted_context_attr(raw, "IdentityPerimeter", "require_delegation_in_scope_attr")
        })
        .transpose()?;
    let max_hops_path = id_cfg
        .max_delegation_hops_attr
        .as_deref()
        .map(|raw| parse_trusted_context_attr(raw, "IdentityPerimeter", "max_delegation_hops_attr"))
        .transpose()?;
    let max_risk_path = id_cfg
        .max_risk_attr
        .as_deref()
        .map(|raw| parse_trusted_context_attr(raw, "IdentityPerimeter", "max_risk_attr"))
        .transpose()?;
    let max_risk_req_path = id_cfg
        .max_risk_requires_attr
        .as_deref()
        .map(|raw| parse_trusted_context_attr(raw, "IdentityPerimeter", "max_risk_requires_attr"))
        .transpose()?;

    if let Some(ref p) = in_scope_path
        && !all_matching_envs_have_attr(bundle, &id_cfg.guarded_actions, p, |ty| {
            *ty == TermType::Bool
        })
    {
        return Err(Error::ConfigParse(format!(
            "IdentityPerimeter.require_delegation_in_scope_attr `{}` is missing or not Bool in applicable policy context",
            p.join(".")
        )));
    }
    if let Some(ref p) = max_hops_path
        && !all_matching_envs_have_attr(bundle, &id_cfg.guarded_actions, p, is_i64_bitvec_type)
    {
        return Err(Error::ConfigParse(format!(
            "IdentityPerimeter.max_delegation_hops_attr `{}` is missing or not Long in applicable policy context",
            p.join(".")
        )));
    }
    if let Some(ref p) = max_risk_path
        && !all_matching_envs_have_attr(bundle, &id_cfg.guarded_actions, p, is_i64_bitvec_type)
    {
        return Err(Error::ConfigParse(format!(
            "IdentityPerimeter.max_risk_attr `{}` is missing or not Long in applicable policy context",
            p.join(".")
        )));
    }
    if let Some(ref p) = max_risk_req_path
        && !all_matching_envs_have_attr(bundle, &id_cfg.guarded_actions, p, |_| true)
    {
        return Err(Error::ConfigParse(format!(
            "IdentityPerimeter.max_risk_requires_attr `{}` is missing in applicable policy context",
            p.join(".")
        )));
    }

    // 1. 传统受信任组织 / 时序委托动作检查（仅当显式配置时运行）。
    if !id_cfg.trusted_orgs.is_empty() || !id_cfg.delegation_actions.is_empty() {
        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let symenv = env_bundle.symenv();
            let trusted_id = build_trusted_identity_term(id_cfg, symenv);
            let env_sum = env_bundle.env_summary().clone();
            let is_deleg_action = id_cfg
                .delegation_actions
                .iter()
                .any(|a| action_spec_matches(&env_sum.action, a));

            let outcome = if !id_cfg.delegation_actions.is_empty() && !is_deleg_action {
                let spec = FlowQuerySpec {
                    untrusted_sources: Vec::new(),
                    trusted_approvals: id_cfg.delegation_actions.clone(),
                    critical_params: Vec::new(),
                    approval_lifetime_secs: None,
                    expected_isolation_keys: perimeter.expected_isolation_keys.clone(),
                    extra_cedar_terms: vec![term_factory::not(trusted_id)],
                    approval_trusted_orgs: id_cfg.trusted_orgs.clone(),
                    approval_trusted_org_attr: id_cfg
                        .trusted_org_attr
                        .as_deref()
                        .map(|s| strip_leading_principal_prefix(s).to_string())
                        .filter(|s| !s.is_empty()),
                };
                solve_flow_perimeter_query(bundle, env_bundle, &spec, config).await?
            } else {
                solve_allow_violation_query(
                    bundle,
                    env_bundle,
                    term_factory::not(trusted_id),
                    config,
                )
                .await?
            };

            record_perimeter_outcome(
                PerimeterDimension::Identity,
                env_sum,
                outcome,
                "identity:trusted_org",
                "Allowed request principal is outside trusted_orgs without a valid delegation prerequisite",
                &mut best_scope,
                violations,
            );
        }
    }

    // 2. 平台认证上下文委托范围 / 跳数 / 风险等级守卫检查。
    if in_scope_path.is_some() || max_hops_path.is_some() || max_risk_path.is_some() {
        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let env_sum = env_bundle.env_summary();
            if !env_matches_action_filter(&env_sum.action, &id_cfg.guarded_actions) {
                continue;
            }
            let symenv = env_bundle.symenv();
            let ctx = &symenv.request.context;
            let mut pending: Vec<PendingAllowViolation> = Vec::new();

            if let Some(ref path) = in_scope_path
                && let Some((val_t, pres_t)) = resolve_record_path_term(ctx.clone(), path, symenv)
                && val_t.type_of() == TermType::Bool
            {
                let cond = guard_with_presence(pres_t, term_factory::not(val_t));
                pending.push(PendingAllowViolation {
                    cond,
                    rule_id: "identity:delegation_in_scope".into(),
                    message: "Allowed request carries an out-of-scope delegation credential (delegation.in_scope is false)".into(),
                });
            }

            if let (Some(path), Some(max_hops)) = (&max_hops_path, id_cfg.max_delegation_hops)
                && let Some((val_t, pres_t)) = resolve_record_path_term(ctx.clone(), path, symenv)
                && is_i64_bitvec_type(&val_t.type_of())
            {
                let exceeded = term_factory::bvslt(Term::from(max_hops), val_t);
                let cond = guard_with_presence(pres_t, exceeded);
                pending.push(PendingAllowViolation {
                    cond,
                    rule_id: "identity:max_delegation_hops".into(),
                    message: format!(
                        "Allowed request delegation chain hop count exceeds limit {max_hops}"
                    ),
                });
            }

            if let (Some(risk_path), Some(max_risk)) = (&max_risk_path, id_cfg.max_risk_score)
                && let Some((val_t, pres_t)) =
                    resolve_record_path_term(ctx.clone(), risk_path, symenv)
                && is_i64_bitvec_type(&val_t.type_of())
            {
                let req_guard = match &max_risk_req_path {
                    Some(req_path) => {
                        resolve_record_path_term(ctx.clone(), req_path, symenv).map(|(_, p)| p)
                    }
                    None => Some(None),
                };
                if let Some(req_pres) = req_guard {
                    let exceeded = term_factory::bvslt(Term::from(max_risk), val_t);
                    let cond = guard_with_presence(req_pres, guard_with_presence(pres_t, exceeded));
                    pending.push(PendingAllowViolation {
                        cond,
                        rule_id: "identity:max_risk".into(),
                        message: format!(
                            "Allowed request principal risk score exceeds limit {max_risk}"
                        ),
                    });
                }
            }

            run_allow_violation_batch(
                bundle,
                env_bundle,
                PerimeterDimension::Identity,
                pending,
                config,
                &mut best_scope,
                violations,
            )
            .await?;
        }
    }

    if let Some(scope) = best_scope {
        dimension_scopes.insert(PerimeterDimension::Identity.to_string(), scope);
    }
    Ok(())
}

async fn check_resource_dimension(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) -> Result<()> {
    let mut best_scope: Option<ProofScope> = None;
    let res = &perimeter.resource;

    // 0. 校验敏感路径与资源机密性标签配置。
    if res.sensitive_path_attr.is_some() != !res.sensitive_path_patterns.is_empty() {
        return Err(Error::ConfigParse(
            "ResourcePerimeter.sensitive_path_attr and sensitive_path_patterns must be configured together".into(),
        ));
    }
    if res.forbidden_res_conf_attr.is_some() != !res.forbidden_res_conf_tags.is_empty() {
        return Err(Error::ConfigParse(
            "ResourcePerimeter.forbidden_res_conf_attr and forbidden_res_conf_tags must be configured together"
                .into(),
        ));
    }

    let sensitive_path = res
        .sensitive_path_attr
        .as_deref()
        .map(|raw| parse_any_context_attr(raw, "ResourcePerimeter", "sensitive_path_attr"))
        .transpose()?;
    let compiled_patterns: Vec<OrdPattern> = res
        .sensitive_path_patterns
        .iter()
        .map(|raw| parse_like_pattern(raw, "ResourcePerimeter", "sensitive_path_patterns"))
        .collect::<Result<Vec<_>>>()?;
    let forbidden_conf_path = res
        .forbidden_res_conf_attr
        .as_deref()
        .map(|raw| parse_trusted_context_attr(raw, "ResourcePerimeter", "forbidden_res_conf_attr"))
        .transpose()?;

    if let Some(ref p) = sensitive_path
        && !all_matching_envs_have_attr(bundle, &res.sensitive_path_actions, p, |ty| {
            *ty == TermType::String
        })
    {
        return Err(Error::ConfigParse(format!(
            "ResourcePerimeter.sensitive_path_attr `{}` is missing or not String in applicable policy context",
            p.join(".")
        )));
    }
    if let Some(ref p) = forbidden_conf_path
        && !all_matching_envs_have_attr(bundle, &[], p, is_string_set_type)
    {
        return Err(Error::ConfigParse(format!(
            "ResourcePerimeter.forbidden_res_conf_attr `{}` is missing or not Set<String> in policy context",
            p.join(".")
        )));
    }

    // 1. 传统受信任所有者检查（仅当显式配置 trusted_owners 时运行）。
    if !res.trusted_owners.is_empty() {
        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let env_sum = env_bundle.env_summary().clone();
            let trusted_res =
                build_trusted_resource_term(res, &env_sum.action, env_bundle.symenv());
            let outcome = solve_allow_violation_query(
                bundle,
                env_bundle,
                term_factory::not(trusted_res),
                config,
            )
            .await?;
            record_perimeter_outcome(
                PerimeterDimension::Resource,
                env_sum,
                outcome,
                "resource:trusted_owner",
                "Allowed request accesses a resource outside trusted_owners and readonly_public_exemptions",
                &mut best_scope,
                violations,
            );
        }
    }

    // 2. 敏感路径模式封禁检查。
    if let Some(ref path) = sensitive_path {
        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let env_sum = env_bundle.env_summary();
            if !env_matches_action_filter(&env_sum.action, &res.sensitive_path_actions) {
                continue;
            }
            let symenv = env_bundle.symenv();
            if let Some((val_t, pres_t)) =
                resolve_record_path_term(symenv.request.context.clone(), path, symenv)
                && val_t.type_of() == TermType::String
            {
                let any_pat = build_any_pattern_match_term(&val_t, &compiled_patterns);
                let cond = guard_with_presence(pres_t, any_pat);
                let outcome = solve_allow_violation_query(bundle, env_bundle, cond, config).await?;
                record_perimeter_outcome(
                    PerimeterDimension::Resource,
                    env_sum.clone(),
                    outcome,
                    "resource:sensitive_path",
                    "Allowed request accesses a protected resource matching sensitive_path_patterns",
                    &mut best_scope,
                    violations,
                );
            }
        }
    }

    // 3. 资源机密性标签集合封禁检查（满足规则 T1）。
    if let Some(ref conf_path) = forbidden_conf_path {
        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let symenv = env_bundle.symenv();
            if let Some((val_t, pres_t)) =
                resolve_record_path_term(symenv.request.context.clone(), conf_path, symenv)
                && is_string_set_type(&val_t.type_of())
            {
                let any_tag = build_any_tag_member_term(&val_t, &res.forbidden_res_conf_tags);
                let cond = guard_with_presence(pres_t, any_tag);
                let outcome = solve_allow_violation_query(bundle, env_bundle, cond, config).await?;
                record_perimeter_outcome(
                    PerimeterDimension::Resource,
                    env_bundle.env_summary().clone(),
                    outcome,
                    "resource:forbidden_res_conf",
                    "Allowed request accesses a resource carrying forbidden confidentiality tags",
                    &mut best_scope,
                    violations,
                );
            }
        }
    }

    if let Some(scope) = best_scope {
        dimension_scopes.insert(PerimeterDimension::Resource.to_string(), scope);
    }
    Ok(())
}

async fn check_network_dimension(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) -> Result<()> {
    let mut best_scope: Option<ProofScope> = None;
    let net = &perimeter.network;

    // 0. 校验 CIDR 语法、显式受信网络字段路径与出站守卫配置。
    for cidr in &net.expected_cidrs {
        validate_cidr_syntax(cidr)?;
    }
    if net.egress_host_attr.is_some() != !net.allowed_egress_hosts.is_empty() {
        return Err(Error::ConfigParse(
            "NetworkPerimeter.egress_host_attr and allowed_egress_hosts must be configured together".into(),
        ));
    }
    if net.forbidden_conf_tags_attr.is_some() != !net.forbidden_conf_tags.is_empty() {
        return Err(Error::ConfigParse(
            "NetworkPerimeter.forbidden_conf_tags_attr and forbidden_conf_tags must be configured together".into(),
        ));
    }

    let needs_payload_conf = net.enforce_cleared_targets
        || !net.cleared_targets.is_empty()
        || net.require_positive_conf_bound
        || net.require_target_tag_for_conf
        || net.require_clean_integ_for_conf;
    if needs_payload_conf && net.egress_payload_conf_attr.is_none() {
        return Err(Error::ConfigParse(
            "NetworkPerimeter requires egress_payload_conf_attr when positive egress clearance or unknown-class bounds are enabled"
                .into(),
        ));
    }
    let needs_res_tags =
        net.require_target_tag_for_conf || net.cleared_targets.iter().any(|t| t.res_tag.is_some());
    if needs_res_tags && net.egress_res_tags_attr.is_none() {
        return Err(Error::ConfigParse(
            "NetworkPerimeter requires egress_res_tags_attr when target tag clearance or require_target_tag_for_conf is enabled"
                .into(),
        ));
    }
    let needs_payload_integ = net.require_clean_integ_for_conf || !net.cleared_targets.is_empty();
    if needs_payload_integ && net.egress_payload_integ_attr.is_none() {
        return Err(Error::ConfigParse(
            "NetworkPerimeter requires egress_payload_integ_attr when require_clean_integ_for_conf or cleared_targets is configured"
                .into(),
        ));
    }

    let explicit_vpc_path = net
        .vpc_attr
        .as_deref()
        .map(|raw| parse_trusted_network_attr(raw, "vpc_attr"))
        .transpose()?;
    let explicit_ip_path = net
        .source_ip_attr
        .as_deref()
        .map(|raw| parse_trusted_network_attr(raw, "source_ip_attr"))
        .transpose()?;
    let egress_host_path = net
        .egress_host_attr
        .as_deref()
        .map(|raw| parse_any_context_attr(raw, "NetworkPerimeter", "egress_host_attr"))
        .transpose()?;
    let allowed_host_patterns: Vec<OrdPattern> = net
        .allowed_egress_hosts
        .iter()
        .map(|raw| parse_like_pattern(raw, "NetworkPerimeter", "allowed_egress_hosts"))
        .collect::<Result<Vec<_>>>()?;
    let egress_payload_conf_path = net
        .egress_payload_conf_attr
        .as_deref()
        .map(|raw| parse_trusted_network_attr(raw, "egress_payload_conf_attr"))
        .transpose()?;
    let egress_payload_integ_path = net
        .egress_payload_integ_attr
        .as_deref()
        .map(|raw| parse_trusted_network_attr(raw, "egress_payload_integ_attr"))
        .transpose()?;
    let egress_res_tags_path = net
        .egress_res_tags_attr
        .as_deref()
        .map(|raw| parse_trusted_network_attr(raw, "egress_res_tags_attr"))
        .transpose()?;
    let egress_conf_path = net
        .forbidden_conf_tags_attr
        .as_deref()
        .map(|raw| parse_trusted_network_attr(raw, "forbidden_conf_tags_attr"))
        .transpose()?;

    if let Some(ref vp) = explicit_vpc_path {
        let found = bundle.envs().iter().any(|e| {
            bundle.env_has_decision_sig(e)
                && resolve_record_path_term(e.symenv().request.context.clone(), vp, e.symenv())
                    .is_some_and(|(t, _)| t.type_of() == TermType::String)
        });
        if !found {
            return Err(Error::ConfigParse(format!(
                "NetworkPerimeter.vpc_attr `{}` is missing or not String in policy context",
                vp.join(".")
            )));
        }
    }
    if let Some(ref ip_p) = explicit_ip_path {
        let found = bundle.envs().iter().any(|e| {
            bundle.env_has_decision_sig(e)
                && resolve_record_path_term(e.symenv().request.context.clone(), ip_p, e.symenv())
                    .is_some_and(|(t, _)| {
                        matches!(
                            t.type_of(),
                            TermType::Ext {
                                xty: ExtType::IpAddr
                            }
                        )
                    })
        });
        if !found {
            return Err(Error::ConfigParse(format!(
                "NetworkPerimeter.source_ip_attr `{}` is missing or not ipaddr in policy context",
                ip_p.join(".")
            )));
        }
    }
    if let Some(ref p) = egress_host_path
        && !all_matching_envs_have_attr(bundle, &net.egress_actions, p, |ty| {
            *ty == TermType::String
        })
    {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.egress_host_attr `{}` is missing or not String in applicable egress context",
            p.join(".")
        )));
    }
    if let Some(ref p) = egress_payload_conf_path
        && !all_matching_envs_have_attr(bundle, &net.egress_actions, p, is_string_set_type)
    {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.egress_payload_conf_attr `{}` is missing or not Set<String> in applicable egress context",
            p.join(".")
        )));
    }
    if let Some(ref p) = egress_payload_integ_path
        && !all_matching_envs_have_attr(bundle, &net.egress_actions, p, is_string_set_type)
    {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.egress_payload_integ_attr `{}` is missing or not Set<String> in applicable egress context",
            p.join(".")
        )));
    }
    if let Some(ref p) = egress_res_tags_path
        && !all_matching_envs_have_attr(bundle, &net.egress_actions, p, is_string_set_type)
    {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.egress_res_tags_attr `{}` is missing or not Set<String> in applicable egress context",
            p.join(".")
        )));
    }
    if let Some(ref p) = egress_conf_path
        && !all_matching_envs_have_attr(bundle, &net.egress_actions, p, is_string_set_type)
    {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.forbidden_conf_tags_attr `{}` is missing or not Set<String> in applicable egress context",
            p.join(".")
        )));
    }

    // 1. 检查未列入 trusted_providers 白名单的外部 Provider 调用。
    //    将与 Provider 无关的 Allow 可满足性查询外提至 RequestEnv 层，每环境至多执行一次。
    if !net.trusted_providers.is_empty() || net.block_all_providers {
        let untrusted_providers: Vec<(&str, String)> = bundle
            .lowered()
            .provider_fields()
            .filter_map(|pf| {
                let pname = pf.invocation.key();
                if net.trusted_providers.iter().any(|tp| tp == &pname) {
                    None
                } else {
                    Some((pf.id.as_str(), pname))
                }
            })
            .collect();
        let mut untrusted_by_env = false;
        if !untrusted_providers.is_empty() {
            for env_bundle in bundle.envs() {
                if !bundle.env_has_decision_sig(env_bundle) {
                    continue;
                }
                let env_untrusted: Vec<&str> = untrusted_providers
                    .iter()
                    .filter(|(fid, _)| env_has_provider_field(env_bundle, fid))
                    .map(|(_, pname)| pname.as_str())
                    .collect();
                if env_untrusted.is_empty() {
                    continue;
                }
                untrusted_by_env = true;
                let mut sorted_providers = env_untrusted.clone();
                sorted_providers.sort_unstable();
                sorted_providers.dedup();
                let q = CustomEnvQuery {
                    target_terms: vec![env_bundle.decision_term(config.decision_mode).clone()],
                    mode: EnvQueryMode::ExactOrBounded,
                    expected_decision: Some(DecisionKind::Allow),
                    expect_error: false,
                    expected_leaves: BTreeMap::new(),
                };
                match solve_env_custom_query(bundle, env_bundle, &q, config).await? {
                    CheckOutcome::Proved { scope } => {
                        let global = is_global_proof(&scope);
                        ProofScope::merge_into(&mut best_scope, scope.clone());
                        if !global {
                            violations.push(PerimeterViolation {
                                dimension: PerimeterDimension::Network,
                                env: env_bundle.env_summary().clone(),
                                check_id: Some(format!(
                                    "network:provider:{}",
                                    sorted_providers.join(",")
                                )),
                                message: format!(
                                    "{} (untrusted providers: [{}])",
                                    format_inconclusive_perimeter_message(
                                        PerimeterDimension::Network,
                                        &scope
                                    ),
                                    sorted_providers.join(", ")
                                ),
                                outcome: CheckOutcome::Proved { scope },
                                span: None,
                            });
                        }
                    }
                    other => {
                        for pname in sorted_providers {
                            violations.push(PerimeterViolation {
                                dimension: PerimeterDimension::Network,
                                env: env_bundle.env_summary().clone(),
                                check_id: Some(format!("network:provider:{pname}")),
                                message: format!(
                                    "Allowed request invokes provider `{pname}` not listed in trusted_providers"
                                ),
                                outcome: other.clone(),
                                span: None,
                            });
                        }
                    }
                }
            }
        }
        if !untrusted_by_env {
            ProofScope::merge_into(
                &mut best_scope,
                ProofScope::from_config(
                    config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                ),
            );
        }
    }

    // 2. 检查期望 VPC / CIDR 上下文边界。
    if !net.expected_vpcs.is_empty() || !net.expected_cidrs.is_empty() {
        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let net_ok = build_network_context_ok_term(
                bundle,
                env_bundle,
                net,
                explicit_vpc_path.as_deref(),
                explicit_ip_path.as_deref(),
            )?;
            let outcome =
                solve_allow_violation_query(bundle, env_bundle, term_factory::not(net_ok), config)
                    .await?;
            record_perimeter_outcome(
                PerimeterDimension::Network,
                env_bundle.env_summary().clone(),
                outcome,
                "network:vpc_cidr",
                "Allowed request originates outside expected VPCs or CIDR ranges",
                &mut best_scope,
                violations,
            );
        }
    }

    // 3. 检查出站主机白名单、白盒正向集合清关及出站机密性标签封禁。
    let run_egress_clearance = egress_payload_conf_path.is_some()
        && (net.enforce_cleared_targets
            || !net.cleared_targets.is_empty()
            || net.require_positive_conf_bound
            || net.require_target_tag_for_conf
            || net.require_clean_integ_for_conf);
    let unknown_conf_probe = if net.require_positive_conf_bound {
        Some(fresh_unknown_class_probe(bundle, "secret:"))
    } else {
        None
    };
    let unknown_res_tag_probe = if net.require_target_tag_for_conf {
        Some(fresh_unknown_class_probe(bundle, "res:"))
    } else {
        None
    };

    if egress_host_path.is_some() || run_egress_clearance || egress_conf_path.is_some() {
        for env_bundle in bundle.envs() {
            if !bundle.env_has_decision_sig(env_bundle) {
                continue;
            }
            let env_sum = env_bundle.env_summary();
            if !env_matches_action_filter(&env_sum.action, &net.egress_actions) {
                continue;
            }
            let symenv = env_bundle.symenv();
            let ctx = &symenv.request.context;
            let mut pending: Vec<PendingAllowViolation> = Vec::new();

            if let Some(ref host_path) = egress_host_path
                && let Some((val_t, pres_t)) =
                    resolve_record_path_term(ctx.clone(), host_path, symenv)
                && val_t.type_of() == TermType::String
            {
                let any_allowed = build_any_pattern_match_term(&val_t, &allowed_host_patterns);
                let cond = guard_with_presence(pres_t, term_factory::not(any_allowed));
                pending.push(PendingAllowViolation {
                    cond,
                    rule_id: "network:egress_hosts".into(),
                    message: "Allowed outbound request target host is outside allowed_egress_hosts"
                        .into(),
                });
            }

            if run_egress_clearance
                && let Some(ref payload_conf_path) = egress_payload_conf_path
                && let Some((conf_t, conf_pres)) =
                    resolve_record_path_term(ctx.clone(), payload_conf_path, symenv)
                && is_string_set_type(&conf_t.type_of())
            {
                let resolved_integ = egress_payload_integ_path.as_ref().and_then(|p| {
                    resolve_record_path_term(ctx.clone(), p, symenv)
                        .filter(|(t, _)| is_string_set_type(&t.type_of()))
                });
                let resolved_tags = egress_res_tags_path.as_ref().and_then(|p| {
                    resolve_record_path_term(ctx.clone(), p, symenv)
                        .filter(|(t, _)| is_string_set_type(&t.type_of()))
                });

                if net.enforce_cleared_targets || !net.cleared_targets.is_empty() {
                    let mut any_tag_matched = Term::from(false);
                    let mut any_target_cleared = Term::from(false);
                    for target in &net.cleared_targets {
                        let conf_sub = term_factory::set_subset(
                            conf_t.clone(),
                            build_string_set_literal(&target.cleared_conf_classes),
                        );
                        let tag_ok = match &target.res_tag {
                            Some(tag) => match &resolved_tags {
                                Some((tags_t, tags_pres)) => guard_with_presence(
                                    tags_pres.clone(),
                                    term_factory::set_member(
                                        Term::from(Attr::new(tag)),
                                        tags_t.clone(),
                                    ),
                                ),
                                None => Term::from(false),
                            },
                            None => Term::from(true),
                        };
                        let integ_ok = match &resolved_integ {
                            Some((integ_t, integ_pres)) => guard_with_presence(
                                integ_pres.clone(),
                                term_factory::set_subset(
                                    integ_t.clone(),
                                    build_string_set_literal(&target.cleared_integ_classes),
                                ),
                            ),
                            None => Term::from(false),
                        };
                        any_tag_matched = term_factory::or(any_tag_matched, tag_ok.clone());
                        any_target_cleared = term_factory::or(
                            any_target_cleared,
                            term_factory::and(tag_ok, term_factory::and(conf_sub, integ_ok)),
                        );
                    }
                    let cleared_ok = term_factory::or(
                        any_target_cleared,
                        term_factory::and(
                            term_factory::not(any_tag_matched),
                            build_string_set_is_empty_term(conf_t.clone()),
                        ),
                    );
                    let cond =
                        guard_with_presence(conf_pres.clone(), term_factory::not(cleared_ok));
                    pending.push(PendingAllowViolation {
                        cond,
                        rule_id: "network:egress_conf_clearance".into(),
                        message: "Allowed outbound request carries confidentiality or integrity classes not cleared for target".into(),
                    });
                }

                if let Some(ref probe) = unknown_conf_probe {
                    let carries_unknown =
                        term_factory::set_member(Term::from(Attr::new(probe)), conf_t.clone());
                    let cond = guard_with_presence(conf_pres.clone(), carries_unknown);
                    pending.push(PendingAllowViolation {
                        cond,
                        rule_id: "network:egress_positive_conf_bound".into(),
                        message: "Outbound sink lacks a positive containsAll/isEmpty confidentiality bound and allows arbitrary unknown confidentiality classes".into(),
                    });
                }

                if let Some(ref probe_tag) = unknown_res_tag_probe {
                    let conf_non_empty =
                        term_factory::not(build_string_set_is_empty_term(conf_t.clone()));
                    let has_specific_target_tag = match &resolved_tags {
                        Some((tags_t, tags_pres)) => {
                            let non_empty =
                                term_factory::not(build_string_set_is_empty_term(tags_t.clone()));
                            let not_unknown_singleton = term_factory::not(term_factory::eq(
                                tags_t.clone(),
                                build_string_set_literal(std::slice::from_ref(probe_tag)),
                            ));
                            guard_with_presence(
                                tags_pres.clone(),
                                term_factory::and(non_empty, not_unknown_singleton),
                            )
                        }
                        None => Term::from(false),
                    };
                    let cond = guard_with_presence(
                        conf_pres.clone(),
                        term_factory::and(
                            conf_non_empty,
                            term_factory::not(has_specific_target_tag),
                        ),
                    );
                    pending.push(PendingAllowViolation {
                        cond,
                        rule_id: "network:egress_conf_requires_target_tag".into(),
                        message: "Allowed outbound request carrying confidentiality classes is permitted without an explicit cleared target resource tag (res_tags)".into(),
                    });
                }

                if net.require_clean_integ_for_conf {
                    let conf_non_empty =
                        term_factory::not(build_string_set_is_empty_term(conf_t.clone()));
                    let integ_clean = match &resolved_integ {
                        Some((integ_t, integ_pres)) => guard_with_presence(
                            integ_pres.clone(),
                            build_string_set_is_empty_term(integ_t.clone()),
                        ),
                        None => Term::from(false),
                    };
                    let cond = guard_with_presence(
                        conf_pres,
                        term_factory::and(conf_non_empty, term_factory::not(integ_clean)),
                    );
                    pending.push(PendingAllowViolation {
                        cond,
                        rule_id: "network:egress_conf_requires_clean_integ".into(),
                        message: "Allowed outbound request carries confidentiality classes alongside non-empty integrity defects (payload_integ_classes)".into(),
                    });
                }
            }

            if let Some(ref conf_path) = egress_conf_path
                && let Some((val_t, pres_t)) =
                    resolve_record_path_term(ctx.clone(), conf_path, symenv)
                && is_string_set_type(&val_t.type_of())
            {
                let any_tag = build_any_tag_member_term(&val_t, &net.forbidden_conf_tags);
                let cond = guard_with_presence(pres_t, any_tag);
                pending.push(PendingAllowViolation {
                    cond,
                    rule_id: "network:egress_conf_tags".into(),
                    message: "Allowed outbound request carries forbidden confidentiality tags"
                        .into(),
                });
            }

            run_allow_violation_batch(
                bundle,
                env_bundle,
                PerimeterDimension::Network,
                pending,
                config,
                &mut best_scope,
                violations,
            )
            .await?;
        }
    }

    if let Some(scope) = best_scope {
        dimension_scopes.insert(PerimeterDimension::Network.to_string(), scope);
    }
    Ok(())
}

async fn check_flow_dimension(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
    config: &AnalysisConfig,
    violations: &mut Vec<PerimeterViolation>,
    dimension_scopes: &mut BTreeMap<String, ProofScope>,
) -> Result<()> {
    let mut best_scope: Option<ProofScope> = None;
    let flow = &perimeter.flow;

    // 0. 校验上下文信息流、白盒迁移与完备性配置及规则 T1。
    if flow.forbidden_sink_conf_attr.is_some() != !flow.forbidden_sink_conf_tags.is_empty() {
        return Err(Error::ConfigParse(
            "FlowPerimeter.forbidden_sink_conf_attr and forbidden_sink_conf_tags must be configured together"
                .into(),
        ));
    }
    if flow.forbidden_sink_integ_attr.is_some() != !flow.forbidden_sink_integ_tags.is_empty() {
        return Err(Error::ConfigParse(
            "FlowPerimeter.forbidden_sink_integ_attr and forbidden_sink_integ_tags must be configured together"
                .into(),
        ));
    }
    if !flow.sink_integ_cleared_classes.is_empty() && flow.sink_integ_clearance_attr.is_none() {
        return Err(Error::ConfigParse(
            "FlowPerimeter.sink_integ_cleared_classes requires sink_integ_clearance_attr".into(),
        ));
    }

    let sink_integ_clearance_path = flow
        .sink_integ_clearance_attr
        .as_deref()
        .map(|raw| parse_trusted_context_attr(raw, "FlowPerimeter", "sink_integ_clearance_attr"))
        .transpose()?;
    let sink_conf_path = flow
        .forbidden_sink_conf_attr
        .as_deref()
        .map(|raw| parse_trusted_context_attr(raw, "FlowPerimeter", "forbidden_sink_conf_attr"))
        .transpose()?;
    let sink_integ_path = flow
        .forbidden_sink_integ_attr
        .as_deref()
        .map(|raw| parse_trusted_context_attr(raw, "FlowPerimeter", "forbidden_sink_integ_attr"))
        .transpose()?;

    let integ_clearance_targets: &[String] = if flow.sink_integ_clearance_actions.is_empty() {
        &flow.sensitive_sinks
    } else {
        &flow.sink_integ_clearance_actions
    };
    let integ_targets: &[String] = if flow.forbidden_sink_integ_actions.is_empty() {
        &flow.sensitive_sinks
    } else {
        &flow.forbidden_sink_integ_actions
    };

    if let Some(ref p) = sink_integ_clearance_path {
        if integ_clearance_targets.is_empty() {
            return Err(Error::ConfigParse(
                "FlowPerimeter.sink_integ_clearance_attr requires non-empty sink_integ_clearance_actions or sensitive_sinks"
                    .into(),
            ));
        }
        if !all_matching_envs_have_attr(bundle, integ_clearance_targets, p, is_string_set_type) {
            return Err(Error::ConfigParse(format!(
                "FlowPerimeter.sink_integ_clearance_attr `{}` is missing or not Set<String> in target sink context",
                p.join(".")
            )));
        }
    }
    if let Some(ref p) = sink_conf_path {
        if flow.sensitive_sinks.is_empty() {
            return Err(Error::ConfigParse(
                "FlowPerimeter.forbidden_sink_conf_attr requires non-empty sensitive_sinks".into(),
            ));
        }
        if !all_matching_envs_have_attr(bundle, &flow.sensitive_sinks, p, is_string_set_type) {
            return Err(Error::ConfigParse(format!(
                "FlowPerimeter.forbidden_sink_conf_attr `{}` is missing or not Set<String> in sink context",
                p.join(".")
            )));
        }
    }
    if let Some(ref p) = sink_integ_path {
        if integ_targets.is_empty() {
            return Err(Error::ConfigParse(
                "FlowPerimeter.forbidden_sink_integ_attr requires non-empty forbidden_sink_integ_actions or sensitive_sinks"
                    .into(),
            ));
        }
        if !all_matching_envs_have_attr(bundle, integ_targets, p, is_string_set_type) {
            return Err(Error::ConfigParse(format!(
                "FlowPerimeter.forbidden_sink_integ_attr `{}` is missing or not Set<String> in target sink context",
                p.join(".")
            )));
        }
    }

    struct ResolvedTransitionGuard<'a> {
        cfg: &'a TransitionGuardConfig,
        provenance_clean_path: Option<Vec<String>>,
        approval_verified_path: Option<Vec<String>>,
        direct_roles_path: Option<Vec<String>>,
        from_conf_classes_path: Option<Vec<String>>,
        to_conf_path: Option<Vec<String>>,
        from_integ_path: Option<Vec<String>>,
        removed_integ_path: Option<Vec<String>>,
        from_integ_classes_path: Option<Vec<String>>,
        removed_integ_classes_path: Option<Vec<String>>,
        to_integ_path: Option<Vec<String>>,
        unknown_role_probe: Option<String>,
        unknown_from_probe: Option<String>,
        unknown_from_integ_probe: Option<String>,
    }

    let resolved_transition = if let Some(tg) = &flow.transition_guard {
        if tg.actions.is_empty() {
            return Err(Error::ConfigParse(
                "FlowPerimeter.transition_guard.actions must not be empty".into(),
            ));
        }
        let provenance_clean_path = tg
            .provenance_clean_attr
            .as_deref()
            .map(|raw| {
                parse_trusted_context_attr(raw, "TransitionGuardConfig", "provenance_clean_attr")
            })
            .transpose()?;
        let approval_verified_path = tg
            .approval_verified_attr
            .as_deref()
            .map(|raw| {
                parse_trusted_context_attr(raw, "TransitionGuardConfig", "approval_verified_attr")
            })
            .transpose()?;
        let direct_roles_path = tg
            .direct_roles_attr
            .as_deref()
            .map(|raw| {
                parse_trusted_context_attr(raw, "TransitionGuardConfig", "direct_roles_attr")
            })
            .transpose()?;
        let from_conf_classes_path = tg
            .from_conf_classes_attr
            .as_deref()
            .map(|raw| {
                parse_trusted_context_attr(raw, "TransitionGuardConfig", "from_conf_classes_attr")
            })
            .transpose()?;
        let to_conf_path = tg
            .to_conf_attr
            .as_deref()
            .map(|raw| parse_trusted_context_attr(raw, "TransitionGuardConfig", "to_conf_attr"))
            .transpose()?;
        let from_integ_path = tg
            .from_integ_attr
            .as_deref()
            .map(|raw| parse_trusted_context_attr(raw, "TransitionGuardConfig", "from_integ_attr"))
            .transpose()?;
        let removed_integ_path = tg
            .removed_integ_attr
            .as_deref()
            .map(|raw| {
                parse_trusted_context_attr(raw, "TransitionGuardConfig", "removed_integ_attr")
            })
            .transpose()?;
        let from_integ_classes_path = tg
            .from_integ_classes_attr
            .as_deref()
            .map(|raw| {
                parse_trusted_context_attr(raw, "TransitionGuardConfig", "from_integ_classes_attr")
            })
            .transpose()?;
        let removed_integ_classes_path = tg
            .removed_integ_classes_attr
            .as_deref()
            .map(|raw| {
                parse_trusted_context_attr(
                    raw,
                    "TransitionGuardConfig",
                    "removed_integ_classes_attr",
                )
            })
            .transpose()?;
        let to_integ_path = tg
            .to_integ_attr
            .as_deref()
            .map(|raw| parse_trusted_context_attr(raw, "TransitionGuardConfig", "to_integ_attr"))
            .transpose()?;

        if let Some(ref p) = provenance_clean_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, |ty| *ty == TermType::Bool)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.provenance_clean_attr `{}` is missing or not Bool in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = approval_verified_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, |ty| *ty == TermType::Bool)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.approval_verified_attr `{}` is missing or not Bool in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = direct_roles_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, is_string_set_type)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.direct_roles_attr `{}` is missing or not Set<String> in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = from_conf_classes_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, is_string_set_type)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.from_conf_classes_attr `{}` is missing or not Set<String> in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = to_conf_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, is_string_set_type)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.to_conf_attr `{}` is missing or not Set<String> in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = from_integ_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, is_string_set_type)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.from_integ_attr `{}` is missing or not Set<String> in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = removed_integ_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, is_string_set_type)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.removed_integ_attr `{}` is missing or not Set<String> in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = from_integ_classes_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, is_string_set_type)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.from_integ_classes_attr `{}` is missing or not Set<String> in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = removed_integ_classes_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, is_string_set_type)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.removed_integ_classes_attr `{}` is missing or not Set<String> in transition context",
                p.join(".")
            )));
        }
        if let Some(ref p) = to_integ_path
            && !all_matching_envs_have_attr(bundle, &tg.actions, p, is_string_set_type)
        {
            return Err(Error::ConfigParse(format!(
                "TransitionGuardConfig.to_integ_attr `{}` is missing or not Set<String> in transition context",
                p.join(".")
            )));
        }
        if (tg.require_authority || !tg.direct_role_rules.is_empty())
            && approval_verified_path.is_none()
            && direct_roles_path.is_none()
        {
            return Err(Error::ConfigParse(
                "TransitionGuardConfig requires approval_verified_attr or direct_roles_attr when require_authority or direct_role_rules is enabled"
                    .into(),
            ));
        }
        if tg.require_positive_from_conf_bound && from_conf_classes_path.is_none() {
            return Err(Error::ConfigParse(
                "TransitionGuardConfig requires from_conf_classes_attr when require_positive_from_conf_bound is enabled"
                    .into(),
            ));
        }
        if tg.require_positive_from_integ_bound
            && from_integ_path.is_none()
            && removed_integ_path.is_none()
            && from_integ_classes_path.is_none()
            && removed_integ_classes_path.is_none()
        {
            return Err(Error::ConfigParse(
                "TransitionGuardConfig requires from_integ_attr, removed_integ_attr, from_integ_classes_attr, or removed_integ_classes_attr when require_positive_from_integ_bound is enabled"
                    .into(),
            ));
        }
        if tg
            .direct_role_rules
            .iter()
            .any(|r| r.allowed_from_conf_classes.is_some())
            && from_conf_classes_path.is_none()
        {
            return Err(Error::ConfigParse(
                "TransitionGuardConfig.direct_role_rules requires from_conf_classes_attr when allowed_from_conf_classes is configured"
                    .into(),
            ));
        }
        if tg.direct_role_rules.iter().any(|r| r.require_empty_to_conf) && to_conf_path.is_none() {
            return Err(Error::ConfigParse(
                "TransitionGuardConfig.direct_role_rules requires to_conf_attr when require_empty_to_conf is enabled"
                    .into(),
            ));
        }
        if tg
            .direct_role_rules
            .iter()
            .any(|r| r.allowed_from_integ_tags.is_some())
            && from_integ_path.is_none()
        {
            return Err(Error::ConfigParse(
                "TransitionGuardConfig.direct_role_rules requires from_integ_attr when allowed_from_integ_tags is configured"
                    .into(),
            ));
        }
        if tg
            .direct_role_rules
            .iter()
            .any(|r| r.allowed_from_integ_classes.is_some())
            && from_integ_classes_path.is_none()
        {
            return Err(Error::ConfigParse(
                "TransitionGuardConfig.direct_role_rules requires from_integ_classes_attr when allowed_from_integ_classes is configured"
                    .into(),
            ));
        }
        if tg
            .direct_role_rules
            .iter()
            .any(|r| r.require_empty_to_integ)
            && to_integ_path.is_none()
        {
            return Err(Error::ConfigParse(
                "TransitionGuardConfig.direct_role_rules requires to_integ_attr when require_empty_to_integ is enabled"
                    .into(),
            ));
        }

        let unknown_role_probe = if tg.require_authority && tg.direct_role_rules.is_empty() {
            Some(fresh_unknown_class_probe(bundle, "role:"))
        } else {
            None
        };
        let unknown_from_probe = if tg.require_positive_from_conf_bound {
            Some(fresh_unknown_class_probe(bundle, "secret:"))
        } else {
            None
        };
        let unknown_from_integ_probe = if tg.require_positive_from_integ_bound {
            Some(fresh_unknown_class_probe(bundle, "untrusted:"))
        } else {
            None
        };

        Some(ResolvedTransitionGuard {
            cfg: tg,
            provenance_clean_path,
            approval_verified_path,
            direct_roles_path,
            from_conf_classes_path,
            to_conf_path,
            from_integ_path,
            removed_integ_path,
            from_integ_classes_path,
            removed_integ_classes_path,
            to_integ_path,
            unknown_role_probe,
            unknown_from_probe,
            unknown_from_integ_probe,
        })
    } else {
        None
    };

    if let Some(ref tg) = resolved_transition {
        check_transition_inherited_role_into_perimeter(
            bundle,
            &tg.cfg.actions,
            config,
            violations,
            &mut best_scope,
        );
    }

    let mut resolved_required_attrs: Vec<(&RequiredContextAttrRule, Vec<String>)> =
        Vec::with_capacity(flow.required_context_attrs.len());
    for req_rule in &flow.required_context_attrs {
        let path =
            parse_trusted_context_attr(&req_rule.attr, "FlowPerimeter", "required_context_attrs")?;
        if !all_matching_envs_have_attr(bundle, &req_rule.actions, &path, |_| true) {
            return Err(Error::ConfigParse(format!(
                "FlowPerimeter.required_context_attrs `{}` is missing in applicable gated action context",
                path.join(".")
            )));
        }
        resolved_required_attrs.push((req_rule, path));
    }

    let run_temporal = (!flow.trusted_approvals.is_empty() || !flow.untrusted_sources.is_empty())
        && !flow.sensitive_sinks.is_empty();

    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        let env_sum = env_bundle.env_summary();
        let is_sink = !flow.sensitive_sinks.is_empty()
            && flow
                .sensitive_sinks
                .iter()
                .any(|s| action_spec_matches(&env_sum.action, s));
        let is_integ_clearance_target = !integ_clearance_targets.is_empty()
            && integ_clearance_targets
                .iter()
                .any(|s| action_spec_matches(&env_sum.action, s));
        let is_integ_target = !integ_targets.is_empty()
            && integ_targets
                .iter()
                .any(|s| action_spec_matches(&env_sum.action, s));

        if is_sink && run_temporal {
            let critical_params = resolve_sink_critical_params(flow, env_bundle)?;
            let spec = FlowQuerySpec {
                untrusted_sources: flow.untrusted_sources.clone(),
                trusted_approvals: flow.trusted_approvals.clone(),
                critical_params,
                approval_lifetime_secs: flow.approval_lifetime_secs,
                expected_isolation_keys: perimeter.expected_isolation_keys.clone(),
                extra_cedar_terms: Vec::new(),
                approval_trusted_orgs: Vec::new(),
                approval_trusted_org_attr: None,
            };
            let outcome = solve_flow_perimeter_query(bundle, env_bundle, &spec, config).await?;
            record_perimeter_outcome(
                PerimeterDimension::Flow,
                env_sum.clone(),
                outcome,
                "flow:temporal_approval",
                "Sensitive sink action is allowed without a matching isolated approval or cleansing prerequisite",
                &mut best_scope,
                violations,
            );
        }

        let symenv = env_bundle.symenv();
        let ctx = &symenv.request.context;
        let mut pending: Vec<PendingAllowViolation> = Vec::new();

        if is_integ_clearance_target
            && let Some(ref p) = sink_integ_clearance_path
            && let Some((val_t, pres_t)) = resolve_record_path_term(ctx.clone(), p, symenv)
            && is_string_set_type(&val_t.type_of())
        {
            let allowed_set = build_string_set_literal(&flow.sink_integ_cleared_classes);
            let cleared = term_factory::set_subset(val_t, allowed_set);
            let cond = guard_with_presence(pres_t, term_factory::not(cleared));
            pending.push(PendingAllowViolation {
                cond,
                rule_id: "flow:sink_integ_clearance".into(),
                message: "Destructive or gated sink action is allowed while principal carries uncleared integrity defect classes".into(),
            });
        }

        if let Some(ref tg) = resolved_transition
            && tg
                .cfg
                .actions
                .iter()
                .any(|a| action_spec_matches(&env_sum.action, a))
        {
            if let Some(ref prov_path) = tg.provenance_clean_path
                && let Some((val_t, pres_t)) =
                    resolve_record_path_term(ctx.clone(), prov_path, symenv)
                && val_t.type_of() == TermType::Bool
            {
                let prov_ok = guard_with_presence(pres_t, val_t);
                let cond = term_factory::not(prov_ok);
                pending.push(PendingAllowViolation {
                    cond,
                    rule_id: "flow:transition_provenance_clean".into(),
                    message: "Transition action is allowed when trusted transition context is absent or provenance_clean is false".into(),
                });
            }

            let approval_ok_opt = tg.approval_verified_path.as_ref().and_then(|p| {
                resolve_record_path_term(ctx.clone(), p, symenv)
                    .filter(|(t, _)| t.type_of() == TermType::Bool)
                    .map(|(val_t, pres_t)| guard_with_presence(pres_t, val_t))
            });

            if tg.cfg.require_authority || !tg.cfg.direct_role_rules.is_empty() {
                let approval_ok = approval_ok_opt.clone().unwrap_or_else(|| Term::from(false));
                let role_ok = match &tg.direct_roles_path {
                    Some(roles_path) => {
                        if let Some((roles_t, roles_pres)) =
                            resolve_record_path_term(ctx.clone(), roles_path, symenv)
                            && is_string_set_type(&roles_t.type_of())
                        {
                            if tg.cfg.direct_role_rules.is_empty() {
                                let non_empty = term_factory::not(build_string_set_is_empty_term(
                                    roles_t.clone(),
                                ));
                                let positive_role_ok = match &tg.unknown_role_probe {
                                    Some(probe_role) => {
                                        let not_unknown_singleton =
                                            term_factory::not(term_factory::eq(
                                                roles_t,
                                                build_string_set_literal(std::slice::from_ref(
                                                    probe_role,
                                                )),
                                            ));
                                        term_factory::and(non_empty, not_unknown_singleton)
                                    }
                                    None => non_empty,
                                };
                                guard_with_presence(roles_pres, positive_role_ok)
                            } else {
                                let mut matched_any = Term::from(false);
                                for rule in &tg.cfg.direct_role_rules {
                                    if !env_matches_action_filter(&env_sum.action, &rule.actions) {
                                        continue;
                                    }
                                    let has_role = guard_with_presence(
                                        roles_pres.clone(),
                                        term_factory::set_member(
                                            Term::from(Attr::new(&rule.role)),
                                            roles_t.clone(),
                                        ),
                                    );
                                    let from_ok = match &rule.allowed_from_conf_classes {
                                        Some(allowed) => match &tg.from_conf_classes_path {
                                            Some(fp) => match resolve_record_path_term(
                                                ctx.clone(),
                                                fp,
                                                symenv,
                                            ) {
                                                Some((from_t, from_pres))
                                                    if is_string_set_type(&from_t.type_of()) =>
                                                {
                                                    let non_empty = term_factory::not(
                                                        build_string_set_is_empty_term(
                                                            from_t.clone(),
                                                        ),
                                                    );
                                                    let subset = term_factory::set_subset(
                                                        from_t,
                                                        build_string_set_literal(allowed),
                                                    );
                                                    guard_with_presence(
                                                        from_pres,
                                                        term_factory::and(non_empty, subset),
                                                    )
                                                }
                                                _ => Term::from(false),
                                            },
                                            None => Term::from(false),
                                        },
                                        None => Term::from(true),
                                    };
                                    let to_ok = if rule.require_empty_to_conf {
                                        match &tg.to_conf_path {
                                            Some(tp) => match resolve_record_path_term(
                                                ctx.clone(),
                                                tp,
                                                symenv,
                                            ) {
                                                Some((to_t, to_pres))
                                                    if is_string_set_type(&to_t.type_of()) =>
                                                {
                                                    guard_with_presence(
                                                        to_pres,
                                                        build_string_set_is_empty_term(to_t),
                                                    )
                                                }
                                                _ => Term::from(false),
                                            },
                                            None => Term::from(false),
                                        }
                                    } else {
                                        Term::from(true)
                                    };
                                    let from_integ_ok = match &rule.allowed_from_integ_tags {
                                        Some(allowed) => match &tg.from_integ_path {
                                            Some(fp) => match resolve_record_path_term(
                                                ctx.clone(),
                                                fp,
                                                symenv,
                                            ) {
                                                Some((from_t, from_pres))
                                                    if is_string_set_type(&from_t.type_of()) =>
                                                {
                                                    let non_empty = term_factory::not(
                                                        build_string_set_is_empty_term(
                                                            from_t.clone(),
                                                        ),
                                                    );
                                                    let subset = term_factory::set_subset(
                                                        from_t,
                                                        build_string_set_literal(allowed),
                                                    );
                                                    guard_with_presence(
                                                        from_pres,
                                                        term_factory::and(non_empty, subset),
                                                    )
                                                }
                                                _ => Term::from(false),
                                            },
                                            None => Term::from(false),
                                        },
                                        None => Term::from(true),
                                    };
                                    let from_integ_classes_ok = match &rule
                                        .allowed_from_integ_classes
                                    {
                                        Some(allowed) => match &tg.from_integ_classes_path {
                                            Some(fp) => match resolve_record_path_term(
                                                ctx.clone(),
                                                fp,
                                                symenv,
                                            ) {
                                                Some((from_t, from_pres))
                                                    if is_string_set_type(&from_t.type_of()) =>
                                                {
                                                    let non_empty = term_factory::not(
                                                        build_string_set_is_empty_term(
                                                            from_t.clone(),
                                                        ),
                                                    );
                                                    let subset = term_factory::set_subset(
                                                        from_t,
                                                        build_string_set_literal(allowed),
                                                    );
                                                    guard_with_presence(
                                                        from_pres,
                                                        term_factory::and(non_empty, subset),
                                                    )
                                                }
                                                _ => Term::from(false),
                                            },
                                            None => Term::from(false),
                                        },
                                        None => Term::from(true),
                                    };
                                    let to_integ_ok = if rule.require_empty_to_integ {
                                        match &tg.to_integ_path {
                                            Some(tp) => match resolve_record_path_term(
                                                ctx.clone(),
                                                tp,
                                                symenv,
                                            ) {
                                                Some((to_t, to_pres))
                                                    if is_string_set_type(&to_t.type_of()) =>
                                                {
                                                    guard_with_presence(
                                                        to_pres,
                                                        build_string_set_is_empty_term(to_t),
                                                    )
                                                }
                                                _ => Term::from(false),
                                            },
                                            None => Term::from(false),
                                        }
                                    } else {
                                        Term::from(true)
                                    };
                                    matched_any = term_factory::or(
                                        matched_any,
                                        term_factory::and(
                                            has_role,
                                            term_factory::and(
                                                term_factory::and(from_ok, to_ok),
                                                term_factory::and(
                                                    term_factory::and(
                                                        from_integ_ok,
                                                        from_integ_classes_ok,
                                                    ),
                                                    to_integ_ok,
                                                ),
                                            ),
                                        ),
                                    );
                                }
                                matched_any
                            }
                        } else {
                            Term::from(false)
                        }
                    }
                    None => Term::from(false),
                };

                let authorized = term_factory::or(approval_ok, role_ok);
                let cond = term_factory::not(authorized);
                pending.push(PendingAllowViolation {
                    cond,
                    rule_id: "flow:transition_authority".into(),
                    message: "Transition action is allowed without verifying an explicit direct_roles whitelist or kernel-verified approval_verified release approval".into(),
                });
            }

            let bound_actions: &[String] = if tg.cfg.from_conf_bound_actions.is_empty() {
                &tg.cfg.actions
            } else {
                &tg.cfg.from_conf_bound_actions
            };
            let matches_conf_bound = bound_actions
                .iter()
                .any(|a| action_spec_matches(&env_sum.action, a));
            let not_approved = match &approval_ok_opt {
                Some(app_ok) => term_factory::not(app_ok.clone()),
                None => Term::from(true),
            };
            if let Some(ref probe) = tg.unknown_from_probe
                && matches_conf_bound
                && let Some(ref from_path) = tg.from_conf_classes_path
                && let Some((from_t, from_pres)) =
                    resolve_record_path_term(ctx.clone(), from_path, symenv)
                && is_string_set_type(&from_t.type_of())
            {
                let carries_unknown =
                    term_factory::set_member(Term::from(Attr::new(probe)), from_t);
                let cond = term_factory::and(
                    not_approved.clone(),
                    guard_with_presence(from_pres, carries_unknown),
                );
                pending.push(PendingAllowViolation {
                    cond,
                    rule_id: "flow:transition_from_conf_bound".into(),
                    message: "Non-approval declassification rule lacks a positive containsAll upper bound on from_conf_classes, allowing arbitrary unknown confidentiality classes".into(),
                });
            }

            if tg.cfg.direct_role_rules.is_empty()
                && matches_conf_bound
                && let Some(ref to_path) = tg.to_conf_path
                && let Some((to_t, to_pres)) =
                    resolve_record_path_term(ctx.clone(), to_path, symenv)
                && is_string_set_type(&to_t.type_of())
            {
                let to_non_empty = term_factory::not(build_string_set_is_empty_term(to_t));
                let cond = term_factory::and(
                    not_approved.clone(),
                    guard_with_presence(to_pres, to_non_empty),
                );
                pending.push(PendingAllowViolation {
                    cond,
                    rule_id: "flow:transition_to_conf_bound".into(),
                    message: "Non-approval declassification rule does not require to_conf.isEmpty(), allowing arbitrary target confidentiality label transitions".into(),
                });
            }

            let integ_bound_actions: &[String] = if tg.cfg.from_integ_bound_actions.is_empty() {
                &tg.cfg.actions
            } else {
                &tg.cfg.from_integ_bound_actions
            };
            if let Some(ref probe) = tg.unknown_from_integ_probe
                && integ_bound_actions
                    .iter()
                    .any(|a| action_spec_matches(&env_sum.action, a))
            {
                let integ_paths = [
                    tg.from_integ_path.as_ref(),
                    tg.removed_integ_path.as_ref(),
                    tg.from_integ_classes_path.as_ref(),
                    tg.removed_integ_classes_path.as_ref(),
                ];
                let mut carries_unknown: Option<Term> = None;
                for path in integ_paths.into_iter().flatten() {
                    if let Some((t, pres)) = resolve_record_path_term(ctx.clone(), path, symenv)
                        && is_string_set_type(&t.type_of())
                    {
                        let term = guard_with_presence(
                            pres,
                            term_factory::set_member(Term::from(Attr::new(probe)), t),
                        );
                        carries_unknown = Some(match carries_unknown {
                            Some(acc) => term_factory::and(acc, term),
                            None => term,
                        });
                    }
                }
                if let Some(unknown_term) = carries_unknown {
                    let cond = term_factory::and(not_approved, unknown_term);
                    pending.push(PendingAllowViolation {
                        cond,
                        rule_id: "flow:transition_from_integ_bound".into(),
                        message: "Non-approval endorsement rule lacks a positive containsAll upper bound on from_integ_classes/removed_integ_classes (or from_integ/removed_integ), allowing arbitrary unknown integrity defects".into(),
                    });
                }
            }
        }

        for (req_rule, path) in &resolved_required_attrs {
            if !env_matches_action_filter(&env_sum.action, &req_rule.actions) {
                continue;
            }
            if let Some((_, pres_opt)) = resolve_record_path_term(ctx.clone(), path, symenv) {
                let path_str = path.join(".");
                match pres_opt {
                    Some(pres_t) => {
                        pending.push(PendingAllowViolation {
                            cond: term_factory::not(pres_t),
                            rule_id: format!("flow:context_completeness:{path_str}"),
                            message: format!(
                                "Gated action is not denied fail-closed when required trusted context `{path_str}` is absent"
                            ),
                        });
                    }
                    None => {
                        let outcome = CheckOutcome::Proved {
                            scope: ProofScope::from_config(
                                config,
                                ProviderModelTier::None,
                                TierLevel::Tier0ZeroHistory,
                            ),
                        };
                        record_perimeter_outcome(
                            PerimeterDimension::Flow,
                            env_sum.clone(),
                            outcome,
                            format!("flow:context_completeness:{path_str}"),
                            format!(
                                "Gated action is not denied fail-closed when required trusted context `{path_str}` is absent"
                            ),
                            &mut best_scope,
                            violations,
                        );
                    }
                }
            }
        }

        if is_sink
            && let Some(ref p) = sink_conf_path
            && let Some((val_t, pres_t)) = resolve_record_path_term(ctx.clone(), p, symenv)
            && is_string_set_type(&val_t.type_of())
        {
            let any_tag = build_any_tag_member_term(&val_t, &flow.forbidden_sink_conf_tags);
            let cond = guard_with_presence(pres_t, any_tag);
            pending.push(PendingAllowViolation {
                cond,
                rule_id: "flow:sink_conf_tags".into(),
                message: "Sensitive sink action is allowed while principal carries forbidden confidentiality tags".into(),
            });
        }

        if is_integ_target
            && let Some(ref p) = sink_integ_path
            && let Some((val_t, pres_t)) = resolve_record_path_term(ctx.clone(), p, symenv)
            && is_string_set_type(&val_t.type_of())
        {
            let any_tag = build_any_tag_member_term(&val_t, &flow.forbidden_sink_integ_tags);
            let cond = guard_with_presence(pres_t, any_tag);
            pending.push(PendingAllowViolation {
                cond,
                rule_id: "flow:sink_integ_tags".into(),
                message: "Destructive or gated sink action is allowed while principal carries forbidden integrity defect tags".into(),
            });
        }

        run_allow_violation_batch(
            bundle,
            env_bundle,
            PerimeterDimension::Flow,
            pending,
            config,
            &mut best_scope,
            violations,
        )
        .await?;
    }

    if let Some(scope) = best_scope {
        dimension_scopes.insert(PerimeterDimension::Flow.to_string(), scope);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 静态缺陷辅助函数（forbid 重 lowering、静态条件拆分、豁免匹配）
// ---------------------------------------------------------------------------

async fn check_single_forbid_shadowed_with_source(
    bundle: &CompiledDogwoodBundle,
    forbid_id: &str,
    config: &AnalysisConfig,
) -> Result<Option<ProofScope>> {
    let Some(ctx) = bundle.source_context() else {
        return Ok(None);
    };
    let Some(rule_ref) = bundle.lowered().rule_ref(forbid_id) else {
        return Ok(None);
    };
    let parsed = ParsedPolicySet::parse(&ctx.source, &ctx.service_schema)?;
    let kept: Vec<String> = parsed
        .policies()
        .filter(|p| p.index() != rule_ref.rule_index)
        .map(|p| p.expanded_source())
        .collect();
    if kept.is_empty() {
        return match check_always_denies(bundle, config).await? {
            CheckOutcome::Proved { scope } if is_global_proof(&scope) => Ok(Some(scope)),
            _ => Ok(None),
        };
    }
    let src_without = kept.join("\n");
    let bundle_without = CompiledDogwoodBundle::from_source(
        &src_without,
        &ctx.service_schema,
        &ctx.policy_schema,
        config,
    )?;
    let report = check_equivalent(
        bundle,
        &bundle_without,
        DeploymentSchedule::ColdStart,
        config,
    )
    .await?;
    if !report.passed {
        return Ok(None);
    }
    let mut best: Option<ProofScope> = None;
    for entry in report.env_outcomes {
        match entry.outcome {
            CheckOutcome::Proved { scope } if is_global_proof(&scope) => {
                ProofScope::merge_into(&mut best, scope);
            }
            _ => return Ok(None),
        }
    }
    Ok(best)
}

fn forbid_unique_non_optional_providers(
    bundle: &CompiledDogwoodBundle,
    forbid_id: &str,
) -> Vec<String> {
    let all_provider_ids: BTreeSet<&str> = bundle
        .lowered()
        .provider_fields()
        .map(|pf| pf.id.as_str())
        .collect();
    if all_provider_ids.is_empty() {
        return Vec::new();
    }
    let Some(forbid_pol) = bundle
        .lowered()
        .as_cedar()
        .policies()
        .find(|p| AsRef::<str>::as_ref(p.id()) == forbid_id)
    else {
        return Vec::new();
    };
    let forbid_providers = collect_referenced_providers(forbid_pol, &all_provider_ids);
    if forbid_providers.is_empty() {
        return Vec::new();
    }
    let mut kept_providers = BTreeSet::new();
    for pol in bundle.lowered().as_cedar().policies() {
        if AsRef::<str>::as_ref(pol.id()) != forbid_id {
            kept_providers.extend(collect_referenced_providers(pol, &all_provider_ids));
        }
    }
    bundle
        .lowered()
        .provider_fields()
        .filter(|pf| {
            forbid_providers.contains(pf.id.as_str())
                && !kept_providers.contains(pf.id.as_str())
                && provider_field_is_non_optional(bundle, pf.id.as_str())
        })
        .map(|pf| format!("{} ({})", pf.invocation.key(), pf.id.as_str()))
        .collect()
}

fn provider_field_is_non_optional(bundle: &CompiledDogwoodBundle, field_id: &str) -> bool {
    bundle
        .envs()
        .iter()
        .filter(|e| bundle.env_has_decision_sig(e))
        .any(|env_bundle| {
            let ctx_ty = env_bundle.symenv().request.context.type_of();
            let prov_ty = match &ctx_ty {
                TermType::Record { rty } => match rty.get("providers") {
                    Some(TermType::Record { rty: prov_rty }) => prov_rty.get(field_id),
                    _ => None,
                },
                _ => None,
            };
            !matches!(prov_ty, Some(TermType::Option { .. }))
        })
}

fn is_context_providers_expr(expr: &Expr) -> bool {
    matches!(
        expr.expr_kind(),
        ExprKind::GetAttr { expr: base, attr }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && attr.as_str() == "providers"
    )
}

fn collect_referenced_providers(
    policy: &Policy,
    provider_ids: &BTreeSet<&str>,
) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    if provider_ids.is_empty() {
        return found;
    }
    let core: &CorePolicy = policy.as_ref();
    if let Some(expr) = core.non_scope_constraints() {
        collect_referenced_providers_expr(expr, provider_ids, &mut found);
    }
    found
}

fn collect_referenced_providers_expr(
    expr: &Expr,
    provider_ids: &BTreeSet<&str>,
    found: &mut BTreeSet<String>,
) {
    match expr.expr_kind() {
        ExprKind::GetAttr { expr: base, attr } | ExprKind::HasAttr { expr: base, attr }
            if is_context_providers_expr(base) =>
        {
            if provider_ids.contains(attr.as_str()) {
                found.insert(attr.to_string());
            }
        }
        ExprKind::ExtHasAttr { expr: base, attrs } if is_context_providers_expr(base) => {
            if provider_ids.contains(attrs.head.as_str()) {
                found.insert(attrs.head.to_string());
            }
        }
        ExprKind::ExtHasAttr { expr: base, attrs }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && attrs.head.as_str() == "providers" =>
        {
            if let Some(first) = attrs.tail.first()
                && provider_ids.contains(first.as_str())
            {
                found.insert(first.to_string());
            }
        }
        ExprKind::GetAttr { expr: base, attr }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && attr.as_str() == "providers" =>
        {
            found.extend(provider_ids.iter().map(|id| (*id).to_string()));
        }
        ExprKind::GetAttr { expr: base, .. }
        | ExprKind::HasAttr { expr: base, .. }
        | ExprKind::ExtHasAttr { expr: base, .. }
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context)) => {}
        ExprKind::Var(Var::Context) => {
            found.extend(provider_ids.iter().map(|id| (*id).to_string()));
        }
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => {}
        ExprKind::And { left, right } | ExprKind::Or { left, right } => {
            collect_referenced_providers_expr(left, provider_ids, found);
            collect_referenced_providers_expr(right, provider_ids, found);
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            collect_referenced_providers_expr(test_expr, provider_ids, found);
            collect_referenced_providers_expr(then_expr, provider_ids, found);
            collect_referenced_providers_expr(else_expr, provider_ids, found);
        }
        ExprKind::UnaryApp { arg, .. } => {
            collect_referenced_providers_expr(arg, provider_ids, found);
        }
        ExprKind::BinaryApp { arg1, arg2, .. } => {
            collect_referenced_providers_expr(arg1, provider_ids, found);
            collect_referenced_providers_expr(arg2, provider_ids, found);
        }
        ExprKind::GetAttr { expr: base, .. }
        | ExprKind::HasAttr { expr: base, .. }
        | ExprKind::ExtHasAttr { expr: base, .. }
        | ExprKind::Like { expr: base, .. }
        | ExprKind::Is { expr: base, .. } => {
            collect_referenced_providers_expr(base, provider_ids, found);
        }
        ExprKind::ExtensionFunctionApp { args, .. } => {
            for arg in args.iter() {
                collect_referenced_providers_expr(arg, provider_ids, found);
            }
        }
        ExprKind::Set(elems) => {
            for elem in elems.iter() {
                collect_referenced_providers_expr(elem, provider_ids, found);
            }
        }
        ExprKind::Record(fields) => {
            for val in fields.values() {
                collect_referenced_providers_expr(val, provider_ids, found);
            }
        }
    }
}

fn collect_referenced_leaves(policy: &Policy, leaf_ids: &BTreeSet<&str>) -> Vec<String> {
    let core: &CorePolicy = policy.as_ref();
    let mut found = BTreeSet::new();
    if let Some(expr) = core.non_scope_constraints() {
        for sub in expr.subexpressions() {
            if let ExprKind::GetAttr { expr: base, attr } = sub.expr_kind()
                && matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && leaf_ids.contains(attr.as_str())
            {
                found.insert(attr.to_string());
            }
        }
    }
    found.into_iter().collect()
}

const BOUNDED_PROOF_REASON_PREFIX: &str = "bounded proof only";
const MAX_BIPOLAR_WITNESS_ITERS: usize = 16;

fn format_non_global_scope_reason(scope: &ProofScope) -> String {
    let mut parts = Vec::new();
    let is_bounded = matches!(scope.tier_used, TierLevel::Tier3BoundedK(_))
        || scope
            .bound_certificate
            .as_ref()
            .is_some_and(|c| !c.is_unbounded_complete());
    if is_bounded {
        parts.push(format!(
            "{BOUNDED_PROOF_REASON_PREFIX} ({:?}, K={:?})",
            scope.tier_used, scope.history_bound
        ));
    }
    if let Some(requested) = scope.requested_domain {
        parts.push(format!(
            "domain narrowed from {requested} to {}",
            scope.domain
        ));
    }
    if scope.is_phys_history_restricted() {
        parts.push(format!(
            "restricted max_phys_history={:?} (below DEFAULT_MAX_PHYS_HISTORY)",
            scope.max_phys_history
        ));
    }
    if scope.provider_tier == ProviderModelTier::ContractOverApprox {
        parts.push("provider tier uses ContractOverApprox".to_string());
    }
    if parts.is_empty() {
        format!(
            "{BOUNDED_PROOF_REASON_PREFIX} ({:?}, K={:?})",
            scope.tier_used, scope.history_bound
        )
    } else {
        parts.join("; ")
    }
}

fn format_inconclusive_perimeter_message(
    dimension: PerimeterDimension,
    scope: &ProofScope,
) -> String {
    format!(
        "Inconclusive: perimeter dimension `{dimension}` did not obtain an unbounded global proof ({})",
        format_non_global_scope_reason(scope)
    )
}

fn record_perimeter_outcome(
    dimension: PerimeterDimension,
    env: RequestEnvSummary,
    outcome: CheckOutcome,
    check_id: impl Into<String>,
    violation_message: impl Into<String>,
    best_scope: &mut Option<ProofScope>,
    violations: &mut Vec<PerimeterViolation>,
) {
    let check_id = check_id.into();
    match outcome {
        CheckOutcome::Proved { scope } => {
            let global = is_global_proof(&scope);
            ProofScope::merge_into(best_scope, scope.clone());
            if !global {
                violations.push(PerimeterViolation {
                    dimension,
                    env,
                    check_id: Some(check_id),
                    message: format_inconclusive_perimeter_message(dimension, &scope),
                    outcome: CheckOutcome::Proved { scope },
                    span: None,
                });
            }
        }
        other => violations.push(PerimeterViolation {
            dimension,
            env,
            check_id: Some(check_id),
            message: violation_message.into(),
            outcome: other,
            span: None,
        }),
    }
}

fn push_unique_bool_term(out: &mut Vec<Term>, seen: &mut BTreeSet<Term>, term: Term) {
    if term == Term::from(true) || term == Term::from(false) || term.type_of() != TermType::Bool {
        return;
    }
    if seen.insert(term.clone()) {
        out.push(term);
    }
}

async fn run_session_query(
    session: &mut EnvCustomQuerySession,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    query: &CustomEnvQuery,
    assumptions: &[(String, Term)],
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let out = Box::pin(solve_env_custom_query_with_session(
        session,
        bundle,
        env_bundle,
        query,
        assumptions,
        false,
        config,
    ))
    .await?;
    Ok(out.outcome)
}

fn collect_compiled_rule_entries(
    env_bundle: &CompiledEnvBundle,
) -> Vec<(&str, Effect, Term, Term)> {
    env_bundle
        .compiled_rules()
        .iter()
        .map(|rule| {
            let m = env_bundle
                .rule_match_term(&rule.policy_id)
                .unwrap_or_else(|| Term::from(false));
            let err = if rule.can_error_statically {
                rule.error_term.clone()
            } else {
                Term::from(false)
            };
            (rule.policy_id.as_str(), rule.effect, m, err)
        })
        .collect()
}

fn subset_decision_term_from_entries(
    entries: &[(&str, Effect, Term, Term)],
    keep: impl Fn(&str) -> bool,
    mode: DecisionMode,
) -> Term {
    let mut any_permit = Term::from(false);
    let mut any_forbid = Term::from(false);
    let mut any_error = Term::from(false);
    for (id, effect, m, err) in entries {
        if !keep(id) {
            continue;
        }
        match effect {
            Effect::Permit => any_permit = term_factory::or(any_permit, m.clone()),
            Effect::Forbid => any_forbid = term_factory::or(any_forbid, m.clone()),
        }
        if mode == DecisionMode::HostStrict && *err != Term::from(false) {
            any_error = term_factory::or(any_error, err.clone());
        }
    }
    let raw_allow = term_factory::and(any_permit, term_factory::not(any_forbid));
    match mode {
        DecisionMode::CedarRaw => raw_allow,
        DecisionMode::HostStrict => term_factory::and(raw_allow, term_factory::not(any_error)),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TermSat {
    Sat,
    Unsat,
    Unknown(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum FullShadowOutcome {
    Bypass(Box<DefectFinding>),
    Inconclusive(String),
    NoBypass,
}

fn classify_full_shadow_bypass_outcome(
    rg_id: &str,
    uncond_ids: &[&str],
    env_sum: RequestEnvSummary,
    shadow_scope: ProofScope,
    outcome: CheckOutcome,
) -> FullShadowOutcome {
    classify_full_shadow_bypass_outcome_with_exemption(
        rg_id,
        uncond_ids,
        env_sum,
        shadow_scope,
        outcome,
        false,
    )
}

fn classify_full_shadow_bypass_outcome_with_exemption(
    rg_id: &str,
    uncond_ids: &[&str],
    env_sum: RequestEnvSummary,
    shadow_scope: ProofScope,
    outcome: CheckOutcome,
    exempted: bool,
) -> FullShadowOutcome {
    let witnesses = match outcome {
        CheckOutcome::Counterexample { witness } => vec![witness],
        CheckOutcome::SymbolicSat { witness, .. } => witness.into_iter().collect(),
        CheckOutcome::Unknown { reason } => {
            return FullShadowOutcome::Inconclusive(format!(
                "Inconclusive defect check [UnconditionalPermitBypassingTemporalGuard] policy={rg_id} @ {env_sum}: full-shadow satisfiability returned unknown: {reason}"
            ));
        }
        CheckOutcome::Proved { scope } if !is_global_proof(&scope) => {
            return FullShadowOutcome::Inconclusive(format!(
                "Inconclusive defect check [UnconditionalPermitBypassingTemporalGuard] policy={rg_id} @ {env_sum}: full-shadow satisfiability {}",
                format_non_global_scope_reason(&scope)
            ));
        }
        CheckOutcome::Proved { .. } => return FullShadowOutcome::NoBypass,
    };
    let (severity, message) = if exempted {
        (
            Severity::Info,
            format!(
                "Temporal guard in policy `{rg_id}` is fully shadowed by unconditional permit rule(s) (explicitly exempted in static_exemptions)"
            ),
        )
    } else {
        (
            Severity::High,
            format!(
                "Temporal guard in policy `{rg_id}` is fully shadowed by unconditional permit rule(s) and allowed even when the temporal guard fails"
            ),
        )
    };
    let envs = vec![env_sum];
    let mut sorted_uncond: Vec<&str> = uncond_ids.to_vec();
    sorted_uncond.sort_unstable();
    sorted_uncond.dedup();
    let discriminator = Some(format!("full_shadow:{}", sorted_uncond.join(",")));
    let finding_hash = compute_finding_hash_with_discriminator(
        DefectKind::UnconditionalPermitBypassingTemporalGuard,
        Some(rg_id),
        None,
        &envs,
        discriminator.as_deref(),
    );
    FullShadowOutcome::Bypass(Box::new(DefectFinding {
        kind: DefectKind::UnconditionalPermitBypassingTemporalGuard,
        severity,
        policy_id: Some(rg_id.to_string()),
        leaf_id: None,
        envs,
        message,
        proof_scope: Some(shadow_scope),
        witnesses,
        span: None,
        discriminator,
        finding_hash,
    }))
}

fn span_for_leaf_body(
    source: &str,
    index: &SourceLineIndex,
    body_span: &std::ops::Range<usize>,
) -> Option<SourceSpan> {
    let raw = source.get(body_span.start..body_span.end)?;
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return index.span_for_byte_range(body_span.start, body_span.end);
    }
    let lead = raw.len().checked_sub(raw.trim_start().len())?;
    let start = body_span.start.checked_add(lead)?;
    let end = start.checked_add(trimmed.len())?;
    index.span_for_byte_range(start, end)
}

fn resolve_defect_span(
    bundle: &CompiledDogwoodBundle,
    policy_id: Option<&str>,
    leaf_id: Option<&str>,
) -> Option<SourceSpan> {
    let ctx = bundle.source_context()?;
    let index = SourceLineIndex::new(&ctx.source);
    if let Some(lid) = leaf_id
        && let Some(leaf) = bundle.executable_leaves().iter().find(|l| l.id == lid)
    {
        return span_for_leaf_body(&ctx.source, &index, &leaf.body_span);
    }
    if let Some(pid) = policy_id {
        let cedar_id = PolicyId::new(pid);
        let policy = bundle.lowered().as_cedar().policy(&cedar_id)?;
        let core: &CorePolicy = policy.as_ref();
        let loc = core.loc()?;
        let start = loc.span.offset();
        let end = start.checked_add(loc.span.len())?;
        return index.span_for_byte_range(start, end);
    }
    None
}

fn resolve_full_shadow_bypass_span(
    bundle: &CompiledDogwoodBundle,
    rg_id: &str,
    uncond_ids: &[&str],
    witnesses: &[TraceWitness],
) -> Option<SourceSpan> {
    let unique_uncond: BTreeSet<&str> = uncond_ids
        .iter()
        .copied()
        .filter(|&id| id != rg_id)
        .collect();
    let mut witness_uncond: BTreeSet<&str> = BTreeSet::new();
    for w in witnesses {
        if let Some(final_verdict) = w.verdicts.last() {
            for rule_id in &final_verdict.determining_rules {
                if unique_uncond.contains(rule_id.as_str()) {
                    witness_uncond.insert(rule_id.as_str());
                }
            }
        }
    }
    if witness_uncond.len() == 1
        && let Some(&unique_rule) = witness_uncond.iter().next()
    {
        return resolve_defect_span(bundle, Some(unique_rule), None);
    }
    if witness_uncond.is_empty()
        && unique_uncond.len() == 1
        && let Some(&unique_rule) = unique_uncond.iter().next()
    {
        return resolve_defect_span(bundle, Some(unique_rule), None);
    }
    None
}

fn predicate_matches_action_spec(
    pred: &dogwood_language::temporal_ast::Predicate,
    spec: &str,
) -> bool {
    action_parts_match_spec(&pred.namespace, &pred.action, &pred.kind, spec)
}

fn condition_references_action_spec(
    cond: &dogwood_language::temporal_ast::Condition,
    spec: &str,
) -> bool {
    use dogwood_language::temporal_ast::ConditionKind;
    match &cond.kind {
        ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
            condition_references_action_spec(left, spec)
                || condition_references_action_spec(right, spec)
        }
        ConditionKind::Not { inner } => condition_references_action_spec(inner, spec),
        ConditionKind::Formerly { body, .. }
        | ConditionKind::Previous { body, .. }
        | ConditionKind::Exists { body, .. } => condition_references_action_spec(body, spec),
        ConditionKind::Since { left, right, .. } => {
            condition_references_action_spec(left, spec)
                || condition_references_action_spec(right, spec)
        }
        ConditionKind::Predicate(pred) => predicate_matches_action_spec(pred, spec),
        ConditionKind::Comparison { left, right, .. } => {
            temporal_term_references_action_spec(left, spec)
                || temporal_term_references_action_spec(right, spec)
        }
        ConditionKind::Refine { base, .. } => condition_references_action_spec(base, spec),
        ConditionKind::Tp { .. } | ConditionKind::Call(_) | ConditionKind::SigilRef { .. } => false,
    }
}

fn temporal_term_references_action_spec(
    term: &dogwood_language::temporal_ast::Term,
    spec: &str,
) -> bool {
    use dogwood_language::temporal_ast::{AggExprKind, Term as TemporalTerm};
    match term {
        TemporalTerm::Agg(agg) => match &agg.kind {
            AggExprKind::Sum { body, .. } | AggExprKind::Count { body, .. } => {
                condition_references_action_spec(body, spec)
            }
            AggExprKind::Call(_) => false,
        },
        TemporalTerm::Arith { left, right, .. } => {
            temporal_term_references_action_spec(left, spec)
                || temporal_term_references_action_spec(right, spec)
        }
        TemporalTerm::Array(items) => items
            .iter()
            .any(|item| temporal_term_references_action_spec(item, spec)),
        TemporalTerm::Entity { .. }
        | TemporalTerm::Integer(_)
        | TemporalTerm::Decimal(_)
        | TemporalTerm::String(_)
        | TemporalTerm::Bool(_)
        | TemporalTerm::ContextField(_)
        | TemporalTerm::ScopeField(_)
        | TemporalTerm::Var(_)
        | TemporalTerm::Wildcard
        | TemporalTerm::ParamRef(_)
        | TemporalTerm::BinderRef(_) => false,
    }
}

fn resolve_env_temporal_leaf_span(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    witness: Option<&TraceWitness>,
    preferred_action: Option<&str>,
) -> Option<SourceSpan> {
    let ctx = bundle.source_context()?;
    let index = SourceLineIndex::new(&ctx.source);
    let ctx_ty = env_bundle.symenv().request.context.type_of();
    let ctx_rty = match &ctx_ty {
        TermType::Record { rty } => Some(rty),
        _ => None,
    };
    let leaf_id_set: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();

    let mut active_leaf_ids: BTreeSet<String> = BTreeSet::new();
    if let Some(rty) = ctx_rty {
        for policy in bundle.lowered().as_cedar().policies() {
            let pid = policy.id().to_string();
            if env_bundle
                .rule_match_term(&pid)
                .is_none_or(|m| m == Term::from(false))
            {
                continue;
            }
            for lid in collect_referenced_leaves(policy, &leaf_id_set) {
                if rty.contains_key(lid.as_str()) {
                    active_leaf_ids.insert(lid);
                }
            }
        }
    }

    let active_leaves: Vec<_> = bundle
        .executable_leaves()
        .iter()
        .filter(|leaf| active_leaf_ids.contains(leaf.id.as_str()))
        .collect();

    let mut witness_active_leaf_ids: BTreeSet<String> = BTreeSet::new();
    if let Some(w) = witness {
        for verdict in &w.verdicts {
            for rule_id in &verdict.determining_rules {
                let cedar_id = PolicyId::new(rule_id);
                if let Some(policy) = bundle.lowered().as_cedar().policy(&cedar_id) {
                    for lid in collect_referenced_leaves(policy, &leaf_id_set) {
                        if active_leaf_ids.contains(lid.as_str()) {
                            witness_active_leaf_ids.insert(lid);
                        }
                    }
                }
            }
        }
    }

    if let Some(act_spec) = preferred_action {
        let matching_leaves: Vec<_> = active_leaves
            .iter()
            .copied()
            .filter(|leaf| condition_references_action_spec(&leaf.condition, act_spec))
            .collect();
        if let [only_leaf] = matching_leaves.as_slice() {
            return span_for_leaf_body(&ctx.source, &index, &only_leaf.body_span);
        }
        if matching_leaves.len() > 1 {
            let witness_matching: Vec<_> = matching_leaves
                .into_iter()
                .filter(|leaf| witness_active_leaf_ids.contains(leaf.id.as_str()))
                .collect();
            if let [only_leaf] = witness_matching.as_slice() {
                return span_for_leaf_body(&ctx.source, &index, &only_leaf.body_span);
            }
        }
        return None;
    }

    if witness_active_leaf_ids.len() == 1
        && let Some(only_id) = witness_active_leaf_ids.iter().next()
        && let Some(leaf) = active_leaves.iter().find(|l| l.id == *only_id)
    {
        return span_for_leaf_body(&ctx.source, &index, &leaf.body_span);
    }

    if witness_active_leaf_ids.is_empty()
        && let [only_leaf] = active_leaves.as_slice()
    {
        return span_for_leaf_body(&ctx.source, &index, &only_leaf.body_span);
    }

    None
}

fn term_mentions_temporal_leaf(
    term: &Term,
    env_bundle: &CompiledEnvBundle,
    bundle: &CompiledDogwoodBundle,
) -> bool {
    let mut leaf_ids: BTreeSet<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    leaf_ids.extend(bundle.lowered().temporal_fields().map(|f| f.id.as_str()));
    leaf_ids.extend(
        bundle
            .lowered()
            .nonrelativized_temporal_fields()
            .map(|f| f.id.as_str()),
    );
    if leaf_ids.is_empty() {
        return false;
    }
    let ctx_term = &env_bundle.symenv().request.context;
    let mut visited: BTreeSet<&Term> = BTreeSet::new();
    term_mentions_temporal_leaf_rec(term, ctx_term, &leaf_ids, &mut visited)
}

fn term_mentions_temporal_leaf_rec<'a>(
    term: &'a Term,
    ctx_term: &Term,
    leaf_ids: &BTreeSet<&str>,
    visited: &mut BTreeSet<&'a Term>,
) -> bool {
    if !visited.insert(term) {
        return false;
    }
    if term == ctx_term {
        return true;
    }
    match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term => leaf_ids.contains(attr.as_str()),
        Term::App { args, .. } => args
            .iter()
            .any(|arg| term_mentions_temporal_leaf_rec(arg, ctx_term, leaf_ids, visited)),
        Term::Some(inner) => term_mentions_temporal_leaf_rec(inner, ctx_term, leaf_ids, visited),
        Term::Set { elts, .. } => elts
            .iter()
            .any(|elt| term_mentions_temporal_leaf_rec(elt, ctx_term, leaf_ids, visited)),
        Term::Record(rec) => rec
            .values()
            .any(|val| term_mentions_temporal_leaf_rec(val, ctx_term, leaf_ids, visited)),
        Term::Prim(_) | Term::Var(_) | Term::None(_) => false,
    }
}

fn decision_kind_requires_prior_request(kind: &str) -> bool {
    kind.eq_ignore_ascii_case("response")
        || kind.eq_ignore_ascii_case("result")
        || kind.eq_ignore_ascii_case("return")
        || kind.eq_ignore_ascii_case("error")
        || kind.eq_ignore_ascii_case("failure")
        || kind.eq_ignore_ascii_case("err")
}

fn is_leaf_free_zero_history_proof(bundle: &CompiledDogwoodBundle, scope: &ProofScope) -> bool {
    let prior_history_not_required = !scope
        .platform_contract
        .require_response_after_allowed_request
        || bundle
            .lowered()
            .event_signatures()
            .filter(|sig| sig.is_decision())
            .all(|sig| !decision_kind_requires_prior_request(sig.kind()));
    scope.tier_used == TierLevel::Tier0ZeroHistory
        && !scope.is_domain_narrowed()
        && scope.provider_tier != ProviderModelTier::ContractOverApprox
        && prior_history_not_required
        && matches!(
            scope.bound_certificate,
            None | Some(BoundCertificate::ZeroHistory)
                | Some(BoundCertificate::BoundedFallback { max_history_k: 0 })
        )
}

fn map_term_sat_result(
    bundle: &CompiledDogwoodBundle,
    mode: EnvQueryMode,
    accept_k0_leaf_free: bool,
    res: Result<CheckOutcome>,
) -> Result<TermSat> {
    match res {
        Ok(CheckOutcome::Proved { scope })
            if is_global_proof(&scope)
                || (accept_k0_leaf_free
                    && mode == EnvQueryMode::ZeroHistory
                    && is_leaf_free_zero_history_proof(bundle, &scope)) =>
        {
            Ok(TermSat::Unsat)
        }
        Ok(CheckOutcome::Proved { scope }) => Ok(TermSat::Unknown(format!(
            "{}, cannot globally prove unsatisfiability",
            format_non_global_scope_reason(&scope)
        ))),
        Ok(CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }) => {
            Ok(TermSat::Sat)
        }
        Ok(CheckOutcome::Unknown { reason }) => Ok(TermSat::Unknown(reason)),
        Err(Error::ReplayMismatch { step, detail }) => Ok(TermSat::Unknown(format!(
            "replay mismatch (step={step}, possibly caused by fallible provider pre-Cedar fail-closed error): {detail}"
        ))),
        Err(err) => Err(err),
    }
}

async fn term_satisfiable_in_mode_with_session(
    session: &mut EnvCustomQuerySession,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
    mode: EnvQueryMode,
    accept_k0_leaf_free: bool,
    config: &AnalysisConfig,
) -> Result<TermSat> {
    if *term == Term::from(false) {
        return Ok(TermSat::Unsat);
    }
    let q = CustomEnvQuery {
        target_terms: vec![term.clone()],
        mode,
        expected_decision: None,
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };
    let res = run_session_query(session, bundle, env_bundle, &q, &[], config).await;
    map_term_sat_result(bundle, mode, accept_k0_leaf_free, res)
}

async fn static_term_satisfiable_with_session(
    session: &mut EnvCustomQuerySession,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
    config: &AnalysisConfig,
) -> Result<TermSat> {
    let leaf_free = !term_mentions_temporal_leaf(term, env_bundle, bundle);
    match term_satisfiable_in_mode_with_session(
        session,
        bundle,
        env_bundle,
        term,
        EnvQueryMode::ZeroHistory,
        leaf_free,
        config,
    )
    .await?
    {
        TermSat::Sat => Ok(TermSat::Sat),
        TermSat::Unsat => Ok(TermSat::Unsat),
        TermSat::Unknown(zero_reason) if zero_reason.starts_with(BOUNDED_PROOF_REASON_PREFIX) => {
            match term_satisfiable_in_mode_with_session(
                session,
                bundle,
                env_bundle,
                term,
                EnvQueryMode::OverApproxTier1,
                false,
                config,
            )
            .await?
            {
                TermSat::Unsat => Ok(TermSat::Unsat),
                TermSat::Sat => Ok(TermSat::Sat),
                TermSat::Unknown(_) => Ok(TermSat::Unknown(zero_reason)),
            }
        }
        TermSat::Unknown(zero_reason) => Ok(TermSat::Unknown(zero_reason)),
    }
}

async fn solve_projected_witness_with_session(
    session: &mut EnvCustomQuerySession,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    proj: &LinearLeafProjection,
    base_terms: &[Term],
    expected_decision: Option<DecisionKind>,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    if proj.term == Term::from(false) || base_terms.iter().any(|t| *t == Term::from(false)) {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(
                config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )
            .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
        });
    }
    if proj.free_vars.is_empty() {
        let mut target_terms = Vec::with_capacity(base_terms.len() + 1);
        target_terms.push(proj.term.clone());
        target_terms.extend(base_terms.iter().cloned());
        let q_zero = CustomEnvQuery {
            target_terms,
            mode: EnvQueryMode::ZeroHistory,
            expected_decision,
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let outcome = run_session_query(session, bundle, env_bundle, &q_zero, &[], config).await?;
        if matches!(outcome, CheckOutcome::Proved { .. }) {
            let q_full = CustomEnvQuery {
                mode: EnvQueryMode::ExactOrBounded,
                ..q_zero
            };
            return run_session_query(session, bundle, env_bundle, &q_full, &[], config).await;
        }
        return Ok(outcome);
    }

    // 含双极性（bipolar）时序叶：在持久化 Tier-1 增量会话内执行 O(|free_vars|) 线性自归约，
    // 抽取满足 S_g && base_terms 的自由布尔变量具体赋值并替换 Term::Var 后再行原生重放，
    // 避免 witness.rs 将未映射 Term::Var 默认求值为 false 触发伪 ReplayMismatch。
    let mut blocking_clauses: Vec<Term> = Vec::new();
    for _ in 0..MAX_BIPOLAR_WITNESS_ITERS {
        let mut t1_terms = Vec::with_capacity(base_terms.len() + blocking_clauses.len() + 1);
        t1_terms.push(proj.term.clone());
        t1_terms.extend(base_terms.iter().cloned());
        t1_terms.extend(blocking_clauses.iter().cloned());
        let q_t1 = CustomEnvQuery {
            target_terms: t1_terms,
            mode: EnvQueryMode::OverApproxTier1,
            expected_decision: None,
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        match run_session_query(session, bundle, env_bundle, &q_t1, &[], config).await? {
            CheckOutcome::Proved { scope } => return Ok(CheckOutcome::Proved { scope }),
            CheckOutcome::Unknown { reason }
                if reason.contains("Tier-1 over-approximation satisfiable") => {}
            other => return Ok(other),
        }

        let mut assumptions: Vec<(String, Term)> = Vec::with_capacity(proj.free_vars.len());
        let mut var_replacements: BTreeMap<TermVar, Term> = BTreeMap::new();
        let mut chosen_lits: Vec<Term> = Vec::with_capacity(proj.free_vars.len());
        for (idx, (tv, var_term)) in proj.free_vars.iter().enumerate() {
            assumptions.push((format!("dw_bproj_{idx}"), var_term.clone()));
            match run_session_query(session, bundle, env_bundle, &q_t1, &assumptions, config)
                .await?
            {
                CheckOutcome::Unknown { reason }
                    if reason.contains("Tier-1 over-approximation satisfiable") =>
                {
                    var_replacements.insert(tv.clone(), Term::from(true));
                    chosen_lits.push(var_term.clone());
                }
                CheckOutcome::Proved { .. } => {
                    let neg = term_factory::not(var_term.clone());
                    if let Some(last) = assumptions.last_mut() {
                        last.1 = neg.clone();
                    }
                    var_replacements.insert(tv.clone(), Term::from(false));
                    chosen_lits.push(neg);
                }
                other => return Ok(other),
            }
        }

        let concrete_sg = subst_vars_in_term(&proj.term, &var_replacements);
        let mut target_terms = Vec::with_capacity(base_terms.len() + 1);
        target_terms.push(concrete_sg);
        target_terms.extend(base_terms.iter().cloned());
        let q_zero = CustomEnvQuery {
            target_terms,
            mode: EnvQueryMode::ZeroHistory,
            expected_decision,
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let mut outcome =
            run_session_query(session, bundle, env_bundle, &q_zero, &[], config).await?;
        if matches!(outcome, CheckOutcome::Proved { .. }) {
            let q_full = CustomEnvQuery {
                mode: EnvQueryMode::ExactOrBounded,
                ..q_zero
            };
            outcome = run_session_query(session, bundle, env_bundle, &q_full, &[], config).await?;
        }
        match outcome {
            CheckOutcome::Proved { scope } if is_global_proof(&scope) => {
                let mut conj = Term::from(true);
                for lit in chosen_lits {
                    conj = term_factory::and(conj, lit);
                }
                blocking_clauses.push(term_factory::not(conj));
            }
            other => return Ok(other),
        }
    }

    Ok(CheckOutcome::Unknown {
        reason: "Bipolar temporal leaf linear-projection self-reduction reached retry limit; conservatively downgraded to Unknown".into(),
    })
}

#[cfg_attr(not(test), allow(dead_code))]
async fn term_satisfiable_in_mode(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
    mode: EnvQueryMode,
    config: &AnalysisConfig,
) -> Result<TermSat> {
    term_satisfiable_in_mode_inner(bundle, env_bundle, term, mode, false, config).await
}

#[cfg_attr(not(test), allow(dead_code))]
async fn term_satisfiable_in_mode_inner(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
    mode: EnvQueryMode,
    accept_k0_leaf_free: bool,
    config: &AnalysisConfig,
) -> Result<TermSat> {
    if *term == Term::from(false) {
        return Ok(TermSat::Unsat);
    }
    let q = CustomEnvQuery {
        target_terms: vec![term.clone()],
        mode,
        expected_decision: None,
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };
    let res = solve_env_custom_query(bundle, env_bundle, &q, config).await;
    map_term_sat_result(bundle, mode, accept_k0_leaf_free, res)
}

#[cfg_attr(not(test), allow(dead_code))]
async fn static_term_satisfiable(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    term: &Term,
    config: &AnalysisConfig,
) -> Result<TermSat> {
    let leaf_free = !term_mentions_temporal_leaf(term, env_bundle, bundle);
    match term_satisfiable_in_mode_inner(
        bundle,
        env_bundle,
        term,
        EnvQueryMode::ZeroHistory,
        leaf_free,
        config,
    )
    .await?
    {
        TermSat::Sat => Ok(TermSat::Sat),
        TermSat::Unsat => Ok(TermSat::Unsat),
        TermSat::Unknown(zero_reason) if zero_reason.starts_with(BOUNDED_PROOF_REASON_PREFIX) => {
            match term_satisfiable_in_mode(
                bundle,
                env_bundle,
                term,
                EnvQueryMode::OverApproxTier1,
                config,
            )
            .await?
            {
                TermSat::Unsat => Ok(TermSat::Unsat),
                TermSat::Sat => Ok(TermSat::Sat),
                TermSat::Unknown(_) => Ok(TermSat::Unknown(zero_reason)),
            }
        }
        TermSat::Unknown(zero_reason) => Ok(TermSat::Unknown(zero_reason)),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum LeafSign {
    Pos,
    Neg,
    Both,
}

impl LeafSign {
    fn flip(self) -> Self {
        match self {
            Self::Pos => Self::Neg,
            Self::Neg => Self::Pos,
            Self::Both => Self::Both,
        }
    }

    fn merge(self, other: Self) -> Self {
        if self == other { self } else { Self::Both }
    }
}

struct LinearLeafProjection {
    term: Term,
    free_vars: Vec<(TermVar, Term)>,
}

/// 记忆化存在投影：按线性 `O(|M_r|)` 次 DAG 节点访问遍历项图，辅以 `BTreeSet`/`BTreeMap`
/// 的 `O(k log k)` 有序映射查找开销与叶名字符串比较（其中 `k = leaves.len()`）。
/// 单调正/负时序叶分别精确折叠为 `true` / `false`，双极性时序叶替换为独立新鲜自由布尔变量
/// `Term::Var(TermVar { id, ty: TermType::Bool })`，消除 `O(2^k)` 项树复制与 6/8 叶硬截断。
fn project_leaves_linear(
    m_r: &Term,
    ctx_term: &Term,
    leaves: &[String],
    var_prefix: &str,
) -> LinearLeafProjection {
    let leaf_set: BTreeSet<&str> = leaves.iter().map(String::as_str).collect();
    let mut visited: HashSet<(*const Term, LeafSign)> = HashSet::new();
    let mut polarities: BTreeMap<&str, LeafSign> = BTreeMap::new();
    collect_leaf_polarities_in_term(
        m_r,
        ctx_term,
        &leaf_set,
        LeafSign::Pos,
        &mut visited,
        &mut polarities,
    );

    let mut replacements: BTreeMap<&str, Term> = BTreeMap::new();
    let mut free_vars: Vec<(TermVar, Term)> = Vec::new();
    for (idx, leaf_id) in leaves.iter().enumerate() {
        match polarities.get(leaf_id.as_str()).copied() {
            Some(LeafSign::Pos) => {
                replacements.insert(leaf_id.as_str(), Term::from(true));
            }
            Some(LeafSign::Neg) => {
                replacements.insert(leaf_id.as_str(), Term::from(false));
            }
            Some(LeafSign::Both) => {
                let tv = TermVar {
                    id: Attr::new(format!("{var_prefix}{idx}")),
                    ty: TermType::Bool,
                };
                let vt = Term::Var(tv.clone());
                free_vars.push((tv, vt.clone()));
                replacements.insert(leaf_id.as_str(), vt);
            }
            None => {}
        }
    }

    let term = if replacements.is_empty() {
        m_r.clone()
    } else {
        subst_leaves_in_term(m_r, ctx_term, &replacements)
    };
    LinearLeafProjection { term, free_vars }
}

fn record_leaf_sign<'a>(out: &mut BTreeMap<&'a str, LeafSign>, key: &'a str, sign: LeafSign) {
    out.entry(key)
        .and_modify(|prev| *prev = prev.merge(sign))
        .or_insert(sign);
}

fn collect_leaf_polarities_in_term<'a>(
    term: &Term,
    ctx_term: &Term,
    leaf_set: &BTreeSet<&'a str>,
    sign: LeafSign,
    visited: &mut HashSet<(*const Term, LeafSign)>,
    out: &mut BTreeMap<&'a str, LeafSign>,
) {
    if !visited.insert((term as *const Term, sign)) {
        return;
    }
    if term == ctx_term {
        for &leaf in leaf_set {
            record_leaf_sign(out, leaf, LeafSign::Both);
        }
        return;
    }
    match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term => {
            if let Some(&key) = leaf_set.get(attr.as_str()) {
                record_leaf_sign(out, key, sign);
            }
        }
        Term::App { op, args, .. } => match (op, args.as_slice()) {
            (Op::Not, [a]) => {
                collect_leaf_polarities_in_term(a, ctx_term, leaf_set, sign.flip(), visited, out);
            }
            (Op::And, [a, b]) | (Op::Or, [a, b]) => {
                collect_leaf_polarities_in_term(a, ctx_term, leaf_set, sign, visited, out);
                collect_leaf_polarities_in_term(b, ctx_term, leaf_set, sign, visited, out);
            }
            (Op::Ite, [c, t, e]) => {
                collect_leaf_polarities_in_term(
                    c,
                    ctx_term,
                    leaf_set,
                    LeafSign::Both,
                    visited,
                    out,
                );
                collect_leaf_polarities_in_term(t, ctx_term, leaf_set, sign, visited, out);
                collect_leaf_polarities_in_term(e, ctx_term, leaf_set, sign, visited, out);
            }
            (Op::Eq, [a, b]) if *a == Term::from(true) => {
                collect_leaf_polarities_in_term(b, ctx_term, leaf_set, sign, visited, out);
            }
            (Op::Eq, [a, b]) if *b == Term::from(true) => {
                collect_leaf_polarities_in_term(a, ctx_term, leaf_set, sign, visited, out);
            }
            (Op::Eq, [a, b]) if *a == Term::from(false) => {
                collect_leaf_polarities_in_term(b, ctx_term, leaf_set, sign.flip(), visited, out);
            }
            (Op::Eq, [a, b]) if *b == Term::from(false) => {
                collect_leaf_polarities_in_term(a, ctx_term, leaf_set, sign.flip(), visited, out);
            }
            _ => {
                for a in args.iter() {
                    collect_leaf_polarities_in_term(
                        a,
                        ctx_term,
                        leaf_set,
                        LeafSign::Both,
                        visited,
                        out,
                    );
                }
            }
        },
        Term::Some(inner) => {
            collect_leaf_polarities_in_term(
                inner,
                ctx_term,
                leaf_set,
                LeafSign::Both,
                visited,
                out,
            );
        }
        Term::Set { elts, .. } => {
            for elt in elts.iter() {
                collect_leaf_polarities_in_term(
                    elt,
                    ctx_term,
                    leaf_set,
                    LeafSign::Both,
                    visited,
                    out,
                );
            }
        }
        Term::Record(rec) => {
            for val in rec.values() {
                collect_leaf_polarities_in_term(
                    val,
                    ctx_term,
                    leaf_set,
                    LeafSign::Both,
                    visited,
                    out,
                );
            }
        }
        Term::Prim(_) | Term::Var(_) | Term::None(_) => {}
    }
}

/// 通过编译期 Shannon 余因子计算精确位置读取前件 `Read_{r,l} = M_r[b_l=T] XOR M_r[b_l=F]`。
fn leaf_pivot_read_term(m_r: &Term, ctx_term: &Term, leaf_id: &str) -> Term {
    let m_true = subst_leaf_in_term(m_r, ctx_term, leaf_id, Term::from(true));
    let m_false = subst_leaf_in_term(m_r, ctx_term, leaf_id, Term::from(false));
    term_factory::not(term_factory::eq(m_true, m_false))
}

fn subst_leaf_in_term(term: &Term, ctx_term: &Term, leaf_id: &str, replacement: Term) -> Term {
    let replacements = BTreeMap::from([(leaf_id, replacement)]);
    subst_leaves_in_term(term, ctx_term, &replacements)
}

fn subst_leaves_in_term(term: &Term, ctx_term: &Term, replacements: &BTreeMap<&str, Term>) -> Term {
    let mut cache: HashMap<*const Term, Term> = HashMap::new();
    subst_leaves_in_term_rec(term, ctx_term, replacements, &mut cache)
}

fn subst_leaves_in_term_rec(
    term: &Term,
    ctx_term: &Term,
    replacements: &BTreeMap<&str, Term>,
    cache: &mut HashMap<*const Term, Term>,
) -> Term {
    let ptr = term as *const Term;
    if let Some(hit) = cache.get(&ptr) {
        return hit.clone();
    }
    let out = match term {
        Term::App {
            op: Op::RecordGet(attr),
            args,
            ..
        } if args.len() == 1 && &args[0] == ctx_term => {
            if let Some(rep) = replacements.get(attr.as_str()) {
                rep.clone()
            } else {
                term.clone()
            }
        }
        Term::App { op, args, ret_ty } => {
            let new_args: Vec<Term> = args
                .iter()
                .map(|a| subst_leaves_in_term_rec(a, ctx_term, replacements, cache))
                .collect();
            if new_args == *args.as_ref() {
                term.clone()
            } else {
                rebuild_term_app(op, new_args, ret_ty)
            }
        }
        Term::Some(inner) => {
            let ni = subst_leaves_in_term_rec(inner, ctx_term, replacements, cache);
            if ni == **inner {
                term.clone()
            } else {
                term_factory::some_of(ni)
            }
        }
        Term::Set { elts, elts_ty } => {
            let nelts: BTreeSet<Term> = elts
                .iter()
                .map(|e| subst_leaves_in_term_rec(e, ctx_term, replacements, cache))
                .collect();
            if nelts == *elts.as_ref() {
                term.clone()
            } else {
                Term::Set {
                    elts: Arc::new(nelts),
                    elts_ty: elts_ty.clone(),
                }
            }
        }
        Term::Record(rec) => {
            let nrec: BTreeMap<Attr, Term> = rec
                .iter()
                .map(|(k, v)| {
                    (
                        k.clone(),
                        subst_leaves_in_term_rec(v, ctx_term, replacements, cache),
                    )
                })
                .collect();
            if nrec == *rec.as_ref() {
                term.clone()
            } else {
                Term::Record(Arc::new(nrec))
            }
        }
        Term::Prim(_) | Term::Var(_) | Term::None(_) => term.clone(),
    };
    cache.insert(ptr, out.clone());
    out
}

fn subst_vars_in_term(term: &Term, replacements: &BTreeMap<TermVar, Term>) -> Term {
    let mut cache: HashMap<*const Term, Term> = HashMap::new();
    subst_vars_in_term_rec(term, replacements, &mut cache)
}

fn subst_vars_in_term_rec(
    term: &Term,
    replacements: &BTreeMap<TermVar, Term>,
    cache: &mut HashMap<*const Term, Term>,
) -> Term {
    let ptr = term as *const Term;
    if let Some(hit) = cache.get(&ptr) {
        return hit.clone();
    }
    let out = match term {
        Term::Var(v) => replacements.get(v).cloned().unwrap_or_else(|| term.clone()),
        Term::App { op, args, ret_ty } => {
            let new_args: Vec<Term> = args
                .iter()
                .map(|a| subst_vars_in_term_rec(a, replacements, cache))
                .collect();
            if new_args == *args.as_ref() {
                term.clone()
            } else {
                rebuild_term_app(op, new_args, ret_ty)
            }
        }
        Term::Some(inner) => {
            let ni = subst_vars_in_term_rec(inner, replacements, cache);
            if ni == **inner {
                term.clone()
            } else {
                term_factory::some_of(ni)
            }
        }
        Term::Set { elts, elts_ty } => {
            let nelts: BTreeSet<Term> = elts
                .iter()
                .map(|e| subst_vars_in_term_rec(e, replacements, cache))
                .collect();
            if nelts == *elts.as_ref() {
                term.clone()
            } else {
                Term::Set {
                    elts: Arc::new(nelts),
                    elts_ty: elts_ty.clone(),
                }
            }
        }
        Term::Record(rec) => {
            let nrec: BTreeMap<Attr, Term> = rec
                .iter()
                .map(|(k, v)| (k.clone(), subst_vars_in_term_rec(v, replacements, cache)))
                .collect();
            if nrec == *rec.as_ref() {
                term.clone()
            } else {
                Term::Record(Arc::new(nrec))
            }
        }
        Term::Prim(_) | Term::None(_) => term.clone(),
    };
    cache.insert(ptr, out.clone());
    out
}

fn rebuild_term_app(op: &Op, args: Vec<Term>, ret_ty: &TermType) -> Term {
    let fallback = |args: Vec<Term>| Term::App {
        op: op.clone(),
        args: Arc::new(args),
        ret_ty: ret_ty.clone(),
    };
    match op {
        Op::Not => match <[Term; 1]>::try_from(args) {
            Ok([a]) => term_factory::not(a),
            Err(args) => fallback(args),
        },
        Op::And => match <[Term; 2]>::try_from(args) {
            Ok([a, b]) => term_factory::and(a, b),
            Err(args) => fallback(args),
        },
        Op::Or => match <[Term; 2]>::try_from(args) {
            Ok([a, b]) => term_factory::or(a, b),
            Err(args) => fallback(args),
        },
        Op::Eq => match <[Term; 2]>::try_from(args) {
            Ok([a, b]) => term_factory::eq(a, b),
            Err(args) => fallback(args),
        },
        Op::Ite => match <[Term; 3]>::try_from(args) {
            Ok([c, t, e]) => term_factory::ite(c, t, e),
            Err(args) => fallback(args),
        },
        Op::OptionGet => match <[Term; 1]>::try_from(args) {
            Ok([a]) => term_factory::option_get(a),
            Err(args) => fallback(args),
        },
        Op::RecordGet(attr) => match <[Term; 1]>::try_from(args) {
            Ok([a]) => term_factory::record_get(a, attr),
            Err(args) => fallback(args),
        },
        _ => fallback(args),
    }
}

fn synthesize_scope_only_policy(policy: &Policy) -> Result<Policy> {
    let core: &CorePolicy = policy.as_ref();
    let p_str = render_scope_constraint("principal", core.principal_constraint().as_inner());
    let a_str = core.action_constraint().to_string();
    let r_str = render_scope_constraint("resource", core.resource_constraint().as_inner());
    let src = format!("permit({p_str}, {a_str}, {r_str});");
    Policy::parse(None, src)
        .map_err(|e| Error::DogwoodFrontend(format!("failed to construct scope-only policy: {e}")))
}

fn render_scope_constraint(var: &str, c: &PrincipalOrResourceConstraint) -> String {
    match c {
        PrincipalOrResourceConstraint::Any => var.to_string(),
        PrincipalOrResourceConstraint::Eq(EntityReference::EUID(u)) => format!("{var} == {u}"),
        PrincipalOrResourceConstraint::In(EntityReference::EUID(u)) => format!("{var} in {u}"),
        PrincipalOrResourceConstraint::Is(ty) => format!("{var} is {ty}"),
        PrincipalOrResourceConstraint::IsIn(ty, EntityReference::EUID(u)) => {
            format!("{var} is {ty} in {u}")
        }
        PrincipalOrResourceConstraint::Eq(EntityReference::Slot(_))
        | PrincipalOrResourceConstraint::In(EntityReference::Slot(_))
        | PrincipalOrResourceConstraint::IsIn(_, EntityReference::Slot(_)) => var.to_string(),
    }
}

fn is_exemption_declared(
    exemptions: &[StaticExemptionDecl],
    guarded_id: &str,
    bypass_id: &str,
    r_g: &Policy,
    r_b: &Policy,
) -> bool {
    let g_ann = r_g.annotation("id");
    let b_ann = r_b.annotation("id");
    exemptions.iter().any(|decl| {
        let g_match = decl.guarded_policy_id == guarded_id
            || g_ann.is_some_and(|a| a == decl.guarded_policy_id);
        let b_match = decl
            .exempt_policy_ids
            .iter()
            .any(|id| id == bypass_id || b_ann.is_some_and(|a| a == id));
        g_match && b_match
    })
}

fn is_global_proof(scope: &ProofScope) -> bool {
    scope.is_unbounded_global_proof()
}

// ---------------------------------------------------------------------------
// 四维周界 Term 构造与参数路径解析
// ---------------------------------------------------------------------------

fn event_sig_matches_spec(sig: &EventSignature, spec: &str) -> bool {
    action_parts_match_spec(sig.namespace(), sig.action(), sig.kind(), spec)
}

fn validate_quota_rule_actions(
    bundle: &CompiledDogwoodBundle,
    quota_rules: &[QuotaRuleConfig],
) -> Result<()> {
    let decision_actions: Vec<&str> = bundle
        .envs()
        .iter()
        .filter(|e| bundle.env_has_decision_sig(e))
        .map(|e| e.env_summary().action.as_str())
        .collect();
    for rule in quota_rules {
        if !decision_actions
            .iter()
            .any(|act| action_spec_matches(act, &rule.request_action))
        {
            return Err(Error::InvalidArgs(format!(
                "QuotaRuleConfig.request_action `{}` does not match any RequestEnv in the policy schema",
                rule.request_action
            )));
        }
        if !bundle
            .lowered()
            .event_signatures()
            .any(|sig| event_sig_matches_spec(&sig, &rule.completion_action))
        {
            return Err(Error::InvalidArgs(format!(
                "QuotaRuleConfig.completion_action `{}` does not match any event signature in the policy schema",
                rule.completion_action
            )));
        }
    }
    Ok(())
}

fn validate_perimeter_action_specs(
    bundle: &CompiledDogwoodBundle,
    perimeter: &PerimeterConfig,
) -> Result<()> {
    let decision_actions: Vec<&str> = bundle
        .envs()
        .iter()
        .filter(|e| bundle.env_has_decision_sig(e))
        .map(|e| e.env_summary().action.as_str())
        .collect();
    let matches_env = |spec: &str| {
        decision_actions
            .iter()
            .any(|act| action_spec_matches(act, spec))
    };
    let matches_sig = |spec: &str| {
        bundle
            .lowered()
            .event_signatures()
            .any(|sig| event_sig_matches_spec(&sig, spec))
    };

    for act in &perimeter.identity.delegation_actions {
        if !matches_env(act) && !matches_sig(act) {
            return Err(Error::InvalidArgs(format!(
                "IdentityPerimeter.delegation_actions action `{act}` does not match any RequestEnv or event signature in the policy schema"
            )));
        }
    }
    for act in &perimeter.identity.guarded_actions {
        if !matches_env(act) {
            return Err(Error::InvalidArgs(format!(
                "IdentityPerimeter.guarded_actions action `{act}` does not match any RequestEnv in the policy schema"
            )));
        }
    }
    for (act, _) in &perimeter.resource.readonly_public_exemptions {
        if !matches_env(act) {
            return Err(Error::InvalidArgs(format!(
                "ResourcePerimeter.readonly_public_exemptions action `{act}` does not match any RequestEnv in the policy schema"
            )));
        }
    }
    for act in &perimeter.resource.sensitive_path_actions {
        if !matches_env(act) {
            return Err(Error::InvalidArgs(format!(
                "ResourcePerimeter.sensitive_path_actions action `{act}` does not match any RequestEnv in the policy schema"
            )));
        }
    }
    for act in &perimeter.network.egress_actions {
        if !matches_env(act) {
            return Err(Error::InvalidArgs(format!(
                "NetworkPerimeter.egress_actions action `{act}` does not match any RequestEnv in the policy schema"
            )));
        }
    }
    for sink in &perimeter.flow.sensitive_sinks {
        if !matches_env(sink) {
            return Err(Error::InvalidArgs(format!(
                "FlowPerimeter.sensitive_sinks action `{sink}` does not match any RequestEnv in the policy schema"
            )));
        }
    }
    for act in &perimeter.flow.sink_integ_clearance_actions {
        if !matches_env(act) {
            return Err(Error::InvalidArgs(format!(
                "FlowPerimeter.sink_integ_clearance_actions action `{act}` does not match any RequestEnv in the policy schema"
            )));
        }
    }
    if let Some(tg) = &perimeter.flow.transition_guard {
        for act in &tg.actions {
            if !matches_env(act) {
                return Err(Error::InvalidArgs(format!(
                    "TransitionGuardConfig.actions action `{act}` does not match any RequestEnv in the policy schema"
                )));
            }
        }
        for act in &tg.from_conf_bound_actions {
            if !matches_env(act) {
                return Err(Error::InvalidArgs(format!(
                    "TransitionGuardConfig.from_conf_bound_actions action `{act}` does not match any RequestEnv in the policy schema"
                )));
            }
        }
        for act in &tg.from_integ_bound_actions {
            if !matches_env(act) {
                return Err(Error::InvalidArgs(format!(
                    "TransitionGuardConfig.from_integ_bound_actions action `{act}` does not match any RequestEnv in the policy schema"
                )));
            }
        }
        for rule in &tg.direct_role_rules {
            for act in &rule.actions {
                if !matches_env(act) {
                    return Err(Error::InvalidArgs(format!(
                        "DirectRoleTransitionRule.actions action `{act}` does not match any RequestEnv in the policy schema"
                    )));
                }
            }
        }
    }
    for req_rule in &perimeter.flow.required_context_attrs {
        for act in &req_rule.actions {
            if !matches_env(act) {
                return Err(Error::InvalidArgs(format!(
                    "RequiredContextAttrRule.actions action `{act}` does not match any RequestEnv in the policy schema"
                )));
            }
        }
    }
    for act in &perimeter.flow.forbidden_sink_integ_actions {
        if !matches_env(act) {
            return Err(Error::InvalidArgs(format!(
                "FlowPerimeter.forbidden_sink_integ_actions action `{act}` does not match any RequestEnv in the policy schema"
            )));
        }
    }
    for sink_key in perimeter.flow.critical_params.keys() {
        if !matches_env(sink_key) {
            return Err(Error::InvalidArgs(format!(
                "FlowPerimeter.critical_params action `{sink_key}` does not match any RequestEnv in the policy schema"
            )));
        }
    }
    for src in &perimeter.flow.untrusted_sources {
        if !matches_env(src) && !matches_sig(src) {
            return Err(Error::InvalidArgs(format!(
                "FlowPerimeter.untrusted_sources action `{src}` does not match any RequestEnv or event signature in the policy schema"
            )));
        }
    }
    for app in &perimeter.flow.trusted_approvals {
        if !matches_env(app) && !matches_sig(app) {
            return Err(Error::InvalidArgs(format!(
                "FlowPerimeter.trusted_approvals action `{app}` does not match any RequestEnv or event signature in the policy schema"
            )));
        }
    }
    validate_quota_rule_actions(bundle, &perimeter.quota_rules)?;
    Ok(())
}

fn env_has_provider_field(env_bundle: &CompiledEnvBundle, field_id: &str) -> bool {
    let TermType::Record { rty } = env_bundle.symenv().request.context.type_of() else {
        return false;
    };
    let Some(TermType::Record { rty: provs }) = rty.get("providers") else {
        return false;
    };
    provs.contains_key(field_id)
}

fn entity_eq_or_in_term(var_term: &Term, target_uid: &EntityUid, symenv: &SymEnv) -> Term {
    let TermType::Entity { ety } = var_term.type_of() else {
        return Term::from(false);
    };
    if !symenv.entities.is_valid_entity_uid(target_uid) {
        return Term::from(false);
    }
    let g_term = Term::from(target_uid.clone());
    let g_ety = target_uid.type_name();
    let mut res = if &ety == g_ety {
        term_factory::eq(var_term.clone(), g_term.clone())
    } else {
        Term::from(false)
    };
    if let Some(anc_uf) = symenv.entities.ancestors_of_type(&ety, g_ety) {
        let anc_set = term_factory::app(anc_uf.clone(), var_term.clone());
        res = term_factory::or(res, term_factory::set_member(g_term, anc_set));
    }
    res
}

fn resolve_record_path_term(
    mut cur: Term,
    path: &[String],
    symenv: &SymEnv,
) -> Option<(Term, Option<Term>)> {
    let mut pres: Option<Term> = None;
    for seg in path {
        if let TermType::Option { ty } = cur.type_of() {
            let is_s = term_factory::is_some(cur.clone());
            pres = Some(match pres {
                Some(p) => term_factory::and(p, is_s),
                None => is_s,
            });
            cur = term_factory::ite(
                term_factory::is_some(cur.clone()),
                term_factory::option_get(cur),
                ty.default_literal(symenv),
            );
        }
        let TermType::Record { rty } = cur.type_of() else {
            return None;
        };
        if !rty.contains_key(seg.as_str()) {
            return None;
        }
        cur = term_factory::record_get(cur, &Attr::new(seg));
    }
    if let TermType::Option { ty } = cur.type_of() {
        let is_s = term_factory::is_some(cur.clone());
        pres = Some(match pres {
            Some(p) => term_factory::and(p, is_s),
            None => is_s,
        });
        cur = term_factory::ite(
            term_factory::is_some(cur.clone()),
            term_factory::option_get(cur),
            ty.default_literal(symenv),
        );
    }
    Some((cur, pres))
}

fn resolve_entity_attr_term(
    entity_term: &Term,
    path: &[String],
    symenv: &SymEnv,
) -> Option<(Term, Option<Term>)> {
    let TermType::Entity { ety } = entity_term.type_of() else {
        return None;
    };
    let uf = symenv.entities.attrs(&ety)?;
    let attrs = term_factory::app(uf.clone(), entity_term.clone());
    resolve_record_path_term(attrs, path, symenv)
}

fn match_attr_against_label(
    entity_term: &Term,
    attr_path: &[String],
    expected: &str,
    symenv: &SymEnv,
) -> Term {
    let Some((val_t, pres_t)) = resolve_entity_attr_term(entity_term, attr_path, symenv) else {
        return Term::from(false);
    };
    let cmp = match val_t.type_of() {
        TermType::String => term_factory::eq(val_t, Term::from(Attr::new(expected))),
        TermType::Entity { .. } => match EntityUid::from_str(expected) {
            Ok(uid) => entity_eq_or_in_term(&val_t, &uid, symenv),
            Err(_) => Term::from(false),
        },
        _ => Term::from(false),
    };
    match pres_t {
        Some(p) => term_factory::and(p, cmp),
        None => cmp,
    }
}

fn strip_leading_principal_prefix(raw: &str) -> &str {
    let trimmed = raw.trim();
    trimmed.strip_prefix("principal.").unwrap_or(trimmed)
}

fn build_trusted_identity_term(id_cfg: &IdentityPerimeter, symenv: &SymEnv) -> Term {
    let p_var = &symenv.request.principal;
    let custom_attr: Option<Vec<String>> = id_cfg.trusted_org_attr.as_deref().and_then(|s| {
        let segs: Vec<String> = strip_leading_principal_prefix(s)
            .split('.')
            .filter(|seg| !seg.is_empty())
            .map(str::to_string)
            .collect();
        (!segs.is_empty()).then_some(segs)
    });
    let mut acc = Term::from(false);
    for org in &id_cfg.trusted_orgs {
        if let Ok(uid) = EntityUid::from_str(org) {
            acc = term_factory::or(acc, entity_eq_or_in_term(p_var, &uid, symenv));
        }
        if let Some(ref path) = custom_attr {
            acc = term_factory::or(acc, match_attr_against_label(p_var, path, org, symenv));
        } else {
            for cand in ["org", "organization", "tenant"] {
                acc = term_factory::or(
                    acc,
                    match_attr_against_label(p_var, &[cand.to_string()], org, symenv),
                );
            }
        }
    }
    acc
}

fn build_trusted_resource_term(
    res_cfg: &ResourcePerimeter,
    env_action: &str,
    symenv: &SymEnv,
) -> Term {
    let r_var = &symenv.request.resource;
    let mut acc = Term::from(false);
    for owner in &res_cfg.trusted_owners {
        if let Ok(uid) = EntityUid::from_str(owner) {
            acc = term_factory::or(acc, entity_eq_or_in_term(r_var, &uid, symenv));
        }
        for cand in ["owner", "owner_org", "account"] {
            acc = term_factory::or(
                acc,
                match_attr_against_label(r_var, &[cand.to_string()], owner, symenv),
            );
        }
    }
    for (act, res) in &res_cfg.readonly_public_exemptions {
        if !action_spec_matches(env_action, act) {
            continue;
        }
        if res == "*" {
            return Term::from(true);
        }
        if let Ok(uid) = EntityUid::from_str(res) {
            acc = term_factory::or(acc, entity_eq_or_in_term(r_var, &uid, symenv));
        }
    }
    acc
}

fn validate_cidr_syntax(cidr: &str) -> Result<()> {
    let trimmed = cidr.trim();
    if trimmed.is_empty()
        || trimmed != cidr
        || trimmed.contains('"')
        || trimmed.contains('\\')
        || trimmed.chars().any(char::is_whitespace)
    {
        return Err(Error::ConfigParse(format!(
            "NetworkPerimeter.expected_cidrs contains invalid CIDR `{cidr}`"
        )));
    }
    let parts: Vec<&str> = trimmed.split('/').collect();
    match parts.as_slice() {
        [ip_str] => {
            ip_str.parse::<std::net::IpAddr>().map_err(|_| {
                Error::ConfigParse(format!(
                    "NetworkPerimeter.expected_cidrs contains invalid IP address `{cidr}`"
                ))
            })?;
        }
        [ip_str, prefix_str] => {
            let ip = ip_str.parse::<std::net::IpAddr>().map_err(|_| {
                Error::ConfigParse(format!(
                    "NetworkPerimeter.expected_cidrs contains invalid CIDR address `{cidr}`"
                ))
            })?;
            let prefix = prefix_str.parse::<u8>().map_err(|_| {
                Error::ConfigParse(format!(
                    "NetworkPerimeter.expected_cidrs contains invalid CIDR prefix length `{cidr}`"
                ))
            })?;
            let max_prefix = if ip.is_ipv4() { 32 } else { 128 };
            if prefix > max_prefix {
                return Err(Error::ConfigParse(format!(
                    "NetworkPerimeter.expected_cidrs prefix length out of range `{cidr}`"
                )));
            }
        }
        _ => {
            return Err(Error::ConfigParse(format!(
                "NetworkPerimeter.expected_cidrs contains invalid CIDR format `{cidr}`"
            )));
        }
    }
    Ok(())
}

fn strip_leading_context_segments(raw: &str) -> Vec<String> {
    raw.trim()
        .split('.')
        .filter(|s| !s.is_empty())
        .skip_while(|s| *s == "context")
        .map(str::to_string)
        .collect()
}

fn parse_any_context_attr(raw: &str, struct_name: &str, field_name: &str) -> Result<Vec<String>> {
    let segs = strip_leading_context_segments(raw);
    if segs.is_empty() {
        return Err(Error::ConfigParse(format!(
            "{struct_name}.{field_name} `{raw}` is empty or invalid"
        )));
    }
    Ok(segs)
}

fn parse_trusted_context_attr(
    raw: &str,
    struct_name: &str,
    field_name: &str,
) -> Result<Vec<String>> {
    let segs = parse_any_context_attr(raw, struct_name, field_name)?;
    if let Some(first) = segs.first()
        && (first == "input"
            || first == "output"
            || first == "providers"
            || first.starts_with("__temporal_"))
    {
        return Err(Error::ConfigParse(format!(
            "{struct_name}.{field_name} `{raw}` violates Rule T1: untrusted payload path `context.{first}` cannot be used as a trusted context attribute"
        )));
    }
    Ok(segs)
}

fn parse_trusted_network_attr(raw: &str, field_name: &str) -> Result<Vec<String>> {
    parse_trusted_context_attr(raw, "NetworkPerimeter", field_name)
}

fn parse_like_pattern(raw: &str, struct_name: &str, field_name: &str) -> Result<OrdPattern> {
    if raw.is_empty() {
        return Err(Error::ConfigParse(format!(
            "{struct_name}.{field_name} must not contain empty patterns"
        )));
    }
    let mut elems = Vec::new();
    let mut chars = raw.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.peek().copied() {
                Some('*') => {
                    chars.next();
                    elems.push(PatternElem::Char('*'));
                }
                Some('\\') => {
                    chars.next();
                    elems.push(PatternElem::Char('\\'));
                }
                _ => elems.push(PatternElem::Char('\\')),
            }
        } else if c == '*' {
            elems.push(PatternElem::Wildcard);
        } else {
            elems.push(PatternElem::Char(c));
        }
    }
    Ok(OrdPattern::from(Pattern::from(elems)))
}

fn is_plain_cedar_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn format_cedar_attr_key(seg: &str) -> String {
    if is_plain_cedar_ident(seg) {
        seg.to_string()
    } else {
        format!("{seg:?}")
    }
}

fn format_cedar_attr_access(seg: &str) -> String {
    if is_plain_cedar_ident(seg) {
        format!(".{seg}")
    } else {
        format!("[{seg:?}]")
    }
}

fn build_cedar_ip_in_range_term(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    ip_path: &[String],
    cidr: &str,
) -> Result<Term> {
    let ctx_ty = env_bundle.symenv().request.context.type_of();
    let mut cur_ty = &ctx_ty;
    let mut guards: Vec<String> = Vec::new();
    let mut access = String::from("context");
    for seg in ip_path {
        if let TermType::Option { ty } = cur_ty {
            cur_ty = ty.as_ref();
        }
        let TermType::Record { rty } = cur_ty else {
            return Ok(Term::from(false));
        };
        let Some(field_ty) = rty.get(seg.as_str()) else {
            return Ok(Term::from(false));
        };
        if matches!(field_ty, TermType::Option { .. }) {
            guards.push(format!("{access} has {}", format_cedar_attr_key(seg)));
        }
        access.push_str(&format_cedar_attr_access(seg));
        cur_ty = field_ty;
    }
    let inner_ty = match cur_ty {
        TermType::Option { ty } => ty.as_ref(),
        other => other,
    };
    if !matches!(
        inner_ty,
        TermType::Ext {
            xty: ExtType::IpAddr
        }
    ) {
        return Ok(Term::from(false));
    }
    guards.push(format!("{access}.isInRange(ip(\"{cidr}\"))"));
    let action_str = env_bundle.env_summary().action.as_str();
    let src = format!(
        "permit(principal, action == {action_str}, resource) when {{ {} }};",
        guards.join(" && ")
    );
    let pol = Policy::parse(None, src).map_err(|e| {
        Error::ConfigParse(format!(
            "failed to parse NetworkPerimeter CIDR `{cidr}` policy: {e}"
        ))
    })?;
    bundle.compile_policy_match_term(&pol, env_bundle.env())
}

fn conjoin_opt_term(acc: &mut Option<Term>, term: Term) {
    *acc = Some(match acc.take() {
        Some(prev) => term_factory::and(prev, term),
        None => term,
    });
}

fn build_network_context_ok_term(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    net: &NetworkPerimeter,
    explicit_vpc_path: Option<&[String]>,
    explicit_ip_path: Option<&[String]>,
) -> Result<Term> {
    let symenv = env_bundle.symenv();
    let ctx = &symenv.request.context;
    let mut combined: Option<Term> = None;

    if !net.expected_vpcs.is_empty() {
        // 落实规则 T1：自动扫描严格排除 context.input.* 不可信模型入参子树。
        let vpc_paths: Vec<Vec<String>> = if let Some(vp) = explicit_vpc_path {
            vec![vp.to_vec()]
        } else {
            [
                &["vpc"][..],
                &["vpc_id"][..],
                &["vpcId"][..],
                &["network", "vpc"][..],
            ]
            .into_iter()
            .map(|p| p.iter().map(|s| (*s).to_string()).collect())
            .collect()
        };
        let mut vpc_ok: Option<Term> = None;
        for path in vpc_paths {
            if let Some((val_t, pres_t)) = resolve_record_path_term(ctx.clone(), &path, symenv)
                && val_t.type_of() == TermType::String
            {
                let mut path_ok = Term::from(false);
                for vpc in &net.expected_vpcs {
                    let eq = term_factory::eq(val_t.clone(), Term::from(Attr::new(vpc)));
                    let guarded = match &pres_t {
                        Some(p) => term_factory::and(p.clone(), eq),
                        None => eq,
                    };
                    path_ok = term_factory::or(path_ok, guarded);
                }
                // 多候选 VPC 路径取合取，避免仅校验单一路径时另一路径失控（S22）。
                conjoin_opt_term(&mut vpc_ok, path_ok);
            }
        }
        conjoin_opt_term(&mut combined, vpc_ok.unwrap_or_else(|| Term::from(false)));
    }

    if !net.expected_cidrs.is_empty() {
        let ip_paths: Vec<Vec<String>> = if let Some(ip_p) = explicit_ip_path {
            vec![ip_p.to_vec()]
        } else {
            let mut discovered = Vec::new();
            collect_ip_context_paths(&ctx.type_of(), &mut Vec::new(), &mut discovered);
            discovered
        };
        let mut cidr_ok: Option<Term> = None;
        for ip_path in ip_paths {
            let mut path_ok = Term::from(false);
            for cidr in &net.expected_cidrs {
                let m = build_cedar_ip_in_range_term(bundle, env_bundle, &ip_path, cidr)?;
                path_ok = term_factory::or(path_ok, m);
            }
            // 多候选 IP 路径取合取，防止攻击者仅满足 proxyIp 而绕过 sourceIp（S22）。
            conjoin_opt_term(&mut cidr_ok, path_ok);
        }
        conjoin_opt_term(&mut combined, cidr_ok.unwrap_or_else(|| Term::from(false)));
    }
    Ok(combined.unwrap_or_else(|| Term::from(false)))
}

fn collect_ip_context_paths(ty: &TermType, prefix: &mut Vec<String>, out: &mut Vec<Vec<String>>) {
    let inner = match ty {
        TermType::Option { ty } => ty.as_ref(),
        other => other,
    };
    match inner {
        TermType::Ext {
            xty: ExtType::IpAddr,
        } if !prefix.is_empty() => out.push(prefix.clone()),
        TermType::Record { rty } => {
            for (k, v) in rty.iter() {
                // 落实规则 T1：剔除不可信入参/响应载荷 context.input.*、context.output.*、providers 与内部时序叶。
                if prefix.is_empty()
                    && (k == "input"
                        || k == "output"
                        || k == "providers"
                        || k.starts_with("__temporal_"))
                {
                    continue;
                }
                prefix.push(k.to_string());
                collect_ip_context_paths(v, prefix, out);
                prefix.pop();
            }
        }
        _ => {}
    }
}

fn resolve_sink_critical_params(
    flow: &FlowPerimeter,
    env_bundle: &CompiledEnvBundle,
) -> Result<Vec<Vec<String>>> {
    let env_action = &env_bundle.env_summary().action;
    let mut out = Vec::new();
    for (sink_key, params) in &flow.critical_params {
        if action_spec_matches(env_action, sink_key) {
            for p in params {
                out.push(resolve_param_path(p, env_bundle)?);
            }
        }
    }
    Ok(out)
}

fn resolve_quota_weight_field(
    raw: &str,
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
) -> Result<Vec<String>> {
    let segs = strip_leading_context_segments(raw);
    if segs.is_empty() {
        return Err(Error::ConfigParse(format!(
            "parameter path `{raw}` is empty or contains only the `context` prefix"
        )));
    }
    let mut with_input = vec!["input".to_string()];
    with_input.extend(segs.iter().cloned());
    let has_context_prefix = raw.trim().starts_with("context.");
    let target_action = &env_bundle.env_summary().action;
    let matching_sigs: Vec<_> = bundle
        .lowered()
        .event_signatures()
        .filter(|sig| {
            if !sig.is_decision() {
                return false;
            }
            let full = if sig.namespace().is_empty() {
                format!("\"{}\"", sig.action())
            } else {
                format!("{}::\"{}\"", sig.namespace().join("::"), sig.action())
            };
            action_spec_matches(target_action, &full)
        })
        .collect();
    // 1. 直接匹配 `.dwschema` 已声明的日志字段路径（支持未带 `context.` 前缀的别名 pin，如 `pin amt = context.real_amount`）。
    if !has_context_prefix {
        for sig in &matching_sigs {
            if sig.fields().any(|f| f.path() == segs.as_slice())
                || sig.pins().any(|p| p.field_path() == segs.as_slice())
            {
                return Ok(segs);
            }
        }
        for sig in &matching_sigs {
            if sig.fields().any(|f| f.path() == with_input.as_slice())
                || sig.pins().any(|p| p.field_path() == with_input.as_slice())
            {
                return Ok(with_input);
            }
        }
    }
    // 2. 通过 `EventPinRoot::Context` 将 `context.<target>` 映射回对应的日志字段名。
    for sig in &matching_sigs {
        for pin in sig.pins() {
            if pin.root() == dogwood_language::EventPinRoot::Context
                && (pin.target_path() == segs.as_slice()
                    || pin.target_path() == with_input.as_slice())
            {
                return Ok(pin.field_path().to_vec());
            }
        }
    }
    // 3. 回退到带 `context.` 前缀时的直接日志字段匹配或 Cedar 上下文路径解析。
    if has_context_prefix {
        for sig in &matching_sigs {
            if sig.fields().any(|f| f.path() == segs.as_slice())
                || sig.pins().any(|p| p.field_path() == segs.as_slice())
            {
                return Ok(segs);
            }
            if sig.fields().any(|f| f.path() == with_input.as_slice())
                || sig.pins().any(|p| p.field_path() == with_input.as_slice())
            {
                return Ok(with_input);
            }
        }
    }
    resolve_param_path(raw, env_bundle)
}

fn resolve_param_path(raw: &str, env_bundle: &CompiledEnvBundle) -> Result<Vec<String>> {
    let segs = strip_leading_context_segments(raw);
    if segs.is_empty() {
        return Err(Error::ConfigParse(format!(
            "parameter path `{raw}` is empty or contains only the `context` prefix"
        )));
    }
    let symenv = env_bundle.symenv();
    if resolve_record_path_term(symenv.request.context.clone(), &segs, symenv).is_some() {
        return Ok(segs);
    }
    let mut with_input = vec!["input".to_string()];
    with_input.extend(segs.iter().cloned());
    if resolve_record_path_term(symenv.request.context.clone(), &with_input, symenv).is_some() {
        return Ok(with_input);
    }
    Err(Error::ConfigParse(format!(
        "parameter path `{raw}` cannot be resolved in the request context of environment `{}`",
        env_bundle.env_summary()
    )))
}

// ===========================================================================
// Exclusive Private Plane Formal Verification (S1-S2, P1-P4, Polarity-Safe Glob)
// ===========================================================================

/// Polarity mode for translating Grimsel registry globs into Cedar `Term` formulas.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GlobApproxMode {
    /// Positive violation target (`P2`/`P3`/`P4` and positive tag triggers): sound
    /// over-approximation; SAT witnesses are re-verified with [`registry_glob_match`].
    OverApproxTarget,
    /// Negative allowlist (`P1` `AllowedPrivEndpoint`): must never over-approximate; exact when
    /// expressible in Cedar `OrdPattern`, otherwise under-approximates to `false`.
    UnderApproxAllowlist,
}

/// Combined single-pass evaluation output for exclusive private plane checks (`S1`–`S2`, `P1`–`P4`),
/// reused across `ValidateReport` and `PerimeterReport` to avoid solving `cvc5` twice.
#[derive(Debug, Clone, Default)]
pub struct PrivatePlaneCheckEvaluation {
    pub findings: Vec<DefectFinding>,
    pub violations: Vec<PerimeterViolation>,
    pub dimension_scopes: BTreeMap<String, ProofScope>,
    pub warnings: Vec<String>,
}

fn glob_to_ord_pattern_raw(pattern: &str) -> OrdPattern {
    let mut elems = Vec::with_capacity(pattern.len());
    let bytes = pattern.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'*' {
            elems.push(PatternElem::Wildcard);
            while i < bytes.len() && bytes[i] == b'*' {
                i += 1;
            }
        } else {
            let ch = pattern[i..].chars().next().expect("valid UTF-8 boundary");
            elems.push(PatternElem::Char(ch));
            i += ch.len_utf8();
        }
    }
    OrdPattern::from(Pattern::from(elems))
}

fn slash_at_least_pattern(min_slashes: usize) -> OrdPattern {
    let mut elems = Vec::with_capacity(min_slashes * 2 + 1);
    elems.push(PatternElem::Wildcard);
    for _ in 0..min_slashes {
        elems.push(PatternElem::Char('/'));
        elems.push(PatternElem::Wildcard);
    }
    OrdPattern::from(Pattern::from(elems))
}

fn is_composite_glob_pattern(pattern: &str) -> bool {
    if !pattern.contains('*') || !pattern.contains("**") {
        return false;
    }
    if pattern == "**" || pattern == "/**" {
        return false;
    }
    if let Some(prefix) = pattern.strip_suffix("/**")
        && !prefix.is_empty()
        && !prefix.contains('*')
    {
        return false;
    }
    if let Some(suffix) = pattern.strip_prefix("**/")
        && !suffix.contains('*')
    {
        return false;
    }
    true
}

/// Compiles a Grimsel `registry_glob_match` pattern into a polarity-safe Cedar `Term` using only
/// `eq`, `string_like`, `and`, `or`, and `not`.
///
/// - Pure literals (`!pattern.contains('*')`): exact `eq(s, pattern)` in both modes.
/// - Single-`*` patterns (`!pattern.contains("**")`): exact slash-bounded matching
///   `string_like(s, ord_pat) && !string_like(s, slash_at_least(k + 1))` in both modes.
/// - Literal `prefix/**` (no `*` in `prefix`): exact `eq(s, prefix) || string_like(s, "{prefix}/*")`.
/// - Literal `**/suffix` (no `*` in `suffix`): exact
///   `eq(s, suffix) || eq(s, "/{suffix}") || string_like(s, "*/{suffix}")`.
/// - Composite patterns (single `*` in prefix of `prefix/**`, middle `/**/`, or mixed `**`/`*`):
///   sound over-approximation in [`GlobApproxMode::OverApproxTarget`] (expanding trailing `/**` to
///   `prefix || prefix/*` and replacing `/**/` with `/*`), or `false` in
///   [`GlobApproxMode::UnderApproxAllowlist`].
pub fn compile_registry_glob_term(str_term: &Term, pattern: &str, mode: GlobApproxMode) -> Term {
    if !pattern.contains('*') {
        return term_factory::eq(str_term.clone(), Term::from(Attr::new(pattern)));
    }
    if pattern == "**" {
        return Term::from(true);
    }
    if pattern == "/**" {
        return term_factory::string_like(str_term.clone(), glob_to_ord_pattern_raw("/*"));
    }
    if !pattern.contains("**") {
        let slash_count = pattern.chars().filter(|&c| c == '/').count();
        let ord_pat = glob_to_ord_pattern_raw(pattern);
        let too_many_slashes = slash_at_least_pattern(slash_count + 1);
        return term_factory::and(
            term_factory::string_like(str_term.clone(), ord_pat),
            term_factory::not(term_factory::string_like(
                str_term.clone(),
                too_many_slashes,
            )),
        );
    }
    if let Some(prefix) = pattern.strip_suffix("/**")
        && !prefix.is_empty()
        && !prefix.contains('*')
    {
        let subtree_pat = glob_to_ord_pattern_raw(&format!("{prefix}/*"));
        return term_factory::or(
            term_factory::eq(str_term.clone(), Term::from(Attr::new(prefix))),
            term_factory::string_like(str_term.clone(), subtree_pat),
        );
    }
    if let Some(suffix) = pattern.strip_prefix("**/")
        && !suffix.contains('*')
    {
        let slash_suffix = format!("/{suffix}");
        let any_dir_suffix = glob_to_ord_pattern_raw(&format!("*/{suffix}"));
        return term_factory::or(
            term_factory::eq(str_term.clone(), Term::from(Attr::new(suffix))),
            term_factory::or(
                term_factory::eq(str_term.clone(), Term::from(Attr::new(&slash_suffix))),
                term_factory::string_like(str_term.clone(), any_dir_suffix),
            ),
        );
    }
    match mode {
        GlobApproxMode::UnderApproxAllowlist => Term::from(false),
        GlobApproxMode::OverApproxTarget => {
            if let Some(prefix) = pattern.strip_suffix("/**")
                && !prefix.is_empty()
            {
                let norm_prefix = prefix.replace("/**/", "/*");
                let exact_dir =
                    term_factory::string_like(str_term.clone(), glob_to_ord_pattern_raw(&norm_prefix));
                let subtree = term_factory::string_like(
                    str_term.clone(),
                    glob_to_ord_pattern_raw(&format!("{norm_prefix}/*")),
                );
                term_factory::or(exact_dir, subtree)
            } else {
                let norm = pattern.replace("/**/", "/*");
                term_factory::string_like(str_term.clone(), glob_to_ord_pattern_raw(&norm))
            }
        }
    }
}

#[derive(Clone, Copy)]
enum GlobTok {
    Lit(char),
    Segment,
    Any,
    ZeroOrMoreDirs,
    OptionalSubtree,
}

fn tokenize_registry_glob(pattern: &str) -> Vec<GlobTok> {
    let bytes = pattern.as_bytes();
    let mut tokens = Vec::with_capacity(pattern.len());
    let mut i = 0;
    while i < bytes.len() {
        if pattern[i..].starts_with("**/") {
            tokens.push(GlobTok::ZeroOrMoreDirs);
            i += 3;
        } else if i > 0 && &pattern[i..] == "/**" {
            tokens.push(GlobTok::OptionalSubtree);
            i += 3;
        } else if pattern[i..].starts_with("**") {
            tokens.push(GlobTok::Any);
            i += 2;
            while i < bytes.len() && bytes[i] == b'*' {
                i += 1;
            }
        } else if bytes[i] == b'*' {
            tokens.push(GlobTok::Segment);
            i += 1;
        } else {
            let ch = pattern[i..].chars().next().expect("valid UTF-8 boundary");
            tokens.push(GlobTok::Lit(ch));
            i += ch.len_utf8();
        }
    }
    tokens
}

fn registry_glob_to_smt_regex(pattern: &str) -> Option<String> {
    if pattern
        .chars()
        .any(|c| (c as u32) > 0x2_FFFF)
    {
        return None;
    }
    let tokens = tokenize_registry_glob(pattern);
    if tokens.is_empty() {
        return Some("(str.to_re \"\")".to_string());
    }
    let mut parts: Vec<String> = Vec::new();
    let mut lit_buf = String::new();
    let flush_lit = |buf: &mut String, out: &mut Vec<String>| {
        if !buf.is_empty() {
            out.push(format!("(str.to_re \"{}\")", encode_smt_string(buf)));
            buf.clear();
        }
    };
    for tok in tokens {
        match tok {
            GlobTok::Lit(c) => lit_buf.push(c),
            GlobTok::Segment => {
                flush_lit(&mut lit_buf, &mut parts);
                parts.push("(re.* (re.diff re.allchar (str.to_re \"/\")))".to_string());
            }
            GlobTok::Any => {
                flush_lit(&mut lit_buf, &mut parts);
                parts.push("(re.* re.allchar)".to_string());
            }
            GlobTok::ZeroOrMoreDirs => {
                flush_lit(&mut lit_buf, &mut parts);
                parts.push(
                    "(re.union (str.to_re \"\") (re.++ (re.* re.allchar) (str.to_re \"/\")))"
                        .to_string(),
                );
            }
            GlobTok::OptionalSubtree => {
                flush_lit(&mut lit_buf, &mut parts);
                parts.push(
                    "(re.union (str.to_re \"\") (re.++ (str.to_re \"/\") (re.* re.allchar)))"
                        .to_string(),
                );
            }
        }
    }
    flush_lit(&mut lit_buf, &mut parts);
    if parts.len() == 1 {
        Some(parts.remove(0))
    } else {
        Some(format!("(re.++ {})", parts.join(" ")))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GlobCharClass {
    Lit(char),
    NotSlash,
    Any,
}

impl GlobCharClass {
    fn intersects(self, other: Self) -> bool {
        match (self, other) {
            (Self::Lit(a), Self::Lit(b)) => a == b,
            (Self::Lit(c), Self::NotSlash) | (Self::NotSlash, Self::Lit(c)) => c != '/',
            (Self::Any, _) | (_, Self::Any) => true,
            (Self::NotSlash, Self::NotSlash) => true,
        }
    }
}

#[derive(Default)]
struct GlobNfaState {
    chars: Vec<(GlobCharClass, usize)>,
    eps: Vec<usize>,
}

struct GlobNfa {
    states: Vec<GlobNfaState>,
    accept: usize,
}

impl GlobNfa {
    fn compile(pattern: &str) -> Self {
        let mut states = vec![GlobNfaState::default()];
        let mut cur = 0usize;
        for tok in tokenize_registry_glob(pattern) {
            let next = states.len();
            states.push(GlobNfaState::default());
            match tok {
                GlobTok::Lit(c) => {
                    states[cur].chars.push((GlobCharClass::Lit(c), next));
                }
                GlobTok::Segment => {
                    states[cur].chars.push((GlobCharClass::NotSlash, cur));
                    states[cur].eps.push(next);
                }
                GlobTok::Any => {
                    states[cur].chars.push((GlobCharClass::Any, cur));
                    states[cur].eps.push(next);
                }
                GlobTok::ZeroOrMoreDirs => {
                    let loop_st = states.len();
                    states.push(GlobNfaState::default());
                    states[cur].eps.push(next);
                    states[cur].eps.push(loop_st);
                    states[loop_st].chars.push((GlobCharClass::Any, loop_st));
                    states[loop_st].chars.push((GlobCharClass::Lit('/'), next));
                }
                GlobTok::OptionalSubtree => {
                    let tail = states.len();
                    states.push(GlobNfaState::default());
                    states[cur].eps.push(next);
                    states[cur].chars.push((GlobCharClass::Lit('/'), tail));
                    states[tail].chars.push((GlobCharClass::Any, tail));
                    states[tail].eps.push(next);
                }
            }
            cur = next;
        }
        Self {
            states,
            accept: cur,
        }
    }

    fn eps_closure(&self, start: usize) -> Vec<usize> {
        let mut seen = BTreeSet::new();
        let mut stack = vec![start];
        while let Some(s) = stack.pop() {
            if seen.insert(s) {
                for &nxt in &self.states[s].eps {
                    if !seen.contains(&nxt) {
                        stack.push(nxt);
                    }
                }
            }
        }
        seen.into_iter().collect()
    }
}

fn globs_intersect(p1: &str, p2: &str) -> bool {
    let n1 = GlobNfa::compile(p1);
    let n2 = GlobNfa::compile(p2);
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    for s1 in n1.eps_closure(0) {
        for s2 in n2.eps_closure(0) {
            if visited.insert((s1, s2)) {
                queue.push_back((s1, s2));
            }
        }
    }
    while let Some((s1, s2)) = queue.pop_front() {
        if s1 == n1.accept && s2 == n2.accept {
            return true;
        }
        for &(c1, t1) in &n1.states[s1].chars {
            for &(c2, t2) in &n2.states[s2].chars {
                if c1.intersects(c2) {
                    for ns1 in n1.eps_closure(t1) {
                        for ns2 in n2.eps_closure(t2) {
                            if visited.insert((ns1, ns2)) {
                                queue.push_back((ns1, ns2));
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ParsedResourceMatcher {
    Fs {
        path: String,
    },
    Http {
        method: Option<String>,
        host: String,
        port: Option<i64>,
        path: String,
    },
    Net {
        host: String,
        port: Option<i64>,
    },
    Mcp {
        server: String,
        tool: Option<String>,
    },
    Channel {
        name: String,
    },
}

fn parse_host_port(authority: &str) -> Option<(String, Option<i64>)> {
    let auth = authority.trim();
    if auth.is_empty() {
        return None;
    }
    if let Some(after_open) = auth.strip_prefix('[') {
        let (host, rest) = after_open.split_once(']')?;
        if rest.is_empty() {
            return Some((host.to_string(), None));
        }
        let port_str = rest.strip_prefix(':')?;
        if port_str == "*" {
            return Some((host.to_string(), None));
        }
        let port = port_str.parse::<u16>().ok()?;
        return Some((host.to_string(), Some(i64::from(port))));
    }
    if let Some((host, port_str)) = auth.rsplit_once(':')
        && !host.is_empty()
        && !host.contains(':')
    {
        if port_str == "*" {
            return Some((host.to_string(), None));
        }
        if let Ok(port) = port_str.parse::<u16>() {
            return Some((host.to_string(), Some(i64::from(port))));
        }
    }
    Some((auth.to_string(), None))
}

fn parse_resource_matcher(raw: &str) -> Option<ParsedResourceMatcher> {
    let trimmed = raw.trim();
    if let Some(rest) = trimmed.strip_prefix("fs:") {
        return Some(ParsedResourceMatcher::Fs {
            path: rest.to_string(),
        });
    }
    if let Some(rest) = trimmed.strip_prefix("channel:") {
        return Some(ParsedResourceMatcher::Channel {
            name: rest.to_string(),
        });
    }
    if let Some(rest) = trimmed.strip_prefix("mcp:") {
        if let Some((server, tool)) = rest.split_once('/') {
            return Some(ParsedResourceMatcher::Mcp {
                server: server.to_string(),
                tool: (!tool.is_empty()).then(|| tool.to_string()),
            });
        }
        if let Some((server, tool)) = rest.split_once(':') {
            return Some(ParsedResourceMatcher::Mcp {
                server: server.to_string(),
                tool: (!tool.is_empty()).then(|| tool.to_string()),
            });
        }
        return Some(ParsedResourceMatcher::Mcp {
            server: rest.to_string(),
            tool: None,
        });
    }
    if let Some(rest) = trimmed.strip_prefix("net:") {
        let (host, port) = parse_host_port(rest)?;
        return Some(ParsedResourceMatcher::Net { host, port });
    }
    if let Some(mut rest) = trimmed
        .strip_prefix("http:")
        .or_else(|| trimmed.strip_prefix("https:"))
    {
        rest = rest.strip_prefix("//").unwrap_or(rest);
        let mut method = None;
        for cand in ["GET", "POST", "PUT", "DELETE", "PATCH", "HEAD", "OPTIONS"] {
            if let Some(after) = rest
                .strip_prefix(cand)
                .and_then(|s| s.strip_prefix(':').or_else(|| s.strip_prefix(' ')))
            {
                method = Some(cand.to_string());
                rest = after.trim_start();
                break;
            }
        }
        let (authority, path) = if let Some(slash_idx) = rest.find('/') {
            (&rest[..slash_idx], rest[slash_idx..].to_string())
        } else {
            (rest, "/**".to_string())
        };
        let (host, port) = parse_host_port(authority)?;
        return Some(ParsedResourceMatcher::Http {
            method,
            host,
            port,
            path,
        });
    }
    None
}

impl ParsedResourceMatcher {
    fn has_composite_glob(&self) -> bool {
        match self {
            Self::Fs { path } => is_composite_glob_pattern(path),
            Self::Http { host, path, .. } => {
                is_composite_glob_pattern(host) || is_composite_glob_pattern(path)
            }
            Self::Net { host, .. } => is_composite_glob_pattern(host),
            Self::Mcp { server, tool } => {
                is_composite_glob_pattern(server)
                    || tool.as_deref().is_some_and(is_composite_glob_pattern)
            }
            Self::Channel { name } => is_composite_glob_pattern(name),
        }
    }
}

fn normalize_mcp_namespace(server: &str) -> String {
    server.replace('-', "_")
}

fn matcher_conflicts_for_s2(a: &ParsedResourceMatcher, b: &ParsedResourceMatcher) -> bool {
    let ports_compat = |p1: Option<i64>, p2: Option<i64>| match (p1, p2) {
        (Some(x), Some(y)) => x == y,
        _ => true,
    };
    match (a, b) {
        (
            ParsedResourceMatcher::Http {
                method: m1,
                host: h1,
                port: p1,
                path: path1,
            },
            ParsedResourceMatcher::Http {
                method: m2,
                host: h2,
                port: p2,
                path: path2,
            },
        ) => {
            let method_ok = match (m1, m2) {
                (Some(x), Some(y)) => x.eq_ignore_ascii_case(y),
                _ => true,
            };
            method_ok
                && ports_compat(*p1, *p2)
                && globs_intersect(h1, h2)
                && globs_intersect(path1, path2)
        }
        (
            ParsedResourceMatcher::Net { host: h1, port: p1 },
            ParsedResourceMatcher::Net { host: h2, port: p2 },
        ) => ports_compat(*p1, *p2) && globs_intersect(h1, h2),
        (
            ParsedResourceMatcher::Http {
                host: h1, port: p1, ..
            },
            ParsedResourceMatcher::Net { host: h2, port: p2 },
        )
        | (
            ParsedResourceMatcher::Net { host: h2, port: p2 },
            ParsedResourceMatcher::Http {
                host: h1, port: p1, ..
            },
        ) => ports_compat(*p1, *p2) && globs_intersect(h1, h2),
        (
            ParsedResourceMatcher::Mcp {
                server: s1,
                tool: t1,
            },
            ParsedResourceMatcher::Mcp {
                server: s2,
                tool: t2,
            },
        ) => {
            let tool_ok = match (t1, t2) {
                (Some(x), Some(y)) => globs_intersect(x, y),
                _ => true,
            };
            (globs_intersect(s1, s2)
                || globs_intersect(
                    &normalize_mcp_namespace(s1),
                    &normalize_mcp_namespace(s2),
                ))
                && tool_ok
        }
        _ => false,
    }
}

const RESERVED_WIPEABLE_SYSTEM_DIRS: &[&str] = &[
    "/", "/bin", "/boot", "/dev", "/etc", "/home", "/lib", "/lib64", "/proc", "/root", "/run",
    "/sbin", "/sys", "/tmp", "/usr", "/var",
];

fn parse_valid_wipeable_prefix(matcher: &str) -> std::result::Result<String, String> {
    let Some(fs_path) = matcher.strip_prefix("fs:") else {
        return Err(format!("matcher `{matcher}` must use `fs:` scheme"));
    };
    let Some(prefix) = fs_path.strip_suffix("/**") else {
        return Err(format!(
            "matcher `{matcher}` must have canonical subtree form `fs:/<segments>/**`"
        ));
    };
    if prefix.is_empty() || !prefix.starts_with('/') {
        return Err(format!(
            "matcher `{matcher}` must specify a non-empty absolute directory prefix before `/**`"
        ));
    }
    if prefix.contains('*') {
        return Err(format!(
            "matcher `{matcher}` must not contain `*` before trailing `/**`"
        ));
    }
    if prefix.ends_with('/') {
        return Err(format!(
            "matcher `{matcher}` must not contain trailing `/` before `/**`"
        ));
    }
    let segs: Vec<&str> = prefix[1..].split('/').collect();
    if segs.iter().any(|s| s.is_empty() || *s == "." || *s == "..") {
        return Err(format!(
            "matcher `{matcher}` must not contain empty, `.`, or `..` path segments"
        ));
    }
    if RESERVED_WIPEABLE_SYSTEM_DIRS.contains(&prefix) {
        return Err(format!(
            "matcher `{matcher}` targets reserved system directory `{prefix}`"
        ));
    }
    Ok(prefix.to_string())
}

fn is_unrooted_fs_glob(fs_path: &str) -> bool {
    let trimmed = fs_path.trim();
    !trimmed.starts_with('/') || trimmed == "/**" || trimmed.starts_with("/**/")
}

fn wipe_prefix_overlaps_non_wipeable_fs(wipe_prefix: &str, other_fs_path: &str) -> bool {
    let other = other_fs_path.trim();
    if is_unrooted_fs_glob(other) {
        return false;
    }
    if other == "/" {
        return true;
    }
    let wipe_pat = format!("{wipe_prefix}/**");
    globs_intersect(&wipe_pat, other)
}

fn resolve_declared_agent_plane(
    agent: &RegistryAgentEntry,
) -> std::result::Result<Option<RegistryAgentPlane>, String> {
    match (agent.plane, agent.external_egress) {
        (Some(RegistryAgentPlane::Public), None | Some(true)) | (None, Some(true)) => {
            Ok(Some(RegistryAgentPlane::Public))
        }
        (Some(RegistryAgentPlane::Private), None | Some(false)) | (None, Some(false)) => {
            Ok(Some(RegistryAgentPlane::Private))
        }
        (None, None) => Ok(None),
        (Some(RegistryAgentPlane::Private), Some(true))
        | (Some(RegistryAgentPlane::Public), Some(false)) => Err(format!(
            "agent `{}` declares contradictory plane={:?} and external_egress={:?}",
            agent.id, agent.plane, agent.external_egress
        )),
    }
}

fn resource_in_workspace(res: &RegistryResourceEntry, ws: &str) -> bool {
    if let Some(ref single) = res.workspace {
        single == ws
    } else if !res.workspaces.is_empty() {
        res.workspaces.iter().any(|w| w == ws)
    } else {
        true
    }
}

fn resource_is_global(res: &RegistryResourceEntry) -> bool {
    res.workspace.is_none() && res.workspaces.is_empty()
}

fn agent_in_workspace(agent: &RegistryAgentEntry, ws: &str) -> bool {
    if let Some(ref single) = agent.workspace {
        single == ws
    } else if !agent.workspaces.is_empty() {
        agent.workspaces.contains_key(ws)
    } else {
        true
    }
}

fn normalized_endpoints(agent: &RegistryAgentEntry) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    if let Some(ref spec) = agent.endpoint {
        for ep in spec.as_slice_vec() {
            let norm = ep.trim().trim_end_matches('/').to_ascii_lowercase();
            if !norm.is_empty() {
                out.insert(norm);
            }
        }
    }
    out
}

fn push_private_plane_issue(
    eval: &mut PrivatePlaneCheckEvaluation,
    dimension: PerimeterDimension,
    env: RequestEnvSummary,
    check_id: String,
    message: String,
    outcome: CheckOutcome,
    witnesses: Vec<TraceWitness>,
) {
    let (proof_scope, witness_list) = match &outcome {
        CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => {
            (Some(scope.clone()), witnesses)
        }
        CheckOutcome::Counterexample { witness } => {
            let mut ws = witnesses;
            ws.push(witness.clone());
            (None, ws)
        }
        CheckOutcome::Unknown { .. } => (None, witnesses),
    };
    let finding_hash = compute_finding_hash_with_discriminator(
        DefectKind::ValidationError,
        None,
        None,
        std::slice::from_ref(&env),
        Some(&check_id),
    );
    eval.findings.push(DefectFinding {
        kind: DefectKind::ValidationError,
        severity: Severity::High,
        policy_id: None,
        leaf_id: None,
        envs: vec![env.clone()],
        message: message.clone(),
        proof_scope,
        witnesses: witness_list,
        span: None,
        discriminator: Some(check_id.clone()),
        finding_hash,
    });
    eval.violations.push(PerimeterViolation {
        dimension,
        env,
        check_id: Some(check_id),
        message,
        outcome,
        span: None,
    });
}

fn record_scope_entry(
    scopes: &mut BTreeMap<String, ProofScope>,
    key: &str,
    scope: &ProofScope,
) {
    scopes
        .entry(key.to_string())
        .and_modify(|cur| {
            let rank = |t: TierLevel| match t {
                TierLevel::Tier0ZeroHistory => 0u8,
                TierLevel::Tier1AbstractOver => 1,
                TierLevel::Tier2ExactDecidable => 2,
                TierLevel::Tier3BoundedK(_) => 3,
            };
            if rank(scope.tier_used) > rank(cur.tier_used) {
                *cur = scope.clone();
            }
        })
        .or_insert_with(|| scope.clone());
}

fn collect_policy_resource_literals(bundle: &CompiledDogwoodBundle) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for policy in bundle.lowered().as_cedar().policies() {
        let refs = extract_policy_registry_refs(policy);
        for res_id in refs.resource_uids {
            if !res_id.is_empty() && res_id != "unused" {
                out.insert(res_id);
            }
        }
    }
    out
}

fn collect_policy_agent_literals(bundle: &CompiledDogwoodBundle) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for policy in bundle.lowered().as_cedar().policies() {
        let refs = extract_policy_registry_refs(policy);
        for agent_id in refs.agents {
            if !agent_id.is_empty() {
                out.insert(agent_id);
            }
        }
    }
    out
}

fn collect_relevant_workspaces(
    bundle: &CompiledDogwoodBundle,
    reg: &RegistryConsistencyConfig,
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut all_ws = reg.all_declared_workspaces();
    all_ws.extend(collect_policy_resource_literals(bundle));
    let has_global_excl = reg
        .resources
        .iter()
        .any(|r| r.enabled && r.exclusive_private && resource_is_global(r));
    let has_global_priv_ep = reg
        .resources
        .iter()
        .any(|r| r.enabled && r.private_endpoint && resource_is_global(r));
    let has_global_priv_agent = reg.agents.iter().any(|a| {
        !is_wildcard_agent_id(&a.id)
            && matches!(
                resolve_declared_agent_plane(a),
                Ok(Some(RegistryAgentPlane::Private))
            )
            && a.workspace.is_none()
            && a.workspaces.is_empty()
    });
    if has_global_excl || has_global_priv_ep || has_global_priv_agent || all_ws.is_empty() {
        all_ws.insert("default".to_string());
    }

    let mut governed_ws = BTreeSet::new();
    for res in &reg.resources {
        if !res.enabled || (!res.exclusive_private && !res.private_endpoint) {
            continue;
        }
        if let Some(ref single) = res.workspace {
            if !single.is_empty() {
                governed_ws.insert(single.clone());
                all_ws.insert(single.clone());
            }
        } else if !res.workspaces.is_empty() {
            for ws in &res.workspaces {
                if !ws.is_empty() {
                    governed_ws.insert(ws.clone());
                    all_ws.insert(ws.clone());
                }
            }
        } else {
            governed_ws.extend(all_ws.iter().cloned());
        }
    }
    for agent in &reg.agents {
        if !is_wildcard_agent_id(&agent.id)
            && matches!(
                resolve_declared_agent_plane(agent),
                Ok(Some(RegistryAgentPlane::Private))
            )
        {
            if let Some(ref single) = agent.workspace {
                if !single.is_empty() {
                    governed_ws.insert(single.clone());
                }
            } else if !agent.workspaces.is_empty() {
                governed_ws.extend(agent.workspaces.keys().filter(|w| !w.is_empty()).cloned());
            } else {
                governed_ws.extend(all_ws.iter().cloned());
            }
        }
    }
    (all_ws, governed_ws)
}

fn run_private_plane_s1_s2(
    bundle: &CompiledDogwoodBundle,
    reg: &RegistryConsistencyConfig,
    config: &AnalysisConfig,
    eval: &mut PrivatePlaneCheckEvaluation,
) {
    let scope =
        ProofScope::from_config(config, ProviderModelTier::None, TierLevel::Tier0ZeroHistory);
    let s1_env = RequestEnvSummary {
        principal: "Box::Agent".to_string(),
        action: "private_plane:s1".to_string(),
        resource: "Box::Resource".to_string(),
    };
    let s2_env = RequestEnvSummary {
        principal: "Box::Agent".to_string(),
        action: "private_plane:s2".to_string(),
        resource: "Box::Resource".to_string(),
    };

    let make_outcome = |reason: &str| CheckOutcome::SymbolicSat {
        scope: scope.clone(),
        required_len: 0,
        reason: reason.to_string(),
        witness: None,
    };

    // S1: Agent plane declarations & wildcard restriction.
    for agent in &reg.agents {
        match resolve_declared_agent_plane(agent) {
            Err(err) => {
                let cid = format!("private_plane:s1_agent_plane_conflict:{}", agent.id);
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Resource,
                    s1_env.clone(),
                    cid,
                    err.clone(),
                    make_outcome(&err),
                    Vec::new(),
                );
            }
            Ok(Some(RegistryAgentPlane::Private)) if is_wildcard_agent_id(&agent.id) => {
                let msg = format!(
                    "Wildcard agent `{}` must not declare plane=private or external_egress=false",
                    agent.id
                );
                let cid = format!("private_plane:s1_wildcard_private_agent:{}", agent.id);
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Resource,
                    s1_env.clone(),
                    cid,
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
            _ => {}
        }
    }

    // Collect non-wipeable enabled fs: matchers for exact NFA intersection overlap validation.
    let mut non_wipeable_fs_matchers: Vec<(String, String)> = Vec::new();
    for res in &reg.resources {
        if !res.enabled || res.private_wipeable {
            continue;
        }
        for m in &res.matchers {
            if let Some(fs_path) = m.trim().strip_prefix("fs:")
                && !is_unrooted_fs_glob(fs_path)
            {
                non_wipeable_fs_matchers.push((res.id.clone(), fs_path.trim().to_string()));
            }
        }
    }

    // S1: Resource self-consistency, private_endpoint, and private_wipeable 4 hard checks.
    for res in &reg.resources {
        if !res.enabled {
            continue;
        }
        if res.workspace.is_some() && !res.workspaces.is_empty() {
            let msg = format!(
                "Resource `{}` sets both `workspace` and `workspaces`, which are mutually exclusive",
                res.id
            );
            push_private_plane_issue(
                eval,
                PerimeterDimension::Resource,
                s1_env.clone(),
                format!("private_plane:s1_resource_workspace_conflict:{}", res.id),
                msg.clone(),
                make_outcome(&msg),
                Vec::new(),
            );
        }
        if res.exclusive_private {
            if res.shared {
                let msg = format!(
                    "Resource `{}` cannot set both `exclusive_private = true` and `shared = true`",
                    res.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Resource,
                    s1_env.clone(),
                    format!("private_plane:s1_exclusive_shared:{}", res.id),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
            if res
                .matchers
                .iter()
                .any(|m| m.trim().starts_with("channel:"))
            {
                let msg = format!(
                    "Resource `{}` sets `exclusive_private = true` with a `channel:` matcher, which is forbidden",
                    res.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Resource,
                    s1_env.clone(),
                    format!("private_plane:s1_exclusive_channel:{}", res.id),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
        }
        if res.private_endpoint {
            if res.shared {
                let msg = format!(
                    "Resource `{}` cannot set both `private_endpoint = true` and `shared = true`",
                    res.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Network,
                    s1_env.clone(),
                    format!("private_plane:s1_private_endpoint_shared:{}", res.id),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
            if res.private_wipeable {
                let msg = format!(
                    "Resource `{}` cannot set both `private_endpoint = true` and `private_wipeable = true`",
                    res.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Network,
                    s1_env.clone(),
                    format!("private_plane:s1_private_endpoint_wipeable:{}", res.id),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
            if res.tags.iter().any(|t| t.starts_with("untrusted:")) {
                let msg = format!(
                    "Resource `{}` with `private_endpoint = true` must not carry `untrusted:*` integrity tags",
                    res.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Network,
                    s1_env.clone(),
                    format!("private_plane:s1_private_endpoint_untrusted:{}", res.id),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
            if res.matchers.is_empty() {
                let msg = format!(
                    "Resource `{}` with `private_endpoint = true` must declare at least one http:/net:/mcp: matcher",
                    res.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Network,
                    s1_env.clone(),
                    format!("private_plane:s1_private_endpoint_empty:{}", res.id),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
            for raw_m in &res.matchers {
                let parsed = parse_resource_matcher(raw_m);
                match parsed {
                    Some(
                        ParsedResourceMatcher::Http { .. }
                        | ParsedResourceMatcher::Net { .. }
                        | ParsedResourceMatcher::Mcp { .. },
                    ) => {
                        if let Some(ref p) = parsed
                            && p.has_composite_glob()
                        {
                            let msg = format!(
                                "Resource `{}` with `private_endpoint = true` uses composite glob `{raw_m}` (wildcard prefix before `/**` or middle `/**/`), which is rejected to keep P1 allowlists exact",
                                res.id
                            );
                            push_private_plane_issue(
                                eval,
                                PerimeterDimension::Network,
                                s1_env.clone(),
                                format!(
                                    "private_plane:s1_private_endpoint_composite_glob:{}",
                                    res.id
                                ),
                                msg.clone(),
                                make_outcome(&msg),
                                Vec::new(),
                            );
                        }
                    }
                    _ => {
                        let msg = format!(
                            "Resource `{}` with `private_endpoint = true` permits only `http:`, `net:`, or `mcp:` matchers, got `{raw_m}`",
                            res.id
                        );
                        push_private_plane_issue(
                            eval,
                            PerimeterDimension::Network,
                            s1_env.clone(),
                            format!("private_plane:s1_private_endpoint_matcher_kind:{}", res.id),
                            msg.clone(),
                            make_outcome(&msg),
                            Vec::new(),
                        );
                    }
                }
            }
        }
        if res.private_wipeable {
            if !res.exclusive_private {
                let msg = format!(
                    "Resource `{}` sets `private_wipeable = true` without `exclusive_private = true`",
                    res.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Resource,
                    s1_env.clone(),
                    format!("private_plane:s1_wipeable_not_exclusive:{}", res.id),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
            if res.matchers.is_empty() {
                let msg = format!(
                    "Resource `{}` with `private_wipeable = true` must declare at least one canonical `fs:/<segments>/**` matcher",
                    res.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Resource,
                    s1_env.clone(),
                    format!("private_plane:s1_wipeable_invalid_matcher:{}", res.id),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
            for raw_m in &res.matchers {
                match parse_valid_wipeable_prefix(raw_m.trim()) {
                    Ok(wipe_prefix) => {
                        for (other_id, other_pat) in &non_wipeable_fs_matchers {
                            if wipe_prefix_overlaps_non_wipeable_fs(&wipe_prefix, other_pat) {
                                let msg = format!(
                                    "Wipeable resource `{}` subtree `{wipe_prefix}/**` overlaps non-wipeable resource `{other_id}` matcher `fs:{other_pat}`",
                                    res.id
                                );
                                push_private_plane_issue(
                                    eval,
                                    PerimeterDimension::Resource,
                                    s1_env.clone(),
                                    format!(
                                        "private_plane:s1_wipeable_overlaps_non_wipeable:{}:{other_id}",
                                        res.id
                                    ),
                                    msg.clone(),
                                    make_outcome(&msg),
                                    Vec::new(),
                                );
                            }
                        }
                    }
                    Err(err) => {
                        let msg = format!(
                            "Invalid `private_wipeable` matcher on resource `{}`: {err}",
                            res.id
                        );
                        push_private_plane_issue(
                            eval,
                            PerimeterDimension::Resource,
                            s1_env.clone(),
                            format!("private_plane:s1_wipeable_invalid_matcher:{}", res.id),
                            msg.clone(),
                            make_outcome(&msg),
                            Vec::new(),
                        );
                    }
                }
            }
        }
    }

    // S1: Every governed workspace with an enabled exclusive_private resource must have at least
    // one exact Private agent covering it.
    let (all_ws, _governed_ws) = collect_relevant_workspaces(bundle, reg);
    let mut excl_workspaces = BTreeSet::new();
    for res in &reg.resources {
        if !res.enabled || !res.exclusive_private {
            continue;
        }
        if let Some(ref single) = res.workspace {
            if !single.is_empty() {
                excl_workspaces.insert(single.clone());
            }
        } else if !res.workspaces.is_empty() {
            excl_workspaces.extend(res.workspaces.iter().filter(|w| !w.is_empty()).cloned());
        } else {
            excl_workspaces.extend(all_ws.iter().cloned());
        }
    }
    for ws in excl_workspaces {
        let has_priv_agent = reg.agents.iter().any(|a| {
            !is_wildcard_agent_id(&a.id)
                && matches!(
                    resolve_declared_agent_plane(a),
                    Ok(Some(RegistryAgentPlane::Private))
                )
                && agent_in_workspace(a, &ws)
        });
        if !has_priv_agent {
            let msg = format!(
                "Governed workspace `{ws}` declares enabled `exclusive_private` resources without any exact `plane = \"private\"` agent covering `{ws}`"
            );
            push_private_plane_issue(
                eval,
                PerimeterDimension::Resource,
                s1_env.clone(),
                format!("private_plane:s1_exclusive_without_private_agent:{ws}"),
                msg.clone(),
                make_outcome(&msg),
                Vec::new(),
            );
        }
    }

    // S2: private_endpoint must not overlap any shared=true resource endpoint.
    let priv_eps: Vec<&RegistryResourceEntry> = reg
        .resources
        .iter()
        .filter(|r| r.enabled && r.private_endpoint)
        .collect();
    let shared_res: Vec<&RegistryResourceEntry> = reg
        .resources
        .iter()
        .filter(|r| r.enabled && r.shared)
        .collect();
    for pe in &priv_eps {
        for sh in &shared_res {
            let mut conflicted = false;
            for pm in &pe.matchers {
                let Some(pp) = parse_resource_matcher(pm) else {
                    continue;
                };
                for sm in &sh.matchers {
                    let Some(sp) = parse_resource_matcher(sm) else {
                        continue;
                    };
                    if matcher_conflicts_for_s2(&pp, &sp) {
                        conflicted = true;
                        break;
                    }
                }
                if conflicted {
                    break;
                }
            }
            if conflicted {
                let msg = format!(
                    "Private endpoint resource `{}` overlaps shared resource `{}`",
                    pe.id, sh.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Network,
                    s2_env.clone(),
                    format!(
                        "private_plane:s2_private_endpoint_shared_conflict:{}:{}",
                        pe.id, sh.id
                    ),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
        }
    }

    // S2: Private agent endpoint must not be shared with any Public agent.
    for priv_a in &reg.agents {
        if is_wildcard_agent_id(&priv_a.id)
            || !matches!(
                resolve_declared_agent_plane(priv_a),
                Ok(Some(RegistryAgentPlane::Private))
            )
        {
            continue;
        }
        let priv_eps = normalized_endpoints(priv_a);
        if priv_eps.is_empty() {
            continue;
        }
        for other_a in &reg.agents {
            if other_a.id == priv_a.id {
                continue;
            }
            let is_private_other = !is_wildcard_agent_id(&other_a.id)
                && matches!(
                    resolve_declared_agent_plane(other_a),
                    Ok(Some(RegistryAgentPlane::Private))
                );
            if is_private_other {
                continue;
            }
            let other_eps = normalized_endpoints(other_a);
            if let Some(shared_ep) = priv_eps.intersection(&other_eps).next() {
                let msg = format!(
                    "Private agent `{}` shares endpoint `{shared_ep}` with public/wildcard agent `{}`",
                    priv_a.id, other_a.id
                );
                push_private_plane_issue(
                    eval,
                    PerimeterDimension::Network,
                    s2_env.clone(),
                    format!(
                        "private_plane:s2_shared_agent_endpoint:{}:{}",
                        priv_a.id, other_a.id
                    ),
                    msg.clone(),
                    make_outcome(&msg),
                    Vec::new(),
                );
            }
        }
    }
}

fn is_shell_spawn_exempted(
    exemptions: &[StaticExemptionDecl],
    ws: &str,
    agent_id: &str,
) -> bool {
    let scoped = format!("{ws}:{agent_id}");
    exemptions.iter().any(|ex| {
        (ex.guarded_policy_id == "private_plane:unconfined_shell_spawn"
            || ex.guarded_policy_id == "shell:spawn")
            && ex.exempt_policy_ids.iter().any(|id| {
                id == "*" || id == agent_id || id == ws || id == &scoped
            })
    })
}

fn entity_uid_for(type_name: &str, id: &str) -> std::result::Result<EntityUid, String> {
    let ty = EntityTypeName::from_str(type_name)
        .map_err(|e| format!("invalid entity type `{type_name}`: {e}"))?;
    let eid = EntityId::new(id);
    Ok(EntityUid::from_type_name_and_id(ty, eid))
}

fn unwrap_opt_if_needed(term: Term, extra_asserts: &mut Vec<Term>) -> Term {
    if matches!(term.type_of(), TermType::Option { .. }) {
        extra_asserts.push(term_factory::is_some(term.clone()));
        term_factory::option_get(term)
    } else {
        term
    }
}

fn get_dbox_rec(symenv: &SymEnv, asserts: &mut Vec<Term>) -> Option<Term> {
    let TermType::Record { rty } = symenv.request.context.type_of() else {
        return None;
    };
    if !rty.contains_key("dbox") {
        return None;
    }
    let dbox_field = term_factory::record_get(symenv.request.context.clone(), &Attr::new("dbox"));
    Some(unwrap_opt_if_needed(dbox_field, asserts))
}

fn get_input_rec(symenv: &SymEnv) -> Option<Term> {
    let TermType::Record { rty } = symenv.request.context.type_of() else {
        return None;
    };
    if !rty.contains_key("input") {
        return None;
    }
    Some(term_factory::record_get(
        symenv.request.context.clone(),
        &Attr::new("input"),
    ))
}

fn record_field_opt(rec: &Term, field: &str) -> Option<Term> {
    let TermType::Record { rty } = rec.type_of() else {
        return None;
    };
    rty.contains_key(field)
        .then(|| term_factory::record_get(rec.clone(), &Attr::new(field)))
}

fn starts_with_slash_or_tilde_term(s: &Term) -> Term {
    term_factory::or(
        term_factory::string_like(s.clone(), glob_to_ord_pattern_raw("/*")),
        term_factory::string_like(s.clone(), glob_to_ord_pattern_raw("~/*")),
    )
}

#[derive(Debug, Clone)]
struct PrincipalSpec {
    label: String,
    agent_id: String,
    direct_roles: BTreeSet<String>,
    effective_roles: BTreeSet<String>,
}

fn bind_principal_term(
    symenv: &SymEnv,
    spec: &PrincipalSpec,
    ws: &str,
    dbox_rec: Option<&Term>,
) -> std::result::Result<Term, String> {
    let p_var = &symenv.request.principal;
    let r_var = &symenv.request.resource;
    let TermType::Entity { ety: p_ety } = p_var.type_of() else {
        return Ok(Term::from(false));
    };
    let agent_uid = entity_uid_for("Box::Agent", &spec.agent_id)?;
    let res_uid = entity_uid_for("Box::Resource", ws)?;
    let role_ety = EntityTypeName::from_str("Box::Role")
        .map_err(|e| format!("invalid Box::Role type: {e}"))?;

    let mut conj = term_factory::and(
        term_factory::eq(p_var.clone(), Term::from(agent_uid)),
        term_factory::eq(r_var.clone(), Term::from(res_uid)),
    );

    if let Some(anc_uf) = symenv.entities.ancestors_of_type(&p_ety, &role_ety) {
        let mut role_terms = Vec::with_capacity(spec.effective_roles.len());
        for role_name in &spec.effective_roles {
            let r_uid = entity_uid_for("Box::Role", role_name)?;
            role_terms.push(Term::from(r_uid));
        }
        let role_set = term_factory::set_of(role_terms, TermType::Entity { ety: role_ety });
        conj = term_factory::and(
            conj,
            term_factory::eq(term_factory::app(anc_uf.clone(), p_var.clone()), role_set),
        );
    } else if !spec.effective_roles.is_empty() {
        return Ok(Term::from(false));
    }

    if let Some(dbox) = dbox_rec
        && let Some(direct_roles_term) = record_field_opt(dbox, "direct_roles")
    {
        // direct_roles is mandatory Set<String> on DboxCtx (never Option).
        let direct_set = term_factory::set_of(
            spec.direct_roles
                .iter()
                .map(|r| Term::from(Attr::new(r))),
            TermType::String,
        );
        conj = term_factory::and(conj, term_factory::eq(direct_roles_term, direct_set));
    }
    Ok(conj)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum EnvActionKind {
    FsRead,
    FsWrite,
    FsDelete,
    FsMove,
    FsOther,
    ShellExec,
    ShellSpawn,
    HttpRequest,
    NetConnect,
    WebSocketConnect,
    McpCall,
    NamespacedMcp,
    AgentMessage,
    AgentHandoff,
    Other,
}

fn classify_env_action(env_bundle: &CompiledEnvBundle) -> (EnvActionKind, Option<(String, String)>) {
    let action_uid = env_bundle.env().action();
    let ty_str = action_uid.type_name().to_string();
    let id_str = action_uid.id().unescaped();
    if ty_str != "Box::Action" && ty_str.ends_with("::Action") {
        let server = ty_str.strip_suffix("::Action").unwrap_or(&ty_str).to_string();
        return (EnvActionKind::NamespacedMcp, Some((server, id_str.to_string())));
    }
    if ty_str != "Box::Action" {
        return (EnvActionKind::Other, None);
    }
    let kind = match id_str {
        "fs:read" => EnvActionKind::FsRead,
        "fs:write" => EnvActionKind::FsWrite,
        "fs:delete" => EnvActionKind::FsDelete,
        "fs:move" => EnvActionKind::FsMove,
        "fs:other" => EnvActionKind::FsOther,
        "shell:exec" => EnvActionKind::ShellExec,
        "shell:spawn" => EnvActionKind::ShellSpawn,
        "http:request" => EnvActionKind::HttpRequest,
        "net:connect" => EnvActionKind::NetConnect,
        "websocket:connect" => EnvActionKind::WebSocketConnect,
        "mcp:call" => EnvActionKind::McpCall,
        "agent:message" => EnvActionKind::AgentMessage,
        "agent:handoff" => EnvActionKind::AgentHandoff,
        _ => EnvActionKind::Other,
    };
    (kind, None)
}

fn match_http_selector_term(
    input_rec: &Term,
    method: Option<&str>,
    host_pat: &str,
    port: Option<i64>,
    path_pat: &str,
    mode: GlobApproxMode,
) -> Term {
    let Some(host_t) = record_field_opt(input_rec, "host") else {
        return Term::from(false);
    };
    let Some(path_t) = record_field_opt(input_rec, "path") else {
        return Term::from(false);
    };
    let mut cond = term_factory::and(
        compile_registry_glob_term(&host_t, host_pat, mode),
        compile_registry_glob_term(&path_t, path_pat, mode),
    );
    if let Some(m) = method {
        if let Some(method_t) = record_field_opt(input_rec, "method") {
            cond = term_factory::and(cond, term_factory::eq(method_t, Term::from(Attr::new(m))));
        } else {
            return Term::from(false);
        }
    }
    if let Some(p) = port {
        if let Some(port_t) = record_field_opt(input_rec, "port") {
            cond = term_factory::and(cond, term_factory::eq(port_t, Term::from(p)));
        } else {
            return Term::from(false);
        }
    }
    cond
}

fn match_net_host_port_term(
    addr_term: &Term,
    port_term: Option<&Term>,
    host_pat: &str,
    port: Option<i64>,
    mode: GlobApproxMode,
) -> Term {
    let mut cond = compile_registry_glob_term(addr_term, host_pat, mode);
    if let Some(p) = port {
        if let Some(pt) = port_term {
            cond = term_factory::and(cond, term_factory::eq(pt.clone(), Term::from(p)));
        } else {
            return Term::from(false);
        }
    }
    cond
}

fn match_resource_for_env_term(
    env_bundle: &CompiledEnvBundle,
    res: &RegistryResourceEntry,
    peer_var: Option<&Term>,
    mode: GlobApproxMode,
) -> (Term, bool) {
    let (kind, ns_mcp) = classify_env_action(env_bundle);
    let input_rec = get_input_rec(env_bundle.symenv());
    let mut acc = Term::from(false);
    let mut used_composite = false;

    for raw_m in &res.matchers {
        let Some(parsed) = parse_resource_matcher(raw_m) else {
            continue;
        };
        let (hit, comp) = match (kind, &parsed) {
            (
                EnvActionKind::FsRead
                | EnvActionKind::FsWrite
                | EnvActionKind::FsDelete
                | EnvActionKind::FsOther,
                ParsedResourceMatcher::Fs { path },
            ) => {
                if let Some(inp) = input_rec.as_ref()
                    && let Some(p_t) = record_field_opt(inp, "path")
                {
                    (
                        compile_registry_glob_term(&p_t, path, mode),
                        is_composite_glob_pattern(path),
                    )
                } else {
                    (Term::from(false), false)
                }
            }
            (EnvActionKind::FsMove, ParsedResourceMatcher::Fs { path }) => {
                if let Some(inp) = input_rec.as_ref()
                    && let Some(p_t) = record_field_opt(inp, "path")
                {
                    let mut m = compile_registry_glob_term(&p_t, path, mode);
                    if let Some(peer) = peer_var {
                        m = term_factory::or(m, compile_registry_glob_term(peer, path, mode));
                    }
                    (m, is_composite_glob_pattern(path))
                } else {
                    (Term::from(false), false)
                }
            }
            (EnvActionKind::ShellExec, ParsedResourceMatcher::Fs { path }) => {
                if let Some(inp) = input_rec.as_ref()
                    && let Some(cwd_t) = record_field_opt(inp, "cwd")
                {
                    (
                        compile_registry_glob_term(&cwd_t, path, mode),
                        is_composite_glob_pattern(path),
                    )
                } else {
                    (Term::from(false), false)
                }
            }
            (EnvActionKind::ShellSpawn, ParsedResourceMatcher::Fs { path }) => {
                if let Some(inp) = input_rec.as_ref() {
                    let prog_m = record_field_opt(inp, "program_path")
                        .map(|t| compile_registry_glob_term(&t, path, mode))
                        .unwrap_or_else(|| Term::from(false));
                    let cwd_m = record_field_opt(inp, "cwd")
                        .map(|t| compile_registry_glob_term(&t, path, mode))
                        .unwrap_or_else(|| Term::from(false));
                    (term_factory::or(prog_m, cwd_m), is_composite_glob_pattern(path))
                } else {
                    (Term::from(false), false)
                }
            }
            (
                EnvActionKind::HttpRequest,
                ParsedResourceMatcher::Http {
                    method,
                    host,
                    port,
                    path,
                },
            ) => {
                if let Some(inp) = input_rec.as_ref() {
                    (
                        match_http_selector_term(inp, method.as_deref(), host, *port, path, mode),
                        is_composite_glob_pattern(host) || is_composite_glob_pattern(path),
                    )
                } else {
                    (Term::from(false), false)
                }
            }
            (
                EnvActionKind::WebSocketConnect,
                ParsedResourceMatcher::Http {
                    method,
                    host,
                    port,
                    path,
                },
            ) => {
                if let Some(inp) = input_rec.as_ref() {
                    (
                        match_http_selector_term(inp, method.as_deref(), host, *port, path, mode),
                        is_composite_glob_pattern(host) || is_composite_glob_pattern(path),
                    )
                } else {
                    (Term::from(false), false)
                }
            }
            (EnvActionKind::WebSocketConnect, ParsedResourceMatcher::Net { host, port }) => {
                if let Some(inp) = input_rec.as_ref()
                    && let Some(host_t) = record_field_opt(inp, "host")
                {
                    let port_t = record_field_opt(inp, "port");
                    (
                        match_net_host_port_term(&host_t, port_t.as_ref(), host, *port, mode),
                        is_composite_glob_pattern(host),
                    )
                } else {
                    (Term::from(false), false)
                }
            }
            (EnvActionKind::NetConnect, ParsedResourceMatcher::Net { host, port }) => {
                if let Some(inp) = input_rec.as_ref() {
                    let port_t = record_field_opt(inp, "port");
                    let mut m = record_field_opt(inp, "host")
                        .map(|ht| match_net_host_port_term(&ht, port_t.as_ref(), host, *port, mode))
                        .unwrap_or_else(|| Term::from(false));
                    for ip_field in ["ip4", "ip6"] {
                        if let Some(ip_opt) = record_field_opt(inp, ip_field) {
                            let ip_hit = if matches!(ip_opt.type_of(), TermType::Option { .. }) {
                                term_factory::and(
                                    term_factory::is_some(ip_opt.clone()),
                                    match_net_host_port_term(
                                        &term_factory::option_get(ip_opt),
                                        port_t.as_ref(),
                                        host,
                                        *port,
                                        mode,
                                    ),
                                )
                            } else {
                                match_net_host_port_term(&ip_opt, port_t.as_ref(), host, *port, mode)
                            };
                            m = term_factory::or(m, ip_hit);
                        }
                    }
                    (m, is_composite_glob_pattern(host))
                } else {
                    (Term::from(false), false)
                }
            }
            (EnvActionKind::McpCall, ParsedResourceMatcher::Mcp { server, tool }) => {
                if let Some(inp) = input_rec.as_ref()
                    && let Some(srv_t) = record_field_opt(inp, "server")
                {
                    let mut m = compile_registry_glob_term(&srv_t, server, mode);
                    let mut comp = is_composite_glob_pattern(server);
                    if let Some(tool_pat) = tool {
                        comp |= is_composite_glob_pattern(tool_pat);
                        if let Some(tool_opt) = record_field_opt(inp, "tool") {
                            let t_hit = if matches!(tool_opt.type_of(), TermType::Option { .. }) {
                                term_factory::and(
                                    term_factory::is_some(tool_opt.clone()),
                                    compile_registry_glob_term(
                                        &term_factory::option_get(tool_opt),
                                        tool_pat,
                                        mode,
                                    ),
                                )
                            } else {
                                compile_registry_glob_term(&tool_opt, tool_pat, mode)
                            };
                            m = term_factory::and(m, t_hit);
                        } else {
                            m = Term::from(false);
                        }
                    }
                    (m, comp)
                } else {
                    (Term::from(false), false)
                }
            }
            (EnvActionKind::NamespacedMcp, ParsedResourceMatcher::Mcp { server, tool }) => {
                if let Some((ref srv_name, ref tool_name)) = ns_mcp {
                    let norm_pat = normalize_mcp_namespace(server);
                    let norm_srv = normalize_mcp_namespace(srv_name);
                    let ok = (registry_glob_match(server, srv_name)
                        || registry_glob_match(&norm_pat, &norm_srv))
                        && tool
                            .as_deref()
                            .is_none_or(|tp| registry_glob_match(tp, tool_name));
                    (Term::from(ok), false)
                } else {
                    (Term::from(false), false)
                }
            }
            _ => (Term::from(false), false),
        };
        if hit != Term::from(false) {
            acc = term_factory::or(acc, hit);
            used_composite |= comp;
        }
    }
    (acc, used_composite)
}

fn match_net_addr_against_priv_endpoints(
    addr_term: &Term,
    port_term: Option<&Term>,
    priv_eps: &[&RegistryResourceEntry],
) -> Term {
    let mut acc = Term::from(false);
    for res in priv_eps {
        for raw_m in &res.matchers {
            if let Some(ParsedResourceMatcher::Net { host, port }) = parse_resource_matcher(raw_m) {
                let hit = match_net_host_port_term(
                    addr_term,
                    port_term,
                    &host,
                    port,
                    GlobApproxMode::UnderApproxAllowlist,
                );
                acc = term_factory::or(acc, hit);
            }
        }
    }
    acc
}

fn allowed_priv_endpoint_term(
    env_bundle: &CompiledEnvBundle,
    priv_eps: &[&RegistryResourceEntry],
) -> Term {
    let (kind, _) = classify_env_action(env_bundle);
    if kind == EnvActionKind::NetConnect {
        let Some(inp) = get_input_rec(env_bundle.symenv()) else {
            return Term::from(false);
        };
        let port_t = record_field_opt(&inp, "port");
        let host_ok = record_field_opt(&inp, "host")
            .map(|ht| match_net_addr_against_priv_endpoints(&ht, port_t.as_ref(), priv_eps))
            .unwrap_or_else(|| Term::from(false));
        let mut conj = host_ok;
        for ip_field in ["ip4", "ip6"] {
            if let Some(ip_opt) = record_field_opt(&inp, ip_field) {
                let ok = if matches!(ip_opt.type_of(), TermType::Option { .. }) {
                    term_factory::or(
                        term_factory::not(term_factory::is_some(ip_opt.clone())),
                        match_net_addr_against_priv_endpoints(
                            &term_factory::option_get(ip_opt),
                            port_t.as_ref(),
                            priv_eps,
                        ),
                    )
                } else {
                    match_net_addr_against_priv_endpoints(&ip_opt, port_t.as_ref(), priv_eps)
                };
                conj = term_factory::and(conj, ok);
            }
        }
        return conj;
    }

    let mut acc = Term::from(false);
    for res in priv_eps {
        let (m, _) =
            match_resource_for_env_term(env_bundle, res, None, GlobApproxMode::UnderApproxAllowlist);
        acc = term_factory::or(acc, m);
    }
    acc
}

#[derive(Debug, Clone)]
struct CompositeTagAnchor {
    anchor_id: String,
    tag: String,
    tag_kind: &'static str,
}

#[derive(Debug, Clone, Default)]
struct ThetaRegOutput {
    asserts: Vec<Term>,
    dbox_rec: Option<Term>,
    composite_tag_anchors: Vec<CompositeTagAnchor>,
    has_composite: bool,
}

fn build_theta_reg_asserts(
    env_bundle: &CompiledEnvBundle,
    reg: &RegistryConsistencyConfig,
    ws: &str,
    peer_var: Option<&Term>,
    anchor_prefix: Option<&str>,
) -> ThetaRegOutput {
    let mut out = ThetaRegOutput::default();
    let Some(dbox_rec) = get_dbox_rec(env_bundle.symenv(), &mut out.asserts) else {
        return out;
    };
    out.dbox_rec = Some(dbox_rec.clone());

    // Align with runtime `dbox-proto::WorldClassifier`: all enabled resources contribute static
    // `res_tags` / `res_conf` / `res_integ` globally regardless of `res.workspace`.
    let _ = ws;
    let ws_resources: Vec<&RegistryResourceEntry> =
        reg.resources.iter().filter(|r| r.enabled).collect();

    type TagGroupPred = (&'static str, fn(&str) -> bool);
    let tag_groups: [TagGroupPred; 3] = [
        ("res_tags", |t| t.starts_with("res:")),
        ("res_conf", |t| {
            t.starts_with("secret:") || t.starts_with("meta:")
        }),
        ("res_integ", |t| t.starts_with("untrusted:")),
    ];

    let mut anchor_idx = 0usize;
    for (field_name, pred) in tag_groups {
        let Some(raw_field) = record_field_opt(&dbox_rec, field_name) else {
            continue;
        };
        // Only Option fields (res_tags?, res_conf?, res_integ?) get is_some + option_get.
        let set_term = unwrap_opt_if_needed(raw_field, &mut out.asserts);

        let mut tags: BTreeSet<String> = BTreeSet::new();
        for res in &ws_resources {
            for t in &res.tags {
                if pred(t) {
                    tags.insert(t.clone());
                }
            }
        }

        for tag in &tags {
            let mut trig_over = Term::from(false);
            let mut trig_under = Term::from(false);
            let mut tag_is_composite = false;
            for res in &ws_resources {
                if !res.tags.iter().any(|t| t == tag) {
                    continue;
                }
                let (m_over, comp) = match_resource_for_env_term(
                    env_bundle,
                    res,
                    peer_var,
                    GlobApproxMode::OverApproxTarget,
                );
                trig_over = term_factory::or(trig_over, m_over);
                if comp {
                    tag_is_composite = true;
                    let (m_under, _) = match_resource_for_env_term(
                        env_bundle,
                        res,
                        peer_var,
                        GlobApproxMode::UnderApproxAllowlist,
                    );
                    trig_under = term_factory::or(trig_under, m_under);
                } else {
                    let (m_exact, _) = match_resource_for_env_term(
                        env_bundle,
                        res,
                        peer_var,
                        GlobApproxMode::UnderApproxAllowlist,
                    );
                    trig_under = term_factory::or(trig_under, m_exact);
                }
            }

            let mem = term_factory::set_member(Term::from(Attr::new(tag)), set_term.clone());
            if tag_is_composite {
                out.has_composite = true;
                // Sound sandwich: trig_under => mem && mem => trig_over.
                out.asserts
                    .push(term_factory::or(term_factory::not(trig_under), mem.clone()));
                out.asserts
                    .push(term_factory::or(term_factory::not(mem.clone()), trig_over));
                if let Some(pfx) = anchor_prefix {
                    let anchor_id = format!("{pfx}_tag_{anchor_idx}");
                    anchor_idx += 1;
                    let anchor_t = Term::Var(TermVar {
                        id: anchor_id.clone().into(),
                        ty: TermType::Bool,
                    });
                    out.asserts.push(term_factory::eq(anchor_t, mem));
                    out.composite_tag_anchors.push(CompositeTagAnchor {
                        anchor_id,
                        tag: tag.clone(),
                        tag_kind: field_name,
                    });
                }
            } else {
                out.asserts.push(term_factory::eq(mem, trig_over));
            }
        }

        let universe = term_factory::set_of(
            tags.iter().map(|t| Term::from(Attr::new(t))),
            TermType::String,
        );
        out.asserts.push(term_factory::set_subset(set_term, universe));
    }

    out
}

fn make_fs_move_peer_var(env_bundle: &CompiledEnvBundle, extra_asserts: &mut Vec<Term>) -> Option<Term> {
    let (kind, _) = classify_env_action(env_bundle);
    if kind != EnvActionKind::FsMove {
        return None;
    }
    let peer = Term::Var(TermVar {
        id: "__pp_fs_move_peer".into(),
        ty: TermType::String,
    });
    extra_asserts.push(starts_with_slash_or_tilde_term(&peer));
    Some(peer)
}

fn render_top_level_items(items: &[TopLevelItem]) -> String {
    let mut out = String::new();
    for item in items {
        if let Some(comment) = &item.comment {
            let _ = writeln!(out, "; {comment}");
        }
        let _ = writeln!(out, "{}", item.expr.render());
    }
    out
}

fn decode_extracted_smt_string(raw: &str) -> String {
    let trimmed = raw.trim();
    let inner = trimmed
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(trimmed);
    decode_smt_string(inner)
}

fn smt_fs_resource_match_expr(
    res: &RegistryResourceEntry,
    path_smts: &[&str],
) -> Option<String> {
    let mut disjs = Vec::new();
    for raw_m in &res.matchers {
        if let Some(ParsedResourceMatcher::Fs { path }) = parse_resource_matcher(raw_m) {
            let re = registry_glob_to_smt_regex(&path)?;
            for &p_smt in path_smts {
                disjs.push(format!("(str.in_re {p_smt} {re})"));
            }
        }
    }
    if disjs.is_empty() {
        Some("false".to_string())
    } else if disjs.len() == 1 {
        Some(disjs.remove(0))
    } else {
        Some(format!("(or {})", disjs.join(" ")))
    }
}

struct SmtEnvFieldNames<'a> {
    primary_path: Option<&'a str>,
    peer_path: Option<&'a str>,
    host: Option<&'a str>,
    path_url: Option<&'a str>,
    port: Option<&'a str>,
    method: Option<&'a str>,
    ip4: Option<&'a str>,
    ip6: Option<&'a str>,
    cwd: Option<&'a str>,
    prog: Option<&'a str>,
}

fn smt_resource_match_for_env_expr(
    env_bundle: &CompiledEnvBundle,
    res: &RegistryResourceEntry,
    fields: &SmtEnvFieldNames<'_>,
) -> Option<String> {
    let (kind, _) = classify_env_action(env_bundle);
    let mut disjs = Vec::new();
    for raw_m in &res.matchers {
        let Some(parsed) = parse_resource_matcher(raw_m) else {
            continue;
        };
        let expr = match (kind, &parsed) {
            (
                EnvActionKind::FsRead
                | EnvActionKind::FsWrite
                | EnvActionKind::FsDelete
                | EnvActionKind::FsOther,
                ParsedResourceMatcher::Fs { path },
            ) => {
                let p = fields.primary_path?;
                let re = registry_glob_to_smt_regex(path)?;
                format!("(str.in_re {p} {re})")
            }
            (EnvActionKind::FsMove, ParsedResourceMatcher::Fs { path }) => {
                let p = fields.primary_path?;
                let re = registry_glob_to_smt_regex(path)?;
                if let Some(peer) = fields.peer_path {
                    format!("(or (str.in_re {p} {re}) (str.in_re {peer} {re}))")
                } else {
                    format!("(str.in_re {p} {re})")
                }
            }
            (EnvActionKind::ShellExec, ParsedResourceMatcher::Fs { path }) => {
                let cwd = fields.cwd?;
                let re = registry_glob_to_smt_regex(path)?;
                format!("(str.in_re {cwd} {re})")
            }
            (EnvActionKind::ShellSpawn, ParsedResourceMatcher::Fs { path }) => {
                let prog = fields.prog?;
                let cwd = fields.cwd?;
                let re = registry_glob_to_smt_regex(path)?;
                format!("(or (str.in_re {prog} {re}) (str.in_re {cwd} {re}))")
            }
            (
                EnvActionKind::HttpRequest | EnvActionKind::WebSocketConnect,
                ParsedResourceMatcher::Http {
                    method,
                    host,
                    port,
                    path,
                },
            ) => {
                let h = fields.host?;
                let u = fields.path_url?;
                let h_re = registry_glob_to_smt_regex(host)?;
                let u_re = registry_glob_to_smt_regex(path)?;
                let mut parts = vec![
                    format!("(str.in_re {h} {h_re})"),
                    format!("(str.in_re {u} {u_re})"),
                ];
                if let Some(m) = method
                    && let Some(ms) = fields.method
                {
                    parts.push(format!("(= {ms} \"{}\")", encode_smt_string(m)));
                }
                if let Some(pt) = port
                    && let Some(ps) = fields.port
                {
                    parts.push(format!("(= {ps} (_ bv{} 64))", (*pt as u64)));
                }
                format!("(and {})", parts.join(" "))
            }
            (EnvActionKind::WebSocketConnect, ParsedResourceMatcher::Net { host, port }) => {
                let h = fields.host?;
                let h_re = registry_glob_to_smt_regex(host)?;
                let mut parts = vec![format!("(str.in_re {h} {h_re})")];
                if let Some(pt) = port
                    && let Some(ps) = fields.port
                {
                    parts.push(format!("(= {ps} (_ bv{} 64))", (*pt as u64)));
                }
                if parts.len() == 1 {
                    parts.remove(0)
                } else {
                    format!("(and {})", parts.join(" "))
                }
            }
            (EnvActionKind::NetConnect, ParsedResourceMatcher::Net { host, port }) => {
                let h = fields.host?;
                let h_re = registry_glob_to_smt_regex(host)?;
                let mut addr_disjs = vec![format!("(str.in_re {h} {h_re})")];
                if let Some(i4) = fields.ip4 {
                    addr_disjs.push(format!("(and (not (= {i4} \"\")) (str.in_re {i4} {h_re}))"));
                }
                if let Some(i6) = fields.ip6 {
                    addr_disjs.push(format!("(and (not (= {i6} \"\")) (str.in_re {i6} {h_re}))"));
                }
                let addr_expr = if addr_disjs.len() == 1 {
                    addr_disjs.remove(0)
                } else {
                    format!("(or {})", addr_disjs.join(" "))
                };
                if let Some(pt) = port
                    && let Some(ps) = fields.port
                {
                    format!("(and {addr_expr} (= {ps} (_ bv{} 64)))", (*pt as u64))
                } else {
                    addr_expr
                }
            }
            _ => continue,
        };
        disjs.push(expr);
    }
    if disjs.is_empty() {
        Some("false".to_string())
    } else if disjs.len() == 1 {
        Some(disjs.remove(0))
    } else {
        Some(format!("(or {})", disjs.join(" ")))
    }
}

fn emit_composite_tag_exact_assertions(
    frame: &mut SmtFrame,
    anchors: &[CompositeTagAnchor],
    index: &grimsel_symcc::sexpr::CedarScriptIndex,
    ws_resources: &[&RegistryResourceEntry],
    path_smts: &[&str],
) -> std::result::Result<(), String> {
    for anc in anchors {
        let Some((anc_smt, _)) = index.var_smt(&anc.anchor_id) else {
            return Err(format!("missing composite tag anchor `{}`", anc.anchor_id));
        };
        let mut disjs = Vec::new();
        for res in ws_resources {
            if !res.tags.iter().any(|t| t == &anc.tag) {
                continue;
            }
            let Some(m_expr) = smt_fs_resource_match_expr(res, path_smts) else {
                return Err(format!(
                    "pattern on resource `{}` contains code point unsupported by SMT-LIB regex",
                    res.id
                ));
            };
            if m_expr != "false" {
                disjs.push(m_expr);
            }
        }
        let rhs = if disjs.is_empty() {
            "false".to_string()
        } else if disjs.len() == 1 {
            disjs.remove(0)
        } else {
            format!("(or {})", disjs.join(" "))
        };
        let _ = anc.tag_kind;
        frame
            .extension_script
            .push(format!("(assert (= {anc_smt} {rhs}))"));
    }
    Ok(())
}

/// Synthesizes realizable multi-wildcard agent intersection witnesses for `ws` via `cvc5`
/// string regex solving, excluding exact registered IDs and policy literal IDs.
async fn synthesize_wildcard_intersection_principals(
    reg: &RegistryConsistencyConfig,
    ws: &str,
    exact_ids: &BTreeSet<String>,
    policy_literals: &BTreeSet<String>,
    config: &AnalysisConfig,
    warnings: &mut Vec<String>,
) -> Result<(Vec<PrincipalSpec>, bool)> {
    let wildcards: Vec<(&RegistryAgentEntry, BTreeSet<String>)> = reg
        .agents
        .iter()
        .filter(|a| is_wildcard_agent_id(&a.id))
        .map(|a| (a, a.direct_roles_for_workspace(Some(ws))))
        .collect();
    if wildcards.is_empty() {
        return Ok((Vec::new(), false));
    }

    let mut excluded: BTreeSet<String> = exact_ids.clone();
    excluded.extend(policy_literals.iter().cloned());

    let mut regexes = Vec::with_capacity(wildcards.len());
    for (a, _) in &wildcards {
        match registry_glob_to_smt_regex(&a.id) {
            Some(re) => regexes.push(re),
            None => {
                warnings.push(format!(
                    "Wildcard agent pattern `{}` contains Unicode > U+2FFFF; falling back to over-approximate intersection check",
                    a.id
                ));
                return Ok((Vec::new(), true));
            }
        }
    }

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let empty_base = CompiledBaseScript::compile("")?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let mut blocked_signatures: Vec<Vec<bool>> = Vec::new();
    let mut by_effective_roles: BTreeMap<BTreeSet<String>, PrincipalSpec> = BTreeMap::new();
    let max_iters = 64usize;
    let mut overflow = false;

    // For large wildcard sets (> 6), let callers run the single over-approx check first and
    // invoke `check_role_subset_realizable_by_wildcards` on demand.
    if wildcards.len() > 6 {
        proxy.clean_up().await;
        return Ok((Vec::new(), true));
    }

    for iter in 0..max_iters {
        let mut frame = proxy.begin_frame();
        frame
            .extension_script
            .push("(declare-const __pp_w String)".to_string());
        frame
            .extension_script
            .push("(assert (not (= __pp_w \"\")))".to_string());
        for ex in &excluded {
            if ex.chars().all(|c| (c as u32) <= 0x2_FFFF) {
                frame.extension_script.push(format!(
                    "(assert (not (= __pp_w \"{}\")))",
                    encode_smt_string(ex)
                ));
            }
        }
        let mut b_names = Vec::with_capacity(regexes.len());
        for (i, re) in regexes.iter().enumerate() {
            let b = format!("__pp_wm_{i}");
            frame
                .extension_script
                .push(format!("(declare-const {b} Bool)"));
            frame
                .extension_script
                .push(format!("(assert (= {b} (str.in_re __pp_w {re})))"));
            b_names.push(b);
        }
        frame
            .extension_script
            .push(format!("(assert (or {}))", b_names.join(" ")));
        for sig in &blocked_signatures {
            let terms: Vec<String> = sig
                .iter()
                .enumerate()
                .map(|(i, &hit)| {
                    if hit {
                        b_names[i].clone()
                    } else {
                        format!("(not {})", b_names[i])
                    }
                })
                .collect();
            frame
                .extension_script
                .push(format!("(assert (not (and {})))", terms.join(" ")));
        }
        frame.value_queries.push("__pp_w".to_string());

        match proxy.execute_compiled_frame(&empty_base, &frame).await? {
            ProxyCheckResult::Unsat { .. } => break,
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let Some((_, raw_w)) = extracted_values.iter().find(|(k, _)| k == "__pp_w") else {
                    overflow = true;
                    break;
                };
                let witness_id = decode_extracted_smt_string(raw_w);
                let sig: Vec<bool> = wildcards
                    .iter()
                    .map(|(a, _)| registry_glob_match(&a.id, &witness_id))
                    .collect();
                if !sig.iter().any(|&b| b) {
                    warnings.push(format!(
                        "Wildcard witness synthesis produced inconsistent match for `{witness_id}`"
                    ));
                    overflow = true;
                    break;
                }
                let mut seed_roles = BTreeSet::new();
                for (i, &hit) in sig.iter().enumerate() {
                    if hit {
                        seed_roles.extend(wildcards[i].1.iter().cloned());
                    }
                }
                let (eff_roles, _) =
                    reg.expand_effective_roles(seed_roles.iter().map(String::as_str));
                by_effective_roles
                    .entry(eff_roles.clone())
                    .and_modify(|existing| {
                        let better = (witness_id.len(), &witness_id)
                            < (existing.agent_id.len(), &existing.agent_id);
                        if better {
                            existing.agent_id = witness_id.clone();
                            existing.label = witness_id.clone();
                        }
                    })
                    .or_insert_with(|| PrincipalSpec {
                        label: witness_id.clone(),
                        agent_id: witness_id,
                        direct_roles: BTreeSet::new(),
                        effective_roles: eff_roles,
                    });
                blocked_signatures.push(sig);
                if iter + 1 == max_iters {
                    overflow = true;
                }
            }
            ProxyCheckResult::Unknown { reason } => {
                warnings.push(format!(
                    "Wildcard intersection synthesis returned unknown in workspace `{ws}`: {reason}"
                ));
                overflow = true;
                break;
            }
        }
    }

    proxy.clean_up().await;
    Ok((by_effective_roles.into_values().collect(), overflow))
}

async fn check_role_subset_realizable_by_wildcards(
    reg: &RegistryConsistencyConfig,
    ws: &str,
    required_roles: &BTreeSet<String>,
    exact_ids: &BTreeSet<String>,
    policy_literals: &BTreeSet<String>,
    config: &AnalysisConfig,
) -> Result<Option<String>> {
    let wildcards: Vec<(&RegistryAgentEntry, BTreeSet<String>)> = reg
        .agents
        .iter()
        .filter(|a| is_wildcard_agent_id(&a.id))
        .map(|a| {
            let seeds = a.direct_roles_for_workspace(Some(ws));
            let (eff, _) = reg.expand_effective_roles(seeds.iter().map(String::as_str));
            (a, eff)
        })
        .collect();
    if wildcards.is_empty() {
        return Ok(None);
    }
    let mut regexes = Vec::with_capacity(wildcards.len());
    for (a, _) in &wildcards {
        if let Some(re) = registry_glob_to_smt_regex(&a.id) {
            regexes.push(re);
        } else {
            return Ok(Some("<wildcard-overapprox>".to_string()));
        }
    }
    let mut excluded: BTreeSet<String> = exact_ids.clone();
    excluded.extend(policy_literals.iter().cloned());

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(config)?;
    let empty_base = CompiledBaseScript::compile("")?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let mut frame = proxy.begin_frame();
    frame
        .extension_script
        .push("(declare-const __pp_rw String)".to_string());
    frame
        .extension_script
        .push("(assert (not (= __pp_rw \"\")))".to_string());
    for ex in &excluded {
        if ex.chars().all(|c| (c as u32) <= 0x2_FFFF) {
            frame.extension_script.push(format!(
                "(assert (not (= __pp_rw \"{}\")))",
                encode_smt_string(ex)
            ));
        }
    }
    let mut b_names = Vec::with_capacity(regexes.len());
    for (i, re) in regexes.iter().enumerate() {
        let b = format!("__pp_rwm_{i}");
        frame
            .extension_script
            .push(format!("(declare-const {b} Bool)"));
        frame
            .extension_script
            .push(format!("(assert (= {b} (str.in_re __pp_rw {re})))"));
        b_names.push(b);
    }
    frame
        .extension_script
        .push(format!("(assert (or {}))", b_names.join(" ")));
    for req_role in required_roles {
        let providers: Vec<String> = wildcards
            .iter()
            .enumerate()
            .filter(|(_, (_, eff))| eff.contains(req_role))
            .map(|(i, _)| b_names[i].clone())
            .collect();
        if providers.is_empty() {
            proxy.clean_up().await;
            return Ok(None);
        }
        frame
            .extension_script
            .push(format!("(assert (or {}))", providers.join(" ")));
    }
    frame.value_queries.push("__pp_rw".to_string());
    let res = match proxy.execute_compiled_frame(&empty_base, &frame).await? {
        ProxyCheckResult::Sat {
            extracted_values, ..
        } => extracted_values
            .into_iter()
            .find(|(k, _)| k == "__pp_rw")
            .map(|(_, v)| decode_extracted_smt_string(&v)),
        ProxyCheckResult::Unsat { .. } => None,
        ProxyCheckResult::Unknown { .. } => Some("<wildcard-unknown>".to_string()),
    };
    proxy.clean_up().await;
    Ok(res)
}

async fn solve_private_plane_query_via_proxy(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    asserts: Vec<Term>,
    config: &AnalysisConfig,
    peer_var_present: bool,
) -> Result<CheckOutcome> {
    let mut pp_config = config.clone();
    pp_config.decision_mode = DecisionMode::HostStrict;
    let dec = env_bundle.decision_term(DecisionMode::HostStrict);
    if *dec == Term::from(false) {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &pp_config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )
            .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
        });
    }
    let mut full_asserts = Vec::with_capacity(asserts.len() + 2);
    let allow_var = Term::Var(TermVar {
        id: "dw_anchor_pp_q_allow".into(),
        ty: TermType::Bool,
    });
    full_asserts.push(term_factory::eq(allow_var.clone(), dec.clone()));
    full_asserts.push(allow_var);
    for a in asserts {
        if a == Term::from(false) {
            return Ok(CheckOutcome::Proved {
                scope: ProofScope::from_config(
                    &pp_config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                )
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
            });
        }
        full_asserts.push(a);
    }

    let cap = capture_cedar_block(
        env_bundle.build_query_asserts(full_asserts.clone()),
        env_bundle.symenv(),
    )
    .await?;
    if let Some(reason) = cap.short_circuited_unsupported {
        return Ok(CheckOutcome::Unknown { reason });
    }
    if cap.short_circuited_unsat {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &pp_config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            ),
        });
    }

    let mut builtins = BTreeSet::new();
    let items = rename_cedar_block(&cap.items, "ppq_", &mut builtins);
    let index = index_cedar_items_with_schema(&items, bundle.augmented_schema().as_ref());
    let base = CompiledBaseScript::compile(&render_top_level_items(&items))?;

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(&pp_config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let mut frame = proxy.begin_frame();
    let peer_smt = if peer_var_present {
        index.var_smt("__pp_fs_move_peer").map(|(s, _)| s.to_string())
    } else {
        None
    };
    if let Some(ref ps) = peer_smt {
        frame.value_queries.push(ps.clone());
    }
    let res = proxy.execute_compiled_frame(&base, &frame).await?;
    proxy.clean_up().await;

    let tier = if bundle.executable_leaves().is_empty() {
        TierLevel::Tier0ZeroHistory
    } else {
        TierLevel::Tier1AbstractOver
    };
    let scope = ProofScope::from_config(&pp_config, ProviderModelTier::None, tier);
    match res {
        ProxyCheckResult::Unsat { .. } => Ok(CheckOutcome::Proved { scope }),
        ProxyCheckResult::Sat {
            extracted_values, ..
        } => {
            if !bundle.executable_leaves().is_empty() {
                let mut subst_asserts = full_asserts;
                if let Some(ref ps) = peer_smt
                    && let Some((_, raw_v)) = extracted_values.iter().find(|(k, _)| k == ps)
                {
                    let peer_val = decode_extracted_smt_string(raw_v);
                    let peer_lit = Term::from(Attr::new(&peer_val));
                    let peer_tv = TermVar {
                        id: "__pp_fs_move_peer".into(),
                        ty: TermType::String,
                    };
                    let mut rep = BTreeMap::new();
                    rep.insert(peer_tv, peer_lit);
                    subst_asserts = subst_asserts
                        .into_iter()
                        .map(|t| subst_vars_in_term(&t, &rep))
                        .collect();
                }
                let mut conj = dec.clone();
                for a in subst_asserts {
                    conj = term_factory::and(conj, a);
                }
                let q_exact = CustomEnvQuery {
                    target_terms: vec![conj],
                    mode: EnvQueryMode::ExactOrBounded,
                    expected_decision: Some(DecisionKind::Allow),
                    expect_error: false,
                    expected_leaves: BTreeMap::new(),
                };
                return solve_env_custom_query(bundle, env_bundle, &q_exact, &pp_config).await;
            }
            let detail = peer_smt
                .as_ref()
                .and_then(|ps| extracted_values.iter().find(|(k, _)| k == ps))
                .map(|(_, v)| format!(" (peer `{}`)", decode_extracted_smt_string(v)))
                .unwrap_or_default();
            Ok(CheckOutcome::SymbolicSat {
                scope,
                required_len: 0,
                reason: format!("satisfiable violation on `{}`{detail}", env_bundle.env_summary().action),
                witness: None,
            })
        }
        ProxyCheckResult::Unknown { reason } => Ok(CheckOutcome::Unknown { reason }),
    }
}

async fn solve_private_plane_query(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    asserts: Vec<Term>,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    if classify_env_action(env_bundle).0 == EnvActionKind::FsMove {
        return solve_private_plane_query_via_proxy(bundle, env_bundle, asserts, config, true)
            .await;
    }
    let mut pp_config = config.clone();
    pp_config.decision_mode = DecisionMode::HostStrict;
    let dec = env_bundle.decision_term(DecisionMode::HostStrict);
    if *dec == Term::from(false) {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &pp_config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )
            .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
        });
    }
    let mut conj = dec.clone();
    for a in asserts {
        if a == Term::from(false) {
            return Ok(CheckOutcome::Proved {
                scope: ProofScope::from_config(
                    &pp_config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                )
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
            });
        }
        conj = term_factory::and(conj, a);
    }
    let q_tier1 = CustomEnvQuery {
        target_terms: vec![conj.clone()],
        mode: EnvQueryMode::OverApproxTier1,
        expected_decision: None,
        expect_error: false,
        expected_leaves: BTreeMap::new(),
    };
    let outcome = solve_env_custom_query(bundle, env_bundle, &q_tier1, &pp_config).await?;
    match &outcome {
        CheckOutcome::Proved { .. } => Ok(outcome),
        CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
            if !bundle.executable_leaves().is_empty() =>
        {
            let q_exact = CustomEnvQuery {
                target_terms: vec![conj],
                mode: EnvQueryMode::ExactOrBounded,
                expected_decision: Some(DecisionKind::Allow),
                expect_error: false,
                expected_leaves: BTreeMap::new(),
            };
            solve_env_custom_query(bundle, env_bundle, &q_exact, &pp_config).await
        }
        _ => Ok(outcome),
    }
}

/// Refines a SAT result involving composite glob patterns using exact SMT-LIB2 `str.in_re`.
#[allow(clippy::too_many_arguments)]
async fn refine_composite_target_with_smt_regex(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    reg: &RegistryConsistencyConfig,
    ws: &str,
    principal: &PrincipalSpec,
    target_res: &RegistryResourceEntry,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    let mut pp_config = config.clone();
    pp_config.decision_mode = DecisionMode::HostStrict;
    let dec = env_bundle.decision_term(DecisionMode::HostStrict);
    if *dec == Term::from(false) {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &pp_config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            )
            .with_bound_certificate(Some(BoundCertificate::ZeroHistory)),
        });
    }

    let mut asserts = Vec::new();
    let allow_var = Term::Var(TermVar {
        id: "dw_anchor_pp_comp_allow".into(),
        ty: TermType::Bool,
    });
    asserts.push(term_factory::eq(allow_var.clone(), dec.clone()));
    asserts.push(allow_var);

    let peer_var = make_fs_move_peer_var(env_bundle, &mut asserts);
    let theta = build_theta_reg_asserts(env_bundle, reg, ws, peer_var.as_ref(), Some("dw_anchor_pp_comp"));
    asserts.extend(theta.asserts);
    let p_bind = bind_principal_term(env_bundle.symenv(), principal, ws, theta.dbox_rec.as_ref())
        .map_err(Error::ConfigParse)?;
    asserts.push(p_bind);

    let (target_over, _) = match_resource_for_env_term(
        env_bundle,
        target_res,
        peer_var.as_ref(),
        GlobApproxMode::OverApproxTarget,
    );
    asserts.push(target_over);

    // Anchor input fields used by SMT regex matching.
    let mut anchor_field = |name: &str, term: Option<Term>, is_opt_str: bool| -> Option<String> {
        let t = term?;
        let aid = format!("dw_anchor_pp_comp_{name}");
        if is_opt_str && matches!(t.type_of(), TermType::Option { .. }) {
            let v = Term::Var(TermVar {
                id: aid.clone().into(),
                ty: TermType::String,
            });
            let expr = term_factory::ite(
                term_factory::is_some(t.clone()),
                term_factory::option_get(t),
                Term::from(Attr::new("")),
            );
            asserts.push(term_factory::eq(v, expr));
            Some(aid)
        } else {
            let ty = t.type_of();
            let v = Term::Var(TermVar {
                id: aid.clone().into(),
                ty,
            });
            asserts.push(term_factory::eq(v, t));
            Some(aid)
        }
    };

    let inp = get_input_rec(env_bundle.symenv());
    let primary_path_aid = inp
        .as_ref()
        .and_then(|i| anchor_field("path", record_field_opt(i, "path"), false));
    let peer_path_aid = anchor_field("peer", peer_var.clone(), false);
    let host_aid = inp
        .as_ref()
        .and_then(|i| anchor_field("host", record_field_opt(i, "host"), false));
    let url_path_aid = primary_path_aid.clone();
    let port_aid = inp
        .as_ref()
        .and_then(|i| anchor_field("port", record_field_opt(i, "port"), false));
    let method_aid = inp
        .as_ref()
        .and_then(|i| anchor_field("method", record_field_opt(i, "method"), false));
    let ip4_aid = inp
        .as_ref()
        .and_then(|i| anchor_field("ip4", record_field_opt(i, "ip4"), true));
    let ip6_aid = inp
        .as_ref()
        .and_then(|i| anchor_field("ip6", record_field_opt(i, "ip6"), true));
    let cwd_aid = inp
        .as_ref()
        .and_then(|i| anchor_field("cwd", record_field_opt(i, "cwd"), false));
    let prog_aid = inp
        .as_ref()
        .and_then(|i| anchor_field("prog", record_field_opt(i, "program_path"), false));

    let cap = capture_cedar_block(env_bundle.build_query_asserts(asserts), env_bundle.symenv()).await?;
    if let Some(reason) = cap.short_circuited_unsupported {
        return Ok(CheckOutcome::Unknown { reason });
    }
    if cap.short_circuited_unsat {
        return Ok(CheckOutcome::Proved {
            scope: ProofScope::from_config(
                &pp_config,
                ProviderModelTier::None,
                TierLevel::Tier0ZeroHistory,
            ),
        });
    }

    let mut builtins = BTreeSet::new();
    let items = rename_cedar_block(&cap.items, "cmp_", &mut builtins);
    let index = index_cedar_items_with_schema(&items, bundle.augmented_schema().as_ref());
    let base = CompiledBaseScript::compile(&render_top_level_items(&items))?;

    let lookup = |opt: &Option<String>| -> Option<String> {
        opt.as_ref()
            .and_then(|id| index.var_smt(id))
            .map(|(s, _)| s.to_string())
    };
    let p_smt = lookup(&primary_path_aid);
    let peer_smt = lookup(&peer_path_aid);
    let h_smt = lookup(&host_aid);
    let u_smt = lookup(&url_path_aid);
    let port_smt = lookup(&port_aid);
    let method_smt = lookup(&method_aid);
    let ip4_smt = lookup(&ip4_aid);
    let ip6_smt = lookup(&ip6_aid);
    let cwd_smt = lookup(&cwd_aid);
    let prog_smt = lookup(&prog_aid);

    let smt_fields = SmtEnvFieldNames {
        primary_path: p_smt.as_deref(),
        peer_path: peer_smt.as_deref(),
        host: h_smt.as_deref(),
        path_url: u_smt.as_deref(),
        port: port_smt.as_deref(),
        method: method_smt.as_deref(),
        ip4: ip4_smt.as_deref(),
        ip6: ip6_smt.as_deref(),
        cwd: cwd_smt.as_deref(),
        prog: prog_smt.as_deref(),
    };
    let Some(target_re_expr) =
        smt_resource_match_for_env_expr(env_bundle, target_res, &smt_fields)
    else {
        return Ok(CheckOutcome::Unknown {
            reason: format!(
                "composite glob on resource `{}` contains code point unsupported by SMT-LIB regex",
                target_res.id
            ),
        });
    };

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(&pp_config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let mut frame = proxy.begin_frame();
    frame
        .extension_script
        .push(format!("(assert {target_re_expr})"));

    let ws_resources: Vec<&RegistryResourceEntry> =
        reg.resources.iter().filter(|r| r.enabled).collect();
    if !theta.composite_tag_anchors.is_empty() {
        let mut path_smts = Vec::new();
        if let Some(ref s) = p_smt {
            path_smts.push(s.as_str());
        }
        if let Some(ref s) = peer_smt {
            path_smts.push(s.as_str());
        }
        if let Err(err) = emit_composite_tag_exact_assertions(
            &mut frame,
            &theta.composite_tag_anchors,
            &index,
            &ws_resources,
            &path_smts,
        ) {
            proxy.clean_up().await;
            return Ok(CheckOutcome::Unknown { reason: err });
        }
    }

    let tier = if bundle.executable_leaves().is_empty() {
        TierLevel::Tier0ZeroHistory
    } else {
        TierLevel::Tier1AbstractOver
    };
    let scope = ProofScope::from_config(&pp_config, ProviderModelTier::None, tier);
    let outcome = match proxy.execute_compiled_frame(&base, &frame).await? {
        ProxyCheckResult::Unsat { .. } => CheckOutcome::Proved { scope },
        ProxyCheckResult::Sat { .. } => CheckOutcome::SymbolicSat {
            scope,
            required_len: 0,
            reason: format!(
                "exact regex refinement confirmed access by `{}` to `{}`",
                principal.label, target_res.id
            ),
            witness: None,
        },
        ProxyCheckResult::Unknown { reason } => CheckOutcome::Unknown { reason },
    };
    proxy.clean_up().await;
    Ok(outcome)
}

#[allow(clippy::too_many_arguments)]
async fn check_p2_overapprox_wildcards_for_env(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    reg: &RegistryConsistencyConfig,
    ws: &str,
    target_res: &RegistryResourceEntry,
    exact_ids: &BTreeSet<String>,
    policy_literals: &BTreeSet<String>,
    config: &AnalysisConfig,
) -> Result<(CheckOutcome, Option<String>)> {
    let mut pp_config = config.clone();
    pp_config.decision_mode = DecisionMode::HostStrict;
    let dec = env_bundle.decision_term(DecisionMode::HostStrict);
    if *dec == Term::from(false) {
        return Ok((
            CheckOutcome::Proved {
                scope: ProofScope::from_config(
                    &pp_config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                ),
            },
            None,
        ));
    }
    let (probe_match, _) = match_resource_for_env_term(
        env_bundle,
        target_res,
        None,
        GlobApproxMode::OverApproxTarget,
    );
    if probe_match == Term::from(false) && classify_env_action(env_bundle).0 != EnvActionKind::FsMove
    {
        return Ok((
            CheckOutcome::Proved {
                scope: ProofScope::from_config(
                    &pp_config,
                    ProviderModelTier::None,
                    TierLevel::Tier0ZeroHistory,
                ),
            },
            None,
        ));
    }
    let wildcard_roles: BTreeSet<String> = {
        let mut seeds = BTreeSet::new();
        for a in &reg.agents {
            if is_wildcard_agent_id(&a.id) {
                seeds.extend(a.direct_roles_for_workspace(Some(ws)));
            }
        }
        reg.expand_effective_roles(seeds.iter().map(String::as_str))
            .0
    };
    let role_list: Vec<String> = wildcard_roles.iter().cloned().collect();
    let role_ety = EntityTypeName::from_str("Box::Role")
        .map_err(|e| Error::ConfigParse(format!("invalid Box::Role: {e}")))?;

    let mut blocked_role_sets: Vec<BTreeSet<String>> = Vec::new();
    for _ in 0..64 {
        let mut asserts = Vec::new();
        let peer_var = make_fs_move_peer_var(env_bundle, &mut asserts);
        let theta = build_theta_reg_asserts(env_bundle, reg, ws, peer_var.as_ref(), None);
        asserts.extend(theta.asserts);

        let p_var = &env_bundle.symenv().request.principal;
        let r_var = &env_bundle.symenv().request.resource;
        let res_uid = entity_uid_for("Box::Resource", ws).map_err(Error::ConfigParse)?;
        asserts.push(term_factory::eq(r_var.clone(), Term::from(res_uid)));

        let mut excluded: BTreeSet<String> = exact_ids.clone();
        excluded.extend(policy_literals.iter().cloned());
        for ex in &excluded {
            let ex_uid = entity_uid_for("Box::Agent", ex).map_err(Error::ConfigParse)?;
            asserts.push(term_factory::not(term_factory::eq(
                p_var.clone(),
                Term::from(ex_uid),
            )));
        }
        if let Some(dbox) = theta.dbox_rec.as_ref()
            && let Some(dr) = record_field_opt(dbox, "direct_roles")
        {
            asserts.push(term_factory::eq(
                dr,
                term_factory::set_of(std::iter::empty(), TermType::String),
            ));
        }
        let TermType::Entity { ety: p_ety } = p_var.type_of() else {
            break;
        };
        let Some(anc_uf) = env_bundle.symenv().entities.ancestors_of_type(&p_ety, &role_ety) else {
            break;
        };
        let anc_term = term_factory::app(anc_uf.clone(), p_var.clone());
        let mut all_r_terms = Vec::new();
        for rname in &role_list {
            all_r_terms.push(Term::from(
                entity_uid_for("Box::Role", rname).map_err(Error::ConfigParse)?,
            ));
        }
        let all_r_set = term_factory::set_of(
            all_r_terms,
            TermType::Entity {
                ety: role_ety.clone(),
            },
        );
        asserts.push(term_factory::set_subset(anc_term.clone(), all_r_set));

        let mut role_anchor_ids = Vec::with_capacity(role_list.len());
        for (i, rname) in role_list.iter().enumerate() {
            let r_uid = entity_uid_for("Box::Role", rname).map_err(Error::ConfigParse)?;
            let aid = format!("dw_anchor_pp_wr_{i}");
            let av = Term::Var(TermVar {
                id: aid.clone().into(),
                ty: TermType::Bool,
            });
            asserts.push(term_factory::eq(
                av,
                term_factory::set_member(Term::from(r_uid), anc_term.clone()),
            ));
            role_anchor_ids.push((rname.clone(), aid));
        }

        for blocked in &blocked_role_sets {
            let mut all_present = Term::from(true);
            for rname in blocked {
                let r_uid = entity_uid_for("Box::Role", rname).map_err(Error::ConfigParse)?;
                all_present = term_factory::and(
                    all_present,
                    term_factory::set_member(Term::from(r_uid), anc_term.clone()),
                );
            }
            asserts.push(term_factory::not(all_present));
        }

        let (m_target, _) = match_resource_for_env_term(
            env_bundle,
            target_res,
            peer_var.as_ref(),
            GlobApproxMode::OverApproxTarget,
        );
        asserts.push(m_target);

        let allow_var = Term::Var(TermVar {
            id: "dw_anchor_pp_woa_allow".into(),
            ty: TermType::Bool,
        });
        asserts.push(term_factory::eq(allow_var.clone(), dec.clone()));
        asserts.push(allow_var);

        let cap = capture_cedar_block(env_bundle.build_query_asserts(asserts), env_bundle.symenv())
            .await?;
        if let Some(reason) = cap.short_circuited_unsupported {
            return Ok((CheckOutcome::Unknown { reason }, None));
        }
        if cap.short_circuited_unsat {
            return Ok((
                CheckOutcome::Proved {
                    scope: ProofScope::from_config(
                        &pp_config,
                        ProviderModelTier::None,
                        TierLevel::Tier1AbstractOver,
                    ),
                },
                None,
            ));
        }
        let mut builtins = BTreeSet::new();
        let items = rename_cedar_block(&cap.items, "woa_", &mut builtins);
        let index = index_cedar_items_with_schema(&items, bundle.augmented_schema().as_ref());
        let base = CompiledBaseScript::compile(&render_top_level_items(&items))?;

        let proc_cfg = Cvc5ProcessConfig::from_analysis_config(&pp_config)?;
        let mut proxy = JoinedProxySolver::new(proc_cfg);
        let mut frame = proxy.begin_frame();
        for (_, aid) in &role_anchor_ids {
            if let Some((smt, _)) = index.var_smt(aid) {
                frame.value_queries.push(smt.to_string());
            }
        }
        let res = proxy.execute_compiled_frame(&base, &frame).await?;
        proxy.clean_up().await;
        match res {
            ProxyCheckResult::Unsat { .. } => {
                return Ok((
                    CheckOutcome::Proved {
                        scope: ProofScope::from_config(
                            &pp_config,
                            ProviderModelTier::None,
                            TierLevel::Tier1AbstractOver,
                        ),
                    },
                    None,
                ));
            }
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let mut picked_roles = BTreeSet::new();
                for (rname, aid) in &role_anchor_ids {
                    if let Some((smt, _)) = index.var_smt(aid)
                        && extracted_values
                            .iter()
                            .any(|(k, v)| k == smt && v.trim() == "true")
                    {
                        picked_roles.insert(rname.clone());
                    }
                }
                if let Some(witness_id) = check_role_subset_realizable_by_wildcards(
                    reg,
                    ws,
                    &picked_roles,
                    exact_ids,
                    policy_literals,
                    &pp_config,
                )
                .await?
                {
                    let scope = ProofScope::from_config(
                        &pp_config,
                        ProviderModelTier::None,
                        TierLevel::Tier1AbstractOver,
                    );
                    return Ok((
                        CheckOutcome::SymbolicSat {
                            scope,
                            required_len: 0,
                            reason: format!(
                                "wildcard intersection witness `{witness_id}` with roles {picked_roles:?} can access `{}`",
                                target_res.id
                            ),
                            witness: None,
                        },
                        Some(witness_id),
                    ));
                }
                blocked_role_sets.push(picked_roles);
            }
            ProxyCheckResult::Unknown { reason } => {
                return Ok((CheckOutcome::Unknown { reason }, None));
            }
        }
    }
    Ok((
        CheckOutcome::Unknown {
            reason: "wildcard over-approximation refinement exceeded 64 iterations".to_string(),
        },
        None,
    ))
}

#[allow(clippy::too_many_arguments)]
async fn check_p4_action_pair(
    bundle: &CompiledDogwoodBundle,
    env_mut: &CompiledEnvBundle,
    env_touch: &CompiledEnvBundle,
    reg: &RegistryConsistencyConfig,
    ws: &str,
    mut_principals: &[PrincipalSpec],
    touch_principals: &[PrincipalSpec],
    direction_label: &str,
    config: &AnalysisConfig,
) -> Result<(Option<(String, CheckOutcome)>, Option<ProofScope>)> {
    if mut_principals.is_empty() || touch_principals.is_empty() {
        return Ok((None, None));
    }
    let mut pp_config = config.clone();
    pp_config.decision_mode = DecisionMode::HostStrict;
    let mut_dec = env_mut.decision_term(DecisionMode::HostStrict);
    let touch_dec = env_touch.decision_term(DecisionMode::HostStrict);
    if *mut_dec == Term::from(false) || *touch_dec == Term::from(false) {
        let s = ProofScope::from_config(
            &pp_config,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        );
        return Ok((None, Some(s)));
    }

    let ws_resources: Vec<&RegistryResourceEntry> =
        reg.resources.iter().filter(|r| r.enabled).collect();

    let build_side_asserts = |env_b: &CompiledEnvBundle,
                              principals: &[PrincipalSpec],
                              side_pfx: &str|
     -> std::result::Result<(Vec<Term>, ThetaRegOutput, bool), String> {
        let mut asserts = Vec::new();
        let allow_id = format!("dw_anchor_pp_{side_pfx}_allow");
        let path_id = format!("dw_anchor_pp_{side_pfx}_path");
        let allow_var = Term::Var(TermVar {
            id: allow_id.into(),
            ty: TermType::Bool,
        });
        let path_var = Term::Var(TermVar {
            id: path_id.into(),
            ty: TermType::String,
        });
        let dec = env_b.decision_term(DecisionMode::HostStrict);
        asserts.push(term_factory::eq(allow_var.clone(), dec.clone()));
        asserts.push(allow_var);

        let inp = get_input_rec(env_b.symenv())
            .ok_or_else(|| format!("missing context.input on `{}`", env_b.env_summary()))?;
        let inp_path = record_field_opt(&inp, "path")
            .ok_or_else(|| format!("missing context.input.path on `{}`", env_b.env_summary()))?;
        let peer_var = make_fs_move_peer_var(env_b, &mut asserts);
        if let Some(ref peer) = peer_var {
            asserts.push(term_factory::or(
                term_factory::eq(path_var.clone(), inp_path.clone()),
                term_factory::eq(path_var.clone(), peer.clone()),
            ));
        } else {
            asserts.push(term_factory::eq(path_var.clone(), inp_path.clone()));
        }
        asserts.push(starts_with_slash_or_tilde_term(&path_var));

        let anchor_pfx = format!("dw_anchor_pp_{side_pfx}");
        let theta =
            build_theta_reg_asserts(env_b, reg, ws, peer_var.as_ref(), Some(&anchor_pfx));
        let has_peer = peer_var.is_some();
        if theta.has_composite {
            let inp_anchor = Term::Var(TermVar {
                id: format!("dw_anchor_pp_{side_pfx}_input_path").into(),
                ty: TermType::String,
            });
            asserts.push(term_factory::eq(inp_anchor, inp_path));
            if let Some(peer) = peer_var {
                let peer_anchor = Term::Var(TermVar {
                    id: format!("dw_anchor_pp_{side_pfx}_peer_path").into(),
                    ty: TermType::String,
                });
                asserts.push(term_factory::eq(peer_anchor, peer));
            }
        }
        asserts.extend(theta.asserts.iter().cloned());

        let mut p_disj = Term::from(false);
        for spec in principals {
            p_disj = term_factory::or(
                p_disj,
                bind_principal_term(env_b.symenv(), spec, ws, theta.dbox_rec.as_ref())?,
            );
        }
        asserts.push(p_disj);
        Ok((asserts, theta, has_peer))
    };

    let (mut_asserts, mut_theta, mut_has_peer) =
        build_side_asserts(env_mut, mut_principals, "mut").map_err(Error::ConfigParse)?;
    let (touch_asserts, touch_theta, touch_has_peer) =
        build_side_asserts(env_touch, touch_principals, "touch").map_err(Error::ConfigParse)?;

    let mut_cap =
        capture_cedar_block(env_mut.build_query_asserts(mut_asserts), env_mut.symenv()).await?;
    let touch_cap = capture_cedar_block(
        env_touch.build_query_asserts(touch_asserts),
        env_touch.symenv(),
    )
    .await?;

    if let Some(reason) = mut_cap
        .short_circuited_unsupported
        .or(touch_cap.short_circuited_unsupported)
    {
        return Ok((Some((String::new(), CheckOutcome::Unknown { reason })), None));
    }
    if mut_cap.short_circuited_unsat || touch_cap.short_circuited_unsat {
        let s = ProofScope::from_config(
            &pp_config,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        );
        return Ok((None, Some(s)));
    }

    let mut builtins = BTreeSet::new();
    let mut_items = rename_cedar_block(&mut_cap.items, "priv_", &mut builtins);
    let touch_items = rename_cedar_block(&touch_cap.items, "pub_", &mut builtins);
    let schema = bundle.augmented_schema().as_ref();
    let mut_index = index_cedar_items_with_schema(&mut_items, schema);
    let touch_index = index_cedar_items_with_schema(&touch_items, schema);

    let combined_prefix = format!(
        "{}{}",
        render_top_level_items(&mut_items),
        render_top_level_items(&touch_items),
    );
    let compiled_base = CompiledBaseScript::compile(&combined_prefix)?;

    let mut_allow_smt = mut_index
        .var_smt("dw_anchor_pp_mut_allow")
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("missing mut allow anchor".into()))?;
    let mut_path_smt = mut_index
        .var_smt("dw_anchor_pp_mut_path")
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("missing mut path anchor".into()))?;
    let touch_allow_smt = touch_index
        .var_smt("dw_anchor_pp_touch_allow")
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("missing touch allow anchor".into()))?;
    let touch_path_smt = touch_index
        .var_smt("dw_anchor_pp_touch_path")
        .map(|(s, _)| s.to_string())
        .ok_or_else(|| Error::Serialization("missing touch path anchor".into()))?;

    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(&pp_config)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let tier = if bundle.executable_leaves().is_empty() {
        TierLevel::Tier0ZeroHistory
    } else {
        TierLevel::Tier1AbstractOver
    };
    let scope = ProofScope::from_config(&pp_config, ProviderModelTier::None, tier);

    let mut blocked_paths: Vec<String> = Vec::new();
    let max_refine = if bundle.executable_leaves().is_empty() {
        1
    } else {
        8
    };

    let mut final_result: (Option<(String, CheckOutcome)>, Option<ProofScope>) =
        (None, Some(scope.clone()));

    for attempt in 0..max_refine {
        let mut frame = proxy.begin_frame();
        frame
            .extension_script
            .push(format!("(assert {mut_allow_smt})"));
        frame
            .extension_script
            .push(format!("(assert {touch_allow_smt})"));
        frame
            .extension_script
            .push(format!("(assert (= {mut_path_smt} {touch_path_smt}))"));
        frame.extension_script.push(format!(
            "(assert (or (str.prefixof \"/\" {mut_path_smt}) (str.prefixof \"~/\" {mut_path_smt})))"
        ));
        for bp in &blocked_paths {
            if bp.chars().all(|c| (c as u32) <= 0x2_FFFF) {
                frame.extension_script.push(format!(
                    "(assert (not (= {mut_path_smt} \"{}\")))",
                    encode_smt_string(bp)
                ));
            }
        }

        if mut_theta.has_composite {
            let mut path_smts = Vec::new();
            let inp_smt = mut_index
                .var_smt("dw_anchor_pp_mut_input_path")
                .map(|(s, _)| s);
            let peer_smt = mut_has_peer
                .then(|| {
                    mut_index
                        .var_smt("dw_anchor_pp_mut_peer_path")
                        .map(|(s, _)| s)
                })
                .flatten();
            if let Some(s) = inp_smt {
                path_smts.push(s);
            }
            if let Some(s) = peer_smt {
                path_smts.push(s);
            }
            if let Err(err) = emit_composite_tag_exact_assertions(
                &mut frame,
                &mut_theta.composite_tag_anchors,
                &mut_index,
                &ws_resources,
                &path_smts,
            ) {
                final_result = (Some((String::new(), CheckOutcome::Unknown { reason: err })), None);
                break;
            }
        }
        if touch_theta.has_composite {
            let mut path_smts = Vec::new();
            let inp_smt = touch_index
                .var_smt("dw_anchor_pp_touch_input_path")
                .map(|(s, _)| s);
            let peer_smt = touch_has_peer
                .then(|| {
                    touch_index
                        .var_smt("dw_anchor_pp_touch_peer_path")
                        .map(|(s, _)| s)
                })
                .flatten();
            if let Some(s) = inp_smt {
                path_smts.push(s);
            }
            if let Some(s) = peer_smt {
                path_smts.push(s);
            }
            if let Err(err) = emit_composite_tag_exact_assertions(
                &mut frame,
                &touch_theta.composite_tag_anchors,
                &touch_index,
                &ws_resources,
                &path_smts,
            ) {
                final_result = (Some((String::new(), CheckOutcome::Unknown { reason: err })), None);
                break;
            }
        }

        frame.value_queries.push(mut_path_smt.clone());

        match proxy.execute_compiled_frame(&compiled_base, &frame).await? {
            ProxyCheckResult::Unsat { .. } => {
                final_result = (None, Some(scope.clone()));
                break;
            }
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let p_shared = extracted_values
                    .iter()
                    .find(|(k, _)| k == &mut_path_smt)
                    .map(|(_, v)| decode_extracted_smt_string(v))
                    .unwrap_or_default();

                if bundle.executable_leaves().is_empty() {
                    let msg = format!(
                        "Overlapping mutable filesystem bridge in workspace `{ws}` ({direction_label}, `{}` <-> `{}`): shared path `{p_shared}`",
                        env_mut.env_summary().action,
                        env_touch.env_summary().action,
                    );
                    final_result = (
                        Some((
                            p_shared,
                            CheckOutcome::SymbolicSat {
                                scope: scope.clone(),
                                required_len: 0,
                                reason: msg,
                                witness: None,
                            },
                        )),
                        Some(scope.clone()),
                    );
                    break;
                }

                // Re-check both sides independently with ExactOrBounded at p_shared.
                // For `fs:move`, split cleanly into (input.path == p_shared with concrete proxy-solved peer)
                // and (peer == p_shared substituted directly) so no free synthetic variable reaches replay.
                let check_side = async |env_b: &CompiledEnvBundle,
                                        principals: &[PrincipalSpec]|
                 -> Result<CheckOutcome> {
                    let is_move = classify_env_action(env_b).0 == EnvActionKind::FsMove;
                    let build_base = |peer_override: Option<&Term>, peer_as_var: bool| {
                        let mut s_asserts = Vec::new();
                        let peer_opt = if is_move {
                            if peer_as_var {
                                make_fs_move_peer_var(env_b, &mut s_asserts)
                            } else {
                                peer_override.cloned()
                            }
                        } else {
                            None
                        };
                        let th = build_theta_reg_asserts(env_b, reg, ws, peer_opt.as_ref(), None);
                        s_asserts.extend(th.asserts);
                        let mut p_disj = Term::from(false);
                        for spec in principals {
                            p_disj = term_factory::or(
                                p_disj,
                                bind_principal_term(
                                    env_b.symenv(),
                                    spec,
                                    ws,
                                    th.dbox_rec.as_ref(),
                                )
                                .map_err(Error::ConfigParse)?,
                            );
                        }
                        s_asserts.push(p_disj);
                        let inp = get_input_rec(env_b.symenv()).ok_or_else(|| {
                            Error::ConfigParse("missing context.input".to_string())
                        })?;
                        let inp_path = record_field_opt(&inp, "path").ok_or_else(|| {
                            Error::ConfigParse("missing context.input.path".to_string())
                        })?;
                        Ok::<(Vec<Term>, Term), Error>((s_asserts, inp_path))
                    };

                    let target_lit = Term::from(Attr::new(&p_shared));
                    if is_move {
                        // Branch A: input.path == p_shared, solve free peer via proxy before ExactOrBounded.
                        let (mut a_asserts, inp_path_a) = build_base(None, true)?;
                        a_asserts.push(term_factory::eq(inp_path_a, target_lit.clone()));
                        let branch_a = solve_private_plane_query_via_proxy(
                            bundle, env_b, a_asserts, &pp_config, true,
                        )
                        .await?;
                        if !matches!(branch_a, CheckOutcome::Proved { .. }) {
                            return Ok(branch_a);
                        }
                        // Branch B: peer == p_shared concretely substituted (zero free synthetic vars).
                        let (b_asserts, _inp_path_b) = build_base(Some(&target_lit), false)?;
                        let mut conj = env_b.decision_term(DecisionMode::HostStrict).clone();
                        for a in b_asserts {
                            conj = term_factory::and(conj, a);
                        }
                        let q_exact = CustomEnvQuery {
                            target_terms: vec![conj],
                            mode: EnvQueryMode::ExactOrBounded,
                            expected_decision: Some(DecisionKind::Allow),
                            expect_error: false,
                            expected_leaves: BTreeMap::new(),
                        };
                        return solve_env_custom_query(bundle, env_b, &q_exact, &pp_config).await;
                    }

                    let (mut s_asserts, inp_path) = build_base(None, false)?;
                    s_asserts.push(term_factory::eq(inp_path, target_lit));
                    let mut conj = env_b.decision_term(DecisionMode::HostStrict).clone();
                    for a in s_asserts {
                        conj = term_factory::and(conj, a);
                    }
                    let q_exact = CustomEnvQuery {
                        target_terms: vec![conj],
                        mode: EnvQueryMode::ExactOrBounded,
                        expected_decision: Some(DecisionKind::Allow),
                        expect_error: false,
                        expected_leaves: BTreeMap::new(),
                    };
                    solve_env_custom_query(bundle, env_b, &q_exact, &pp_config).await
                };

                let left_out = check_side(env_mut, mut_principals).await?;
                let right_out = check_side(env_touch, touch_principals).await?;
                match (&left_out, &right_out) {
                    (CheckOutcome::Proved { .. }, _) | (_, CheckOutcome::Proved { .. }) => {
                        blocked_paths.push(p_shared);
                        if attempt + 1 == max_refine {
                            final_result = (
                                Some((
                                    String::new(),
                                    CheckOutcome::Unknown {
                                        reason: format!(
                                            "temporal refinement of P4 in workspace `{ws}` exceeded {max_refine} spurious candidate paths"
                                        ),
                                    },
                                )),
                                Some(scope.clone()),
                            );
                        }
                    }
                    (CheckOutcome::Unknown { reason }, _)
                    | (_, CheckOutcome::Unknown { reason }) => {
                        final_result = (
                            Some((
                                p_shared,
                                CheckOutcome::Unknown {
                                    reason: reason.clone(),
                                },
                            )),
                            Some(scope.clone()),
                        );
                        break;
                    }
                    _ => {
                        let exact_scope = match &left_out {
                            CheckOutcome::SymbolicSat { scope, .. } => scope.clone(),
                            CheckOutcome::Counterexample { .. } => ProofScope::from_config(
                                &pp_config,
                                ProviderModelTier::None,
                                TierLevel::Tier2ExactDecidable,
                            ),
                            _ => scope.clone(),
                        };
                        let msg = format!(
                            "Overlapping mutable filesystem bridge in workspace `{ws}` ({direction_label}, `{}` <-> `{}`): shared path `{p_shared}`",
                            env_mut.env_summary().action,
                            env_touch.env_summary().action,
                        );
                        final_result = (
                            Some((
                                p_shared,
                                CheckOutcome::SymbolicSat {
                                    scope: exact_scope.clone(),
                                    required_len: 0,
                                    reason: msg,
                                    witness: None,
                                },
                            )),
                            Some(exact_scope),
                        );
                        break;
                    }
                }
            }
            ProxyCheckResult::Unknown { reason } => {
                final_result = (
                    Some((String::new(), CheckOutcome::Unknown { reason })),
                    None,
                );
                break;
            }
        }
    }

    proxy.clean_up().await;
    Ok(final_result)
}

/// Over-approximate `P4` check for `>6` wildcard agents (or regex-synthesis overflow),
/// paired with `cvc5` regex realizability verification and blocking clauses.
#[allow(clippy::too_many_arguments)]
async fn check_p4_overapprox_wildcards_for_pair(
    bundle: &CompiledDogwoodBundle,
    env_mut: &CompiledEnvBundle,
    env_touch: &CompiledEnvBundle,
    reg: &RegistryConsistencyConfig,
    ws: &str,
    priv_principals: &[PrincipalSpec],
    wildcard_is_mut: bool,
    exact_ids: &BTreeSet<String>,
    policy_literals: &BTreeSet<String>,
    config: &AnalysisConfig,
) -> Result<(Option<(String, String, CheckOutcome)>, Option<ProofScope>)> {
    if priv_principals.is_empty() {
        return Ok((None, None));
    }
    let mut pp_config = config.clone();
    pp_config.decision_mode = DecisionMode::HostStrict;
    let mut_dec = env_mut.decision_term(DecisionMode::HostStrict);
    let touch_dec = env_touch.decision_term(DecisionMode::HostStrict);
    if *mut_dec == Term::from(false) || *touch_dec == Term::from(false) {
        let s = ProofScope::from_config(
            &pp_config,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        );
        return Ok((None, Some(s)));
    }

    let role_list: Vec<String> = {
        let mut seeds = BTreeSet::new();
        for a in &reg.agents {
            if is_wildcard_agent_id(&a.id) {
                seeds.extend(a.direct_roles_for_workspace(Some(ws)));
            }
        }
        reg.expand_effective_roles(seeds.iter().map(String::as_str))
            .0
            .into_iter()
            .collect()
    };
    let role_ety = EntityTypeName::from_str("Box::Role")
        .map_err(|e| Error::ConfigParse(format!("invalid Box::Role: {e}")))?;
    let enabled_resources: Vec<&RegistryResourceEntry> =
        reg.resources.iter().filter(|r| r.enabled).collect();
    let dir_label = if wildcard_is_mut {
        "wildcard-mut/private-touch"
    } else {
        "private-mut/wildcard-touch"
    };

    let mut excluded: BTreeSet<String> = exact_ids.clone();
    excluded.extend(policy_literals.iter().cloned());

    let mut blocked_role_sets: Vec<BTreeSet<String>> = Vec::new();
    let scope = ProofScope::from_config(
        &pp_config,
        ProviderModelTier::None,
        TierLevel::Tier1AbstractOver,
    );

    struct P4WildcardSideOutput {
        asserts: Vec<Term>,
        theta: ThetaRegOutput,
        has_peer: bool,
        role_anchors: Vec<(String, String)>,
    }

    for _ in 0..64 {
        let build_side = |env_b: &CompiledEnvBundle,
                          side_pfx: &str,
                          is_wildcard: bool|
         -> std::result::Result<P4WildcardSideOutput, String> {
            let mut asserts = Vec::new();
            let allow_var = Term::Var(TermVar {
                id: format!("dw_anchor_pp_{side_pfx}_allow").into(),
                ty: TermType::Bool,
            });
            let path_var = Term::Var(TermVar {
                id: format!("dw_anchor_pp_{side_pfx}_path").into(),
                ty: TermType::String,
            });
            let dec = env_b.decision_term(DecisionMode::HostStrict);
            asserts.push(term_factory::eq(allow_var.clone(), dec.clone()));
            asserts.push(allow_var);

            let inp = get_input_rec(env_b.symenv())
                .ok_or_else(|| format!("missing context.input on `{}`", env_b.env_summary()))?;
            let inp_path = record_field_opt(&inp, "path")
                .ok_or_else(|| format!("missing context.input.path on `{}`", env_b.env_summary()))?;
            let peer_var = make_fs_move_peer_var(env_b, &mut asserts);
            if let Some(ref peer) = peer_var {
                asserts.push(term_factory::or(
                    term_factory::eq(path_var.clone(), inp_path.clone()),
                    term_factory::eq(path_var.clone(), peer.clone()),
                ));
            } else {
                asserts.push(term_factory::eq(path_var.clone(), inp_path.clone()));
            }
            asserts.push(starts_with_slash_or_tilde_term(&path_var));

            let anchor_pfx = format!("dw_anchor_pp_{side_pfx}");
            let theta =
                build_theta_reg_asserts(env_b, reg, ws, peer_var.as_ref(), Some(&anchor_pfx));
            let has_peer = peer_var.is_some();
            if theta.has_composite {
                let inp_anchor = Term::Var(TermVar {
                    id: format!("dw_anchor_pp_{side_pfx}_input_path").into(),
                    ty: TermType::String,
                });
                asserts.push(term_factory::eq(inp_anchor, inp_path));
                if let Some(peer) = peer_var {
                    let peer_anchor = Term::Var(TermVar {
                        id: format!("dw_anchor_pp_{side_pfx}_peer_path").into(),
                        ty: TermType::String,
                    });
                    asserts.push(term_factory::eq(peer_anchor, peer));
                }
            }
            asserts.extend(theta.asserts.iter().cloned());

            let mut role_anchors = Vec::new();
            if is_wildcard {
                let p_var = &env_b.symenv().request.principal;
                let r_var = &env_b.symenv().request.resource;
                let res_uid = entity_uid_for("Box::Resource", ws)?;
                asserts.push(term_factory::eq(r_var.clone(), Term::from(res_uid)));
                for ex in &excluded {
                    let ex_uid = entity_uid_for("Box::Agent", ex)?;
                    asserts.push(term_factory::not(term_factory::eq(
                        p_var.clone(),
                        Term::from(ex_uid),
                    )));
                }
                if let Some(dbox) = theta.dbox_rec.as_ref()
                    && let Some(dr) = record_field_opt(dbox, "direct_roles")
                {
                    asserts.push(term_factory::eq(
                        dr,
                        term_factory::set_of(std::iter::empty(), TermType::String),
                    ));
                }
                if let TermType::Entity { ety: p_ety } = p_var.type_of()
                    && let Some(anc_uf) = env_b.symenv().entities.ancestors_of_type(&p_ety, &role_ety)
                {
                    let anc_term = term_factory::app(anc_uf.clone(), p_var.clone());
                    let mut all_r_terms = Vec::with_capacity(role_list.len());
                    for rname in &role_list {
                        all_r_terms.push(Term::from(entity_uid_for("Box::Role", rname)?));
                    }
                    let all_r_set = term_factory::set_of(
                        all_r_terms,
                        TermType::Entity {
                            ety: role_ety.clone(),
                        },
                    );
                    asserts.push(term_factory::set_subset(anc_term.clone(), all_r_set));
                    for (i, rname) in role_list.iter().enumerate() {
                        let r_uid = entity_uid_for("Box::Role", rname)?;
                        let aid = format!("dw_anchor_pp_{side_pfx}_wr_{i}");
                        let av = Term::Var(TermVar {
                            id: aid.clone().into(),
                            ty: TermType::Bool,
                        });
                        asserts.push(term_factory::eq(
                            av,
                            term_factory::set_member(Term::from(r_uid), anc_term.clone()),
                        ));
                        role_anchors.push((rname.clone(), aid));
                    }
                    for blocked in &blocked_role_sets {
                        let mut all_present = Term::from(true);
                        for rname in blocked {
                            let r_uid = entity_uid_for("Box::Role", rname)?;
                            all_present = term_factory::and(
                                all_present,
                                term_factory::set_member(Term::from(r_uid), anc_term.clone()),
                            );
                        }
                        asserts.push(term_factory::not(all_present));
                    }
                }
            } else {
                let mut p_disj = Term::from(false);
                for spec in priv_principals {
                    p_disj = term_factory::or(
                        p_disj,
                        bind_principal_term(env_b.symenv(), spec, ws, theta.dbox_rec.as_ref())?,
                    );
                }
                asserts.push(p_disj);
            }
            Ok(P4WildcardSideOutput {
                asserts,
                theta,
                has_peer,
                role_anchors,
            })
        };

        let P4WildcardSideOutput {
            asserts: mut_asserts,
            theta: mut_theta,
            has_peer: mut_has_peer,
            role_anchors: mut_role_anchors,
        } = build_side(env_mut, "mut", wildcard_is_mut).map_err(Error::ConfigParse)?;
        let P4WildcardSideOutput {
            asserts: touch_asserts,
            theta: touch_theta,
            has_peer: touch_has_peer,
            role_anchors: touch_role_anchors,
        } = build_side(env_touch, "touch", !wildcard_is_mut).map_err(Error::ConfigParse)?;

        let mut_cap =
            capture_cedar_block(env_mut.build_query_asserts(mut_asserts), env_mut.symenv()).await?;
        let touch_cap = capture_cedar_block(
            env_touch.build_query_asserts(touch_asserts),
            env_touch.symenv(),
        )
        .await?;
        if let Some(reason) = mut_cap
            .short_circuited_unsupported
            .or(touch_cap.short_circuited_unsupported)
        {
            return Ok((
                Some((String::new(), String::new(), CheckOutcome::Unknown { reason })),
                None,
            ));
        }
        if mut_cap.short_circuited_unsat || touch_cap.short_circuited_unsat {
            return Ok((None, Some(scope)));
        }

        let mut builtins = BTreeSet::new();
        let mut_items = rename_cedar_block(&mut_cap.items, "priv_", &mut builtins);
        let touch_items = rename_cedar_block(&touch_cap.items, "pub_", &mut builtins);
        let schema = bundle.augmented_schema().as_ref();
        let mut_index = index_cedar_items_with_schema(&mut_items, schema);
        let touch_index = index_cedar_items_with_schema(&touch_items, schema);
        let compiled_base = CompiledBaseScript::compile(&format!(
            "{}{}",
            render_top_level_items(&mut_items),
            render_top_level_items(&touch_items),
        ))?;

        let mut_allow_smt = mut_index
            .var_smt("dw_anchor_pp_mut_allow")
            .map(|(s, _)| s.to_string())
            .ok_or_else(|| Error::Serialization("missing mut allow anchor".into()))?;
        let mut_path_smt = mut_index
            .var_smt("dw_anchor_pp_mut_path")
            .map(|(s, _)| s.to_string())
            .ok_or_else(|| Error::Serialization("missing mut path anchor".into()))?;
        let touch_allow_smt = touch_index
            .var_smt("dw_anchor_pp_touch_allow")
            .map(|(s, _)| s.to_string())
            .ok_or_else(|| Error::Serialization("missing touch allow anchor".into()))?;
        let touch_path_smt = touch_index
            .var_smt("dw_anchor_pp_touch_path")
            .map(|(s, _)| s.to_string())
            .ok_or_else(|| Error::Serialization("missing touch path anchor".into()))?;

        let proc_cfg = Cvc5ProcessConfig::from_analysis_config(&pp_config)?;
        let mut proxy = JoinedProxySolver::new(proc_cfg);
        let mut frame = proxy.begin_frame();
        frame
            .extension_script
            .push(format!("(assert {mut_allow_smt})"));
        frame
            .extension_script
            .push(format!("(assert {touch_allow_smt})"));
        frame
            .extension_script
            .push(format!("(assert (= {mut_path_smt} {touch_path_smt}))"));
        frame.extension_script.push(format!(
            "(assert (or (str.prefixof \"/\" {mut_path_smt}) (str.prefixof \"~/\" {mut_path_smt})))"
        ));

        if mut_theta.has_composite {
            let mut path_smts = Vec::new();
            if let Some((s, _)) = mut_index.var_smt("dw_anchor_pp_mut_input_path") {
                path_smts.push(s);
            }
            if mut_has_peer
                && let Some((s, _)) = mut_index.var_smt("dw_anchor_pp_mut_peer_path")
            {
                path_smts.push(s);
            }
            if let Err(err) = emit_composite_tag_exact_assertions(
                &mut frame,
                &mut_theta.composite_tag_anchors,
                &mut_index,
                &enabled_resources,
                &path_smts,
            ) {
                proxy.clean_up().await;
                return Ok((
                    Some((
                        String::new(),
                        String::new(),
                        CheckOutcome::Unknown { reason: err },
                    )),
                    None,
                ));
            }
        }
        if touch_theta.has_composite {
            let mut path_smts = Vec::new();
            if let Some((s, _)) = touch_index.var_smt("dw_anchor_pp_touch_input_path") {
                path_smts.push(s);
            }
            if touch_has_peer
                && let Some((s, _)) = touch_index.var_smt("dw_anchor_pp_touch_peer_path")
            {
                path_smts.push(s);
            }
            if let Err(err) = emit_composite_tag_exact_assertions(
                &mut frame,
                &touch_theta.composite_tag_anchors,
                &touch_index,
                &enabled_resources,
                &path_smts,
            ) {
                proxy.clean_up().await;
                return Ok((
                    Some((
                        String::new(),
                        String::new(),
                        CheckOutcome::Unknown { reason: err },
                    )),
                    None,
                ));
            }
        }

        frame.value_queries.push(mut_path_smt.clone());
        let (wc_index, wc_anchors) = if wildcard_is_mut {
            (&mut_index, &mut_role_anchors)
        } else {
            (&touch_index, &touch_role_anchors)
        };
        for (_, aid) in wc_anchors {
            if let Some((smt, _)) = wc_index.var_smt(aid) {
                frame.value_queries.push(smt.to_string());
            }
        }
        let res = proxy.execute_compiled_frame(&compiled_base, &frame).await?;
        proxy.clean_up().await;
        match res {
            ProxyCheckResult::Unsat { .. } => return Ok((None, Some(scope))),
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                let p_shared = extracted_values
                    .iter()
                    .find(|(k, _)| k == &mut_path_smt)
                    .map(|(_, v)| decode_extracted_smt_string(v))
                    .unwrap_or_default();
                let mut picked_roles = BTreeSet::new();
                for (rname, aid) in wc_anchors {
                    if let Some((smt, _)) = wc_index.var_smt(aid)
                        && extracted_values
                            .iter()
                            .any(|(k, v)| k == smt && v.trim() == "true")
                    {
                        picked_roles.insert(rname.clone());
                    }
                }
                if let Some(witness_id) = check_role_subset_realizable_by_wildcards(
                    reg,
                    ws,
                    &picked_roles,
                    exact_ids,
                    policy_literals,
                    &pp_config,
                )
                .await?
                {
                    let msg = format!(
                        "Overlapping mutable filesystem bridge in workspace `{ws}` ({dir_label}, wildcard witness `{witness_id}`, `{}` <-> `{}`): shared path `{p_shared}`",
                        env_mut.env_summary().action,
                        env_touch.env_summary().action,
                    );
                    return Ok((
                        Some((
                            witness_id,
                            p_shared,
                            CheckOutcome::SymbolicSat {
                                scope: scope.clone(),
                                required_len: 0,
                                reason: msg,
                                witness: None,
                            },
                        )),
                        Some(scope),
                    ));
                }
                blocked_role_sets.push(picked_roles);
            }
            ProxyCheckResult::Unknown { reason } => {
                return Ok((
                    Some((String::new(), String::new(), CheckOutcome::Unknown { reason })),
                    None,
                ));
            }
        }
    }
    Ok((
        Some((
            String::new(),
            String::new(),
            CheckOutcome::Unknown {
                reason: "P4 wildcard over-approximation refinement exceeded 64 iterations"
                    .to_string(),
            },
        )),
        Some(scope),
    ))
}

/// Evaluates exclusive private plane structural checks (`S1`–`S2`) and formal `cvc5` proofs
/// (`P1`–`P4`) in a single pass.
///
/// When `reg.has_private_plane_declarations()` is `false`, returns an empty evaluation with zero
/// solver invocations.
pub async fn evaluate_private_plane_consistency(
    bundle: &CompiledDogwoodBundle,
    reg: &RegistryConsistencyConfig,
    config: &AnalysisConfig,
) -> Result<PrivatePlaneCheckEvaluation> {
    evaluate_private_plane_consistency_with_exemptions(bundle, reg, &[], config).await
}

/// Evaluates exclusive private plane structural checks (`S1`–`S2`) and formal `cvc5` proofs
/// (`P1`–`P4`) in a single pass while honoring explicit `static_exemptions` (e.g. physical mount
/// isolation exemptions for `shell:spawn`).
pub async fn evaluate_private_plane_consistency_with_exemptions(
    bundle: &CompiledDogwoodBundle,
    reg: &RegistryConsistencyConfig,
    static_exemptions: &[StaticExemptionDecl],
    config: &AnalysisConfig,
) -> Result<PrivatePlaneCheckEvaluation> {
    let mut eval = PrivatePlaneCheckEvaluation::default();
    if !reg.has_private_plane_declarations() {
        return Ok(eval);
    }

    // Deterministic structural checks S1 & S2.
    run_private_plane_s1_s2(bundle, reg, config, &mut eval);

    let (all_ws, governed_ws) = collect_relevant_workspaces(bundle, reg);
    let policy_agent_lits = collect_policy_agent_literals(bundle);

    let exact_ids: BTreeSet<String> = reg
        .agents
        .iter()
        .filter(|a| !a.id.is_empty() && !is_wildcard_agent_id(&a.id))
        .map(|a| a.id.clone())
        .chain(
            reg.declared_agents
                .iter()
                .filter(|id| !id.is_empty() && !is_wildcard_agent_id(id))
                .cloned(),
        )
        .collect();

    let declared_channels: BTreeSet<String> = reg
        .resources
        .iter()
        .filter(|r| r.enabled && !r.exclusive_private)
        .flat_map(|r| r.matchers.iter())
        .filter_map(|m| m.trim().strip_prefix("channel:").map(str::to_string))
        .filter(|ch| !ch.is_empty())
        .collect();

    let all_excl_or_priv_ep: Vec<&RegistryResourceEntry> = reg
        .resources
        .iter()
        .filter(|r| r.enabled && (r.exclusive_private || r.private_endpoint))
        .collect();
    let all_shared: Vec<&RegistryResourceEntry> = reg
        .resources
        .iter()
        .filter(|r| r.enabled && r.shared)
        .collect();

    let mut pp_config = config.clone();
    pp_config.decision_mode = DecisionMode::HostStrict;

    let build_exact_spec = |agent: &RegistryAgentEntry, ws: &str| -> PrincipalSpec {
        let direct_roles = agent.direct_roles_for_workspace(Some(ws));
        let (effective_roles, _) =
            reg.expand_effective_roles(direct_roles.iter().map(String::as_str));
        PrincipalSpec {
            label: agent.id.clone(),
            agent_id: agent.id.clone(),
            direct_roles,
            effective_roles,
        }
    };

    let build_priv_principals = |ws: &str| -> Vec<PrincipalSpec> {
        reg.agents
            .iter()
            .filter(|a| {
                !a.id.is_empty()
                    && !is_wildcard_agent_id(&a.id)
                    && matches!(
                        resolve_declared_agent_plane(a),
                        Ok(Some(RegistryAgentPlane::Private))
                    )
                    && agent_in_workspace(a, ws)
            })
            .map(|a| build_exact_spec(a, ws))
            .collect()
    };

    let mut pub_principals_cache: BTreeMap<String, (Vec<PrincipalSpec>, bool)> = BTreeMap::new();
    for ws in &all_ws {
        let mut list = Vec::new();
        for agent in &reg.agents {
            if agent.id.is_empty() || is_wildcard_agent_id(&agent.id) {
                continue;
            }
            if matches!(
                resolve_declared_agent_plane(agent),
                Ok(Some(RegistryAgentPlane::Private))
            ) {
                continue;
            }
            if agent_in_workspace(agent, ws) {
                list.push(build_exact_spec(agent, ws));
            }
        }
        // Policy literal agents matching wildcard patterns (not exact IDs).
        for lit in &policy_agent_lits {
            if exact_ids.contains(lit) {
                continue;
            }
            if let Some(resolved) = reg.resolve_agent(lit, Some(ws))
                && matches!(resolved.match_kind, AgentMatchKind::WildcardFallback { .. })
            {
                list.push(PrincipalSpec {
                    label: lit.clone(),
                    agent_id: lit.clone(),
                    direct_roles: BTreeSet::new(),
                    effective_roles: resolved.effective_roles,
                });
            }
        }
        // Dynamic non-literal wildcard intersections synthesized via cvc5 regexes.
        let (synth, need_overapprox) = synthesize_wildcard_intersection_principals(
            reg,
            ws,
            &exact_ids,
            &policy_agent_lits,
            &pp_config,
            &mut eval.warnings,
        )
        .await?;
        let mut seen_eff: BTreeSet<(bool, String)> = BTreeSet::new();
        for existing in &list {
            seen_eff.insert((false, existing.agent_id.clone()));
        }
        for spec in synth {
            if seen_eff.insert((true, spec.agent_id.clone())) {
                list.push(spec);
            }
        }
        pub_principals_cache.insert(ws.clone(), (list, need_overapprox));
    }

    // Per-workspace isolation checks P1, P2, P3, P4.
    for ws in &governed_ws {
        let priv_principals = build_priv_principals(ws);
        let (pub_principals, need_wildcard_overapprox) =
            pub_principals_cache.get(ws).cloned().unwrap_or_default();
        let ws_priv_eps: Vec<&RegistryResourceEntry> = reg
            .resources
            .iter()
            .filter(|r| r.enabled && r.private_endpoint && resource_in_workspace(r, ws))
            .collect();
        let ws_shared: Vec<&RegistryResourceEntry> = all_shared
            .iter()
            .copied()
            .filter(|r| resource_in_workspace(r, ws))
            .collect();

        // ----- P1: private agents zero external egress, cross-plane A2A, shell:spawn -----
        for priv_a in &priv_principals {
            for env_bundle in bundle.envs() {
                if !bundle.env_has_decision_sig(env_bundle) {
                    continue;
                }
                let (act_kind, _) = classify_env_action(env_bundle);
                match act_kind {
                    EnvActionKind::HttpRequest
                    | EnvActionKind::NetConnect
                    | EnvActionKind::WebSocketConnect
                    | EnvActionKind::McpCall
                    | EnvActionKind::NamespacedMcp => {
                        let mut asserts = Vec::new();
                        let theta = build_theta_reg_asserts(env_bundle, reg, ws, None, None);
                        asserts.extend(theta.asserts);
                        let p_bind = bind_principal_term(
                            env_bundle.symenv(),
                            priv_a,
                            ws,
                            theta.dbox_rec.as_ref(),
                        )
                        .map_err(Error::ConfigParse)?;
                        asserts.push(p_bind);
                        let allowed_ep = allowed_priv_endpoint_term(env_bundle, &ws_priv_eps);
                        asserts.push(term_factory::not(allowed_ep));

                        let outcome =
                            solve_private_plane_query(bundle, env_bundle, asserts, &pp_config)
                                .await?;
                        match &outcome {
                            CheckOutcome::Proved { scope } => {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p1", scope);
                            }
                            CheckOutcome::Counterexample { .. }
                            | CheckOutcome::SymbolicSat { .. } => {
                                if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                    record_scope_entry(&mut eval.dimension_scopes, "private_plane.p1", scope);
                                }
                                let act_name = env_bundle.env().action().to_string();
                                let msg = format!(
                                    "Private agent `{}` in workspace `{ws}` can perform unauthorized external egress on `{act_name}`",
                                    priv_a.agent_id
                                );
                                push_private_plane_issue(
                                    &mut eval,
                                    PerimeterDimension::Network,
                                    env_bundle.env_summary().clone(),
                                    format!(
                                        "private_plane:private_agent_external_egress:{}:{act_name}",
                                        priv_a.agent_id
                                    ),
                                    msg,
                                    outcome,
                                    Vec::new(),
                                );
                            }
                            CheckOutcome::Unknown { reason } => {
                                eval.warnings.push(format!(
                                    "P1 returned unknown for `{}` @ `{}`: {reason}",
                                    priv_a.agent_id,
                                    env_bundle.env_summary().action
                                ));
                                let act_name = env_bundle.env().action().to_string();
                                push_private_plane_issue(
                                    &mut eval,
                                    PerimeterDimension::Network,
                                    env_bundle.env_summary().clone(),
                                    format!(
                                        "private_plane:private_agent_external_egress:{}:{act_name}",
                                        priv_a.agent_id
                                    ),
                                    format!("P1 inconclusive: {reason}"),
                                    outcome,
                                    Vec::new(),
                                );
                            }
                        }
                    }
                    EnvActionKind::AgentMessage | EnvActionKind::AgentHandoff => {
                        let Some(inp) = get_input_rec(env_bundle.symenv()) else {
                            continue;
                        };
                        let Some(to_group_t) = record_field_opt(&inp, "to_group") else {
                            continue;
                        };
                        let Some(to_agent_t) = record_field_opt(&inp, "to_agent") else {
                            continue;
                        };
                        let mut asserts = Vec::new();
                        let theta = build_theta_reg_asserts(env_bundle, reg, ws, None, None);
                        asserts.extend(theta.asserts);
                        let p_bind = bind_principal_term(
                            env_bundle.symenv(),
                            priv_a,
                            ws,
                            theta.dbox_rec.as_ref(),
                        )
                        .map_err(Error::ConfigParse)?;
                        asserts.push(p_bind);

                        let mut same_agent_disj = Term::from(false);
                        for target in &priv_principals {
                            same_agent_disj = term_factory::or(
                                same_agent_disj,
                                term_factory::eq(
                                    to_agent_t.clone(),
                                    Term::from(Attr::new(&target.agent_id)),
                                ),
                            );
                        }
                        let same_plane = term_factory::and(
                            term_factory::eq(to_group_t, Term::from(Attr::new(ws))),
                            same_agent_disj,
                        );
                        let permitted_target = if act_kind == EnvActionKind::AgentMessage
                            && !declared_channels.is_empty()
                        {
                            let mut has_ch = Term::from(false);
                            if let Some(dbox) = theta.dbox_rec.as_ref()
                                && let Some(sc_term) = record_field_opt(dbox, "scoped_channels")
                            {
                                // scoped_channels is mandatory Set<String> (never Option).
                                for ch in &declared_channels {
                                    has_ch = term_factory::or(
                                        has_ch,
                                        term_factory::set_member(
                                            Term::from(Attr::new(ch)),
                                            sc_term.clone(),
                                        ),
                                    );
                                }
                            }
                            term_factory::or(same_plane, has_ch)
                        } else {
                            same_plane
                        };
                        asserts.push(term_factory::not(permitted_target));

                        let outcome =
                            solve_private_plane_query(bundle, env_bundle, asserts, &pp_config)
                                .await?;
                        match &outcome {
                            CheckOutcome::Proved { scope } => {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p1", scope);
                            }
                            CheckOutcome::Counterexample { .. }
                            | CheckOutcome::SymbolicSat { .. } => {
                                if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                    record_scope_entry(&mut eval.dimension_scopes, "private_plane.p1", scope);
                                }
                                let act_name = env_bundle.env().action().to_string();
                                let msg = format!(
                                    "Private agent `{}` in workspace `{ws}` can perform cross-plane A2A `{act_name}` outside private plane `{ws}`",
                                    priv_a.agent_id
                                );
                                push_private_plane_issue(
                                    &mut eval,
                                    PerimeterDimension::Network,
                                    env_bundle.env_summary().clone(),
                                    format!(
                                        "private_plane:private_agent_cross_plane_a2a:{}:{act_name}",
                                        priv_a.agent_id
                                    ),
                                    msg,
                                    outcome,
                                    Vec::new(),
                                );
                            }
                            CheckOutcome::Unknown { reason } => {
                                eval.warnings.push(format!(
                                    "P1 A2A returned unknown for `{}`: {reason}",
                                    priv_a.agent_id
                                ));
                                let act_name = env_bundle.env().action().to_string();
                                push_private_plane_issue(
                                    &mut eval,
                                    PerimeterDimension::Network,
                                    env_bundle.env_summary().clone(),
                                    format!(
                                        "private_plane:private_agent_cross_plane_a2a:{}:{act_name}",
                                        priv_a.agent_id
                                    ),
                                    format!("P1 A2A inconclusive: {reason}"),
                                    outcome,
                                    Vec::new(),
                                );
                            }
                        }
                    }
                    EnvActionKind::ShellSpawn => {
                        if is_shell_spawn_exempted(static_exemptions, ws, &priv_a.agent_id) {
                            continue;
                        }
                        let mut asserts = Vec::new();
                        let theta = build_theta_reg_asserts(env_bundle, reg, ws, None, None);
                        asserts.extend(theta.asserts);
                        let p_bind = bind_principal_term(
                            env_bundle.symenv(),
                            priv_a,
                            ws,
                            theta.dbox_rec.as_ref(),
                        )
                        .map_err(Error::ConfigParse)?;
                        asserts.push(p_bind);
                        let outcome =
                            solve_private_plane_query(bundle, env_bundle, asserts, &pp_config)
                                .await?;
                        match &outcome {
                            CheckOutcome::Proved { scope } => {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p1", scope);
                            }
                            CheckOutcome::Counterexample { .. }
                            | CheckOutcome::SymbolicSat { .. } => {
                                if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                    record_scope_entry(&mut eval.dimension_scopes, "private_plane.p1", scope);
                                }
                                let msg = format!(
                                    "Private agent `{}` in workspace `{ws}` is permitted unconfined `shell:spawn` without physical mount exemption",
                                    priv_a.agent_id
                                );
                                push_private_plane_issue(
                                    &mut eval,
                                    PerimeterDimension::Resource,
                                    env_bundle.env_summary().clone(),
                                    format!(
                                        "private_plane:unconfined_shell_spawn:private:{}",
                                        priv_a.agent_id
                                    ),
                                    msg,
                                    outcome,
                                    Vec::new(),
                                );
                            }
                            CheckOutcome::Unknown { reason } => {
                                eval.warnings.push(format!(
                                    "P1 shell:spawn returned unknown for `{}`: {reason}",
                                    priv_a.agent_id
                                ));
                                push_private_plane_issue(
                                    &mut eval,
                                    PerimeterDimension::Resource,
                                    env_bundle.env_summary().clone(),
                                    format!(
                                        "private_plane:unconfined_shell_spawn:private:{}",
                                        priv_a.agent_id
                                    ),
                                    format!("P1 shell:spawn inconclusive: {reason}"),
                                    outcome,
                                    Vec::new(),
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }

            // ----- P3: private agents zero shared=true external store bridge -----
            for sh_res in &ws_shared {
                for env_bundle in bundle.envs() {
                    if !bundle.env_has_decision_sig(env_bundle) {
                        continue;
                    }
                    let (act_kind, _) = classify_env_action(env_bundle);
                    if !matches!(
                        act_kind,
                        EnvActionKind::HttpRequest
                            | EnvActionKind::NetConnect
                            | EnvActionKind::WebSocketConnect
                    ) {
                        continue;
                    }
                    let (m_target, used_comp) = match_resource_for_env_term(
                        env_bundle,
                        sh_res,
                        None,
                        GlobApproxMode::OverApproxTarget,
                    );
                    if m_target == Term::from(false) {
                        continue;
                    }
                    let mut asserts = Vec::new();
                    let theta = build_theta_reg_asserts(env_bundle, reg, ws, None, None);
                    asserts.extend(theta.asserts);
                    let p_bind = bind_principal_term(
                        env_bundle.symenv(),
                        priv_a,
                        ws,
                        theta.dbox_rec.as_ref(),
                    )
                    .map_err(Error::ConfigParse)?;
                    asserts.push(p_bind);
                    asserts.push(m_target);

                    let mut outcome =
                        solve_private_plane_query(bundle, env_bundle, asserts, &pp_config).await?;
                    if used_comp
                        && matches!(
                            outcome,
                            CheckOutcome::Counterexample { .. }
                            | CheckOutcome::SymbolicSat { .. }
                        )
                    {
                        outcome = refine_composite_target_with_smt_regex(
                            bundle, env_bundle, reg, ws, priv_a, sh_res, &pp_config,
                        )
                        .await?;
                    }
                    match &outcome {
                        CheckOutcome::Proved { scope } => {
                            record_scope_entry(&mut eval.dimension_scopes, "private_plane.p3", scope);
                        }
                        CheckOutcome::Counterexample { .. }
                        | CheckOutcome::SymbolicSat { .. } => {
                            if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p3", scope);
                            }
                            let msg = format!(
                                "Private agent `{}` in workspace `{ws}` can bridge to shared store `{}` via `{}`",
                                priv_a.agent_id,
                                sh_res.id,
                                env_bundle.env_summary().action
                            );
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Network,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:shared_store_bridge:{}:{}",
                                    priv_a.agent_id, sh_res.id
                                ),
                                msg,
                                outcome,
                                Vec::new(),
                            );
                        }
                        CheckOutcome::Unknown { reason } => {
                            eval.warnings.push(format!(
                                "P3 returned unknown for `{}` -> `{}`: {reason}",
                                priv_a.agent_id, sh_res.id
                            ));
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Network,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:shared_store_bridge:{}:{}",
                                    priv_a.agent_id, sh_res.id
                                ),
                                format!("P3 inconclusive: {reason}"),
                                outcome,
                                Vec::new(),
                            );
                        }
                    }
                }
            }
        }

        // ----- P2: public/wildcard agents zero exclusive_private & private_endpoint access -----
        for pub_a in &pub_principals {
            for env_bundle in bundle.envs() {
                if !bundle.env_has_decision_sig(env_bundle) {
                    continue;
                }
                let (act_kind, _) = classify_env_action(env_bundle);
                if act_kind == EnvActionKind::ShellSpawn
                    && !is_shell_spawn_exempted(static_exemptions, ws, &pub_a.agent_id)
                {
                    let mut asserts = Vec::new();
                    let theta = build_theta_reg_asserts(env_bundle, reg, ws, None, None);
                    asserts.extend(theta.asserts);
                    let p_bind = bind_principal_term(
                        env_bundle.symenv(),
                        pub_a,
                        ws,
                        theta.dbox_rec.as_ref(),
                    )
                    .map_err(Error::ConfigParse)?;
                    asserts.push(p_bind);
                    let outcome =
                        solve_private_plane_query(bundle, env_bundle, asserts, &pp_config).await?;
                    match &outcome {
                        CheckOutcome::Proved { scope } => {
                            record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                        }
                        CheckOutcome::Counterexample { .. }
                        | CheckOutcome::SymbolicSat { .. } => {
                            if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                            }
                            let msg = format!(
                                "Public/wildcard agent `{}` in workspace `{ws}` is permitted unconfined `shell:spawn` without physical mount exemption",
                                pub_a.label
                            );
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Resource,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:unconfined_shell_spawn:public:{}",
                                    pub_a.label
                                ),
                                msg,
                                outcome,
                                Vec::new(),
                            );
                        }
                        CheckOutcome::Unknown { reason } => {
                            eval.warnings.push(format!(
                                "P2 shell:spawn returned unknown for `{}`: {reason}",
                                pub_a.label
                            ));
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Resource,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:unconfined_shell_spawn:public:{}",
                                    pub_a.label
                                ),
                                format!("P2 shell:spawn inconclusive: {reason}"),
                                outcome,
                                Vec::new(),
                            );
                        }
                    }
                }

                if !matches!(
                    act_kind,
                    EnvActionKind::FsRead
                        | EnvActionKind::FsWrite
                        | EnvActionKind::FsDelete
                        | EnvActionKind::FsMove
                        | EnvActionKind::FsOther
                        | EnvActionKind::ShellExec
                        | EnvActionKind::ShellSpawn
                        | EnvActionKind::HttpRequest
                        | EnvActionKind::NetConnect
                        | EnvActionKind::WebSocketConnect
                        | EnvActionKind::McpCall
                        | EnvActionKind::NamespacedMcp
                ) {
                    continue;
                }

                for excl_res in &all_excl_or_priv_ep {
                    let mut asserts = Vec::new();
                    let peer_var = make_fs_move_peer_var(env_bundle, &mut asserts);
                    let (m_target, used_comp) = match_resource_for_env_term(
                        env_bundle,
                        excl_res,
                        peer_var.as_ref(),
                        GlobApproxMode::OverApproxTarget,
                    );
                    if m_target == Term::from(false) {
                        continue;
                    }
                    let theta =
                        build_theta_reg_asserts(env_bundle, reg, ws, peer_var.as_ref(), None);
                    asserts.extend(theta.asserts);
                    let p_bind = bind_principal_term(
                        env_bundle.symenv(),
                        pub_a,
                        ws,
                        theta.dbox_rec.as_ref(),
                    )
                    .map_err(Error::ConfigParse)?;
                    asserts.push(p_bind);
                    asserts.push(m_target);

                    let mut outcome =
                        solve_private_plane_query(bundle, env_bundle, asserts, &pp_config).await?;
                    if used_comp
                        && matches!(
                            outcome,
                            CheckOutcome::Counterexample { .. }
                            | CheckOutcome::SymbolicSat { .. }
                        )
                    {
                        outcome = refine_composite_target_with_smt_regex(
                            bundle, env_bundle, reg, ws, pub_a, excl_res, &pp_config,
                        )
                        .await?;
                    }
                    match &outcome {
                        CheckOutcome::Proved { scope } => {
                            record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                        }
                        CheckOutcome::Counterexample { .. }
                        | CheckOutcome::SymbolicSat { .. } => {
                            if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                            }
                            let msg = format!(
                                "Public/wildcard agent `{}` in workspace `{ws}` can access exclusive/private-endpoint resource `{}` via `{}`",
                                pub_a.label,
                                excl_res.id,
                                env_bundle.env_summary().action
                            );
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Resource,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:public_access_to_exclusive_resource:{}:{}",
                                    pub_a.label, excl_res.id
                                ),
                                msg,
                                outcome,
                                Vec::new(),
                            );
                        }
                        CheckOutcome::Unknown { reason } => {
                            eval.warnings.push(format!(
                                "P2 returned unknown for `{}` -> `{}`: {reason}",
                                pub_a.label, excl_res.id
                            ));
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Resource,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:public_access_to_exclusive_resource:{}:{}",
                                    pub_a.label, excl_res.id
                                ),
                                format!("P2 inconclusive: {reason}"),
                                outcome,
                                Vec::new(),
                            );
                        }
                    }
                }
            }
        }

        // Over-approx wildcard P2 pass when >6 wildcard entries prevented eager enumeration.
        if need_wildcard_overapprox {
            for env_bundle in bundle.envs() {
                if !bundle.env_has_decision_sig(env_bundle) {
                    continue;
                }
                for excl_res in &all_excl_or_priv_ep {
                    let (outcome, witness_opt) = check_p2_overapprox_wildcards_for_env(
                        bundle,
                        env_bundle,
                        reg,
                        ws,
                        excl_res,
                        &exact_ids,
                        &policy_agent_lits,
                        &pp_config,
                    )
                    .await?;
                    match &outcome {
                        CheckOutcome::Proved { scope } => {
                            record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                        }
                        CheckOutcome::Counterexample { .. }
                        | CheckOutcome::SymbolicSat { .. } => {
                            if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                            }
                            let w_label = witness_opt.unwrap_or_else(|| "wildcard".to_string());
                            let msg = format!(
                                "Wildcard intersection agent `{w_label}` in workspace `{ws}` can access exclusive/private-endpoint resource `{}` via `{}`",
                                excl_res.id,
                                env_bundle.env_summary().action
                            );
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Resource,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:public_access_to_exclusive_resource:{w_label}:{}",
                                    excl_res.id
                                ),
                                msg,
                                outcome,
                                Vec::new(),
                            );
                        }
                        CheckOutcome::Unknown { reason } => {
                            eval.warnings.push(format!(
                                "P2 wildcard over-approx inconclusive for `{}`: {reason}",
                                excl_res.id
                            ));
                        }
                    }
                }
            }
        }

        // ----- P4: Dual-block JoinedProxySolver zero overlapping mutable fs bridge -----
        let mut_envs: Vec<&CompiledEnvBundle> = bundle
            .envs()
            .iter()
            .filter(|e| {
                bundle.env_has_decision_sig(e)
                    && matches!(
                        classify_env_action(e).0,
                        EnvActionKind::FsWrite | EnvActionKind::FsMove | EnvActionKind::FsDelete
                    )
                    && *e.decision_term(DecisionMode::HostStrict) != Term::from(false)
            })
            .collect();
        let touch_envs: Vec<&CompiledEnvBundle> = bundle
            .envs()
            .iter()
            .filter(|e| {
                bundle.env_has_decision_sig(e)
                    && matches!(
                        classify_env_action(e).0,
                        EnvActionKind::FsRead
                            | EnvActionKind::FsWrite
                            | EnvActionKind::FsMove
                            | EnvActionKind::FsDelete
                    )
                    && *e.decision_term(DecisionMode::HostStrict) != Term::from(false)
            })
            .collect();

        if !priv_principals.is_empty() && (!pub_principals.is_empty() || need_wildcard_overapprox) {
            let mut reported_p4_ws = false;
            for env_mut in &mut_envs {
                if reported_p4_ws {
                    break;
                }
                for env_touch in &touch_envs {
                    if reported_p4_ws {
                        break;
                    }
                    let same_action = env_mut.env().action() == env_touch.env().action();
                    if !pub_principals.is_empty() {
                        let directions: Vec<(&[PrincipalSpec], &[PrincipalSpec], &str)> =
                            if same_action {
                                vec![(&priv_principals, &pub_principals, "private-mut/public-touch")]
                            } else {
                                vec![
                                    (&priv_principals, &pub_principals, "private-mut/public-touch"),
                                    (&pub_principals, &priv_principals, "public-mut/private-touch"),
                                ]
                            };
                        for (mut_ps, touch_ps, dir_label) in directions {
                            let (hit, scope_opt) = check_p4_action_pair(
                                bundle, env_mut, env_touch, reg, ws, mut_ps, touch_ps, dir_label,
                                &pp_config,
                            )
                            .await?;
                            if let Some(ref s) = scope_opt {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p4", s);
                            }
                            if let Some((p_shared, outcome)) = hit {
                                let is_unknown = matches!(outcome, CheckOutcome::Unknown { .. });
                                let msg = if is_unknown {
                                    format!("P4 check inconclusive in workspace `{ws}`: {outcome:?}")
                                } else {
                                    format!(
                                        "Overlapping mutable filesystem bridge in workspace `{ws}` ({dir_label}, `{}` <-> `{}`): shared path `{p_shared}`",
                                        env_mut.env_summary().action,
                                        env_touch.env_summary().action,
                                    )
                                };
                                push_private_plane_issue(
                                    &mut eval,
                                    PerimeterDimension::Resource,
                                    env_mut.env_summary().clone(),
                                    format!("private_plane:overlapping_mutable_fs_bridge:{ws}"),
                                    msg,
                                    outcome,
                                    Vec::new(),
                                );
                                if !is_unknown {
                                    reported_p4_ws = true;
                                    break;
                                }
                            }
                        }
                    }
                    if !reported_p4_ws && need_wildcard_overapprox {
                        let wc_dirs: Vec<bool> = if same_action {
                            vec![false]
                        } else {
                            vec![false, true]
                        };
                        for wildcard_is_mut in wc_dirs {
                            let (hit, scope_opt) = check_p4_overapprox_wildcards_for_pair(
                                bundle,
                                env_mut,
                                env_touch,
                                reg,
                                ws,
                                &priv_principals,
                                wildcard_is_mut,
                                &exact_ids,
                                &policy_agent_lits,
                                &pp_config,
                            )
                            .await?;
                            if let Some(ref s) = scope_opt {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p4", s);
                            }
                            if let Some((w_id, p_shared, outcome)) = hit {
                                let is_unknown = matches!(outcome, CheckOutcome::Unknown { .. });
                                let dir_label = if wildcard_is_mut {
                                    "wildcard-mut/private-touch"
                                } else {
                                    "private-mut/wildcard-touch"
                                };
                                let msg = if is_unknown {
                                    format!(
                                        "P4 wildcard over-approx inconclusive in workspace `{ws}`: {outcome:?}"
                                    )
                                } else {
                                    format!(
                                        "Overlapping mutable filesystem bridge in workspace `{ws}` ({dir_label}, wildcard witness `{w_id}`, `{}` <-> `{}`): shared path `{p_shared}`",
                                        env_mut.env_summary().action,
                                        env_touch.env_summary().action,
                                    )
                                };
                                push_private_plane_issue(
                                    &mut eval,
                                    PerimeterDimension::Resource,
                                    env_mut.env_summary().clone(),
                                    format!("private_plane:overlapping_mutable_fs_bridge:{ws}"),
                                    msg,
                                    outcome,
                                    Vec::new(),
                                );
                                if !is_unknown {
                                    reported_p4_ws = true;
                                    break;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Cross-workspace P2 checks (W' not in resource's declared workspace scope).
    for excl_res in &all_excl_or_priv_ep {
        if resource_is_global(excl_res) {
            continue;
        }
        for other_ws in &all_ws {
            if resource_in_workspace(excl_res, other_ws) {
                continue;
            }
            let mut cross_agents: Vec<PrincipalSpec> = reg
                .agents
                .iter()
                .filter(|a| {
                    !a.id.is_empty() && !is_wildcard_agent_id(&a.id) && agent_in_workspace(a, other_ws)
                })
                .map(|a| build_exact_spec(a, other_ws))
                .collect();
            let (cross_pub_principals, cross_need_overapprox) =
                pub_principals_cache.get(other_ws).cloned().unwrap_or_default();
            let mut seen_cross: BTreeSet<String> =
                cross_agents.iter().map(|a| a.agent_id.clone()).collect();
            for p in cross_pub_principals {
                if seen_cross.insert(p.agent_id.clone()) {
                    cross_agents.push(p);
                }
            }
            for cross_a in &cross_agents {
                for env_bundle in bundle.envs() {
                    if !bundle.env_has_decision_sig(env_bundle) {
                        continue;
                    }
                    let mut asserts = Vec::new();
                    let peer_var = make_fs_move_peer_var(env_bundle, &mut asserts);
                    let (m_target, used_comp) = match_resource_for_env_term(
                        env_bundle,
                        excl_res,
                        peer_var.as_ref(),
                        GlobApproxMode::OverApproxTarget,
                    );
                    if m_target == Term::from(false) {
                        continue;
                    }
                    let theta =
                        build_theta_reg_asserts(env_bundle, reg, other_ws, peer_var.as_ref(), None);
                    asserts.extend(theta.asserts);
                    let p_bind = bind_principal_term(
                        env_bundle.symenv(),
                        cross_a,
                        other_ws,
                        theta.dbox_rec.as_ref(),
                    )
                    .map_err(Error::ConfigParse)?;
                    asserts.push(p_bind);
                    asserts.push(m_target);

                    let mut outcome =
                        solve_private_plane_query(bundle, env_bundle, asserts, &pp_config).await?;
                    if used_comp
                        && matches!(
                            outcome,
                            CheckOutcome::Counterexample { .. }
                            | CheckOutcome::SymbolicSat { .. }
                        )
                    {
                        outcome = refine_composite_target_with_smt_regex(
                            bundle, env_bundle, reg, other_ws, cross_a, excl_res, &pp_config,
                        )
                        .await?;
                    }
                    match &outcome {
                        CheckOutcome::Proved { scope } => {
                            record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                        }
                        CheckOutcome::Counterexample { .. }
                        | CheckOutcome::SymbolicSat { .. } => {
                            if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                            }
                            let msg = format!(
                                "Cross-workspace agent `{}` in workspace `{other_ws}` can access exclusive/private-endpoint resource `{}` via `{}`",
                                cross_a.agent_id,
                                excl_res.id,
                                env_bundle.env_summary().action
                            );
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Resource,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:public_access_to_exclusive_resource:{}:{}",
                                    cross_a.agent_id, excl_res.id
                                ),
                                msg,
                                outcome,
                                Vec::new(),
                            );
                        }
                        CheckOutcome::Unknown { reason } => {
                            eval.warnings.push(format!(
                                "P2 cross-workspace returned unknown for `{}` ({other_ws}) -> `{}`: {reason}",
                                cross_a.agent_id, excl_res.id
                            ));
                        }
                    }
                }
            }
            if cross_need_overapprox {
                for env_bundle in bundle.envs() {
                    if !bundle.env_has_decision_sig(env_bundle) {
                        continue;
                    }
                    let (outcome, witness_opt) = check_p2_overapprox_wildcards_for_env(
                        bundle,
                        env_bundle,
                        reg,
                        other_ws,
                        excl_res,
                        &exact_ids,
                        &policy_agent_lits,
                        &pp_config,
                    )
                    .await?;
                    match &outcome {
                        CheckOutcome::Proved { scope } => {
                            record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                        }
                        CheckOutcome::Counterexample { .. }
                        | CheckOutcome::SymbolicSat { .. } => {
                            if let CheckOutcome::SymbolicSat { scope, .. } = &outcome {
                                record_scope_entry(&mut eval.dimension_scopes, "private_plane.p2", scope);
                            }
                            let w_label = witness_opt.unwrap_or_else(|| "wildcard".to_string());
                            let msg = format!(
                                "Cross-workspace wildcard intersection agent `{w_label}` in workspace `{other_ws}` can access exclusive/private-endpoint resource `{}` via `{}`",
                                excl_res.id,
                                env_bundle.env_summary().action
                            );
                            push_private_plane_issue(
                                &mut eval,
                                PerimeterDimension::Resource,
                                env_bundle.env_summary().clone(),
                                format!(
                                    "private_plane:public_access_to_exclusive_resource:{w_label}:{}",
                                    excl_res.id
                                ),
                                msg,
                                outcome,
                                Vec::new(),
                            );
                        }
                        CheckOutcome::Unknown { reason } => {
                            eval.warnings.push(format!(
                                "P2 cross-workspace wildcard over-approx inconclusive in `{other_ws}` for `{}`: {reason}",
                                excl_res.id
                            ));
                        }
                    }
                }
            }
        }
    }

    Ok(eval)
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::path::PathBuf;

    use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
    use grimsel_symcc::WitnessStatus;

    use super::*;
    use crate::report::ValidateReport;

    fn fixture_dir(rel: &str) -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures")
            .join(rel)
    }

    fn load_fixture_with(
        rel: &str,
        events_file: &str,
        providers_file: Option<&str>,
        cfg: &AnalysisConfig,
    ) -> (CompiledDogwoodBundle, PerimeterConfig) {
        let dir = fixture_dir(rel);
        let schema_src = fs::read_to_string(dir.join("actions.cedarschema")).expect("读 schema");
        let events_src = fs::read_to_string(dir.join(events_file)).expect("读 events");
        let pol_src = fs::read_to_string(dir.join("policies.dw")).expect("读 policies");
        let perim_src = fs::read_to_string(dir.join("perimeter.json")).expect("读 perimeter");

        let policy_schema = PolicySchema::from_cedarschema_str(&schema_src).expect("解析 schema");
        let mut builder = ServiceSchema::builder().event_schema_str(&events_src);
        if let Some(pf) = providers_file {
            let decls = ProviderDeclarations::from_json_file(dir.join(pf)).expect("读 providers");
            builder = builder.providers(decls);
        }
        let service_schema = builder.build().expect("构建 service schema");
        let bundle =
            CompiledDogwoodBundle::from_source(&pol_src, &service_schema, &policy_schema, cfg)
                .expect("编译夹具策略成功");
        let perimeter: PerimeterConfig = serde_json::from_str(&perim_src).expect("解析 perimeter");
        (bundle, perimeter)
    }

    #[tokio::test]
    async fn perimeter_fixture06_cross_partition_bleed_buggy_vs_fixed() {
        let cfg = AnalysisConfig::default();

        // 1. 缺陷版 events.dwschema（缺失 sessionId 对称 pin）：检出 CrossPartitionStateBleed 与 Flow 越界。
        let (buggy_bundle, perim) = load_fixture_with(
            "06_cross_partition_state_bleed",
            "events.dwschema",
            None,
            &cfg,
        );
        let buggy_findings = run_static_defect_checks(&buggy_bundle, Some(&perim), &cfg)
            .await
            .expect("静态缺陷检查执行成功");
        let bleed = buggy_findings
            .iter()
            .find(|f| f.kind == DefectKind::CrossPartitionStateBleed)
            .expect("缺陷版 06 必须检出 CrossPartitionStateBleed");
        assert_eq!(bleed.severity, Severity::High);
        assert!(
            bleed
                .witnesses
                .iter()
                .any(|w| w.status == WitnessStatus::VerifiedReplay && w.verdicts.len() == 2),
            "CrossPartitionStateBleed 必须附带实际迹与隔离迹双原生重放见证"
        );
        let buggy_perim = check_data_perimeter(&buggy_bundle, &perim, &cfg)
            .await
            .expect("周界检查执行成功");
        assert!(!buggy_perim.clean, "缺陷版 06 应触发 Flow 周界越界");
        assert!(
            buggy_perim
                .violations
                .iter()
                .any(|v| v.dimension == PerimeterDimension::Flow)
        );

        // 2. 修复版 events_fixed.dwschema（双对称 pin）：零误报通过。
        let (fixed_bundle, perim_fixed) = load_fixture_with(
            "06_cross_partition_state_bleed",
            "events_fixed.dwschema",
            None,
            &cfg,
        );
        let fixed_findings = run_static_defect_checks(&fixed_bundle, Some(&perim_fixed), &cfg)
            .await
            .expect("修复版 06 静态检查执行成功");
        assert!(
            fixed_findings.is_empty(),
            "修复版 06 必须零误报通过，实际得到: {fixed_findings:?}"
        );
        // Fixture 06 原始 policies.dw 未声明 App::Action::"Approve" 的 permit 规则，
        // 在 Observe-Before-Decide 下默认拒绝（Deny）的 Approve::request 仍会被记入同会话历史并放行 Transfer，
        // 因此 Flow 周界检查须如实产出 VerifiedReplay 反例而非假 Proved。
        let fixed_perim = check_data_perimeter(&fixed_bundle, &perim_fixed, &cfg)
            .await
            .expect("修复版 06 周界检查执行成功");
        assert!(
            !fixed_perim.clean
                && fixed_perim.violations.iter().any(|v| {
                    v.dimension == PerimeterDimension::Flow
                        && matches!(
                            &v.outcome,
                            CheckOutcome::Counterexample { witness }
                                if witness.status == WitnessStatus::VerifiedReplay
                        )
                }),
            "修复版 06 缺少 Approve permit 时 Flow 周界须检出默认拒绝审批反例: {fixed_perim}"
        );

        // 补齐 Approve 动作 permit 规则并固定 `callerResource`（阻止 `resource: None` 绕过
        // Strict 镜像后以 Deny 入库）后，配合双对称 pin 的修复版 schema 须干净通过 Flow 周界。
        let dir06 = fixture_dir("06_cross_partition_state_bleed");
        let schema06 = PolicySchema::from_cedarschema_str(
            &fs::read_to_string(dir06.join("actions.cedarschema")).expect("读 schema"),
        )
        .expect("解析 schema");
        let events06_fixed =
            fs::read_to_string(dir06.join("events_fixed.dwschema")).expect("读 events");
        let svc06 = ServiceSchema::builder()
            .event_schema_str(&events06_fixed)
            .build()
            .expect("构建 service schema");
        let pol06_with_approve = r#"
permit (
    principal,
    action == App::Action::"Approve",
    resource
);
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when temporal {
    formerly within 10m App::Action::"Approve"::request{ input.approver: _, callerResource: _ }
};
"#;
        let fixed_allowed_bundle =
            CompiledDogwoodBundle::from_source(pol06_with_approve, &svc06, &schema06, &cfg)
                .expect("编译带 Approve permit 的修复版夹具策略成功");
        let fixed_allowed_perim = check_data_perimeter(&fixed_allowed_bundle, &perim_fixed, &cfg)
            .await
            .expect("带 Approve permit 的修复版 06 周界检查执行成功");
        assert!(
            fixed_allowed_perim.clean,
            "带 Approve permit 与 callerResource 存在约束的修复版 06 Flow 周界必须干净通过: {fixed_allowed_perim:?}"
        );
    }

    #[tokio::test]
    async fn perimeter_fixture07_trifecta_flow_bypass_and_exemption() {
        let cfg = AnalysisConfig::default();
        let (bundle, mut perim) = load_fixture_with(
            "07_agentic_data_perimeter_trifecta",
            "events.dwschema",
            Some("providers.json"),
            &cfg,
        );

        // 1. 四维周界检查：Taint::Score 在 trusted_providers 内无 Network 越界；Exfil 检出 Flow 越界。
        let perim_rep = check_data_perimeter(&bundle, &perim, &cfg)
            .await
            .expect("07 周界检查成功");
        assert!(!perim_rep.clean);
        assert!(
            perim_rep
                .violations
                .iter()
                .all(|v| v.dimension != PerimeterDimension::Network),
            "Taint::Score 在白名单内不应报 Network 越界"
        );
        let flow_v = perim_rep
            .violations
            .iter()
            .find(|v| v.dimension == PerimeterDimension::Flow && v.env.action.contains("Exfil"))
            .expect("07 必须在 Exfil 上检出 Flow 越界");
        assert!(
            matches!(
                &flow_v.outcome,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "07 Flow 越界必须附带 VerifiedReplay 反例，实际为: {:?}",
            flow_v.outcome
        );

        // 2. 静态缺陷检查（未声明 static_exemptions）：报 Medium 级无状态旁路，且不误报 R5 ShadowedForbid。
        let findings = run_static_defect_checks(&bundle, Some(&perim), &cfg)
            .await
            .expect("07 静态缺陷检查成功");
        let bypass = findings
            .iter()
            .find(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
            .expect("07 必须检出 R4 绕过 R3 的 UnconditionalPermitBypassingTemporalGuard");
        assert_eq!(bypass.severity, Severity::Medium);
        assert!(
            bypass
                .witnesses
                .iter()
                .any(|w| w.status == WitnessStatus::VerifiedReplay)
        );
        assert!(
            findings
                .iter()
                .all(|f| f.kind != DefectKind::ShadowedForbid),
            "R5 Taint::Score forbid 不应被误报为 ShadowedForbid"
        );
        let val_rep = ValidateReport::from_findings(findings.clone(), Vec::new());
        assert!(
            !val_rep.clean,
            "未豁免的 Medium 缺陷应使 ValidateReport::clean = false"
        );

        // 3. 显式声明 static_exemptions 后降级为 Info，ValidateReport::clean = true。
        let guarded_pid = bypass.policy_id.clone().expect("含 guarded policy_id");
        let exempt_pid = bypass.witnesses[0].verdicts[0]
            .determining_rules
            .first()
            .cloned()
            .expect("含 determining rule");
        perim.static_exemptions.push(StaticExemptionDecl {
            guarded_policy_id: guarded_pid,
            exempt_policy_ids: vec![exempt_pid],
        });
        let findings_exempt = run_static_defect_checks(&bundle, Some(&perim), &cfg)
            .await
            .expect("带豁免声明的 07 静态检查成功");
        let bypass_info = findings_exempt
            .iter()
            .find(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
            .expect("豁免后仍保留 Info 提示项");
        assert_eq!(bypass_info.severity, Severity::Info);
        let val_exempt = ValidateReport::from_findings(findings_exempt, Vec::new());
        assert!(
            val_exempt.clean,
            "仅有 Info 豁免提示项时 ValidateReport::clean 应为 true"
        );
    }

    #[tokio::test]
    async fn perimeter_fixture08_quota_race_buggy_fixed_and_hybrid_large_limit() {
        let cfg = AnalysisConfig::default();
        let (buggy_bundle, perim) = load_fixture_with(
            "08_quota_race_and_invalid_window/race",
            "events.dwschema",
            None,
            &cfg,
        );

        // 1. 夹具 08/race（仅计 Call::response < 2）：必须检出 High 级 ResponseBasedRateLimitRace + VerifiedReplay。
        let findings = run_static_defect_checks(&buggy_bundle, Some(&perim), &cfg)
            .await
            .expect("08/race 静态检查成功");
        let race = findings
            .iter()
            .find(|f| f.kind == DefectKind::ResponseBasedRateLimitRace)
            .expect("08/race 必须检出 ResponseBasedRateLimitRace");
        assert_eq!(race.severity, Severity::High);
        let w = race.witnesses.first().expect("附带竞态见证");
        assert_eq!(w.status, WitnessStatus::VerifiedReplay);
        assert_eq!(w.events.len(), 3, "3 个并发在途 Call::request 绕过上限 2");

        // 2a. 未 pin `input.user` 时，按 `input.user: context.input.user` 计数存在真实镜像漂移绕过
        // （S20 修复后不再对未 pin 字段强加 Strict 镜像，原生重放 VerifiedReplay 确认 logged="A" != ctx=""）。
        let dir = fixture_dir("08_quota_race_and_invalid_window/race");
        let ps = PolicySchema::from_cedarschema_str(
            &fs::read_to_string(dir.join("actions.cedarschema")).unwrap(),
        )
        .unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(&fs::read_to_string(dir.join("events.dwschema")).unwrap())
            .build()
            .unwrap();
        let unpinned_user_src = r#"
            permit (principal, action == App::Action::"Call", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (App::Action::"Call"::request{ input.user: context.input.user } && tp(t))
                    )) == n && n <= 2
                )
            };
        "#;
        let unpinned_bundle =
            CompiledDogwoodBundle::from_source(unpinned_user_src, &ss, &ps, &cfg).unwrap();
        let unpinned_findings = run_static_defect_checks(&unpinned_bundle, Some(&perim), &cfg)
            .await
            .expect("未 pin input.user 配额检查成功");
        let unpinned_race = unpinned_findings
            .iter()
            .find(|f| f.kind == DefectKind::ResponseBasedRateLimitRace)
            .expect("未 pin input.user 应检出真实 VerifiedReplay 绕过");
        assert_eq!(
            unpinned_race.witnesses[0].status,
            WitnessStatus::VerifiedReplay
        );

        // 2b. 真正修复版（按已 pin 的 callerPrincipal 统计 Call::request <= 2）：无界证明无竞态且零告警。
        let fixed_src = r#"
            permit (principal, action == App::Action::"Call", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (App::Action::"Call"::request{} && tp(t))
                    )) == n && n <= 2
                )
            };
        "#;
        let fixed_bundle = CompiledDogwoodBundle::from_source(fixed_src, &ss, &ps, &cfg).unwrap();
        let (fixed_findings, fixed_warnings) =
            run_static_defect_checks_with_warnings(&fixed_bundle, Some(&perim), &cfg)
                .await
                .expect("修复版配额检查成功");
        assert!(
            fixed_findings
                .iter()
                .all(|f| f.kind != DefectKind::ResponseBasedRateLimitRace),
            "统计已 pin Call::request 的配额策略须证明无竞态: {fixed_findings:?}"
        );
        assert!(
            fixed_warnings
                .iter()
                .all(|w| !w.contains("ResponseBasedRateLimitRace")),
            "匹配 expected_isolation_keys=[callerPrincipal] 的修复版不应产生未决告警: {fixed_warnings:?}"
        );

        // 3. 大配额混合重数槽（intended_limit = 50）：验证闭合重数槽 m=49 + 双并发在途槽。
        let big_src = r#"
            permit (principal, action == App::Action::"Call", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (App::Action::"Call"::response{ input.user: context.input.user } && tp(t))
                    )) == n && n < 50
                )
            };
        "#;
        let big_bundle = CompiledDogwoodBundle::from_source(big_src, &ss, &ps, &cfg).unwrap();
        let mut big_perim = perim.clone();
        big_perim.quota_rules[0].intended_limit = 50;
        let big_race =
            check_response_based_rate_limit_race(&big_bundle, &big_perim.quota_rules, &cfg)
                .await
                .expect("大上限混合配额检查成功");
        assert_eq!(big_race.len(), 1);
        assert_eq!(big_race[0].severity, Severity::High);
        assert_eq!(
            big_race[0].witnesses[0].status,
            WitnessStatus::VerifiedReplay
        );
    }

    #[tokio::test]
    async fn perimeter_all_remaining_defects_and_identity_resource_network_dimensions() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Corp {
                entity Org;
                entity Agent in [Org] = { org: String };
                entity Bucket = { owner: String };
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Bucket],
                    context: { vpc: String }
                };
                action "Write" appliesTo {
                    principal: [Agent],
                    resource: [Bucket],
                    context: { vpc: String }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::defaults();

        // 覆盖缺陷 #1（不可满足）、#2（自触发冗余）、#4（全覆盖 High 遮蔽）、#5（被遮蔽 forbid）。
        let defect_src = r#"
            // #1 UnsatisfiableTemporalGuard: Observe-Before-Decide 使当前 Read 计数 >= 1，故 < 1 永假。
            permit(principal, action == Corp::Action::"Read", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Corp::Action::"Read"::request{} && tp(t))
                    )) == n && n < 1
                )
            };
            // #2 RedundantTemporalGuard: 当前 Write 计数 >= 1 恒为真。
            permit(principal, action == Corp::Action::"Write", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Corp::Action::"Write"::request{} && tp(t))
                    )) == n && n >= 1
                )
            };
            // #4 全覆盖遮蔽：无条件放行 Write，遮蔽带审批护栏的 Write 规则。
            permit(principal, action == Corp::Action::"Write", resource)
            when temporal {
                formerly within 10m Corp::Action::"Read"::request{}
            };
            permit(principal, action == Corp::Action::"Write", resource);
            // #5 ShadowedForbid：永假 forbid（principal.org == "a" && principal.org == "b"）。
            forbid(principal, action == Corp::Action::"Write", resource)
            when { principal.org == "a" && principal.org == "b" };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(defect_src, &ss, &ps, &cfg).unwrap();
        let findings = run_static_defect_checks(&bundle, None, &cfg)
            .await
            .expect("全量静态缺陷检测成功");
        assert!(
            findings
                .iter()
                .any(|f| f.kind == DefectKind::UnsatisfiableTemporalGuard
                    && f.severity == Severity::High),
            "应检出 High 级 UnsatisfiableTemporalGuard: {findings:?}"
        );
        assert!(
            findings
                .iter()
                .any(|f| f.kind == DefectKind::RedundantTemporalGuard
                    && f.severity == Severity::High),
            "应检出 High 级 RedundantTemporalGuard: {findings:?}"
        );
        assert!(
            findings.iter().any(|f| {
                f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard
                    && f.severity == Severity::High
            }),
            "应检出全覆盖 High 级 UnconditionalPermitBypassingTemporalGuard: {findings:?}"
        );
        assert!(
            findings
                .iter()
                .any(|f| f.kind == DefectKind::ShadowedForbid && f.severity == Severity::Medium),
            "应检出 Medium 级 ShadowedForbid: {findings:?}"
        );

        // 覆盖 Identity / Resource / Network 三维周界（严格放行策略应全通过，宽松策略应全检出）。
        let strict_src = r#"
            permit(principal in Corp::Org::"acme", action == Corp::Action::"Read", resource)
            when { resource.owner == "acme" && context.vpc == "vpc-1" };
        "#;
        let strict_bundle = CompiledDogwoodBundle::from_source(strict_src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            identity: IdentityPerimeter {
                trusted_orgs: vec!["Corp::Org::\"acme\"".into()],
                trusted_org_attr: None,
                delegation_actions: Vec::new(),
                ..IdentityPerimeter::default()
            },
            resource: ResourcePerimeter {
                trusted_owners: vec!["acme".into()],
                readonly_public_exemptions: Vec::new(),
                ..ResourcePerimeter::default()
            },
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-1".into()],
                expected_cidrs: Vec::new(),
                trusted_providers: Vec::new(),
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let strict_rep = check_data_perimeter(&strict_bundle, &perim, &cfg)
            .await
            .expect("严格周界检查成功");
        assert!(
            strict_rep.clean,
            "严格策略应通过 Identity/Resource/Network 三维周界: {strict_rep}"
        );

        let loose_src = r#"
            permit(principal, action == Corp::Action::"Read", resource);
        "#;
        let loose_bundle = CompiledDogwoodBundle::from_source(loose_src, &ss, &ps, &cfg).unwrap();
        let loose_rep = check_data_perimeter(&loose_bundle, &perim, &cfg)
            .await
            .expect("宽松周界检查成功");
        assert!(!loose_rep.clean);
        for dim in [
            PerimeterDimension::Identity,
            PerimeterDimension::Resource,
            PerimeterDimension::Network,
        ] {
            assert!(
                loose_rep.violations.iter().any(|v| v.dimension == dim),
                "宽松策略必须检出 {dim} 越界"
            );
        }
    }

    #[tokio::test]
    async fn regression_c2_identity_delegation_approval_and_submit_domain_mask() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Corp {
                entity Org;
                entity Agent in [Org];
                entity Acc;
                action "Delegate" appliesTo { principal: [Agent], resource: [Acc] };
                action "Transfer" appliesTo { principal: [Agent], resource: [Acc] };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::defaults();

        // 1. 外部未授信主体先发被策略 Deny（Observe-Before-Decide 仍入库）的 Delegate，再发 Transfer。
        let buggy_src = r#"
            permit(principal in Corp::Org::"trusted", action == Corp::Action::"Delegate", resource);
            permit(principal, action == Corp::Action::"Transfer", resource)
            when temporal { formerly within 10m Corp::Action::"Delegate"::request{} };
        "#;
        let buggy_bundle = CompiledDogwoodBundle::from_source(buggy_src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            identity: IdentityPerimeter {
                trusted_orgs: vec!["Corp::Org::\"trusted\"".into()],
                trusted_org_attr: None,
                delegation_actions: vec!["Corp::Action::\"Delegate\"".into()],
                ..IdentityPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let rep = check_data_perimeter(&buggy_bundle, &perim, &cfg)
            .await
            .expect("Identity 委托检查执行成功");
        assert!(
            !rep.clean,
            "外部未授信主体被拒 Delegate 后放行 Transfer 必须检出 Identity 越界"
        );
        let id_v = rep
            .violations
            .iter()
            .find(|v| {
                v.dimension == PerimeterDimension::Identity && v.env.action.contains("Transfer")
            })
            .expect("Transfer 必须检出 Identity 越界");
        assert!(
            matches!(
                &id_v.outcome,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "Identity 委托越界须附带 VerifiedReplay 反例，实际为: {:?}",
            id_v.outcome
        );

        // 2. 修复版委托策略：要求由受信任主体发起且绑定同资源（admin 在 trusted_orgs 内且获准 Allow）。
        let fixed_src = r#"
            permit(principal == Corp::Agent::"admin", action == Corp::Action::"Delegate", resource);
            permit(principal, action == Corp::Action::"Transfer", resource)
            when temporal {
                formerly within 10m Corp::Action::"Delegate"::request{
                    callerPrincipal: Corp::Agent::"admin",
                    callerResource: resource
                }
            };
        "#;
        let fixed_bundle = CompiledDogwoodBundle::from_source(fixed_src, &ss, &ps, &cfg).unwrap();
        let fixed_perim = PerimeterConfig {
            identity: IdentityPerimeter {
                trusted_orgs: vec!["Corp::Agent::\"admin\"".into()],
                trusted_org_attr: None,
                delegation_actions: vec!["Corp::Action::\"Delegate\"".into()],
                ..IdentityPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let fixed_rep = check_data_perimeter(&fixed_bundle, &fixed_perim, &cfg)
            .await
            .expect("合规委托检查执行成功");
        assert!(fixed_rep.clean, "合规可信委托策略必须干净通过: {fixed_rep}");

        // 3. Flow 默认主体/资源绑定（expected_isolation_keys 为空）及获准状态检验。
        let flow_src = r#"
            permit(principal == Corp::Agent::"approver", action == Corp::Action::"Delegate", resource);
            permit(principal, action == Corp::Action::"Transfer", resource)
            when temporal { formerly within 10m Corp::Action::"Delegate"::request{} };
        "#;
        let flow_bundle = CompiledDogwoodBundle::from_source(flow_src, &ss, &ps, &cfg).unwrap();
        let flow_perim = PerimeterConfig {
            flow: FlowPerimeter {
                untrusted_sources: Vec::new(),
                sensitive_sinks: vec!["Corp::Action::\"Transfer\"".into()],
                trusted_approvals: vec!["Corp::Action::\"Delegate\"".into()],
                critical_params: BTreeMap::new(),
                approval_lifetime_secs: Some(600),
                ..FlowPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let flow_rep = check_data_perimeter(&flow_bundle, &flow_perim, &cfg)
            .await
            .expect("空隔离键 Flow 检查执行成功");
        assert!(
            !flow_rep.clean,
            "空隔离键下无主体/资源绑定或未获准审批须检出 Flow 越界"
        );

        // 4. SubmitDomain 模式下核验后置重放掩码过滤：拒收事件不触发误报 ReplayMismatch。
        let submit_cfg = AnalysisConfig {
            domain: grimsel_symcc::QueryDomain::SubmitDomain,
            ..AnalysisConfig::default()
        };
        let submit_rep = check_data_perimeter(&flow_bundle, &flow_perim, &submit_cfg)
            .await
            .expect("SubmitDomain Flow 检查不应误报 ReplayMismatch");
        assert!(!submit_rep.clean);
    }

    #[tokio::test]
    async fn regression_c3_network_optional_ip_has_guard_invalid_cidr_and_t1_exclusion() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Net {
                entity Agent;
                entity Doc;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: {
                        sourceIp?: ipaddr,
                        vpc?: String,
                        input: { targetIp: ipaddr, vpc: String }
                    }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::defaults();

        // 1. 可选 sourceIp?: ipaddr 必须自动补齐 has 守卫，合规策略零误报通过。
        let ok_src = r#"
            permit(principal, action == Net::Action::"Call", resource)
            when { context has sourceIp && context.sourceIp.isInRange(ip("10.0.0.0/8")) };
        "#;
        let ok_bundle = CompiledDogwoodBundle::from_source(ok_src, &ss, &ps, &cfg).unwrap();
        let cidr_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["10.0.0.0/8".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let ok_rep = check_data_perimeter(&ok_bundle, &cidr_perim, &cfg)
            .await
            .expect("可选 ipaddr 检查执行成功");
        assert!(
            ok_rep.clean,
            "合规可选 sourceIp 策略必须通过 Network 周界: {ok_rep}"
        );

        // 2. 非法 CIDR 必须显式返回 Error::ConfigParse，严禁静默吞错。
        let bad_cidr_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["999.0.0.1/40".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let err = check_data_perimeter(&ok_bundle, &bad_cidr_perim, &cfg)
            .await
            .expect_err("非法 CIDR 必须报错");
        assert!(
            matches!(err, Error::ConfigParse(_)),
            "期望 ConfigParse，实际得到: {err:?}"
        );

        // 3. 规则 T1：策略仅检查不可信模型入参 context.input.targetIp / context.input.vpc 必须检出 Network 越界。
        let spoof_src = r#"
            permit(principal, action == Net::Action::"Call", resource)
            when { context.input.targetIp.isInRange(ip("10.0.0.0/8")) && context.input.vpc == "vpc-prod" };
        "#;
        let spoof_bundle = CompiledDogwoodBundle::from_source(spoof_src, &ss, &ps, &cfg).unwrap();
        let spoof_ip_rep = check_data_perimeter(&spoof_bundle, &cidr_perim, &cfg)
            .await
            .expect("T1 CIDR 检查执行成功");
        assert!(
            !spoof_ip_rep.clean,
            "不可信 context.input.targetIp 严禁满足 Network CIDR 周界"
        );

        let vpc_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-prod".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let spoof_vpc_rep = check_data_perimeter(&spoof_bundle, &vpc_perim, &cfg)
            .await
            .expect("T1 VPC 检查执行成功");
        assert!(
            !spoof_vpc_rep.clean,
            "不可信 context.input.vpc 严禁满足 Network VPC 周界"
        );

        // 显式将 source_ip_attr 指向 context.input.* 须返回 ConfigParse 违背 T1 错误。
        let bad_attr_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["10.0.0.0/8".into()],
                source_ip_attr: Some("context.input.targetIp".into()),
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        assert!(matches!(
            check_data_perimeter(&ok_bundle, &bad_attr_perim, &cfg).await,
            Err(Error::ConfigParse(_))
        ));
    }

    #[tokio::test]
    async fn regression_c4_cross_block_unsat_or_shortcircuit_and_exact_projection() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace C4 {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo { principal: [Agent], resource: [Doc] };
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { mode: String, highRisk: Bool } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();

        // 场景 ①：跨 when/unless 双时序块同体异窗矛盾（5m && !1h）须检出 High 级 UnsatisfiableTemporalGuard。
        let cross_src = r#"
            permit(principal, action == C4::Action::"Call", resource)
            when temporal { formerly within 5m C4::Action::"Approve"::notice{} }
            unless temporal { formerly within 1h C4::Action::"Approve"::notice{} };
        "#;
        let cross_bundle = CompiledDogwoodBundle::from_source(cross_src, &ss, &ps, &cfg).unwrap();
        let cross_f = check_temporal_guard_degeneracy(&cross_bundle, &cfg)
            .await
            .expect("跨块矛盾检查成功");
        assert!(
            cross_f.iter().any(|f| {
                f.kind == DefectKind::UnsatisfiableTemporalGuard && f.severity == Severity::High
            }),
            "跨 when/unless 同体异窗矛盾必须检出 High 级 UnsatisfiableTemporalGuard: {cross_f:?}"
        );

        // 场景 ②：|| 短路条件下到达时序叶必满足 principal == admin，自匹配冗余须检出 High 级 RedundantTemporalGuard。
        let or_src = r#"
            permit(principal, action == C4::Action::"Call", resource)
            when {
                principal != C4::Agent::"admin"
                || temporal { formerly within 1h C4::Action::"Call"::request{ callerPrincipal: C4::Agent::"admin" } }
            };
        "#;
        let or_bundle = CompiledDogwoodBundle::from_source(or_src, &ss, &ps, &cfg).unwrap();
        let or_f = check_temporal_guard_degeneracy(&or_bundle, &cfg)
            .await
            .expect("|| 短路检查成功");
        assert!(
            or_f.iter().any(|f| {
                f.kind == DefectKind::RedundantTemporalGuard && f.severity == Severity::High
            }),
            "|| 短路后置自匹配时序守卫必须检出 High 级 RedundantTemporalGuard: {or_f:?}"
        );

        // 场景 ③：缺陷 #4 精确静态投影：when { highRisk && (mode == "fast" || temporal{...}) }，
        // 仅放行 !highRisk 的无条件规则与 S_g 互斥，严禁误报旁路。
        let proj_src = r#"
            permit(principal, action == C4::Action::"Call", resource)
            when {
                context.input.highRisk
                && (context.input.mode == "fast" || temporal { formerly within 10m C4::Action::"Approve"::notice{} })
            };
            permit(principal, action == C4::Action::"Call", resource)
            when { !context.input.highRisk };
        "#;
        let proj_bundle = CompiledDogwoodBundle::from_source(proj_src, &ss, &ps, &cfg).unwrap();
        let bypass_f = check_unconditional_permit_bypass(&proj_bundle, &[], &cfg)
            .await
            .expect("精确静态投影旁路检查成功");
        assert!(
            bypass_f.is_empty(),
            "与 S_g 互斥的低风险无条件规则严禁误报缺陷 #4: {bypass_f:?}"
        );
    }

    #[tokio::test]
    async fn regression_m1_weighted_3_inflight_zero_limit_and_strict_ticks() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Qr {
                entity Agent;
                entity Tool;
                action "Approve" appliesTo { principal: [Agent], resource: [Tool] };
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::response {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::notice {
                ...inputs(A),
                callerPrincipal: principalType(A),
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();

        // 场景 ①（兼测 context. 前缀）：单笔 amount <= 40，仅检 sum(response) <= 100 且 count(response) == 0。
        // 3 笔并发共 120 > 100，升级并发重数槽 m_inf 后须精确检出 High 级竞态与 VerifiedReplay。
        let buggy_w_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    exists (s: Long). (
                        (sum a for (t: Timepoint), (a: Long). where (
                            formerly within 1h (Qr::Action::"Call"::response{ input.amount: a } && tp(t))
                        )) == s && s <= 100
                    )
                }
                && temporal {
                    exists (c: Long). (
                        (count for (t: Timepoint). where (
                            formerly within 1h (Qr::Action::"Call"::response{} && tp(t))
                        )) == c && c == 0
                    )
                }
            };
        "#;
        let buggy_w = CompiledDogwoodBundle::from_source(buggy_w_src, &ss, &ps, &cfg).unwrap();
        let rule_w = vec![QuotaRuleConfig {
            request_action: "Qr::Action::\"Call\"".into(),
            completion_action: "Qr::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some("context.input.amount".into()),
        }];
        let res_w = check_response_based_rate_limit_race(&buggy_w, &rule_w, &cfg)
            .await
            .expect("加权配额竞态检查成功");
        assert_eq!(
            res_w.len(),
            1,
            "3 笔并发加权越界必须检出 ResponseBasedRateLimitRace"
        );
        assert_eq!(res_w[0].witnesses[0].status, WitnessStatus::VerifiedReplay);
        assert!(res_w[0].witnesses[0].events.len() >= 3);

        // 修复版（统计 Call::request 权重 <= 100）须证明无竞态。
        let fixed_w_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    exists (s: Long). (
                        (sum a for (t: Timepoint), (a: Long). where (
                            formerly within 1h (Qr::Action::"Call"::request{ input.amount: a } && tp(t))
                        )) == s && s <= 100
                    )
                }
            };
        "#;
        let fixed_w = CompiledDogwoodBundle::from_source(fixed_w_src, &ss, &ps, &cfg).unwrap();
        let fixed_call_env = fixed_w
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Call"))
            .expect("含 Call 环境");
        let fixed_raw = solve_quota_race_query(
            &fixed_w,
            fixed_call_env,
            &QuotaRaceQuerySpec {
                completion_action: "Qr::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(vec!["input".into(), "amount".into()]),
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("修复版加权配额直查成功");
        assert!(
            matches!(fixed_raw, CheckOutcome::Unknown { .. }),
            "未守卫 `a > 0` 的 Call::request 有符号求和允许负权重抵消（S6），须保守返回 Unknown，实际: {fixed_raw:?}"
        );
        let res_fixed = check_response_based_rate_limit_race(&fixed_w, &rule_w, &cfg)
            .await
            .expect("修复版加权配额检查成功");
        assert!(
            res_fixed.is_empty(),
            "按 Call::request 求和的配额策略不应误报竞态: {res_fixed:?}"
        );

        // 正权重守卫（`a > 0`）排除了 Observe-Before-Decide 负权重抵消，须直接返回 Proved。
        let fixed_w_guarded_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((Qr::Action::"Call"::request{ input.amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let fixed_w_guarded =
            CompiledDogwoodBundle::from_source(fixed_w_guarded_src, &ss, &ps, &cfg).unwrap();
        let fixed_guarded_env = fixed_w_guarded
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Call"))
            .expect("含 Call 环境");
        let fixed_guarded_raw = solve_quota_race_query(
            &fixed_w_guarded,
            fixed_guarded_env,
            &QuotaRaceQuerySpec {
                completion_action: "Qr::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(vec!["input".into(), "amount".into()]),
                isolation_keys: vec![vec!["callerPrincipal".into()]],
            },
            &cfg,
        )
        .await
        .expect("正权重守卫加权配额直查成功");
        assert!(
            !matches!(fixed_guarded_raw, CheckOutcome::Proved { .. }),
            "未绑定 pin 的 ...inputs(A) 加权配额（C4）不得误报 Proved，实际: {fixed_guarded_raw:?}"
        );

        // 对称 pin `amount = context.amount` 且带正权重守卫（`a > 0`）的 Call::request 加权配额须直接返回 Proved。
        let pinned_schema_src = r#"
            namespace Qrp {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { amount: Long }
                };
            }
        "#;
        let pinned_events_src = r#"
            decision event <A>::request {
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                pin amount: Long = context.amount,
            }
            event <A>::response {
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;
        let pinned_ps = PolicySchema::from_cedarschema_str(pinned_schema_src).unwrap();
        let pinned_ss = ServiceSchema::builder()
            .event_schema_str(pinned_events_src)
            .build()
            .unwrap();
        let fixed_w_pinned_src = r#"
            permit(principal, action == Qrp::Action::"Call", resource)
            when {
                context.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((Qrp::Action::"Call"::request{ amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let fixed_w_pinned =
            CompiledDogwoodBundle::from_source(fixed_w_pinned_src, &pinned_ss, &pinned_ps, &cfg)
                .unwrap();
        let fixed_pinned_env = fixed_w_pinned
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Call"))
            .expect("含 Call 环境");
        let fixed_pinned_keys = vec![vec!["callerPrincipal".into()], vec!["amount".into()]];
        let fixed_pinned_raw = solve_quota_race_query(
            &fixed_w_pinned,
            fixed_pinned_env,
            &QuotaRaceQuerySpec {
                completion_action: "Qrp::Action::\"Call\"::response".into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some(vec!["amount".into()]),
                isolation_keys: fixed_pinned_keys.clone(),
            },
            &cfg,
        )
        .await
        .expect("对称 pin 正权重守卫加权配额直查成功");
        assert!(
            matches!(fixed_pinned_raw, CheckOutcome::Proved { .. }),
            "对称 pin 且带 `a > 0` 守卫的 Call::request 加权配额须直接 Proved，实际: {fixed_pinned_raw:?}"
        );
        let pinned_rule_w = vec![QuotaRuleConfig {
            request_action: "Qrp::Action::\"Call\"".into(),
            completion_action: "Qrp::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some("context.amount".into()),
        }];
        let mut guarded_warnings = Vec::new();
        let res_fixed_guarded = check_response_based_rate_limit_race_with_keys(
            &fixed_w_pinned,
            &pinned_rule_w,
            &fixed_pinned_keys,
            &cfg,
            &mut guarded_warnings,
        )
        .await
        .expect("正权重守卫加权配额检查成功");
        assert!(
            res_fixed_guarded.is_empty(),
            "正权重守卫配额策略须证明无竞态: {res_fixed_guarded:?}"
        );
        assert!(
            guarded_warnings.is_empty(),
            "已 Proved 的正权重守卫策略不应产生未决告警: {guarded_warnings:?}"
        );

        // 场景 ②：intended_limit == 0 且需前置 Approve 才放行，ExactOrBounded 须检出越界。
        let zero_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when temporal { formerly within 10m Qr::Action::"Approve"::notice{} };
        "#;
        let zero_b = CompiledDogwoodBundle::from_source(zero_src, &ss, &ps, &cfg).unwrap();
        let rule_zero = vec![QuotaRuleConfig {
            request_action: "Qr::Action::\"Call\"".into(),
            completion_action: "Qr::Action::\"Call\"::response".into(),
            intended_limit: 0,
            window_secs: 3600,
            weight_field: None,
        }];
        let res_zero = check_response_based_rate_limit_race(&zero_b, &rule_zero, &cfg)
            .await
            .expect("零上限检查成功");
        assert_eq!(
            res_zero.len(),
            1,
            "intended_limit=0 且前置 Approve 可放行必须检出越界"
        );

        // 场景 ③：StrictTicks + 前置 Approve + 仅计 Call::response < 2 须成功产出窗内全 Allow 竞态见证。
        let strict_cfg = AnalysisConfig {
            clock: grimsel_symcc::ClockDiscipline::StrictTicks,
            ..AnalysisConfig::default()
        };
        let approve_race_src = r#"
            permit(principal, action == Qr::Action::"Call", resource)
            when temporal {
                formerly within 10m Qr::Action::"Approve"::notice{}
                && exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Qr::Action::"Call"::response{} && tp(t))
                    )) == n && n < 2
                )
            };
        "#;
        let approve_b =
            CompiledDogwoodBundle::from_source(approve_race_src, &ss, &ps, &strict_cfg).unwrap();
        let rule_cnt = vec![QuotaRuleConfig {
            request_action: "Qr::Action::\"Call\"".into(),
            completion_action: "Qr::Action::\"Call\"::response".into(),
            intended_limit: 2,
            window_secs: 3600,
            weight_field: None,
        }];
        let res_st = check_response_based_rate_limit_race(&approve_b, &rule_cnt, &strict_cfg)
            .await
            .expect("StrictTicks 前置 Approve 竞态检查成功");
        assert_eq!(res_st.len(), 1, "带前置 Approve 的完成事件配额竞态必须检出");
        assert_eq!(res_st[0].witnesses[0].status, WitnessStatus::VerifiedReplay);
    }

    #[tokio::test]
    async fn regression_m2_tier2_tainted_two_segment_and_tier3_bounded_warning() {
        let cfg = AnalysisConfig {
            max_history_k: 4,
            ..AnalysisConfig::default()
        };
        let schema_src = r#"
            namespace Fl {
                entity Agent;
                entity Target;
                action "Audit" appliesTo { principal: [Agent], resource: [Target] };
                action "ExternalRead" appliesTo { principal: [Agent], resource: [Target] };
                action "Cleanse" appliesTo {
                    principal: [Agent],
                    resource: [Target],
                    context: { input: { docId: String } }
                };
                action "Exfil" appliesTo {
                    principal: [Agent],
                    resource: [Target],
                    context: { input: { docId: String } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();

        // 1. count(Audit) >= 5 且无清洗检查，max_history_k=4 下双段重数编码须精确检出 Flow 越界。
        let taint_src = r#"
            permit(principal, action == Fl::Action::"Exfil", resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Fl::Action::"Audit"::notice{} && tp(t))
                    )) == n && n >= 5
                )
            };
        "#;
        let taint_b = CompiledDogwoodBundle::from_source(taint_src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            expected_isolation_keys: vec![vec!["callerPrincipal".into()]],
            flow: FlowPerimeter {
                untrusted_sources: vec!["Fl::Action::\"ExternalRead\"::notice".into()],
                sensitive_sinks: vec!["Fl::Action::\"Exfil\"".into()],
                trusted_approvals: vec!["Fl::Action::\"Cleanse\"::notice".into()],
                critical_params: BTreeMap::from([(
                    "Fl::Action::\"Exfil\"".into(),
                    vec!["context.input.docId".into()],
                )]),
                approval_lifetime_secs: Some(3600),
                ..FlowPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let rep = check_data_perimeter(&taint_b, &perim, &cfg)
            .await
            .expect("双段重数 Flow 检查成功");
        assert!(!rep.clean, "双段重数编码须超越 K=4 限制检出未清洗污染流");
        let fv = rep
            .violations
            .iter()
            .find(|v| v.dimension == PerimeterDimension::Flow)
            .expect("含 Flow 越界");
        assert!(matches!(
            &fv.outcome,
            CheckOutcome::Counterexample { witness }
                if witness.status == WitnessStatus::VerifiedReplay && witness.events.len() >= 7
        ));

        // 2. 无效 critical_params 路径返回显式 ConfigParse 错误。
        let mut bad_perim = perim.clone();
        bad_perim.flow.critical_params.insert(
            "Fl::Action::\"Exfil\"".into(),
            vec!["context.input.missingField".into()],
        );
        assert!(matches!(
            check_data_perimeter(&taint_b, &bad_perim, &cfg).await,
            Err(Error::ConfigParse(_))
        ));

        // 3. 真实 Tier-3 since 策略无越界时，须诚实记录 Tier3BoundedK 作用域与有界证明告警。
        let tier3_safe_src = r#"
            permit(principal, action == Fl::Action::"Exfil", resource)
            when temporal {
                !(Fl::Action::"ExternalRead"::notice{})
                since within 1h Fl::Action::"Cleanse"::notice{
                    callerPrincipal: principal,
                    input.docId: context.input.docId
                }
            };
        "#;
        // 3a. 默认配置下，`!ExternalRead since within 1h Cleanse` 命中 F_mem0 无界精确证明。
        let tier3_b = CompiledDogwoodBundle::from_source(tier3_safe_src, &ss, &ps, &cfg).unwrap();
        let exact_rep = check_data_perimeter(&tier3_b, &perim, &cfg)
            .await
            .expect("F_mem0 无界 Flow 检查成功");
        assert!(exact_rep.clean, "exact_rep = {exact_rep:?}");
        let exact_scope = exact_rep
            .dimension_scopes
            .get("flow")
            .expect("记录 flow 证明作用域");
        assert_eq!(exact_scope.history_bound, None, "F_mem0 应签发无界证明");

        // 3b. 回退 Tier-3 有界模式无越界时，须产出 Inconclusive 违规、置 clean = false 并记录有界证明告警。
        let mut cfg_bounded = cfg.clone();
        cfg_bounded.tier2.mem0_complete_k_cap = 0;
        cfg_bounded.tier2.enable_clock_monitor = false;
        let tier3_rep = check_data_perimeter(&tier3_b, &perim, &cfg_bounded)
            .await
            .expect("Tier-3 Flow 检查成功");
        assert!(
            !tier3_rep.clean,
            "Tier-3 有界证明不得静默标记为 clean = true: {tier3_rep:?}"
        );
        assert!(
            tier3_rep.all_proved_allowing_bounded(),
            "无域窄化有界证明在允许有界 BMC 时应通过: {tier3_rep:?}"
        );
        assert!(
            tier3_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Flow
                    && v.message.contains("Inconclusive")
                    && matches!(&v.outcome, CheckOutcome::Proved { scope } if !is_global_proof(scope))
            }),
            "Tier-3 有界 Flow 须产出 Inconclusive 违规: {tier3_rep:?}"
        );
        let fscope = tier3_rep
            .dimension_scopes
            .get("flow")
            .expect("记录 flow 证明作用域");
        assert!(fscope.history_bound.is_some(), "Tier-3 必须记录有界深度 K");
        assert!(
            !tier3_rep.warnings.is_empty(),
            "Tier-3 有界证明必须在 PerimeterReport.warnings 中输出诚实告警"
        );
    }

    #[tokio::test]
    async fn regression_m2_minor_shadowed_forbid_envs_and_block_all_providers() {
        let cfg = AnalysisConfig::default();

        // 1. ShadowedForbid 的 envs 仅包含该 forbid 作用域适用的环境（不含无关动作 Read）。
        let schema_src = r#"
            namespace M2 {
                entity Agent = { org: String };
                entity Doc;
                action "Read" appliesTo { principal: [Agent], resource: [Doc] };
                action "Write" appliesTo { principal: [Agent], resource: [Doc] };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::defaults();
        let pol_src = r#"
            permit(principal, action == M2::Action::"Read", resource);
            permit(principal, action == M2::Action::"Write", resource);
            forbid(principal, action == M2::Action::"Write", resource)
            when { principal.org == "a" && principal.org == "b" };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).unwrap();
        let sf = check_shadowed_forbid(&bundle, &cfg)
            .await
            .expect("ShadowedForbid 检查成功");
        assert_eq!(sf.len(), 1);
        assert_eq!(sf[0].envs.len(), 1, "仅应包含适用动作 Write 环境");
        assert!(sf[0].envs[0].action.contains("Write"));

        // 2. block_all_providers = true 且 trusted_providers = [] 时拒绝全部外部 Provider 调用。
        let (f07_bundle, mut f07_perim) = load_fixture_with(
            "07_agentic_data_perimeter_trifecta",
            "events.dwschema",
            Some("providers.json"),
            &cfg,
        );
        f07_perim.network.trusted_providers.clear();
        f07_perim.network.block_all_providers = true;
        let net_rep = check_data_perimeter(&f07_bundle, &f07_perim, &cfg)
            .await
            .expect("严格封禁全部 Provider 检查成功");
        assert!(
            net_rep
                .violations
                .iter()
                .any(|v| v.dimension == PerimeterDimension::Network),
            "block_all_providers=true 必须检出未授权 Taint::Score 外联越界"
        );
    }

    #[tokio::test]
    async fn regression_curve3_notice_sum_gt_1000_fast_no_false_defect() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Curve3 {
                entity Agent;
                entity Account;
                action "Pay0" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { user: String, amount: Long } }
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { user: String, amount: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                requestId: String,
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                requestId: String,
            }
        "#;
        let pol_src = r#"
            permit(principal, action == Curve3::Action::"Transfer", resource);
            forbid(principal, action == Curve3::Action::"Transfer", resource)
            when temporal {
                exists (total: Long). (
                    (sum a for (a: Long), (t: Timepoint). where (
                        formerly within 1h (Curve3::Action::"Pay0"::notice{
                            input.user: context.input.user,
                            input.amount: a
                        } && tp(t))
                    )) == total && total > 1000
                )
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).unwrap();
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .unwrap();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).unwrap();
        let start = std::time::Instant::now();
        let findings = run_static_defect_checks(&bundle, None, &cfg)
            .await
            .expect("Curve3 notice sum 缺陷检查成功");
        let elapsed = start.elapsed();
        assert!(
            elapsed < std::time::Duration::from_secs(5),
            "Pure-history sum > 1000 静态缺陷检查耗时超限: {elapsed:?}"
        );
        assert!(
            findings.is_empty(),
            "有效 sum > 1000 forbid 不应产生虚假缺陷: {findings:?}"
        );
    }

    #[tokio::test]
    async fn s11_term_satisfiable_handles_fallible_compiled_rhai_provider() {
        let schema_src = r#"
            namespace S11 {
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Agent], resource: [Account] };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: {
                        input: {
                            d: Long,
                            y: Long,
                        },
                    },
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(d) { 100 / d }" }
                    }
                }
            }"#,
        )
        .expect("provider decls");
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("service schema");
        let cfg = AnalysisConfig::default();
        let pol_src = r#"
            permit(principal is S11::Agent, action == S11::Action::"Transfer", resource is S11::Account)
            when {
                Risk::Div(context.input.d) >= 1
                && context.input.y == 1
                && temporal { formerly within 10m S11::Action::"Approve"::request{} }
            };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("bundle");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");
        let y_eq_1_pol = Policy::parse(
            None,
            r#"permit(principal is S11::Agent, action == S11::Action::"Transfer", resource is S11::Account) when { context.input.y == 1 };"#,
        )
        .expect("parse y==1");
        let y_eq_1 = bundle
            .compile_policy_match_term(&y_eq_1_pol, transfer_env.env())
            .expect("compile y==1");
        let sat = term_satisfiable_in_mode(
            &bundle,
            transfer_env,
            &y_eq_1,
            EnvQueryMode::ZeroHistory,
            &cfg,
        )
        .await
        .expect("term_satisfiable_in_mode 不得因 d=0 触发 ReplayMismatch");
        assert_eq!(sat, TermSat::Sat);

        let (findings, warnings) = run_static_defect_checks_with_warnings(&bundle, None, &cfg)
            .await
            .expect("可失败已编译 Rhai Provider 不得触发 ReplayMismatch 崩溃");
        assert!(findings.is_empty(), "合法规则不应报缺陷: {findings:?}");
        assert!(
            warnings.is_empty(),
            "可满足规则不应产生未决告警: {warnings:?}"
        );
    }

    #[tokio::test]
    async fn s22_network_perimeter_conjoins_vpc_and_cidr_and_multiple_ip_paths() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace S22 {
                entity Agent;
                entity Doc;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: {
                        vpc: String,
                        vpcId: String,
                        sourceIp: ipaddr,
                        proxyIp: ipaddr
                    }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::defaults();

        // 1. 同时声明 expected_vpcs 与 expected_cidrs 时必须合取；仅检 context.vpc 须报 Network 越界。
        let vpc_only_src = r#"
            permit(principal, action == S22::Action::"Call", resource)
            when { context.vpc == "vpc-prod" };
        "#;
        let vpc_only = CompiledDogwoodBundle::from_source(vpc_only_src, &ss, &ps, &cfg).unwrap();
        let both_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-prod".into()],
                expected_cidrs: vec!["10.0.0.0/8".into()],
                vpc_attr: Some("vpc".into()),
                source_ip_attr: Some("sourceIp".into()),
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let rep = check_data_perimeter(&vpc_only, &both_perim, &cfg)
            .await
            .expect("VPC+CIDR 合取检查");
        assert!(!rep.clean, "仅检 vpc 未检 CIDR 必须判定越界: {rep}");
        let net_v = rep
            .violations
            .iter()
            .find(|v| v.dimension == PerimeterDimension::Network)
            .expect("应含 Network 越界");
        assert!(
            matches!(
                &net_v.outcome,
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
            ),
            "应产出公网 IP 反例见证，实际: {:?}",
            net_v.outcome
        );

        let both_ok_src = r#"
            permit(principal, action == S22::Action::"Call", resource)
            when { context.vpc == "vpc-prod" && context.sourceIp.isInRange(ip("10.0.0.0/8")) };
        "#;
        let both_ok = CompiledDogwoodBundle::from_source(both_ok_src, &ss, &ps, &cfg).unwrap();
        let ok_rep = check_data_perimeter(&both_ok, &both_perim, &cfg)
            .await
            .expect("合规 VPC+CIDR 检查");
        assert!(ok_rep.clean, "同时校验 vpc 与 sourceIp 应通过: {ok_rep}");

        // 2. source_ip_attr=None 且上下文存在 sourceIp/proxyIp 双路径时取合取；仅检 proxyIp 须报越界。
        let proxy_only_src = r#"
            permit(principal, action == S22::Action::"Call", resource)
            when { context.proxyIp.isInRange(ip("10.0.0.0/8")) };
        "#;
        let proxy_only =
            CompiledDogwoodBundle::from_source(proxy_only_src, &ss, &ps, &cfg).unwrap();
        let auto_ip_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["10.0.0.0/8".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let proxy_rep = check_data_perimeter(&proxy_only, &auto_ip_perim, &cfg)
            .await
            .expect("自动发现双 IP 路径检查");
        assert!(
            !proxy_rep.clean
                && proxy_rep
                    .violations
                    .iter()
                    .any(|v| v.dimension == PerimeterDimension::Network
                        && matches!(v.outcome, CheckOutcome::Counterexample { .. })),
            "仅检 proxyIp 忽略 sourceIp 必须报 Network 越界: {proxy_rep}"
        );

        let both_ips_src = r#"
            permit(principal, action == S22::Action::"Call", resource)
            when {
                context.sourceIp.isInRange(ip("10.0.0.0/8"))
                && context.proxyIp.isInRange(ip("10.0.0.0/8"))
            };
        "#;
        let both_ips = CompiledDogwoodBundle::from_source(both_ips_src, &ss, &ps, &cfg).unwrap();
        assert!(
            check_data_perimeter(&both_ips, &auto_ip_perim, &cfg)
                .await
                .expect("双 IP 合规检查")
                .clean
        );

        // 3. vpc_attr=None 且上下文存在 vpc/vpcId 双路径时同样取合取。
        let auto_vpc_perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-prod".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        assert!(
            !check_data_perimeter(&vpc_only, &auto_vpc_perim, &cfg)
                .await
                .expect("自动发现双 VPC 路径检查")
                .clean,
            "仅检 vpc 忽略 vpcId 必须报 Network 越界"
        );
    }

    #[tokio::test]
    async fn s29_pure_cedar_perimeter_has_no_bounded_warning_and_merge_scope_is_commutative() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace S29 {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { vpc: String }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::defaults();
        let src = r#"
            permit(principal, action == S29::Action::"Read", resource)
            when { context.vpc == "vpc-prod" };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            network: NetworkPerimeter {
                expected_vpcs: vec!["vpc-prod".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let rep = check_data_perimeter(&bundle, &perim, &cfg)
            .await
            .expect("纯 Cedar 周界检查");
        assert!(rep.clean, "纯 Cedar 策略应 clean: {rep}");
        assert_eq!(
            rep.dimension_scopes.get("network").map(|s| s.tier_used),
            Some(TierLevel::Tier0ZeroHistory)
        );
        assert!(
            rep.warnings.is_empty(),
            "Tier0ZeroHistory 不得触发虚假有界证明告警: {:?}",
            rep.warnings
        );

        let tiers = [
            TierLevel::Tier0ZeroHistory,
            TierLevel::Tier1AbstractOver,
            TierLevel::Tier2ExactDecidable,
            TierLevel::Tier3BoundedK(2),
            TierLevel::Tier3BoundedK(5),
        ];
        let phys_opts = [None, Some(50u64), Some(200u64)];
        let provs = [
            ProviderModelTier::None,
            ProviderModelTier::ExactKnown,
            ProviderModelTier::UninterpretedCongruence,
        ];
        let mut samples = Vec::new();
        for &tier in &tiers {
            for &phys in &phys_opts {
                for &prov in &provs {
                    let mut s = ProofScope::from_config(&cfg, prov, tier);
                    s.max_phys_history = phys;
                    samples.push(s);
                }
            }
        }
        for a in &samples {
            for b in &samples {
                let mut ab = None;
                ProofScope::merge_into(&mut ab, a.clone());
                ProofScope::merge_into(&mut ab, b.clone());
                let mut ba = None;
                ProofScope::merge_into(&mut ba, b.clone());
                ProofScope::merge_into(&mut ba, a.clone());
                assert_eq!(ab, ba, "ProofScope::merge_into 必须满足交换律");
            }
        }

        let mut t1 =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier1AbstractOver);
        t1.max_phys_history = Some(50);
        let mut t2 = ProofScope::from_config(
            &cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        t2.max_phys_history = Some(200);
        let merged = t1.merged(t2);
        assert_eq!(merged.tier_used, TierLevel::Tier2ExactDecidable);
        assert_eq!(merged.max_phys_history, Some(50));
    }

    #[tokio::test]
    async fn s30_unknown_does_not_promote_high_bypass_and_records_warnings() {
        let cfg = AnalysisConfig::default();
        let env_sum = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Write""#.into(),
            resource: "Demo::Doc".into(),
        };
        let shadow_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier1AbstractOver);

        // 1. Unknown 不得提升为无见证 Severity::High 缺陷。
        let unk = classify_full_shadow_bypass_outcome(
            "policy_0",
            &["policy_1"],
            env_sum.clone(),
            shadow_scope.clone(),
            CheckOutcome::Unknown {
                reason: "solver timeout".into(),
            },
        );
        assert!(
            matches!(&unk, FullShadowOutcome::Inconclusive(msg) if msg.contains("solver timeout")),
            "Unknown 必须映射为 Inconclusive 告警，实际: {unk:?}"
        );

        // 2. 有界证明（Tier3BoundedK 与 ZeroHistory+BoundedFallback）不得视为全局证明。
        let tier3_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(4));
        assert!(!is_global_proof(&tier3_scope));
        let k0_fallback_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        assert!(!is_global_proof(&k0_fallback_scope));
        let k0_exact_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
        assert!(is_global_proof(&k0_exact_scope));
        assert!(matches!(
            classify_full_shadow_bypass_outcome(
                "policy_0",
                &["policy_1"],
                env_sum.clone(),
                shadow_scope.clone(),
                CheckOutcome::Proved { scope: tier3_scope },
            ),
            FullShadowOutcome::Inconclusive(_)
        ));
        assert!(matches!(
            classify_full_shadow_bypass_outcome(
                "policy_0",
                &["policy_1"],
                env_sum.clone(),
                shadow_scope.clone(),
                CheckOutcome::Proved {
                    scope: k0_exact_scope,
                },
            ),
            FullShadowOutcome::NoBypass
        ));

        // 3. SymbolicSat 仍正常产出 Severity::High 旁路缺陷。
        let sat_out = classify_full_shadow_bypass_outcome(
            "policy_0",
            &["policy_1"],
            env_sum,
            shadow_scope.clone(),
            CheckOutcome::SymbolicSat {
                scope: shadow_scope,
                required_len: 120,
                reason: "over budget".into(),
                witness: None,
            },
        );
        assert!(matches!(
            sat_out,
            FullShadowOutcome::Bypass(finding)
                if finding.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard
                    && finding.severity == Severity::High
        ));

        // 4. run_static_defect_checks_with_warnings 在配额检查返回 Unknown 时记录告警而非静默吞掉。
        let schema_src = r#"
            namespace S30 {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::response {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("service schema");
        let unguarded_src = r#"
            permit(principal, action == S30::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h (S30::Action::"Call"::request{ input.amount: a } && tp(t))
                    )) <= 100
                }
            };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(unguarded_src, &ss, &ps, &cfg).unwrap();
        let perim = PerimeterConfig {
            expected_isolation_keys: vec![vec!["callerPrincipal".into()]],
            quota_rules: vec![QuotaRuleConfig {
                request_action: r#"S30::Action::"Call""#.into(),
                completion_action: r#"S30::Action::"Call"::response"#.into(),
                intended_limit: 100,
                window_secs: 3600,
                weight_field: Some("input.amount".into()),
            }],
            ..PerimeterConfig::default()
        };
        let (findings, warnings) =
            run_static_defect_checks_with_warnings(&bundle, Some(&perim), &cfg)
                .await
                .expect("带告警静态缺陷检查");
        assert!(
            findings
                .iter()
                .all(|f| f.kind != DefectKind::ResponseBasedRateLimitRace),
            "Unknown 不得伪造 ResponseBasedRateLimitRace 缺陷: {findings:?}"
        );
        assert!(
            warnings
                .iter()
                .any(|w| w.contains("ResponseBasedRateLimitRace")),
            "Unknown 必须记录到 warnings 中: {warnings:?}"
        );
    }

    #[tokio::test]
    async fn m4_static_term_satisfiable_accepts_k0_only_for_leaf_free_terms() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace M4 {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { x: Long } }
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { x: Long } }
                };
            }
        "#;
        let pol_src = r#"
            permit(principal is M4::Agent, action == M4::Action::"Transfer", resource is M4::Doc)
            when {
                context.input.x == 1
                && temporal { formerly within 10m M4::Action::"Approve"::request{} }
            };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::defaults();
        let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg).expect("bundle");
        let transfer_env = bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .expect("Transfer env");

        let k0_fallback =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        let k0_exact =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory)
                .with_bound_certificate(Some(BoundCertificate::ZeroHistory));
        let t3_k0 =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(0))
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        let t1_fallback =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier1AbstractOver)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: 0,
                }));
        assert!(is_leaf_free_zero_history_proof(&bundle, &k0_fallback));
        assert!(is_leaf_free_zero_history_proof(&bundle, &k0_exact));
        assert!(!is_leaf_free_zero_history_proof(&bundle, &t3_k0));
        assert!(!is_leaf_free_zero_history_proof(&bundle, &t1_fallback));

        let unsat_static_pol = Policy::parse(
            None,
            r#"permit(principal is M4::Agent, action == M4::Action::"Transfer", resource is M4::Doc) when { context.input.x > 5 && context.input.x < 3 };"#,
        )
        .expect("parse unsat static");
        let unsat_static = bundle
            .compile_policy_match_term(&unsat_static_pol, transfer_env.env())
            .expect("compile unsat static");
        assert!(!term_mentions_temporal_leaf(
            &unsat_static,
            transfer_env,
            &bundle
        ));
        assert_eq!(
            static_term_satisfiable(&bundle, transfer_env, &unsat_static, &cfg)
                .await
                .expect("leaf-free static sat"),
            TermSat::Unsat
        );

        let leaf_id = &bundle.executable_leaves()[0].id;
        let ctx_term = &transfer_env.symenv().request.context;
        let leaf_term = term_factory::record_get(ctx_term.clone(), &Attr::new(leaf_id));
        assert!(term_mentions_temporal_leaf(
            &leaf_term,
            transfer_env,
            &bundle
        ));
        assert!(term_mentions_temporal_leaf(ctx_term, transfer_env, &bundle));
        let leaf_sat = static_term_satisfiable(&bundle, transfer_env, &leaf_term, &cfg)
            .await
            .expect("leaf static sat");
        assert_ne!(
            leaf_sat,
            TermSat::Unsat,
            "leaf-bearing term must never accept K=0 BoundedFallback as Unsat"
        );
    }

    #[tokio::test]
    async fn m7_from_lowered_shadowed_forbid_skips_unique_non_optional_provider() {
        use dogwood_language::LoweredPolicySet;

        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace M7 {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { d: Long } }
                };
                action "Write" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { d: Long } }
                };
            }
        "#;
        let decls = ProviderDeclarations::from_json(
            r#"{
                "availableProviders": {
                    "Risk::Div": {
                        "argumentTypes": [{ "paramType": "integer" }],
                        "outputType": { "paramType": "integer" },
                        "implementation": { "kind": "rhai", "script": "fn evaluate(d) { 100 / d }" }
                    }
                }
            }"#,
        )
        .expect("provider decls");
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .providers(decls)
            .build()
            .expect("service schema");

        let pol_with_unique_provider = r#"
            permit(principal is M7::Agent, action == M7::Action::"Read", resource is M7::Doc);
            forbid(principal is M7::Agent, action == M7::Action::"Write", resource is M7::Doc)
            when { Risk::Div(context.input.d) >= 1 && context.input.d == 1 && context.input.d == 2 };
        "#;
        let lowered = LoweredPolicySet::from_str(pol_with_unique_provider, &ss, &ps)
            .expect("lower policy set");
        let bundle = CompiledDogwoodBundle::compile(lowered, &cfg).expect("compile from lowered");
        assert!(bundle.source_context().is_none());

        let (findings, warnings) = run_static_defect_checks_with_warnings(&bundle, None, &cfg)
            .await
            .expect("defect checks");
        assert!(
            findings
                .iter()
                .all(|f| f.kind != DefectKind::ShadowedForbid),
            "unique non-optional fallible provider must prevent false ShadowedForbid: {findings:?}"
        );
        assert!(
            warnings.iter().any(|w| w.contains("ShadowedForbid")),
            "expected conservative ShadowedForbid warning: {warnings:?}"
        );

        let pol_without_provider = r#"
            permit(principal is M7::Agent, action == M7::Action::"Read", resource is M7::Doc);
            forbid(principal is M7::Agent, action == M7::Action::"Write", resource is M7::Doc)
            when { context.input.d == 1 && context.input.d == 2 };
        "#;
        let lowered_plain =
            LoweredPolicySet::from_str(pol_without_provider, &ss, &ps).expect("lower plain");
        let plain_bundle = CompiledDogwoodBundle::compile(lowered_plain, &cfg).expect("compile");
        assert!(plain_bundle.source_context().is_none());
        let plain_sf = check_shadowed_forbid(&plain_bundle, &cfg)
            .await
            .expect("shadowed forbid plain");
        assert_eq!(plain_sf.len(), 1);
        assert_eq!(plain_sf[0].kind, DefectKind::ShadowedForbid);
    }

    #[test]
    fn r2_m4_zero_history_proof_rejects_response_and_error_decision_aliases_case_insensitively() {
        let schema_src = r#"
            namespace M4Alias {
                entity Agent;
                entity Doc;
                action "Read" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { x: Long } }
                };
            }
        "#;
        let pol_src = r#"
            permit(principal is M4Alias::Agent, action == M4Alias::Action::"Read", resource is M4Alias::Doc)
            when { context.input.x == 1 };
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");

        let mut cfg_contract = AnalysisConfig::default();
        cfg_contract
            .tier2
            .platform_contract
            .require_response_after_allowed_request = true;
        let scope_contract = ProofScope::from_config(
            &cfg_contract,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        )
        .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 0 }));

        let cfg_no_contract = AnalysisConfig::default();
        let scope_no_contract = ProofScope::from_config(
            &cfg_no_contract,
            ProviderModelTier::None,
            TierLevel::Tier0ZeroHistory,
        )
        .with_bound_certificate(Some(BoundCertificate::BoundedFallback { max_history_k: 0 }));

        for kind in [
            "response", "Response", "result", "Result", "return", "RETURN", "error", "Error",
            "failure", "Failure", "err", "ERR",
        ] {
            let events_src = format!(
                r#"
                decision event <A>::request {{
                    ...inputs(A),
                    callerPrincipal: principalType(A),
                    callerResource: resourceType(A),
                }}
                decision event <A>::{kind} {{
                    ...inputs(A),
                    callerPrincipal: principalType(A),
                    callerResource: resourceType(A),
                }}
                "#
            );
            let ss = ServiceSchema::builder()
                .event_schema_str(&events_src)
                .build()
                .expect("service schema");
            let bundle = CompiledDogwoodBundle::from_source(pol_src, &ss, &ps, &cfg_contract)
                .expect("bundle");
            assert!(
                !is_leaf_free_zero_history_proof(&bundle, &scope_contract),
                "decision kind `{kind}` must reject vacuous K=0 proof under require_response_after_allowed_request"
            );
            assert!(
                is_leaf_free_zero_history_proof(&bundle, &scope_no_contract),
                "decision kind `{kind}` remains accepted when require_response_after_allowed_request is false"
            );
        }

        // Non-decision response/result event must not block K=0 proof for request-only decision events.
        let non_decision_events = r#"
            decision event <A>::request {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
            event <A>::result {
                ...inputs(A),
                callerPrincipal: principalType(A),
                callerResource: resourceType(A),
            }
        "#;
        let ss_ok = ServiceSchema::builder()
            .event_schema_str(non_decision_events)
            .build()
            .expect("service schema");
        let ok_bundle = CompiledDogwoodBundle::from_source(pol_src, &ss_ok, &ps, &cfg_contract)
            .expect("bundle");
        assert!(is_leaf_free_zero_history_proof(&ok_bundle, &scope_contract));
    }

    #[tokio::test]
    async fn r3_finding4_aliasing_quota_weight_field_resolves_logged_path() {
        let cfg = AnalysisConfig::default();
        let schema_a = PolicySchema::from_cedarschema_str(
            r#"
            namespace Qa {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { real_amount: Long },
                };
            }
            "#,
        )
        .expect("schema a");
        let svc_a = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                    pin amt: Long = context.real_amount,
                }
                event <A>::response {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                }
                "#,
            )
            .build()
            .expect("svc a");
        let pol_a = r#"
            permit(principal, action == Qa::Action::"Call", resource)
            when {
                context.real_amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((Qa::Action::"Call"::request{ amt: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let b_a = CompiledDogwoodBundle::from_source(pol_a, &svc_a, &schema_a, &cfg).expect("ba");
        let env_a = &b_a.envs()[0];
        assert_eq!(
            resolve_quota_weight_field("amt", &b_a, env_a).expect("resolve logged alias"),
            vec!["amt".to_string()]
        );
        assert_eq!(
            resolve_quota_weight_field("context.real_amount", &b_a, env_a)
                .expect("resolve context target back to alias pin"),
            vec!["amt".to_string()]
        );

        let schema_b = PolicySchema::from_cedarschema_str(
            r#"
            namespace Qb {
                entity Agent;
                entity Tool;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long } },
                };
            }
            "#,
        )
        .expect("schema b");
        let svc_b = ServiceSchema::builder()
            .event_schema_str(
                r#"
                decision event <A>::request {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                    pin amount: Long = context.input.amount,
                }
                event <A>::response {
                    pin callerPrincipal: principalType(A) = principal,
                    callerResource: resourceType(A),
                }
                "#,
            )
            .build()
            .expect("svc b");
        let pol_b = r#"
            permit(principal, action == Qb::Action::"Call", resource)
            when {
                context.input.amount <= 40
                && temporal {
                    (sum a for (t: Timepoint), (a: Long). where (
                        formerly within 1h ((Qb::Action::"Call"::request{ amount: a } && a > 0) && tp(t))
                    )) <= 100
                }
            };
        "#;
        let b_b = CompiledDogwoodBundle::from_source(pol_b, &svc_b, &schema_b, &cfg).expect("bb");
        let env_b = &b_b.envs()[0];
        assert_eq!(
            resolve_quota_weight_field("amount", &b_b, env_b).expect("resolve top-level alias"),
            vec!["amount".to_string()]
        );
        let mut warnings = Vec::new();
        let rules = vec![QuotaRuleConfig {
            request_action: "Qa::Action::\"Call\"".into(),
            completion_action: "Qa::Action::\"Call\"::response".into(),
            intended_limit: 100,
            window_secs: 3600,
            weight_field: Some("amt".into()),
        }];
        let findings = check_response_based_rate_limit_race_with_keys(
            &b_a,
            &rules,
            &[vec!["callerPrincipal".into()], vec!["amt".into()]],
            &cfg,
            &mut warnings,
        )
        .await
        .expect("aliasing weight_field `amt` must not return ConfigParse");
        assert!(
            findings.is_empty() && warnings.is_empty(),
            "findings={findings:?} warnings={warnings:?}"
        );
    }

    #[tokio::test]
    async fn p1_2_complementary_dual_temporal_permits_have_no_false_defect4() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace P12Dual {
                entity Agent;
                entity Account;
                action "Approve" appliesTo { principal: [Agent], resource: [Account] };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { amount: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("events");

        // 两条互补时序 permit 覆盖 amount > 100，加上一条互不相交的静态 permit（amount <= 100）。
        // 对比集剥离全部时序 permit 后不得误报缺陷 #4。
        let src = r#"
            permit(principal, action == P12Dual::Action::"Transfer", resource)
            when { context.input.amount > 100 }
            when temporal { formerly within 10m P12Dual::Action::"Approve"::notice{} };

            permit(principal, action == P12Dual::Action::"Transfer", resource)
            when { context.input.amount > 100 }
            when temporal { !(formerly within 10m P12Dual::Action::"Approve"::notice{}) };

            permit(principal, action == P12Dual::Action::"Transfer", resource)
            when { context.input.amount <= 100 };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(src, &ss, &ps, &cfg).expect("bundle");
        let findings = check_unconditional_permit_bypass(&bundle, &[], &cfg)
            .await
            .expect("defect 4 check");
        assert!(
            findings.is_empty(),
            "互补双时序 permit + 无关静态 permit 不得误报缺陷 #4: {findings:?}"
        );
    }

    #[tokio::test]
    async fn p1_2_linear_projection_handles_10_plus_leaves_and_bipolar_witness() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace P12Lin {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo { principal: [Agent], resource: [Doc] };
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: { input: { highRisk: Bool, flag: Bool } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("events");

        // 1. 12 叶矛盾时序规则（> 旧 8 叶阈值）：线性投影不触发 OverApproxTier1 误跳过，检出 High 级 UnsatisfiableTemporalGuard。
        let mut twelve_clauses = String::new();
        for mins in 2..=11 {
            twelve_clauses.push_str(&format!(
                "when temporal {{ formerly within {mins}m P12Lin::Action::\"Approve\"::notice{{}} }}\n"
            ));
        }
        let unsat12_src = format!(
            r#"
            permit(principal, action == P12Lin::Action::"Call", resource)
            when {{ context.input.highRisk }}
            {twelve_clauses}
            when temporal {{ formerly within 5s P12Lin::Action::"Approve"::notice{{}} }}
            unless temporal {{ formerly within 1h P12Lin::Action::"Approve"::notice{{}} }};
            "#
        );
        let unsat12_bundle =
            CompiledDogwoodBundle::from_source(&unsat12_src, &ss, &ps, &cfg).expect("unsat12");
        assert_eq!(unsat12_bundle.executable_leaves().len(), 12);
        let deg = check_temporal_guard_degeneracy(&unsat12_bundle, &cfg)
            .await
            .expect("12-leaf degeneracy");
        assert!(
            deg.iter().any(|f| {
                f.kind == DefectKind::UnsatisfiableTemporalGuard && f.severity == Severity::High
            }),
            "12 叶跨块矛盾必须检出 High 级 UnsatisfiableTemporalGuard: {deg:?}"
        );

        // 2. 10 双极性叶（> 旧 6 叶阈值）：线性自由布尔 Term::Var 投影保留 highRisk 静态条件，零误报缺陷 #4。
        let mut bipolar_conj = String::from("context.input.highRisk");
        for mins in 1..=10 {
            bipolar_conj.push_str(&format!(
                " && (context.input.flag == temporal {{ formerly within {mins}m P12Lin::Action::\"Approve\"::notice{{}} }})"
            ));
        }
        let bipolar10_src = format!(
            r#"
            permit(principal, action == P12Lin::Action::"Call", resource)
            when {{ {bipolar_conj} }};
            permit(principal, action == P12Lin::Action::"Call", resource)
            when {{ !context.input.highRisk }};
            "#
        );
        let bipolar10_bundle =
            CompiledDogwoodBundle::from_source(&bipolar10_src, &ss, &ps, &cfg).expect("bipolar10");
        assert_eq!(bipolar10_bundle.executable_leaves().len(), 10);
        let call_env = bipolar10_bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Call"))
            .expect("Call env");
        let leaf_ids: Vec<String> = bipolar10_bundle
            .executable_leaves()
            .iter()
            .map(|l| l.id.clone())
            .collect();
        let leaf_id_refs: BTreeSet<&str> = leaf_ids.iter().map(String::as_str).collect();
        let guarded_pid = bipolar10_bundle
            .lowered()
            .as_cedar()
            .policies()
            .find(|p| collect_referenced_leaves(p, &leaf_id_refs).len() == 10)
            .map(|p| p.id().to_string())
            .expect("10-leaf guarded policy");
        let m_g = call_env
            .rule_match_term(&guarded_pid)
            .expect("guarded rule match term");
        let proj = project_leaves_linear(
            &m_g,
            &call_env.symenv().request.context,
            &leaf_ids,
            "__dw_test_b_",
        );
        assert_eq!(
            proj.free_vars.len(),
            10,
            "10 个双极性叶应映射为 10 个自由 Term::Var"
        );
        assert_ne!(proj.term, Term::from(true), "不得退化为常量 true");
        let bypass10 = check_unconditional_permit_bypass(&bipolar10_bundle, &[], &cfg)
            .await
            .expect("10-leaf bipolar bypass check");
        assert!(
            bypass10.is_empty(),
            "互斥 !highRisk 静态 permit 不得在 10 叶规则上误报缺陷 #4: {bypass10:?}"
        );

        // 3. 真实双极性局部旁路：线性自归约须产出 VerifiedReplay 见证且无 ReplayMismatch。
        let bipolar_real_src = r#"
            permit(principal, action == P12Lin::Action::"Call", resource)
            when {
                context.input.highRisk
                && (context.input.flag == temporal { formerly within 10m P12Lin::Action::"Approve"::notice{} })
            };
            permit(principal == P12Lin::Agent::"admin", action == P12Lin::Action::"Call", resource)
            when { context.input.highRisk };
        "#;
        let bipolar_real = CompiledDogwoodBundle::from_source(bipolar_real_src, &ss, &ps, &cfg)
            .expect("bipolar_real");
        let real_bypass = check_unconditional_permit_bypass(&bipolar_real, &[], &cfg)
            .await
            .expect("real bipolar bypass check");
        assert_eq!(real_bypass.len(), 1, "real_bypass={real_bypass:?}");
        assert_eq!(real_bypass[0].severity, Severity::Medium);
        assert!(
            real_bypass[0]
                .witnesses
                .iter()
                .any(|w| w.status == WitnessStatus::VerifiedReplay)
        );
    }

    #[tokio::test]
    async fn p1_2_full_shadow_applies_static_exemptions() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace P12Ex {
                entity Agent;
                entity Doc;
                action "Approve" appliesTo { principal: [Agent], resource: [Doc] };
                action "Write" appliesTo { principal: [Agent], resource: [Doc] };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::defaults();

        // 1. 全量遮蔽且完整声明豁免 -> 降级为 Info，ValidateReport::clean == true。
        let full_src = r#"
            @id("guarded")
            permit(principal, action == P12Ex::Action::"Write", resource)
            when temporal { formerly within 10m P12Ex::Action::"Approve"::request{} };

            @id("emergency")
            permit(principal, action == P12Ex::Action::"Write", resource);
        "#;
        let full_bundle = CompiledDogwoodBundle::from_source(full_src, &ss, &ps, &cfg).expect("b");
        let raw_findings = check_unconditional_permit_bypass(&full_bundle, &[], &cfg)
            .await
            .expect("raw bypass");
        assert!(
            raw_findings.iter().any(|f| f.severity == Severity::High),
            "未豁免全覆盖遮蔽应为 High: {raw_findings:?}"
        );
        let exemptions = vec![StaticExemptionDecl {
            guarded_policy_id: "guarded".into(),
            exempt_policy_ids: vec!["emergency".into()],
        }];
        let exempt_findings = check_unconditional_permit_bypass(&full_bundle, &exemptions, &cfg)
            .await
            .expect("exempt bypass");
        assert!(
            exempt_findings.iter().all(|f| f.severity == Severity::Info),
            "完整豁免的全覆盖遮蔽不得报 High/Medium: {exempt_findings:?}"
        );
        assert!(ValidateReport::from_findings(exempt_findings, Vec::new()).clean);

        // 2. 全量遮蔽但仅豁免 admin，非 admin 仍被未豁免规则遮蔽 -> 必须保持 High。
        let split_src = r#"
            @id("guarded")
            permit(principal, action == P12Ex::Action::"Write", resource)
            when temporal { formerly within 10m P12Ex::Action::"Approve"::request{} };

            @id("emergency")
            permit(principal == P12Ex::Agent::"admin", action == P12Ex::Action::"Write", resource);

            @id("leak")
            permit(principal, action == P12Ex::Action::"Write", resource)
            when { principal != P12Ex::Agent::"admin" };
        "#;
        let split_bundle =
            CompiledDogwoodBundle::from_source(split_src, &ss, &ps, &cfg).expect("split");
        let split_findings = check_unconditional_permit_bypass(&split_bundle, &exemptions, &cfg)
            .await
            .expect("split bypass");
        assert!(
            split_findings.iter().any(|f| f.severity == Severity::High),
            "扣除豁免后仍存在未豁免全遮蔽请求，必须保持 High: {split_findings:?}"
        );
    }

    #[tokio::test]
    async fn p1_2_action_spec_suffixes_typo_rejection_output_ip_and_principal_prefix() {
        // 1. action_spec_matches 兼容外部 ::request / ::response 后缀、严格区分引号内字面名与命名空间边界。
        assert!(action_spec_matches(r#"App::Action::"Foo"::request"#, "Foo"));
        assert!(action_spec_matches(
            r#"App::Action::"Foo"::response"#,
            "Foo"
        ));
        assert!(action_spec_matches(
            r#"Action::"Foo"::request"#,
            r#"Action::"Foo""#
        ));
        assert!(!action_spec_matches(
            r#"App::Action::"Foo"::request"#,
            r#"Action::"Foo""#
        ));
        assert!(!action_spec_matches(
            r#"App::Action::"Foo::request""#,
            r#"App::Action::"Foo"::request"#
        ));
        assert!(action_spec_matches(
            r#"App::Action::"Foo"::request"#,
            r#"App::Action::"Foo""#
        ));
        assert!(!action_spec_matches(
            r#"Other::Action::"Foo"::request"#,
            r#"App::Action::"Foo""#
        ));
        assert!(action_spec_matches(
            r#"App::Action::"Foo"::request"#,
            "Foo::request"
        ));
        assert!(!action_spec_matches(
            r#"App::Action::"Foo"::response"#,
            "Foo::request"
        ));
        assert!(!action_spec_matches(
            r#"App::Action::"Foo""#,
            "Foo::request"
        ));
        assert!(action_spec_matches(
            r#"App::Action::"Foo"::request"#,
            r#"App::Action::"Foo"::request"#
        ));
        assert!(!action_spec_matches(
            r#"App::Action::"Foo"::response"#,
            r#"App::Action::"Foo"::request"#
        ));

        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace Hyg {
                entity Agent = { org: String };
                entity Doc;
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Doc],
                    context: {
                        sourceIp: ipaddr,
                        output?: { ip: ipaddr }
                    }
                };
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::defaults();
        let src = r#"
            permit(principal, action == Hyg::Action::"Call", resource)
            when {
                principal.org == "acme"
                && context.sourceIp.isInRange(ip("10.0.0.0/8"))
            };
        "#;
        let bundle = CompiledDogwoodBundle::from_source(src, &ss, &ps, &cfg).expect("bundle");

        // 2. 拼写错误的动作名必须返回 Err(Error::InvalidArgs)，严禁静默 0 查询返回 clean = true。
        let typo_perim = PerimeterConfig {
            flow: FlowPerimeter {
                sensitive_sinks: vec![r#"Hyg::Action::"TypoSink""#.into()],
                trusted_approvals: vec![r#"Hyg::Action::"Call""#.into()],
                ..FlowPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        assert!(matches!(
            check_data_perimeter(&bundle, &typo_perim, &cfg).await,
            Err(Error::InvalidArgs(_))
        ));

        let typo_quota = vec![QuotaRuleConfig {
            request_action: "NoSuchAction".into(),
            completion_action: r#"Hyg::Action::"Call""#.into(),
            intended_limit: 1,
            window_secs: 60,
            weight_field: None,
        }];
        assert!(matches!(
            check_response_based_rate_limit_race(&bundle, &typo_quota, &cfg).await,
            Err(Error::InvalidArgs(_))
        ));

        // 3. 网络自动发现排除 context.output.ip；trusted_org_attr 剥离 "principal." 前缀。
        let ok_perim = PerimeterConfig {
            identity: IdentityPerimeter {
                trusted_orgs: vec!["acme".into()],
                trusted_org_attr: Some("principal.org".into()),
                delegation_actions: Vec::new(),
                ..IdentityPerimeter::default()
            },
            network: NetworkPerimeter {
                expected_cidrs: vec!["10.0.0.0/8".into()],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let ok_rep = check_data_perimeter(&bundle, &ok_perim, &cfg)
            .await
            .expect("ok perimeter");
        assert!(
            ok_rep.clean,
            "context.output.ip 必须被排除且 principal.org 须剥离前缀后通过: {ok_rep}"
        );

        let bad_output_attr = PerimeterConfig {
            network: NetworkPerimeter {
                expected_cidrs: vec!["10.0.0.0/8".into()],
                source_ip_attr: Some("context.output.ip".into()),
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        assert!(matches!(
            check_data_perimeter(&bundle, &bad_output_attr, &cfg).await,
            Err(Error::ConfigParse(_))
        ));

        // 4. RequestDomain 域收窄与 ContractOverApprox 均不得视为全局证明。
        let narrowed_cfg = AnalysisConfig {
            domain: grimsel_symcc::QueryDomain::RequestDomain,
            ..AnalysisConfig::default()
        };
        let narrowed_scope = ProofScope::from_config(
            &narrowed_cfg,
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        assert!(!is_global_proof(&narrowed_scope));
        let contract_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::ContractOverApprox,
            TierLevel::Tier2ExactDecidable,
        );
        assert!(!is_global_proof(&contract_scope));

        let narrowed_bundle =
            CompiledDogwoodBundle::from_source(src, &ss, &ps, &narrowed_cfg).expect("narrowed");
        let narrowed_rep = check_data_perimeter(&narrowed_bundle, &ok_perim, &narrowed_cfg)
            .await
            .expect("narrowed perimeter");
        assert!(
            !narrowed_rep.clean,
            "RequestDomain 域窄化周界结果不得静默 clean = true: {narrowed_rep:?}"
        );
        assert!(
            !narrowed_rep.all_proved_allowing_bounded(),
            "域窄化不得被 --allow-bounded-bmc 放行"
        );
        assert!(
            narrowed_rep
                .violations
                .iter()
                .all(|v| v.message.contains("Inconclusive"))
        );
        assert!(!narrowed_rep.warnings.is_empty());
    }

    #[tokio::test]
    async fn unambiguous_span_attribution_multi_rule_and_multi_leaf() {
        let cfg = AnalysisConfig::default();
        let schema_src = r#"
            namespace SpanDemo {
                entity Agent;
                entity Tool;
                action "Audit" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { note: String } }
                };
                action "Call" appliesTo {
                    principal: [Agent],
                    resource: [Tool],
                    context: { input: { amount: Long } }
                };
            }
        "#;
        let events_src = r#"
            decision event <A>::request {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                sessionId: String,
            }
            event <A>::response {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                callerResource: resourceType(A),
                sessionId: String,
            }
            event <A>::notice {
                ...inputs(A),
                pin callerPrincipal: principalType(A) = principal,
                sessionId: String,
            }
        "#;
        let ps = PolicySchema::from_cedarschema_str(schema_src).expect("schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("service schema");

        // 1a. Full-shadow bypass with a single responsible unconditional rule attributes exact span.
        let unique_shadow_src = concat!(
            "@id(\"guarded\")\n",
            "permit(principal, action == SpanDemo::Action::\"Call\", resource)\n",
            "when temporal { formerly within 10m SpanDemo::Action::\"Audit\"::notice{} };\n",
            "permit(principal, action == SpanDemo::Action::\"Call\", resource);\n",
        );
        let unique_shadow_bundle =
            CompiledDogwoodBundle::from_source(unique_shadow_src, &ss, &ps, &cfg).expect("bundle");
        let unique_shadow_findings =
            check_unconditional_permit_bypass(&unique_shadow_bundle, &[], &cfg)
                .await
                .expect("unique shadow check");
        let unique_shadow = unique_shadow_findings
            .iter()
            .find(|f| {
                f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard
                    && f.severity == Severity::High
            })
            .expect("unique full shadow");
        let unique_span = unique_shadow
            .span
            .as_ref()
            .expect("unique bypass must have span");
        assert_eq!(unique_span.start_line, 4);
        assert_eq!(unique_span.end_line, 4);
        assert_eq!(
            &unique_shadow_src[unique_span.start_byte..unique_span.end_byte],
            r#"permit(principal, action == SpanDemo::Action::"Call", resource);"#
        );

        // 1b. Full-shadow bypass with TWO identical unconditional rules is ambiguous -> span == None.
        let ambig_shadow_src = concat!(
            "@id(\"guarded\")\n",
            "permit(principal, action == SpanDemo::Action::\"Call\", resource)\n",
            "when temporal { formerly within 10m SpanDemo::Action::\"Audit\"::notice{} };\n",
            "permit(principal, action == SpanDemo::Action::\"Call\", resource);\n",
            "permit(principal, action == SpanDemo::Action::\"Call\", resource);\n",
        );
        let ambig_shadow_bundle =
            CompiledDogwoodBundle::from_source(ambig_shadow_src, &ss, &ps, &cfg).expect("bundle");
        let ambig_shadow_findings =
            check_unconditional_permit_bypass(&ambig_shadow_bundle, &[], &cfg)
                .await
                .expect("ambig shadow check");
        let ambig_shadow = ambig_shadow_findings
            .iter()
            .find(|f| {
                f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard
                    && f.severity == Severity::High
            })
            .expect("ambiguous full shadow");
        assert_eq!(
            ambig_shadow.span, None,
            "multiple co-determining unconditional rules must return span=None instead of guessing"
        );

        // 2a. ResponseBasedRateLimitRace: structured AST matching skips string-literal decoy leaf 1
        // and attributes exact span to leaf 2 referencing Call::response.
        let quota_decoy_src = concat!(
            "permit(principal, action == SpanDemo::Action::\"Call\", resource)\n",
            "when temporal { formerly within 1h SpanDemo::Action::\"Audit\"::notice{ input.note: \"Call::response\" } }\n",
            "when temporal {\n",
            "    exists (n: Long). (\n",
            "        (count for (t: Timepoint). where (\n",
            "            formerly within 1h (SpanDemo::Action::\"Call\"::response{} && tp(t))\n",
            "        )) == n && n < 2\n",
            "    )\n",
            "};\n",
        );
        let quota_decoy_bundle =
            CompiledDogwoodBundle::from_source(quota_decoy_src, &ss, &ps, &cfg).expect("bundle");
        let quota_rules = vec![QuotaRuleConfig {
            request_action: r#"SpanDemo::Action::"Call""#.into(),
            completion_action: r#"SpanDemo::Action::"Call"::response"#.into(),
            intended_limit: 2,
            window_secs: 3600,
            weight_field: None,
        }];
        let decoy_findings =
            check_response_based_rate_limit_race(&quota_decoy_bundle, &quota_rules, &cfg)
                .await
                .expect("quota decoy check");
        assert_eq!(decoy_findings.len(), 1);
        let decoy_span = decoy_findings[0]
            .span
            .as_ref()
            .expect("unique completion_action leaf must be attributed");
        assert_eq!(decoy_span.start_line, 4);
        assert_eq!(decoy_span.end_line, 8);
        let decoy_slice = &quota_decoy_src[decoy_span.start_byte..decoy_span.end_byte];
        assert!(
            decoy_slice.contains("count for (t: Timepoint)") && !decoy_slice.contains("Audit"),
            "must attribute Call::response leaf, not string-literal decoy: {decoy_slice:?}"
        );

        // 2b. ResponseBasedRateLimitRace: two leaves referencing Call::response in the same rule -> span == None.
        let quota_ambig_src = concat!(
            "permit(principal, action == SpanDemo::Action::\"Call\", resource)\n",
            "when temporal {\n",
            "    exists (c: Long). (\n",
            "        (count for (t: Timepoint). where (\n",
            "            formerly within 1h (SpanDemo::Action::\"Call\"::response{} && tp(t))\n",
            "        )) == c && c < 2\n",
            "    )\n",
            "}\n",
            "when temporal {\n",
            "    exists (c2: Long). (\n",
            "        (count for (t: Timepoint). where (\n",
            "            formerly within 2h (SpanDemo::Action::\"Call\"::response{} && tp(t))\n",
            "        )) == c2 && c2 < 5\n",
            "    )\n",
            "};\n",
        );
        let quota_ambig_bundle =
            CompiledDogwoodBundle::from_source(quota_ambig_src, &ss, &ps, &cfg).expect("bundle");
        let ambig_quota_findings =
            check_response_based_rate_limit_race(&quota_ambig_bundle, &quota_rules, &cfg)
                .await
                .expect("quota ambig check");
        assert_eq!(ambig_quota_findings.len(), 1);
        assert_eq!(
            ambig_quota_findings[0].span, None,
            "multiple active leaves matching completion_action must return span=None"
        );

        // 3a. CrossPartitionStateBleed: single active leaf attributes exact leaf span.
        let bleed_keys = vec![vec!["callerPrincipal".into()], vec!["sessionId".into()]];
        let bleed_unique_src = concat!(
            "permit(principal, action == SpanDemo::Action::\"Call\", resource)\n",
            "when temporal { formerly within 10m SpanDemo::Action::\"Audit\"::notice{} };\n",
        );
        let bleed_unique_bundle =
            CompiledDogwoodBundle::from_source(bleed_unique_src, &ss, &ps, &cfg).expect("bundle");
        let bleed_unique_findings =
            check_cross_partition_state_bleed(&bleed_unique_bundle, &bleed_keys, &cfg)
                .await
                .expect("bleed unique check");
        assert_eq!(bleed_unique_findings.len(), 1);
        let bleed_span = bleed_unique_findings[0]
            .span
            .as_ref()
            .expect("single active bleed leaf must carry span");
        assert_eq!(bleed_span.start_line, 2);
        assert_eq!(bleed_span.end_line, 2);
        assert_eq!(
            &bleed_unique_src[bleed_span.start_byte..bleed_span.end_byte],
            r#"formerly within 10m SpanDemo::Action::"Audit"::notice{}"#
        );

        // 3b. CrossPartitionStateBleed: two active leaves in one rule -> ambiguous -> span == None.
        let bleed_ambig_src = concat!(
            "permit(principal, action == SpanDemo::Action::\"Call\", resource)\n",
            "when temporal { formerly within 10m SpanDemo::Action::\"Audit\"::notice{} }\n",
            "when temporal { formerly within 20m SpanDemo::Action::\"Audit\"::notice{} };\n",
        );
        let bleed_ambig_bundle =
            CompiledDogwoodBundle::from_source(bleed_ambig_src, &ss, &ps, &cfg).expect("bundle");
        let bleed_ambig_findings =
            check_cross_partition_state_bleed(&bleed_ambig_bundle, &bleed_keys, &cfg)
                .await
                .expect("bleed ambig check");
        assert_eq!(bleed_ambig_findings.len(), 1);
        assert_eq!(
            bleed_ambig_findings[0].span, None,
            "multiple co-determining bleed leaves must return span=None"
        );
    }

    #[tokio::test]
    async fn c1_context_perimeter_t1_rejection_egress_hosts_and_res_conf() {
        let cfg = AnalysisConfig::default();
        let (actions_src, events_src) = crate::presets::grimsel_schema_snapshot();
        let ps = PolicySchema::from_cedarschema_str(actions_src).expect("grimsel actions schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("grimsel events schema");

        let base_policy = r#"
            permit (principal, action == Box::Action::"http:request", resource)
            when {
                context.input.host like "*.trusted.internal"
            };
            permit (principal, action == Box::Action::"fs:read", resource);
            forbid (principal, action, resource)
            when {
                context has dbox && context.dbox has res_conf && (
                    context.dbox.res_conf.contains("secret:pii") ||
                    context.dbox.res_conf.contains("secret:key")
                )
            };
        "#;
        let clean_bundle =
            CompiledDogwoodBundle::from_source(base_policy, &ss, &ps, &cfg).expect("clean bundle");

        // 1. Rule T1 rejects input / context.input on every trusted context attribute field.
        let t1_cases = [
            PerimeterConfig {
                identity: IdentityPerimeter {
                    require_delegation_in_scope_attr: Some("input.intercepted".into()),
                    ..IdentityPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                identity: IdentityPerimeter {
                    max_delegation_hops_attr: Some("context.input.port".into()),
                    max_delegation_hops: Some(3),
                    ..IdentityPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                identity: IdentityPerimeter {
                    max_risk_attr: Some("input.port".into()),
                    max_risk_score: Some(1),
                    ..IdentityPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                identity: IdentityPerimeter {
                    max_risk_attr: Some("dbox.risk".into()),
                    max_risk_score: Some(1),
                    max_risk_requires_attr: Some("context.input.path".into()),
                    ..IdentityPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                resource: ResourcePerimeter {
                    forbidden_res_conf_attr: Some("context.input.credential_reads".into()),
                    forbidden_res_conf_tags: vec!["secret:key".into()],
                    ..ResourcePerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                network: NetworkPerimeter {
                    egress_actions: vec![r#"Box::Action::"http:request""#.into()],
                    egress_payload_conf_attr: Some("input.credential_reads".into()),
                    require_positive_conf_bound: true,
                    ..NetworkPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                network: NetworkPerimeter {
                    egress_actions: vec![r#"Box::Action::"http:request""#.into()],
                    egress_payload_conf_attr: Some("dbox.payload_conf_classes".into()),
                    egress_payload_integ_attr: Some("context.input.credential_reads".into()),
                    require_clean_integ_for_conf: true,
                    ..NetworkPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                network: NetworkPerimeter {
                    egress_actions: vec![r#"Box::Action::"http:request""#.into()],
                    egress_payload_conf_attr: Some("dbox.payload_conf_classes".into()),
                    egress_res_tags_attr: Some("context.input.credential_reads".into()),
                    require_target_tag_for_conf: true,
                    ..NetworkPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                network: NetworkPerimeter {
                    egress_actions: vec![r#"Box::Action::"http:request""#.into()],
                    forbidden_conf_tags_attr: Some("context.input.credential_reads".into()),
                    forbidden_conf_tags: vec!["secret:env".into()],
                    ..NetworkPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                flow: FlowPerimeter {
                    sensitive_sinks: vec![r#"Box::Action::"shell:spawn""#.into()],
                    sink_integ_clearance_attr: Some("context.input.credential_reads".into()),
                    ..FlowPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                flow: FlowPerimeter {
                    transition_guard: Some(TransitionGuardConfig {
                        actions: vec![r#"Box::Action::"taint:declassify""#.into()],
                        provenance_clean_attr: Some("context.input.reason".into()),
                        ..TransitionGuardConfig::default()
                    }),
                    ..FlowPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                flow: FlowPerimeter {
                    transition_guard: Some(TransitionGuardConfig {
                        actions: vec![r#"Box::Action::"taint:declassify""#.into()],
                        approval_verified_attr: Some("input.approver".into()),
                        require_authority: true,
                        ..TransitionGuardConfig::default()
                    }),
                    ..FlowPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                flow: FlowPerimeter {
                    required_context_attrs: vec![RequiredContextAttrRule {
                        actions: vec![r#"Box::Action::"http:request""#.into()],
                        attr: "context.input.host".into(),
                    }],
                    ..FlowPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                flow: FlowPerimeter {
                    sensitive_sinks: vec![r#"Box::Action::"shell:spawn""#.into()],
                    forbidden_sink_conf_attr: Some("input.credential_reads".into()),
                    forbidden_sink_conf_tags: vec!["secret:env".into()],
                    ..FlowPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
            PerimeterConfig {
                flow: FlowPerimeter {
                    sensitive_sinks: vec![r#"Box::Action::"shell:spawn""#.into()],
                    forbidden_sink_integ_attr: Some("context.input.credential_reads".into()),
                    forbidden_sink_integ_tags: vec!["untrusted:web".into()],
                    ..FlowPerimeter::default()
                },
                ..PerimeterConfig::default()
            },
        ];
        for (idx, bad_cfg) in t1_cases.iter().enumerate() {
            let res = check_data_perimeter(&clean_bundle, bad_cfg, &cfg).await;
            assert!(
                matches!(res, Err(Error::ConfigParse(_))),
                "T1 case {idx} must be rejected with ConfigParse, got: {res:?}"
            );
        }

        // Verify nested trusted paths under context.dbox.* and context.dbox.transition.* parse cleanly
        // while untrusted context.input.* / context.output.* / providers are rejected.
        assert_eq!(
            parse_trusted_context_attr(
                "context.dbox.transition.provenance_clean",
                "TransitionGuardConfig",
                "provenance_clean_attr"
            )
            .expect("nested trusted transition path must parse"),
            vec!["dbox", "transition", "provenance_clean"]
        );
        assert_eq!(
            parse_trusted_context_attr(
                "dbox.payload_conf_classes",
                "NetworkPerimeter",
                "egress_payload_conf_attr"
            )
            .expect("dbox payload path must parse"),
            vec!["dbox", "payload_conf_classes"]
        );
        assert!(
            parse_trusted_context_attr("context.input.approver", "Test", "attr").is_err(),
            "context.input.* must be rejected"
        );
        assert!(
            parse_trusted_context_attr("context.output.result", "Test", "attr").is_err(),
            "context.output.* must be rejected"
        );
        assert!(
            parse_trusted_context_attr("context.providers.score", "Test", "attr").is_err(),
            "context.providers.* must be rejected"
        );

        // 2. allowed_egress_hosts & forbidden_res_conf_tags: clean policy passes, loose policy fails with VerifiedReplay.
        let hosts_and_res_conf = PerimeterConfig {
            resource: ResourcePerimeter {
                forbidden_res_conf_attr: Some("dbox.res_conf".into()),
                forbidden_res_conf_tags: vec!["secret:pii".into(), "secret:key".into()],
                ..ResourcePerimeter::default()
            },
            network: NetworkPerimeter {
                egress_actions: vec![r#"Box::Action::"http:request""#.into()],
                egress_host_attr: Some("input.host".into()),
                allowed_egress_hosts: vec![
                    "api.internal.example".into(),
                    "*.trusted.internal".into(),
                ],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        let clean_rep = check_data_perimeter(&clean_bundle, &hosts_and_res_conf, &cfg)
            .await
            .expect("clean hosts + res_conf check");
        assert!(clean_rep.clean, "clean policy must pass: {clean_rep}");

        let loose_policy = r#"
            permit (principal, action == Box::Action::"http:request", resource);
            permit (principal, action == Box::Action::"fs:read", resource);
        "#;
        let loose_bundle =
            CompiledDogwoodBundle::from_source(loose_policy, &ss, &ps, &cfg).expect("loose bundle");
        let loose_rep = check_data_perimeter(&loose_bundle, &hosts_and_res_conf, &cfg)
            .await
            .expect("loose hosts + res_conf check");
        assert!(!loose_rep.clean);
        assert!(loose_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Network
                && v.check_id.as_deref() == Some("network:egress_hosts")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }));
        assert!(loose_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Resource
                && v.check_id.as_deref() == Some("resource:forbidden_res_conf")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }));
    }

    #[tokio::test]
    async fn whitebox_set_inclusion_transition_completeness_and_registry_checks() {
        let cfg = AnalysisConfig::default();
        let (actions_src, events_src) = crate::presets::grimsel_schema_snapshot();
        let ps = PolicySchema::from_cedarschema_str(actions_src).expect("grimsel actions schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("grimsel events schema");

        // Reference white-box set-inclusion policy pack with positive containsAll clearance,
        // clean destructive integrity, T4 transition provenance & authority, and fail-closed dbox guard.
        let clean_policy = r#"
@id("global_require_dbox_context")
forbid (principal, action, resource)
when {
    !(context has dbox)
};

@id("global_ifc_conf_egress_guard")
forbid (
    principal,
    action in [
        Box::Action::"http:request",
        Box::Action::"net:connect",
        Box::Action::"websocket:connect",
        Box::Action::"mcp:call"
    ],
    resource
)
when {
    context has dbox &&
    !context.dbox.payload_conf_classes.isEmpty()
}
unless {
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("res:vault") &&
    ["secret:env"].containsAll(context.dbox.payload_conf_classes) &&
    context.dbox.payload_integ_classes.isEmpty()
};

@id("global_ifc_vault_integ_guard")
forbid (
    principal,
    action in [
        Box::Action::"http:request",
        Box::Action::"net:connect",
        Box::Action::"websocket:connect",
        Box::Action::"mcp:call"
    ],
    resource
)
when {
    context has dbox &&
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("res:vault") &&
    !context.dbox.payload_integ_classes.isEmpty()
};

@id("global_ifc_integ_destructive_guard")
forbid (
    principal,
    action in [
        Box::Action::"fs:delete",
        Box::Action::"shell:exec",
        Box::Action::"shell:spawn"
    ],
    resource
)
when {
    context has dbox &&
    !context.dbox.integ_classes.isEmpty()
};

@id("global_taint_transition_require_clean_provenance")
forbid (
    principal,
    action in [
        Box::Action::"taint:declassify",
        Box::Action::"taint:endorse"
    ],
    resource
)
when {
    !(context has dbox &&
      context.dbox has transition &&
      context.dbox.transition.provenance_clean)
};

@id("global_taint_transition_admin_approval")
permit (
    principal,
    action in [
        Box::Action::"taint:declassify",
        Box::Action::"taint:endorse"
    ],
    resource
)
when {
    context has dbox &&
    context.dbox has transition &&
    context.dbox.transition.approval_verified
};

@id("role_env_redactor_declassify")
permit (
    principal,
    action == Box::Action::"taint:declassify",
    resource
)
when {
    context has dbox &&
    context.dbox.direct_roles.contains("env-redactor") &&
    context.dbox has transition &&
    !context.dbox.transition.from_conf_classes.isEmpty() &&
    ["secret:env"].containsAll(context.dbox.transition.from_conf_classes) &&
    context.dbox.transition.to_conf.isEmpty()
};

@id("outbox_block_unredacted_read")
forbid (
    principal,
    action == Box::Action::"fs:read",
    resource
)
when {
    context.input.path like "/workspace/outbox/*" &&
    context has dbox &&
    context.dbox has res_conf &&
    !context.dbox.res_conf.isEmpty()
}
unless {
    context.dbox.direct_roles.contains("env-redactor")
};

@id("base_allow_read")
permit (principal in Box::Role::"coder", action == Box::Action::"fs:read", resource)
when {
    context.input.path like "/workspace/*"
}
unless {
    context.input.path like "*/.ssh/*" ||
    context.input.path like "*/.aws/*"
};

@id("base_allow_http")
permit (principal in Box::Role::"coder", action == Box::Action::"http:request", resource);

@id("base_allow_delete")
permit (principal in Box::Role::"coder", action == Box::Action::"fs:delete", resource);
"#;

        let valid_registry = RegistryConsistencyConfig {
            roles: Some(RegistryRolesDecl::Map(BTreeMap::from([(
                "coder".to_string(),
                vec!["reviewer".to_string()],
            )]))),
            agents: vec![RegistryAgentEntry {
                id: "redactor".to_string(),
                roles: vec!["env-redactor".to_string()],
                ..RegistryAgentEntry::default()
            }],
            resources: vec![
                RegistryResourceEntry {
                    id: "internal-vault".to_string(),
                    tags: vec!["res:vault".to_string()],
                    ..RegistryResourceEntry::default()
                },
                RegistryResourceEntry {
                    id: "env-secrets".to_string(),
                    tags: vec!["secret:env:prod".to_string()],
                    ..RegistryResourceEntry::default()
                },
            ],
            ..RegistryConsistencyConfig::default()
        };

        let mut perim = crate::presets::get_preset("grimsel-standard")
            .expect("grimsel-standard")
            .config;
        perim.network.cleared_targets = vec![SinkClearanceTarget {
            res_tag: Some("res:vault".to_string()),
            cleared_conf_classes: vec!["secret:env".to_string()],
            cleared_integ_classes: Vec::new(),
        }];
        if let Some(ref mut tg) = perim.flow.transition_guard {
            tg.direct_role_rules = vec![DirectRoleTransitionRule {
                role: "env-redactor".to_string(),
                actions: vec![r#"Box::Action::"taint:declassify""#.to_string()],
                allowed_from_conf_classes: Some(vec!["secret:env".to_string()]),
                require_empty_to_conf: true,
                ..DirectRoleTransitionRule::default()
            }];
        }
        perim.registry = Some(valid_registry.clone());
        // Add delegation guards so identity dimension passes too.
        let full_clean_policy = format!(
            "{clean_policy}\n\
            @id(\"global_delegation_guards\")\n\
            forbid (principal, action, resource)\n\
            when {{\n\
                context has dbox && context.dbox has delegation && (\n\
                    !context.dbox.delegation.in_scope ||\n\
                    context.dbox.delegation.hop_count > 3 ||\n\
                    context.dbox.risk >= 2\n\
                )\n\
            }};\n"
        );

        let clean_bundle = CompiledDogwoodBundle::from_source(&full_clean_policy, &ss, &ps, &cfg)
            .expect("clean policy must compile");
        let defect_findings = run_static_defect_checks(&clean_bundle, Some(&perim), &cfg)
            .await
            .expect("validate clean policy");
        assert!(
            defect_findings.is_empty(),
            "clean white-box policy must have 0 static findings: {defect_findings:?}"
        );
        let clean_rep = check_data_perimeter(&clean_bundle, &perim, &cfg)
            .await
            .expect("perimeter check on clean policy");
        assert!(
            clean_rep.clean && clean_rep.violations.is_empty(),
            "clean white-box policy must pass all white-box perimeter proofs: {clean_rep}"
        );

        // Broken 1: negative blocklist instead of positive containsAll on outbound egress.
        let negative_blocklist_policy = r#"
@id("global_require_dbox")
forbid (principal, action, resource) when { !(context has dbox) };
@id("allow_http")
permit (principal, action == Box::Action::"http:request", resource);
@id("broken_negative_egress")
forbid (principal, action == Box::Action::"http:request", resource)
when {
    context has dbox &&
    (context.dbox.payload_conf_classes.contains("secret:ssh") ||
     context.dbox.payload_conf_classes.contains("secret:aws"))
};
"#;
        let neg_bundle =
            CompiledDogwoodBundle::from_source(negative_blocklist_policy, &ss, &ps, &cfg)
                .expect("neg blocklist bundle");
        let neg_rep = check_data_perimeter(
            &neg_bundle,
            &crate::presets::get_preset("grimsel-standard")
                .expect("preset")
                .config,
            &cfg,
        )
        .await
        .expect("check neg blocklist");
        assert!(neg_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Network
                && v.check_id.as_deref() == Some("network:egress_positive_conf_bound")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }));

        // Broken 2: omits provenance_clean on taint:declassify.
        let no_prov_policy = r#"
@id("broken_declassify_no_prov")
permit (principal, action == Box::Action::"taint:declassify", resource)
when {
    context has dbox &&
    context.dbox has transition &&
    context.dbox.transition.approval_verified
};
"#;
        let no_prov_bundle = CompiledDogwoodBundle::from_source(no_prov_policy, &ss, &ps, &cfg)
            .expect("no prov bundle");
        let no_prov_rep = check_data_perimeter(
            &no_prov_bundle,
            &crate::presets::get_preset("grimsel-standard")
                .expect("preset")
                .config,
            &cfg,
        )
        .await
        .expect("check no prov");
        assert!(no_prov_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Flow
                && v.check_id.as_deref() == Some("flow:transition_provenance_clean")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }));

        // Broken 3: trusts context.input.approver or Role DAG inheritance instead of direct_roles / approval_verified.
        let untrusted_input_policy = r#"
@id("prov_guard")
forbid (principal, action == Box::Action::"taint:declassify", resource)
when {
    !(context has dbox && context.dbox has transition && context.dbox.transition.provenance_clean)
};
@id("broken_trust_input_approver")
permit (principal, action == Box::Action::"taint:declassify", resource)
when {
    context.input.approver == "admin"
};
"#;
        let untrusted_bundle =
            CompiledDogwoodBundle::from_source(untrusted_input_policy, &ss, &ps, &cfg)
                .expect("untrusted input bundle");
        let untrusted_rep = check_data_perimeter(
            &untrusted_bundle,
            &crate::presets::get_preset("grimsel-standard")
                .expect("preset")
                .config,
            &cfg,
        )
        .await
        .expect("check untrusted input");
        assert!(untrusted_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Flow
                && v.check_id.as_deref() == Some("flow:transition_authority")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }));

        // Broken 4: DAG inheritance role (principal in Box::Role::"env-redactor") instead of direct_roles.
        let dag_role_policy = r#"
@id("prov_guard")
forbid (principal, action == Box::Action::"taint:declassify", resource)
when {
    !(context has dbox && context.dbox has transition && context.dbox.transition.provenance_clean)
};
@id("broken_dag_role_declassify")
permit (principal in Box::Role::"env-redactor", action == Box::Action::"taint:declassify", resource)
when {
    context has dbox &&
    context.dbox has transition &&
    ["secret:env"].containsAll(context.dbox.transition.from_conf_classes)
};
"#;
        let dag_bundle = CompiledDogwoodBundle::from_source(dag_role_policy, &ss, &ps, &cfg)
            .expect("dag bundle");
        let dag_rep = check_data_perimeter(
            &dag_bundle,
            &crate::presets::get_preset("grimsel-standard")
                .expect("preset")
                .config,
            &cfg,
        )
        .await
        .expect("check dag role");
        assert!(dag_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Flow
                && v.check_id.as_deref() == Some("flow:transition_authority")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }));

        // Broken 5: missing fail-closed dbox context guard on http:request.
        let missing_dbox_guard_policy = r#"
@id("allow_http")
permit (principal, action == Box::Action::"http:request", resource);
@id("egress_guard_only_when_dbox_present")
forbid (principal, action == Box::Action::"http:request", resource)
when {
    context has dbox &&
    !context.dbox.payload_conf_classes.isEmpty()
};
"#;
        let missing_dbox_bundle =
            CompiledDogwoodBundle::from_source(missing_dbox_guard_policy, &ss, &ps, &cfg)
                .expect("missing dbox bundle");
        let missing_dbox_rep = check_data_perimeter(
            &missing_dbox_bundle,
            &crate::presets::get_preset("grimsel-standard")
                .expect("preset")
                .config,
            &cfg,
        )
        .await
        .expect("check missing dbox");
        assert!(missing_dbox_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Flow
                && v.check_id.as_deref() == Some("flow:context_completeness:dbox")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }));

        // Broken 6: Policy-Registry Consistency catches undeclared res:* tag and undeclared role.
        let bad_registry = RegistryConsistencyConfig {
            declared_roles: vec!["coder".to_string()],
            declared_res_tags: vec!["res:other".to_string()],
            ..RegistryConsistencyConfig::default()
        };
        let reg_findings = check_policy_registry_consistency_findings(&clean_bundle, &bad_registry);
        assert!(
            reg_findings
                .iter()
                .any(|f| f.message.contains("env-redactor")),
            "must flag undeclared direct_roles entry `env-redactor`: {reg_findings:?}"
        );
        assert!(
            reg_findings.iter().any(|f| f.message.contains("res:vault")),
            "must flag undeclared res:* tag `res:vault`: {reg_findings:?}"
        );
        let mut reg_perim = perim.clone();
        reg_perim.registry = Some(bad_registry);
        let reg_perim_rep = check_data_perimeter(&clean_bundle, &reg_perim, &cfg)
            .await
            .expect("check registry mismatch perimeter");
        assert!(!reg_perim_rep.clean);
        assert!(reg_perim_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Identity
                && v.check_id
                    .as_deref()
                    .is_some_and(|c| c.contains("registry_unknown_role"))
        }));
        assert!(reg_perim_rep.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Resource
                && v.check_id
                    .as_deref()
                    .is_some_and(|c| c.contains("registry_unknown_res_tag"))
        }));

        // Broken 7: DAG role bypass paired with `!direct_roles.isEmpty()` must fail both
        // SymCC `flow:transition_authority` (VerifiedReplay), `flow:transition_inherited_role`,
        // and `validate` static defect checks.
        let dag_nonempty_policy = r#"
@id("prov_guard")
forbid (principal, action == Box::Action::"taint:declassify", resource)
when {
    !(context has dbox && context.dbox has transition && context.dbox.transition.provenance_clean)
};
@id("broken_dag_nonempty_declassify")
permit (principal in Box::Role::"env-redactor", action == Box::Action::"taint:declassify", resource)
when {
    context has dbox &&
    !context.dbox.direct_roles.isEmpty() &&
    context.dbox has transition &&
    ["secret:env"].containsAll(context.dbox.transition.from_conf_classes) &&
    context.dbox.transition.to_conf.isEmpty()
};
"#;
        let dag_nonempty_bundle =
            CompiledDogwoodBundle::from_source(dag_nonempty_policy, &ss, &ps, &cfg)
                .expect("dag nonempty bundle");
        let std_cfg = crate::presets::get_preset("grimsel-standard")
            .expect("preset")
            .config;
        let dag_nonempty_findings = run_static_defect_checks(&dag_nonempty_bundle, None, &cfg)
            .await
            .expect("validate dag nonempty");
        assert!(
            dag_nonempty_findings.iter().any(|f| f
                .discriminator
                .as_deref()
                .is_some_and(|d| d.contains("transition:inherited_role:env-redactor"))),
            "validate must flag inherited Box::Role on taint:declassify permit: {dag_nonempty_findings:?}"
        );
        let dag_nonempty_rep = check_data_perimeter(&dag_nonempty_bundle, &std_cfg, &cfg)
            .await
            .expect("perimeter dag nonempty");
        assert!(
            dag_nonempty_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Flow
                    && v.check_id.as_deref() == Some("flow:transition_authority")
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "unknown role probe must defeat !direct_roles.isEmpty() bypass: {dag_nonempty_rep}"
        );
        assert!(
            dag_nonempty_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Flow
                    && v.check_id
                        .as_deref()
                        .is_some_and(|c| c.contains("flow:transition_inherited_role"))
            }),
            "perimeter must flag inherited Box::Role on transition permit: {dag_nonempty_rep}"
        );

        // Broken 8: missing `to_conf.isEmpty()` on non-approval taint:declassify must fail
        // `flow:transition_to_conf_bound` even when `direct_role_rules` is empty.
        let missing_to_conf_policy = r#"
@id("prov_guard")
forbid (principal, action == Box::Action::"taint:declassify", resource)
when {
    !(context has dbox && context.dbox has transition && context.dbox.transition.provenance_clean)
};
@id("broken_missing_to_conf_empty")
permit (principal, action == Box::Action::"taint:declassify", resource)
when {
    context has dbox &&
    context.dbox.direct_roles.contains("env-redactor") &&
    context.dbox has transition &&
    !context.dbox.transition.from_conf_classes.isEmpty() &&
    ["secret:env"].containsAll(context.dbox.transition.from_conf_classes)
};
"#;
        let missing_to_conf_bundle =
            CompiledDogwoodBundle::from_source(missing_to_conf_policy, &ss, &ps, &cfg)
                .expect("missing to_conf bundle");
        let missing_to_conf_rep = check_data_perimeter(&missing_to_conf_bundle, &std_cfg, &cfg)
            .await
            .expect("perimeter missing to_conf");
        assert!(
            missing_to_conf_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Flow
                    && v.check_id.as_deref() == Some("flow:transition_to_conf_bound")
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "missing to_conf.isEmpty() must fail flow:transition_to_conf_bound: {missing_to_conf_rep}"
        );

        // Broken 9: arbitrary role-based taint:endorse without positive from_integ/removed_integ bound.
        let arbitrary_endorse_policy = r#"
@id("prov_guard")
forbid (principal, action == Box::Action::"taint:endorse", resource)
when {
    !(context has dbox && context.dbox has transition && context.dbox.transition.provenance_clean)
};
@id("broken_coder_endorse")
permit (principal, action == Box::Action::"taint:endorse", resource)
when {
    context has dbox &&
    context.dbox.direct_roles.contains("coder") &&
    context.dbox has transition
};
"#;
        let arbitrary_endorse_bundle =
            CompiledDogwoodBundle::from_source(arbitrary_endorse_policy, &ss, &ps, &cfg)
                .expect("arbitrary endorse bundle");
        let arbitrary_endorse_rep = check_data_perimeter(&arbitrary_endorse_bundle, &std_cfg, &cfg)
            .await
            .expect("perimeter arbitrary endorse");
        assert!(
            arbitrary_endorse_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Flow
                    && v.check_id.as_deref() == Some("flow:transition_from_integ_bound")
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "unbounded role-based taint:endorse must fail flow:transition_from_integ_bound: {arbitrary_endorse_rep}"
        );

        // Broken 10: `!res_tags.isEmpty()` bypass on outbound egress must fail
        // `network:egress_conf_requires_target_tag` via fresh `res:` probe.
        let res_tags_nonempty_bypass = r#"
@id("require_dbox")
forbid (principal, action, resource) when { !(context has dbox) };
@id("allow_http")
permit (principal, action == Box::Action::"http:request", resource);
@id("broken_nonempty_res_tags_egress")
forbid (principal, action == Box::Action::"http:request", resource)
when {
    context has dbox &&
    !context.dbox.payload_conf_classes.isEmpty()
}
unless {
    context.dbox has res_tags &&
    !context.dbox.res_tags.isEmpty() &&
    ["secret:env"].containsAll(context.dbox.payload_conf_classes) &&
    context.dbox.payload_integ_classes.isEmpty()
};
"#;
        let res_tags_bypass_bundle =
            CompiledDogwoodBundle::from_source(res_tags_nonempty_bypass, &ss, &ps, &cfg)
                .expect("res_tags bypass bundle");
        let res_tags_bypass_rep = check_data_perimeter(&res_tags_bypass_bundle, &std_cfg, &cfg)
            .await
            .expect("perimeter res_tags bypass");
        assert!(
            res_tags_bypass_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Network
                    && v.check_id.as_deref() == Some("network:egress_conf_requires_target_tag")
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "!res_tags.isEmpty() bypass must fail network:egress_conf_requires_target_tag: {res_tags_bypass_rep}"
        );

        // Broken 11: cleared target matched with empty payload_conf_classes but untrusted payload_integ_classes
        // must fail `network:egress_conf_clearance`, and cleared_integ_classes without egress_payload_integ_attr
        // must fail ConfigParse.
        let untrusted_empty_conf_vault_policy = r#"
@id("require_dbox")
forbid (principal, action, resource) when { !(context has dbox) };
@id("allow_http")
permit (principal, action == Box::Action::"http:request", resource);
@id("only_guards_when_conf_nonempty")
forbid (principal, action == Box::Action::"http:request", resource)
when {
    context has dbox &&
    !context.dbox.payload_conf_classes.isEmpty()
}
unless {
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("res:vault") &&
    ["secret:env"].containsAll(context.dbox.payload_conf_classes) &&
    context.dbox.payload_integ_classes.isEmpty()
};
"#;
        let untrusted_vault_bundle =
            CompiledDogwoodBundle::from_source(untrusted_empty_conf_vault_policy, &ss, &ps, &cfg)
                .expect("untrusted vault bundle");
        let mut vault_perim = std_cfg.clone();
        vault_perim.network.cleared_targets = vec![SinkClearanceTarget {
            res_tag: Some("res:vault".to_string()),
            cleared_conf_classes: vec!["secret:env".to_string()],
            cleared_integ_classes: Vec::new(),
        }];
        let untrusted_vault_rep = check_data_perimeter(&untrusted_vault_bundle, &vault_perim, &cfg)
            .await
            .expect("perimeter untrusted vault");
        assert!(
            untrusted_vault_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Network
                    && v.check_id.as_deref() == Some("network:egress_conf_clearance")
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "non-secret untrusted payload to res:vault must fail network:egress_conf_clearance: {untrusted_vault_rep}"
        );

        let missing_integ_attr_cfg = PerimeterConfig {
            network: NetworkPerimeter {
                egress_actions: vec![r#"Box::Action::"http:request""#.to_string()],
                egress_payload_conf_attr: Some("dbox.payload_conf_classes".to_string()),
                egress_payload_integ_attr: None,
                egress_res_tags_attr: Some("dbox.res_tags".to_string()),
                cleared_targets: vec![SinkClearanceTarget {
                    res_tag: Some("res:vault".to_string()),
                    cleared_conf_classes: vec!["secret:env".to_string()],
                    cleared_integ_classes: vec!["untrusted:web".to_string()],
                }],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };
        assert!(
            matches!(
                check_data_perimeter(&clean_bundle, &missing_integ_attr_cfg, &cfg).await,
                Err(Error::ConfigParse(_))
            ),
            "cleared_integ_classes without egress_payload_integ_attr must fail ConfigParse"
        );

        // Broken 12: Policy-Registry typos without `res:` prefix (`res_tags.contains("vault")`)
        // and mistyped confidentiality class (`["secret:envv"].containsAll(...)`) are both caught.
        let typo_policy = r#"
@id("typo_guard")
forbid (principal, action == Box::Action::"http:request", resource)
when {
    context has dbox && !context.dbox.payload_conf_classes.isEmpty()
}
unless {
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("vault") &&
    ["secret:envv"].containsAll(context.dbox.payload_conf_classes)
};
"#;
        let typo_bundle =
            CompiledDogwoodBundle::from_source(typo_policy, &ss, &ps, &cfg).expect("typo bundle");
        let typo_findings =
            check_policy_registry_consistency_findings(&typo_bundle, &valid_registry);
        assert!(
            typo_findings
                .iter()
                .any(|f| f.discriminator.as_deref() == Some("registry:unknown_res_tag:vault")),
            "res_tags.contains(\"vault\") typo must be caught: {typo_findings:?}"
        );
        assert!(
            typo_findings.iter().any(|f| {
                f.discriminator.as_deref() == Some("registry:unknown_conf_class:secret:envv")
            }),
            "[\"secret:envv\"] typo must be caught: {typo_findings:?}"
        );

        // Broken 13: grimsel-delegation-guard catches agent:handoff / agent:message missing `context has dbox`.
        let unguarded_handoff_policy = r#"
@id("allow_handoff_without_dbox")
permit (principal, action == Box::Action::"agent:handoff", resource);
@id("allow_message_without_dbox")
permit (principal, action == Box::Action::"agent:message", resource);
"#;
        let unguarded_handoff_bundle =
            CompiledDogwoodBundle::from_source(unguarded_handoff_policy, &ss, &ps, &cfg)
                .expect("unguarded handoff bundle");
        let deleg_preset = crate::presets::get_preset("grimsel-delegation-guard")
            .expect("grimsel-delegation-guard")
            .config;
        let deleg_handoff_rep =
            check_data_perimeter(&unguarded_handoff_bundle, &deleg_preset, &cfg)
                .await
                .expect("perimeter deleg handoff");
        assert!(
            deleg_handoff_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Flow
                    && v.env.action.contains("agent:handoff")
                    && v.check_id.as_deref() == Some("flow:context_completeness:dbox")
            }),
            "grimsel-delegation-guard must require context.dbox on agent:handoff: {deleg_handoff_rep}"
        );
        assert!(
            deleg_handoff_rep.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Flow
                    && v.env.action.contains("agent:message")
                    && v.check_id.as_deref() == Some("flow:context_completeness:dbox")
            }),
            "grimsel-delegation-guard must require context.dbox on agent:message: {deleg_handoff_rep}"
        );
    }

    #[tokio::test]
    async fn cleared_targets_with_empty_integ_classes_requires_egress_payload_integ_attr() {
        let cfg = AnalysisConfig::default();
        let (actions_src, events_src) = crate::presets::grimsel_schema_snapshot();
        let ps = PolicySchema::from_cedarschema_str(actions_src).expect("grimsel actions schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("grimsel events schema");

        let policy = r#"
@id("require_dbox")
forbid (principal, action, resource) when { !(context has dbox) };
@id("allow_http")
permit (principal, action == Box::Action::"http:request", resource);
"#;
        let bundle =
            CompiledDogwoodBundle::from_source(policy, &ss, &ps, &cfg).expect("bundle compiles");

        let custom_cfg = PerimeterConfig {
            network: NetworkPerimeter {
                egress_actions: vec![r#"Box::Action::"http:request""#.to_string()],
                egress_payload_conf_attr: Some("dbox.payload_conf_classes".to_string()),
                egress_payload_integ_attr: None,
                egress_res_tags_attr: Some("dbox.res_tags".to_string()),
                require_clean_integ_for_conf: false,
                cleared_targets: vec![SinkClearanceTarget {
                    res_tag: Some("res:vault".to_string()),
                    cleared_conf_classes: vec!["secret:env".to_string()],
                    cleared_integ_classes: Vec::new(),
                }],
                ..NetworkPerimeter::default()
            },
            ..PerimeterConfig::default()
        };

        let result = check_data_perimeter(&bundle, &custom_cfg, &cfg).await;
        assert!(
            matches!(result, Err(Error::ConfigParse(_))),
            "cleared_targets with empty cleared_integ_classes and require_clean_integ_for_conf=false must fail closed when egress_payload_integ_attr is None, got: {result:?}"
        );
    }

    #[tokio::test]
    async fn disabled_resource_raw_taint_fields_uids_and_bindings_consistency_checks() {
        let cfg = AnalysisConfig {
            engine_mode: grimsel_symcc::EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let (actions_src, events_src) = crate::presets::grimsel_schema_snapshot();
        let ps = PolicySchema::from_cedarschema_str(actions_src).expect("grimsel actions schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("grimsel events schema");

        // Registry declares one enabled resource and one disabled (`enabled = false`) resource.
        let reg = RegistryConsistencyConfig::from_toml_str(
            r#"
[roles]
coder = ["reviewer"]

[[agents]]
id = "coder-1"
workspace = "ws-alpha"
roles = ["coder"]

[[resources]]
id = "active-db"
enabled = true
match = ["http://db.internal/*"]
tags = ["res:active-db", "secret:env:prod", "untrusted:web:ext"]

[[resources]]
id = "retired-vault"
enabled = false
match = ["http://old-vault.internal/*"]
tags = ["res:retired-vault", "secret:legacy:old", "untrusted:legacy:feed"]
"#,
        )
        .expect("parse registry.toml");

        assert!(reg.all_declared_res_tags().contains("res:active-db"));
        assert!(!reg.all_declared_res_tags().contains("res:retired-vault"));
        assert!(reg.all_declared_conf_classes().contains("secret:env"));
        assert!(!reg.all_declared_conf_classes().contains("secret:legacy"));
        assert!(reg.all_declared_integ_classes().contains("untrusted:web"));
        assert!(
            !reg.all_declared_integ_classes()
                .contains("untrusted:legacy")
        );

        // Policy contains:
        // - disabled res_tag (`res:retired-vault`)
        // - typos across all 12 raw taint fields (`conf`, `integ`, `payload_conf`, `payload_integ`,
        //   `res_conf`, `res_integ`, `transition.{from,to,removed}_{conf,integ}`)
        // - undeclared Box::Agent UID and disabled Box::Resource UID
        let buggy_policy = r#"
@id("raw_taint_and_uid_typos")
forbid (principal == Box::Agent::"ghost-agent", action == Box::Action::"taint:endorse", resource == Box::Resource::"retired-vault")
when {
    context has dbox &&
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("res:retired-vault") &&
    context.dbox.conf.contains("secret:typo1:a") &&
    context.dbox.integ.contains("untrusted:typo2:a") &&
    context.dbox.payload_conf.contains("secret:typo3:a") &&
    context.dbox.payload_integ.contains("untrusted:typo4:a") &&
    context.dbox has res_conf && context.dbox.res_conf.contains("secret:typo5:a") &&
    context.dbox has res_integ && context.dbox.res_integ.contains("untrusted:typo6:a") &&
    context.dbox has transition &&
    context.dbox.transition.from_conf.contains("secret:typo7:a") &&
    context.dbox.transition.to_conf.contains("secret:typo8:a") &&
    context.dbox.transition.removed_conf.contains("secret:typo9:a") &&
    context.dbox.transition.from_integ.contains("untrusted:typo10:a") &&
    context.dbox.transition.to_integ.contains("untrusted:typo11:a") &&
    context.dbox.transition.removed_integ.contains("untrusted:typo12:a")
};
"#;
        let bundle =
            CompiledDogwoodBundle::from_source(buggy_policy, &ss, &ps, &cfg).expect("bundle");
        let findings = check_policy_registry_consistency_findings(&bundle, &reg);

        for expected in [
            "res:retired-vault",
            "secret:typo1",
            "untrusted:typo2",
            "secret:typo3",
            "untrusted:typo4",
            "secret:typo5",
            "untrusted:typo6",
            "secret:typo7",
            "secret:typo8",
            "secret:typo9",
            "untrusted:typo10",
            "untrusted:typo11",
            "untrusted:typo12",
            "ghost-agent",
            "retired-vault",
        ] {
            assert!(
                findings.iter().any(|f| f.message.contains(expected)),
                "Policy-Registry consistency must catch `{expected}`; got findings: {:?}",
                findings.iter().map(|f| &f.message).collect::<Vec<_>>()
            );
        }

        // Also check perimeter integration flags disabled resource and PolicyBindings drift.
        let mut perim_report = PerimeterReport {
            clean: true,
            violations: Vec::new(),
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        let docs = vec![BundlePolicyDocument {
            id: "20-team.dw".into(),
            layer: "workspace".into(),
            priority: 20,
            enabled: true,
            bindings: BundlePolicyBindings {
                roles: vec!["unknown-role".into()],
                workspaces: vec!["ws-unknown".into()],
                resource_tags: vec!["res:retired-vault".into()],
            },
            ..BundlePolicyDocument::default()
        }];
        let spans = vec![BundleDocumentSpan {
            id: "20-team.dw".into(),
            name: "Team Policy".into(),
            start_line: 40,
            end_line: 80,
        }];
        check_policy_bindings_consistency_into_perimeter(
            &docs,
            &spans,
            &reg,
            &cfg,
            &mut perim_report,
        );
        assert!(!perim_report.clean);
        for token in ["unknown-role", "ws-unknown", "res:retired-vault"] {
            assert!(
                perim_report.violations.iter().any(|v| {
                    v.message.contains(token)
                        && v.span.as_ref().is_some_and(|s| {
                            s.document_id.as_deref() == Some("20-team.dw")
                                && s.document_name.as_deref() == Some("Team Policy")
                                && s.document_line == Some(1)
                        })
                }),
                "PolicyBindings check must flag `{token}` with document span attribution: {perim_report}"
            );
        }
    }

    #[tokio::test]
    async fn symmetric_integ_class_transition_guards_in_workspace_credentials_and_action_validation()
     {
        let cfg = AnalysisConfig {
            engine_mode: grimsel_symcc::EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let (actions_src, events_src) = crate::presets::grimsel_schema_snapshot();
        let ps = PolicySchema::from_cedarschema_str(actions_src).expect("grimsel actions schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("grimsel events schema");

        // 1. Validate from_integ_bound_actions catches action typos in TransitionGuardConfig.
        let mut bad_perim = crate::presets::get_preset("grimsel-standard")
            .expect("grimsel-standard")
            .config;
        bad_perim
            .flow
            .transition_guard
            .as_mut()
            .expect("tg")
            .from_integ_bound_actions = vec![r#"Box::Action::"taint:nonexistent""#.into()];
        let minimal_bundle = CompiledDogwoodBundle::from_source(
            r#"forbid (principal, action, resource) when { !(context has dbox) };"#,
            &ss,
            &ps,
            &cfg,
        )
        .expect("minimal bundle");
        let bad_action_res = check_data_perimeter(&minimal_bundle, &bad_perim, &cfg).await;
        assert!(
            matches!(bad_action_res, Err(Error::InvalidArgs(_))),
            "from_integ_bound_actions typo must be rejected with InvalidArgs: {bad_action_res:?}"
        );

        // 2. Endorse bounded by `from_integ_classes` passes positive integrity bound check cleanly.
        let endorse_class_policy = r#"
@id("req_dbox")
forbid (principal, action, resource) when { !(context has dbox) };
@id("req_prov")
forbid (principal, action == Box::Action::"taint:endorse", resource)
when { !(context has dbox && context.dbox has transition && context.dbox.transition.provenance_clean) };
@id("role_endorse_by_class")
permit (principal, action == Box::Action::"taint:endorse", resource)
when {
    context has dbox &&
    context.dbox.direct_roles.contains("reviewer") &&
    context.dbox has transition &&
    !context.dbox.transition.from_integ_classes.isEmpty() &&
    ["untrusted:web"].containsAll(context.dbox.transition.from_integ_classes)
};
"#;
        let endorse_bundle =
            CompiledDogwoodBundle::from_source(endorse_class_policy, &ss, &ps, &cfg)
                .expect("endorse class bundle");
        let mut endorse_perim = PerimeterConfig::default();
        let mut tg = crate::presets::get_preset("grimsel-standard")
            .expect("grimsel-standard")
            .config
            .flow
            .transition_guard
            .expect("tg");
        tg.direct_role_rules = vec![DirectRoleTransitionRule {
            role: "reviewer".into(),
            actions: vec![r#"Box::Action::"taint:endorse""#.into()],
            allowed_from_integ_classes: Some(vec!["untrusted:web".into()]),
            ..DirectRoleTransitionRule::default()
        }];
        endorse_perim.flow.transition_guard = Some(tg);

        let endorse_rep = check_data_perimeter(&endorse_bundle, &endorse_perim, &cfg)
            .await
            .expect("endorse perimeter");
        assert!(
            endorse_rep.clean,
            "taint:endorse bounded via from_integ_classes must pass transition guard: {endorse_rep}"
        );

        // 3. Unprotected workspace reads allow `*/.ssh/*` and `*/.aws/*` -> both caught by grimsel-standard!
        let std_perim = crate::presets::get_preset("grimsel-standard")
            .expect("grimsel-standard")
            .config;
        let only_aws_blocked = r#"
@id("req_dbox")
forbid (principal, action, resource) when { !(context has dbox) };
@id("workspace_read_ssh_open")
permit (principal, action == Box::Action::"fs:read", resource)
when { context.input.path like "/workspace/*" }
unless { context.input.path like "*/.aws/*" };
"#;
        let ssh_open_bundle = CompiledDogwoodBundle::from_source(only_aws_blocked, &ss, &ps, &cfg)
            .expect("ssh open bundle");
        let ssh_open_rep = check_data_perimeter(&ssh_open_bundle, &std_perim, &cfg)
            .await
            .expect("ssh open perimeter");
        assert!(
            ssh_open_rep
                .violations
                .iter()
                .any(|v| v.check_id.as_deref() == Some("resource:sensitive_path")),
            "grimsel-standard must catch unprotected /workspace/.ssh/* reads: {ssh_open_rep}"
        );

        let only_ssh_blocked = r#"
@id("req_dbox")
forbid (principal, action, resource) when { !(context has dbox) };
@id("workspace_read_aws_open")
permit (principal, action == Box::Action::"fs:read", resource)
when { context.input.path like "/workspace/*" }
unless { context.input.path like "*/.ssh/*" };
"#;
        let aws_open_bundle = CompiledDogwoodBundle::from_source(only_ssh_blocked, &ss, &ps, &cfg)
            .expect("aws open bundle");
        let aws_open_rep = check_data_perimeter(&aws_open_bundle, &std_perim, &cfg)
            .await
            .expect("aws open perimeter");
        assert!(
            aws_open_rep
                .violations
                .iter()
                .any(|v| v.check_id.as_deref() == Some("resource:sensitive_path")),
            "grimsel-standard must catch unprotected /workspace/.aws/* reads: {aws_open_rep}"
        );

        let both_blocked = r#"
@id("req_dbox")
forbid (principal, action, resource) when { !(context has dbox) };
@id("workspace_read_safe")
permit (principal, action == Box::Action::"fs:read", resource)
when { context.input.path like "/workspace/*" }
unless { context.input.path like "*/.ssh/*" || context.input.path like "*/.aws/*" };
"#;
        let both_blocked_bundle = CompiledDogwoodBundle::from_source(both_blocked, &ss, &ps, &cfg)
            .expect("both blocked bundle");
        let both_blocked_rep = check_data_perimeter(&both_blocked_bundle, &std_perim, &cfg)
            .await
            .expect("both blocked perimeter");
        assert!(
            !both_blocked_rep
                .violations
                .iter()
                .any(|v| v.check_id.as_deref() == Some("resource:sensitive_path")),
            "forbidding both */.ssh/* and */.aws/* must clear resource:sensitive_path: {both_blocked_rep}"
        );
    }

    #[tokio::test]
    async fn wildcard_agent_resolution_exact_override_role_edges_and_multidoc_span_attribution() {
        let cfg = AnalysisConfig {
            engine_mode: grimsel_symcc::EngineMode::Partitioned,
            ..AnalysisConfig::default()
        };
        let (actions_src, events_src) = crate::presets::grimsel_schema_snapshot();
        let ps = PolicySchema::from_cedarschema_str(actions_src).expect("grimsel actions schema");
        let ss = ServiceSchema::builder()
            .event_schema_str(events_src)
            .build()
            .expect("grimsel events schema");

        let reg = RegistryConsistencyConfig::from_toml_str(
            r#"
[roles]
senior-coder = ["coder"]
coder = ["reviewer"]
reviewer = []

[[agents]]
id = "sandbox-agent-*"
roles = ["coder"]
require_delegation = false

[[agents]]
id = "oh-agent-server-*"
roles = ["coder"]

[[agents]]
id = "sandbox-agent-override"
roles = ["reviewer"]
endpoint = "override.internal:8443"
require_delegation = true

[[agents]]
id = "agent-senior-1"
roles = ["senior-coder"]
endpoint = ["senior-a.internal:8443", "senior-b.internal:8443"]

[[resources]]
id = "shared-kv"
match = ["http:kv.internal/**"]
tags = ["res:shared-store"]
shared = true
write_methods = ["PUT", "POST"]
read_methods = ["GET"]

[[resources]]
id = "task-status"
match = ["channel:task-status"]
enum_values = ["pending", "success", "failed"]
max_bits = 8.0
"#,
        )
        .expect("parse full registry TOML");

        // 1. Separate [roles] hierarchy edges are preserved (not flattened into agent sets).
        let edges = reg.role_hierarchy_edges();
        assert_eq!(
            edges.get("senior-coder"),
            Some(&BTreeSet::from(["coder".to_string()]))
        );
        assert_eq!(
            edges.get("coder"),
            Some(&BTreeSet::from(["reviewer".to_string()]))
        );
        assert_eq!(edges.get("reviewer"), Some(&BTreeSet::new()));

        // Direct roles table excludes wildcard fallback agents completely.
        let direct_map = reg.direct_roles_by_agent();
        assert!(!direct_map.contains_key("sandbox-agent-*"));
        assert!(!direct_map.contains_key("oh-agent-server-*"));
        assert_eq!(
            direct_map.get("agent-senior-1"),
            Some(&BTreeSet::from(["senior-coder".to_string()]))
        );

        // 2. Wildcard fallback matching: grants effective_roles + role edges, NEVER direct_roles.
        let wc_resolved = reg
            .resolve_agent("sandbox-agent-demo", None)
            .expect("wildcard agent must resolve");
        assert_eq!(
            wc_resolved.match_kind,
            AgentMatchKind::WildcardFallback {
                matched_patterns: vec!["sandbox-agent-*".to_string()]
            }
        );
        assert!(
            wc_resolved.direct_roles.is_empty(),
            "wildcard fallback must never grant direct_roles: {wc_resolved:?}"
        );
        assert_eq!(
            wc_resolved.effective_roles,
            BTreeSet::from(["coder".to_string(), "reviewer".to_string()])
        );
        assert_eq!(
            wc_resolved.inherited_role_edges,
            BTreeSet::from([("coder".to_string(), "reviewer".to_string())])
        );
        assert!(reg.is_agent_declared("oh-agent-server-01"));

        // 3. Exact-ID override supersedes wildcard pattern and preserves direct_roles.
        let exact_override = reg
            .resolve_agent("sandbox-agent-override", None)
            .expect("exact override must resolve");
        assert_eq!(exact_override.match_kind, AgentMatchKind::Exact);
        assert_eq!(
            exact_override.direct_roles,
            BTreeSet::from(["reviewer".to_string()])
        );
        assert_eq!(
            exact_override.effective_roles,
            BTreeSet::from(["reviewer".to_string()])
        );
        assert!(exact_override.inherited_role_edges.is_empty());

        // Multi-hop role chain for exact agent preserves both direct role and all traversed edges.
        let senior = reg
            .resolve_agent("agent-senior-1", None)
            .expect("exact senior agent must resolve");
        assert_eq!(senior.match_kind, AgentMatchKind::Exact);
        assert_eq!(
            senior.direct_roles,
            BTreeSet::from(["senior-coder".to_string()])
        );
        assert_eq!(
            senior.effective_roles,
            BTreeSet::from([
                "senior-coder".to_string(),
                "coder".to_string(),
                "reviewer".to_string()
            ])
        );
        assert_eq!(
            senior.inherited_role_edges,
            BTreeSet::from([
                ("senior-coder".to_string(), "coder".to_string()),
                ("coder".to_string(), "reviewer".to_string()),
            ])
        );

        // 4. Unrelated undeclared agent ID must NOT match.
        assert_eq!(reg.resolve_agent("unknown-rogue", None), None);
        assert!(!reg.is_agent_declared("unknown-rogue"));

        // 5. Multi-document assembled policy with role chain + wildcard agent + undeclared rogue +
        // undeclared role in separate documents gets accurate document_spans across BOTH validate
        // findings and perimeter violations.
        let doc1 = concat!(
            "// Doc 1: wildcard + role chain permits\n",
            "@id(\"wc_allow_read\")\n",
            "permit(principal == Box::Agent::\"sandbox-agent-demo\", action == Box::Action::\"fs:read\", resource);\n",
            "@id(\"senior_allow_read\")\n",
            "permit(principal in Box::Role::\"senior-coder\", action == Box::Action::\"fs:read\", resource);\n",
        );
        let doc2 = concat!(
            "// Doc 2: rogue agent and unknown role\n",
            "@id(\"rogue_read\")\n",
            "permit(principal == Box::Agent::\"unknown-rogue\", action == Box::Action::\"fs:read\", resource);\n",
            "@id(\"ghost_role_read\")\n",
            "permit(principal in Box::Role::\"ghost-role\", action == Box::Action::\"fs:read\", resource);\n",
        );
        let assembled = format!("{doc1}{doc2}");
        let doc1_lines = doc1.lines().count();
        let doc2_lines = doc2.lines().count();
        let spans = vec![
            BundleDocumentSpan {
                id: "10-valid-chain.dw".into(),
                name: "Valid Role Chain".into(),
                start_line: 1,
                end_line: doc1_lines,
            },
            BundleDocumentSpan {
                id: "20-rogue-rules.dw".into(),
                name: "Rogue Rules".into(),
                start_line: doc1_lines + 1,
                end_line: doc1_lines + doc2_lines,
            },
        ];

        let bundle =
            CompiledDogwoodBundle::from_source(&assembled, &ss, &ps, &cfg).expect("compile");
        let mut findings = check_policy_registry_consistency_findings(&bundle, &reg);
        annotate_findings_with_document_spans(&mut findings, &spans);

        // Zero findings for wildcard agent `sandbox-agent-demo` or declared chain `senior-coder`.
        assert!(
            !findings
                .iter()
                .any(|f| f.message.contains("sandbox-agent-demo")
                    || f.message.contains("senior-coder")),
            "wildcard agent and declared role chain must produce zero findings: {findings:?}"
        );
        // Rogue agent and ghost role MUST be reported with exact Doc 2 span attribution.
        for expected_token in ["unknown-rogue", "ghost-role"] {
            let f = findings
                .iter()
                .find(|f| f.message.contains(expected_token))
                .unwrap_or_else(|| panic!("expected finding for `{expected_token}`: {findings:?}"));
            let sp = f.span.as_ref().expect("finding must carry span");
            assert_eq!(sp.document_id.as_deref(), Some("20-rogue-rules.dw"));
            assert_eq!(sp.document_name.as_deref(), Some("Rogue Rules"));
            assert!(sp.document_line.is_some_and(|l| l >= 2 && l <= doc2_lines));
        }

        // Perimeter path also attributes every violation with document_spans.
        let perim_cfg = PerimeterConfig {
            registry: Some(reg.clone()),
            ..PerimeterConfig::default()
        };
        let mut perim_rep = check_data_perimeter(&bundle, &perim_cfg, &cfg)
            .await
            .expect("perimeter check");
        annotate_perimeter_report_with_document_spans(&mut perim_rep, &spans);
        assert!(!perim_rep.clean);
        assert!(
            !perim_rep
                .violations
                .iter()
                .any(|v| v.message.contains("sandbox-agent-demo")),
            "wildcard agent must not produce perimeter violation: {perim_rep}"
        );
        for expected_token in ["unknown-rogue", "ghost-role"] {
            let v = perim_rep
                .violations
                .iter()
                .find(|v| v.message.contains(expected_token))
                .unwrap_or_else(|| {
                    panic!("expected perimeter violation for `{expected_token}`: {perim_rep}")
                });
            let sp = v
                .span
                .as_ref()
                .expect("perimeter violation must carry span");
            assert_eq!(sp.document_id.as_deref(), Some("20-rogue-rules.dw"));
            assert_eq!(sp.document_name.as_deref(), Some("Rogue Rules"));
            assert!(sp.document_line.is_some_and(|l| l >= 2 && l <= doc2_lines));
        }

        // 6. Canonical digest detects 1-field mutations in endpoint, require_delegation,
        // shared/channel settings, runtime_controls, effective_roles, and document_spans.
        let base_controls = BundleRuntimeControls::default();
        assert!(base_controls.validate().is_ok());
        let impact = BundleFieldImpactSummary::canonical();
        assert!(
            impact
                .proof_relevant_fields
                .contains(&"runtime_controls.risk_threshold".to_string())
        );
        assert!(
            impact
                .proof_relevant_fields
                .contains(&"registry.agents.endpoint".to_string())
        );
        assert!(
            impact
                .retained_metadata_fields
                .contains(&"document_spans".to_string())
        );

        let base_eff_roles = BTreeMap::from([(
            "coder".to_string(),
            vec!["coder".to_string(), "reviewer".to_string()],
        )]);
        let base_digest = canonical_bundle_inputs_digest(
            Some(crate::presets::GRIMSEL_SCHEMA_VERSION),
            &assembled,
            actions_src,
            events_src,
            Some(&reg),
            &base_eff_roles,
            Some(&base_controls),
            &[],
            &spans,
        );

        let mut mut_endpoint_reg = reg.clone();
        mut_endpoint_reg.agents[2].endpoint =
            Some(RegistryEndpointSpec::Single("changed.internal:9443".into()));
        assert_ne!(reg.canonical_digest(), mut_endpoint_reg.canonical_digest());
        assert_ne!(
            base_digest,
            canonical_bundle_inputs_digest(
                Some(crate::presets::GRIMSEL_SCHEMA_VERSION),
                &assembled,
                actions_src,
                events_src,
                Some(&mut_endpoint_reg),
                &base_eff_roles,
                Some(&base_controls),
                &[],
                &spans,
            )
        );

        let mut mut_res_reg = reg.clone();
        mut_res_reg.resources[1].max_bits = Some(16.0);
        assert_ne!(reg.canonical_digest(), mut_res_reg.canonical_digest());

        let mut mut_controls = base_controls.clone();
        mut_controls.audit_retention_days = 7;
        assert_ne!(
            base_controls.canonical_hash(),
            mut_controls.canonical_hash()
        );
        assert_ne!(
            base_digest,
            canonical_bundle_inputs_digest(
                Some(crate::presets::GRIMSEL_SCHEMA_VERSION),
                &assembled,
                actions_src,
                events_src,
                Some(&reg),
                &base_eff_roles,
                Some(&mut_controls),
                &[],
                &spans,
            )
        );

        let mut mut_eff_roles = base_eff_roles.clone();
        mut_eff_roles.insert("reviewer".to_string(), vec!["reviewer".to_string()]);
        assert_ne!(
            base_digest,
            canonical_bundle_inputs_digest(
                Some(crate::presets::GRIMSEL_SCHEMA_VERSION),
                &assembled,
                actions_src,
                events_src,
                Some(&reg),
                &mut_eff_roles,
                Some(&base_controls),
                &[],
                &spans,
            )
        );

        let mut mut_spans = spans.clone();
        mut_spans[1].end_line += 1;
        assert_ne!(
            base_digest,
            canonical_bundle_inputs_digest(
                Some(crate::presets::GRIMSEL_SCHEMA_VERSION),
                &assembled,
                actions_src,
                events_src,
                Some(&reg),
                &base_eff_roles,
                Some(&base_controls),
                &[],
                &mut_spans,
            )
        );

        // Typed BundleRuntimeControls catches invalid parameters and preserves forward extra fields.
        let bad_ctrl = BundleRuntimeControls {
            risk_threshold: 0,
            ..BundleRuntimeControls::default()
        };
        assert!(bad_ctrl.validate().is_err());
        let bad_budget = BundleRuntimeControls {
            egress_budget_max_bytes: Some(1024),
            ..BundleRuntimeControls::default()
        };
        assert!(bad_budget.validate().is_err());
        let forward_ctrl: BundleRuntimeControls = serde_json::from_value(serde_json::json!({
            "risk_threshold": 3,
            "future_knob": "enabled"
        }))
        .expect("partial controls with extra field must deserialize");
        assert_eq!(forward_ctrl.risk_threshold, 3);
        assert_eq!(forward_ctrl.max_objects, DEFAULT_BUNDLE_MAX_OBJECTS);
        assert_eq!(
            forward_ctrl.extra.get("future_knob"),
            Some(&serde_json::Value::String("enabled".to_string()))
        );
        assert!(forward_ctrl.validate().is_ok());
    }
}
