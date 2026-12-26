use std::collections::BTreeMap;
use std::fmt::Display;
use std::fs;
use std::path::{Path, PathBuf};

use clap::{Args, Parser, Subcommand, ValueEnum};
use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
use grimsel_symcc::{
    AnalysisConfig, CheckOutcome, ClockDiscipline, CompiledDogwoodBundle, DecisionMode,
    DeploymentSchedule, EngineMode, Error, MirrorMode, PlatformContractConfig, QueryDomain, Result,
    check_disjoint, check_equivalent, check_implies, detect_policy_spelling_sensitivity,
};
use serde::Deserialize;

use crate::perimeter::{
    BundleDocumentSpan, BundlePolicyDocument, BundleRuntimeControls, PerimeterConfig,
    RegistryConsistencyConfig, annotate_findings_with_document_spans,
    annotate_perimeter_report_with_document_spans, check_data_perimeter_with_cached_private_plane,
    check_policy_bindings_consistency_findings, check_policy_bindings_consistency_into_perimeter,
    evaluate_private_plane_consistency, run_static_defect_checks_with_warnings,
};
use crate::presets::{
    check_bundle_schema_compatibility, get_preset, grimsel_schema_snapshot,
    is_grimsel_action_schema,
};
use crate::report::{
    AnalyzeReport, ComparisonReport, PerimeterReport, ValidateReport, format_comparison_text,
    map_validation_entry_error,
};
use crate::sa::{
    AccessSummaryBudget, AccessSummaryResult, CeilingExportOptions, CubeStatus, MinimalityMode,
    SaTraceReport, SigmaKind, export_ceiling_with_options, summarize_access,
    summarize_access_with_trace, summarize_all_tiers, summarize_all_tiers_with_trace,
};
use serde::Serialize;

/// 退出码：通过 / 无新增权限 / 无缺陷 / 无周界越界。
pub const EXIT_OK: i32 = 0;
/// 退出码：检出新增权限、不等价、存在交集、周界越界或静态缺陷/校验失败。
pub const EXIT_FINDING: i32 = 1;
/// 退出码：CLI 参数错误、I/O 错误、解析/lowering 错误或求解器不可用/异常。
pub const EXIT_ERROR: i32 = 2;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum OutputFormat {
    Text,
    Json,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum ClockArg {
    Nondecreasing,
    Arrival,
    StrictTicks,
}

impl From<ClockArg> for ClockDiscipline {
    fn from(value: ClockArg) -> Self {
        match value {
            ClockArg::Nondecreasing => Self::Nondecreasing,
            ClockArg::Arrival => Self::Arrival,
            ClockArg::StrictTicks => Self::StrictTicks,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum MirrorArg {
    Strict,
    Current,
    Unchecked,
}

impl From<MirrorArg> for MirrorMode {
    fn from(value: MirrorArg) -> Self {
        match value {
            MirrorArg::Strict => Self::Strict,
            MirrorArg::Current => Self::Current,
            MirrorArg::Unchecked => Self::Unchecked,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum DecisionModeArg {
    HostStrict,
    CedarRaw,
}

impl From<DecisionModeArg> for DecisionMode {
    fn from(value: DecisionModeArg) -> Self {
        match value {
            DecisionModeArg::HostStrict => Self::HostStrict,
            DecisionModeArg::CedarRaw => Self::CedarRaw,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum EngineArg {
    Global,
    Partitioned,
}

impl From<EngineArg> for EngineMode {
    fn from(value: EngineArg) -> Self {
        match value {
            EngineArg::Global => Self::Global,
            EngineArg::Partitioned => Self::Partitioned,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum DomainArg {
    TypedImage,
    Request,
    Submit,
}

impl From<DomainArg> for QueryDomain {
    fn from(value: DomainArg) -> Self {
        match value {
            DomainArg::TypedImage => Self::TypedImageDomain,
            DomainArg::Request => Self::RequestDomain,
            DomainArg::Submit => Self::SubmitDomain,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum SummaryModeArg {
    Zero,
    May,
    Cond,
    All,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum MinimalityModeArg {
    Domain,
    TargetAllow,
}

impl From<MinimalityModeArg> for MinimalityMode {
    fn from(value: MinimalityModeArg) -> Self {
        match value {
            MinimalityModeArg::Domain => Self::Domain,
            MinimalityModeArg::TargetAllow => Self::TargetAllow,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum UpdateModeArg {
    Cold,
    Live,
}

#[derive(Debug, Parser)]
#[command(
    name = "grimsel-analyzer",
    version,
    about = "Static temporal access analyzer and formal verifier for Dogwood policies"
)]
pub struct Cli {
    /// Action schema path (.cedarschema); optional when `--grimsel-schema` or `--bundle` is provided.
    #[arg(long, global = true)]
    pub schema: Option<PathBuf>,

    /// Optional event schema path (.dwschema); defaults to Dogwood pinned events or embedded Grimsel snapshot.
    #[arg(long, global = true)]
    pub event_schema: Option<PathBuf>,

    /// Use embedded Grimsel action and event schema snapshots (defaults `--engine` to `partitioned`).
    #[arg(long, global = true)]
    pub grimsel_schema: bool,

    /// Optional Grimsel VerificationBundle JSON path (`assembled_source`, `schema_cedar`, `event_schema`, `registry`, `documents`, `document_spans`).
    #[arg(long, global = true)]
    pub bundle: Option<PathBuf>,

    /// Optional provider declarations JSON path.
    #[arg(long, global = true)]
    pub providers: Option<PathBuf>,

    /// Optional custom macro library path (.dw).
    #[arg(long, global = true)]
    pub macros: Option<PathBuf>,

    /// Optional analyzer JSON configuration path.
    #[arg(long, global = true)]
    pub config: Option<PathBuf>,

    /// Timestamp discipline (default: nondecreasing).
    #[arg(long, global = true, value_enum)]
    pub clock: Option<ClockArg>,

    /// Event mirror rule (default: strict).
    #[arg(long, global = true, value_enum)]
    pub mirror: Option<MirrorArg>,

    /// Authorization decision mode (default: host-strict).
    #[arg(long, global = true, value_enum)]
    pub decision_mode: Option<DecisionModeArg>,

    /// Temporal engine mode (default: `partitioned` for Grimsel schemas/bundles, `global` otherwise).
    #[arg(long, global = true, value_enum)]
    pub engine: Option<EngineArg>,

    /// Formal query domain (default: typed-image).
    #[arg(long, global = true, value_enum)]
    pub domain: Option<DomainArg>,

    /// Tier-3 bounded history cap K.
    #[arg(long, global = true)]
    pub max_history: Option<usize>,

    /// Per-query cvc5 solver timeout in milliseconds.
    #[arg(long, global = true)]
    pub timeout_ms: Option<u64>,

    /// Explicit path to cvc5 executable.
    #[arg(long, global = true)]
    pub cvc5: Option<PathBuf>,

    /// Enable all host platform event-ingestion contract axioms.
    #[arg(long, global = true)]
    pub platform_contract: bool,

    /// Report output format (text or json).
    #[arg(long, global = true, value_enum, default_value_t = OutputFormat::Text)]
    pub format: OutputFormat,

    #[command(subcommand)]
    pub command: Command,
}

#[derive(Debug, Subcommand)]
pub enum Command {
    /// Run five-axis stratified abstraction (Sigma_zero / Sigma_may / Sigma_cond) and optional perimeter verification.
    Analyze(AnalyzeArgs),
    /// Run strict-mode validation and 6 static defect detectors (plus optional registry/quota/isolation checks).
    Validate(ValidateArgs),
    /// Run 4D Agentic Data Perimeter verification.
    Perimeter(PerimeterArgs),
    /// Verify the new policy does not grant access beyond the existing policy (alias: check-implies).
    #[command(visible_alias = "check-implies")]
    CheckNoNewAccess(CheckNoNewAccessArgs),
    /// Verify two policies are authorization-equivalent under the selected decision mode.
    CheckEquivalent(CheckEquivalentArgs),
    /// Verify two policies are disjoint (forbidden access specification is unreachable).
    CheckDisjoint(CheckDisjointArgs),
}

#[derive(Debug, Args)]
pub struct AnalyzeArgs {
    /// Dogwood policy file (.dw); optional when `--bundle` provides `assembled_source`.
    #[arg(long)]
    pub policy: Option<PathBuf>,

    /// Summary mode (default: all).
    #[arg(long, value_enum, default_value_t = SummaryModeArg::All)]
    pub summary_mode: SummaryModeArg,

    /// Optional 4D Agentic Data Perimeter JSON configuration (mutually exclusive with `--preset`).
    #[arg(long, conflicts_with = "preset")]
    pub perimeter: Option<PathBuf>,

    /// Optional built-in Grimsel perimeter preset ID (mutually exclusive with `--perimeter`).
    #[arg(long, conflicts_with = "perimeter")]
    pub preset: Option<String>,

    /// Optional offline World Registry file (`registry.toml` or JSON) for Policy-Registry consistency checks.
    #[arg(long)]
    pub registry: Option<PathBuf>,

    /// Maximum dimensions kept during stratified abstraction.
    #[arg(long)]
    pub max_dims: Option<usize>,

    /// Maximum solver queries for stratified abstraction.
    #[arg(long)]
    pub max_queries: Option<usize>,

    /// Export temporal-free summary as a Cedar permit ceiling policy (`Sigma_may` when `--summary-mode all`).
    #[arg(long)]
    pub export_ceiling: Option<PathBuf>,

    /// Export static over-approximate Cedar permit ceiling policy (dropping temporal conjuncts with comments).
    #[arg(long)]
    pub export_static_ceiling: Option<PathBuf>,

    /// Entity type declared single-parent (repeatable; verified 1-hop acyclic).
    #[arg(long = "single-parent")]
    pub single_parent: Vec<String>,

    /// Focus dimension key whitelist (repeatable; analyzes all extracted dimensions when omitted).
    #[arg(long = "focus-dim")]
    pub focus_dim: Vec<String>,

    /// Optional BFS trace JSON output path.
    #[arg(long)]
    pub trace: Option<PathBuf>,

    /// M2 semantic minimality pruning mode (`domain` or `target-allow`; default: `domain`).
    #[arg(long, value_enum)]
    pub minimality_mode: Option<MinimalityModeArg>,

    /// Disable unsat-core-guided multi-axis refinement.
    #[arg(long)]
    pub no_core_refine: bool,

    /// Disable zero-query Sigma_cond -> Sigma_may static projection.
    #[arg(long)]
    pub no_may_projection: bool,

    /// Allow exporting Cedar ceilings that rely on `--single-parent` axioms (rejected by default).
    #[arg(long)]
    pub allow_single_parent_assumptions: bool,

    /// Allow bounded `Tier3BoundedK` perimeter proofs (without domain narrowing or ContractOverApprox) to exit 0.
    #[arg(long)]
    pub allow_bounded_bmc: bool,
}

#[derive(Debug, Args)]
pub struct ValidateArgs {
    /// Dogwood policy file (.dw); optional when `--bundle` provides `assembled_source`.
    #[arg(long)]
    pub policy: Option<PathBuf>,

    /// Optional deployment JSON configuration supplying `registry`, `quotas`, or `isolation_keys`.
    #[arg(long)]
    pub perimeter: Option<PathBuf>,

    /// Unsupported on `validate` (rejected with a redirect to `perimeter --preset` or `analyze --preset`).
    #[arg(long, hide = true)]
    pub preset: Option<String>,

    /// Optional offline World Registry file (`registry.toml` or JSON) for Policy-Registry consistency checks.
    #[arg(long)]
    pub registry: Option<PathBuf>,
}

#[derive(Debug, Args)]
pub struct PerimeterArgs {
    /// Dogwood policy file (.dw); optional when `--bundle` provides `assembled_source`.
    #[arg(long)]
    pub policy: Option<PathBuf>,

    /// 4D Agentic Data Perimeter JSON configuration (mutually exclusive with `--preset`; defaults to `grimsel-standard` if both omitted).
    #[arg(long, conflicts_with = "preset")]
    pub perimeter: Option<PathBuf>,

    /// Built-in Grimsel perimeter preset ID (mutually exclusive with `--perimeter`; default: `grimsel-standard`).
    #[arg(long, conflicts_with = "perimeter")]
    pub preset: Option<String>,

    /// Optional offline World Registry file (`registry.toml` or JSON) for Policy-Registry consistency checks.
    #[arg(long)]
    pub registry: Option<PathBuf>,

    /// Allow bounded `Tier3BoundedK` perimeter proofs (without domain narrowing or ContractOverApprox) to exit 0.
    #[arg(long)]
    pub allow_bounded_bmc: bool,
}

#[derive(Debug, Args)]
pub struct CheckNoNewAccessArgs {
    /// Baseline existing policy file (.dw).
    #[arg(long, visible_alias = "old")]
    pub existing: PathBuf,

    /// Candidate new policy file (.dw).
    #[arg(long)]
    pub new: PathBuf,

    /// Dual-history deployment schedule (`cold` or `live`).
    #[arg(long, value_enum, default_value_t = UpdateModeArg::Cold)]
    pub update_mode: UpdateModeArg,

    /// Hot-reload switch index when `--update-mode live`.
    #[arg(long, default_value_t = 0)]
    pub switch_at: usize,

    /// Allow bounded `Tier3BoundedK` proofs (without domain narrowing or ContractOverApprox) to exit 0.
    #[arg(long)]
    pub allow_bounded_bmc: bool,
}

#[derive(Debug, Args)]
pub struct CheckEquivalentArgs {
    /// Left policy file (.dw); post-switch candidate when `--update-mode live`.
    #[arg(long, visible_alias = "new")]
    pub left: PathBuf,

    /// Right policy file (.dw); pre-switch baseline when `--update-mode live`.
    #[arg(long, visible_alias = "old")]
    pub right: PathBuf,

    /// Dual-history deployment schedule (`cold` or `live`).
    #[arg(long, value_enum, default_value_t = UpdateModeArg::Cold)]
    pub update_mode: UpdateModeArg,

    /// Hot-reload switch index when `--update-mode live`.
    #[arg(long, default_value_t = 0)]
    pub switch_at: usize,

    /// Allow bounded `Tier3BoundedK` proofs (without domain narrowing or ContractOverApprox) to exit 0.
    #[arg(long)]
    pub allow_bounded_bmc: bool,
}

#[derive(Debug, Args)]
pub struct CheckDisjointArgs {
    /// Policy file to verify (.dw).
    #[arg(long)]
    pub policy: PathBuf,

    /// Forbidden access specification policy file (.dw).
    #[arg(long)]
    pub access: PathBuf,

    /// Allow bounded `Tier3BoundedK` proofs (without domain narrowing or ContractOverApprox) to exit 0.
    #[arg(long)]
    pub allow_bounded_bmc: bool,
}

impl Cli {
    /// Build `AnalysisConfig` from optional JSON config and explicit CLI flags.
    ///
    /// When neither `--engine` nor `engine_mode` in `--config` is explicitly provided, Grimsel
    /// invocations (`--grimsel-schema`, `--bundle`, or a Grimsel action schema) automatically
    /// default to [`EngineMode::Partitioned`].
    pub fn build_analysis_config(&self) -> Result<AnalysisConfig> {
        self.build_analysis_config_for_schema(None)
    }

    pub fn build_analysis_config_for_schema(
        &self,
        action_schema_src: Option<&str>,
    ) -> Result<AnalysisConfig> {
        let (mut cfg, config_explicit_engine) = match self.config.as_deref() {
            Some(path) => {
                let raw = read_text(path)?;
                let val: serde_json::Value =
                    serde_json::from_str(&raw).map_err(|e| Error::ConfigParse(e.to_string()))?;
                let explicit_engine = val
                    .as_object()
                    .is_some_and(|obj| obj.contains_key("engine_mode"));
                let parsed = serde_json::from_value::<AnalysisConfig>(val)
                    .map_err(|e| Error::ConfigParse(e.to_string()))?;
                (parsed, explicit_engine)
            }
            None => (AnalysisConfig::default(), false),
        };
        if let Some(clock) = self.clock {
            cfg.clock = clock.into();
        }
        if let Some(mirror) = self.mirror {
            cfg.mirror = mirror.into();
        }
        if let Some(mode) = self.decision_mode {
            cfg.decision_mode = mode.into();
        }
        if let Some(engine) = self.engine {
            cfg.engine_mode = engine.into();
        } else if !config_explicit_engine
            && (self.grimsel_schema
                || self.bundle.is_some()
                || action_schema_src.is_some_and(is_grimsel_action_schema))
        {
            cfg.engine_mode = EngineMode::Partitioned;
        }
        if let Some(domain) = self.domain {
            cfg.domain = domain.into();
        }
        if let Some(k) = self.max_history {
            cfg.max_history_k = k;
        }
        if let Some(ms) = self.timeout_ms {
            cfg.solver_timeout_ms = ms;
        }
        if let Some(path) = &self.cvc5 {
            cfg.cvc5_path = Some(path.clone());
        }
        if self.platform_contract {
            cfg.tier2.platform_contract = PlatformContractConfig::all_enabled();
        }
        cfg.validate()?;
        Ok(cfg)
    }
}

fn read_text(path: &Path) -> Result<String> {
    fs::read_to_string(path).map_err(|source| Error::Io {
        path: path.to_path_buf(),
        source,
    })
}

#[derive(Debug, Clone, Deserialize)]
struct CliVerificationBundle {
    #[serde(default)]
    #[allow(dead_code)]
    generation: Option<u64>,
    #[serde(default)]
    #[allow(dead_code)]
    model_hash: Option<String>,
    #[serde(default)]
    #[allow(dead_code)]
    registry_hash: Option<String>,
    #[serde(default)]
    #[allow(dead_code)]
    policy_hash: Option<String>,
    #[serde(default)]
    #[allow(dead_code)]
    schema_hash: Option<String>,
    #[serde(default)]
    schema_version: Option<String>,
    #[serde(default, alias = "source")]
    assembled_source: Option<String>,
    #[serde(default)]
    documents: Vec<BundlePolicyDocument>,
    #[serde(default)]
    document_spans: Vec<BundleDocumentSpan>,
    #[serde(default, alias = "action_schema")]
    schema_cedar: Option<String>,
    #[serde(default, alias = "events_dwschema")]
    event_schema: Option<String>,
    #[serde(default)]
    registry: Option<RegistryConsistencyConfig>,
    #[serde(default)]
    effective_roles: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    #[allow(dead_code)]
    effective_resources: Vec<serde_json::Value>,
    #[serde(default)]
    runtime_controls: Option<BundleRuntimeControls>,
}

impl CliVerificationBundle {
    fn effective_registry(&self) -> Option<RegistryConsistencyConfig> {
        let mut reg = self.registry.clone();
        if !self.effective_roles.is_empty() {
            let target = reg.get_or_insert_with(RegistryConsistencyConfig::default);
            if target.effective_roles.is_empty() {
                target.effective_roles = self.effective_roles.clone();
            }
        }
        reg
    }

    fn validate_contract(&self) -> Result<()> {
        if let Some(err) =
            check_bundle_schema_compatibility(self.schema_version.as_deref()).error_message()
        {
            return Err(Error::ConfigParse(err.to_string()));
        }
        if let Some(controls) = self.runtime_controls.as_ref() {
            controls.validate().map_err(Error::ConfigParse)?;
        }
        Ok(())
    }
}

fn load_cli_bundle(path: Option<&Path>) -> Result<Option<CliVerificationBundle>> {
    match path {
        Some(p) => {
            let raw = read_text(p)?;
            let parsed = serde_json::from_str::<CliVerificationBundle>(&raw)
                .map_err(|e| Error::ConfigParse(e.to_string()))?;
            Ok(Some(parsed))
        }
        None => Ok(None),
    }
}

fn load_service_schema(cli: &Cli, bundle: Option<&CliVerificationBundle>) -> Result<ServiceSchema> {
    let mut builder = ServiceSchema::builder();
    if let Some(path) = cli.event_schema.as_deref() {
        let src = read_text(path)?;
        builder = builder.event_schema_str(&src);
    } else if let Some(src) = bundle.and_then(|b| b.event_schema.as_deref()) {
        builder = builder.event_schema_str(src);
    } else if cli.grimsel_schema || bundle.is_some() {
        let (_, snap_events) = grimsel_schema_snapshot();
        builder = builder.event_schema_str(snap_events);
    }
    if let Some(path) = cli.macros.as_deref() {
        let src = read_text(path)?;
        builder = builder.macros_str(&src);
    }
    if let Some(path) = cli.providers.as_deref() {
        let decls = ProviderDeclarations::from_json_file(path)
            .map_err(|e| Error::ConfigParse(e.to_string()))?;
        builder = builder.providers(decls);
    }
    Ok(builder.build()?)
}

fn load_perimeter_config(
    path: Option<&Path>,
    preset: Option<&str>,
    explicit_registry_path: Option<&Path>,
    bundle_registry: Option<&RegistryConsistencyConfig>,
    default_to_grimsel_standard: bool,
) -> Result<Option<PerimeterConfig>> {
    let mut cfg = match (path, preset) {
        (Some(p), _) => {
            let raw = read_text(p)?;
            let parsed = serde_json::from_str::<PerimeterConfig>(&raw)
                .map_err(|e| Error::ConfigParse(e.to_string()))?;
            Some(parsed)
        }
        (None, Some(id)) => {
            let found = get_preset(id).ok_or_else(|| {
                Error::InvalidArgs(format!("unknown built-in perimeter preset `{id}`"))
            })?;
            Some(found.config)
        }
        (None, None) if default_to_grimsel_standard => {
            let found = get_preset("grimsel-standard").ok_or_else(|| {
                Error::InvalidArgs(
                    "built-in default perimeter preset `grimsel-standard` is missing".into(),
                )
            })?;
            Some(found.config)
        }
        (None, None) => None,
    };

    if let Some(reg_path) = explicit_registry_path {
        let reg = RegistryConsistencyConfig::from_file(reg_path)?;
        match cfg.as_mut() {
            Some(p) => p.registry = Some(reg),
            None => {
                cfg = Some(PerimeterConfig {
                    registry: Some(reg),
                    ..PerimeterConfig::default()
                });
            }
        }
    } else if let Some(reg) = bundle_registry {
        match cfg.as_mut() {
            Some(p) => {
                if p.registry.is_none() {
                    p.registry = Some(reg.clone());
                }
            }
            None => {
                cfg = Some(PerimeterConfig {
                    registry: Some(reg.clone()),
                    ..PerimeterConfig::default()
                });
            }
        }
    }
    Ok(cfg)
}

fn perimeter_has_4d_rules(cfg: &PerimeterConfig) -> bool {
    cfg.identity != crate::perimeter::IdentityPerimeter::default()
        || cfg.resource != crate::perimeter::ResourcePerimeter::default()
        || cfg.network != crate::perimeter::NetworkPerimeter::default()
        || cfg.flow != crate::perimeter::FlowPerimeter::default()
}

fn resolve_policy_source(
    policy_path: Option<&Path>,
    bundle: Option<&CliVerificationBundle>,
) -> Result<String> {
    if let Some(path) = policy_path {
        return read_text(path);
    }
    if let Some(src) = bundle.and_then(|b| b.assembled_source.as_deref())
        && !src.trim().is_empty()
    {
        return Ok(src.to_string());
    }
    Err(Error::InvalidArgs(
        "missing required `--policy <PATH>` (or provide `--bundle <PATH>` containing `assembled_source`)".into(),
    ))
}

fn make_schedule(mode: UpdateModeArg, switch_at: usize) -> DeploymentSchedule {
    match mode {
        UpdateModeArg::Cold => DeploymentSchedule::ColdStart,
        UpdateModeArg::Live => DeploymentSchedule::LiveUpdate { switch_at },
    }
}

fn format_report<T: Serialize + Display>(report: &T, format: OutputFormat) -> Result<String> {
    match format {
        OutputFormat::Text => Ok(report.to_string()),
        OutputFormat::Json => {
            serde_json::to_string_pretty(report).map_err(|e| Error::Serialization(e.to_string()))
        }
    }
}

fn format_comparison_report(
    report: &ComparisonReport,
    spelling_sensitive: bool,
    format: OutputFormat,
) -> Result<String> {
    match format {
        OutputFormat::Text => Ok(format_comparison_text(report, spelling_sensitive)),
        OutputFormat::Json => {
            serde_json::to_string_pretty(report).map_err(|e| Error::Serialization(e.to_string()))
        }
    }
}

fn is_non_error_unknown(outcome: &CheckOutcome) -> bool {
    if outcome.is_conservative_unknown() {
        return true;
    }
    match outcome {
        CheckOutcome::Unknown { reason } => {
            let lower = reason.to_ascii_lowercase();
            let is_timeout_or_resource = lower.contains("timeout")
                || lower.contains("tlimit")
                || lower.contains("resourceout")
                || lower.contains("memout");
            !is_timeout_or_resource
                && (lower.contains("incomplete") || lower.contains("theory inconclusive"))
        }
        _ => false,
    }
}

#[cfg_attr(not(test), allow(dead_code))]
fn comparison_exit_code(report: &ComparisonReport) -> i32 {
    comparison_exit_code_with_options(report, false)
}

fn comparison_exit_code_with_options(report: &ComparisonReport, allow_bounded_bmc: bool) -> i32 {
    if report.passed || (allow_bounded_bmc && report.all_proved_allowing_bounded()) {
        EXIT_OK
    } else if report.env_outcomes.iter().any(|e| {
        matches!(
            e.outcome,
            CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
        )
    }) {
        EXIT_FINDING
    } else if report.env_outcomes.iter().any(|e| {
        matches!(e.outcome, CheckOutcome::Unknown { .. }) && !is_non_error_unknown(&e.outcome)
    }) {
        EXIT_ERROR
    } else {
        EXIT_FINDING
    }
}

#[cfg_attr(not(test), allow(dead_code))]
fn perimeter_exit_code(perimeter: Option<&PerimeterReport>) -> i32 {
    perimeter_exit_code_with_options(perimeter, false)
}

fn perimeter_exit_code_with_options(
    perimeter: Option<&PerimeterReport>,
    allow_bounded_bmc: bool,
) -> i32 {
    let Some(report) = perimeter else {
        return EXIT_OK;
    };
    if report.clean || (allow_bounded_bmc && report.all_proved_allowing_bounded()) {
        EXIT_OK
    } else if report.violations.iter().any(|v| {
        matches!(
            v.outcome,
            CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
        )
    }) {
        EXIT_FINDING
    } else if report.violations.iter().any(|v| {
        matches!(v.outcome, CheckOutcome::Unknown { .. }) && !is_non_error_unknown(&v.outcome)
    }) {
        EXIT_ERROR
    } else {
        EXIT_FINDING
    }
}

fn format_truncation_warning(
    summary: &AccessSummaryResult,
    budget: &AccessSummaryBudget,
) -> String {
    let hit_timeout = summary.cubes.iter().any(|cube| {
        cube.note
            .as_deref()
            .is_some_and(|n| n.to_ascii_lowercase().contains("timeout"))
    });
    let has_budget_cap_note = summary.cubes.iter().any(|cube| {
        cube.note
            .as_deref()
            .is_some_and(|n| n.contains("max_queries"))
    });
    let has_unminimal_cube = summary.cubes.iter().any(|cube| !cube.semantically_minimal);
    let hit_query_budget = has_budget_cap_note
        || (summary.queries_used >= budget.max_queries && has_unminimal_cube && !hit_timeout);

    let mut causes = Vec::new();
    if hit_query_budget {
        causes.push(format!(
            "hit query cap max_queries (used={}/{})",
            summary.queries_used, budget.max_queries
        ));
    }
    if hit_timeout {
        causes.push(format!(
            "solver timeout (used={}/{})",
            summary.queries_used, budget.max_queries
        ));
    }
    if summary.dimensions.len() >= budget.max_dims {
        causes.push(format!(
            "hit dimension cap max_dims (kept={}/{})",
            summary.dimensions.len(),
            budget.max_dims
        ));
    }
    if causes.is_empty() {
        causes.push(format!(
            "triggered summary truncation (dims={}/{}, used={}/{})",
            summary.dimensions.len(),
            budget.max_dims,
            summary.queries_used,
            budget.max_queries
        ));
    }

    let has_budget_capped_cube = summary
        .cubes
        .iter()
        .any(|cube| cube.status == CubeStatus::BudgetCappedOverApprox);
    let prefix = if hit_query_budget {
        "Budget cap warning"
    } else {
        "Summary truncation warning"
    };
    let suffix = if has_budget_capped_cube {
        "unrefined cubes were kept as sound budget-capped-over-approx entries to prevent false negatives"
    } else {
        "results were kept as sound over-approximations to prevent false negatives"
    };

    format!(
        "{prefix}: {} @ {} {}; {suffix}",
        summary.sigma_kind,
        summary.env,
        causes.join(", "),
    )
}

/// Execute the parsed CLI command and return `(exit_code, formatted_stdout)`.
pub async fn execute(cli: Cli) -> Result<(i32, String)> {
    let cli_bundle = load_cli_bundle(cli.bundle.as_deref())?;
    if let Some(cb) = cli_bundle.as_ref() {
        cb.validate_contract()?;
    }
    let action_schema_src = if let Some(schema_path) = cli.schema.as_deref() {
        read_text(schema_path)?
    } else if let Some(src) = cli_bundle.as_ref().and_then(|b| b.schema_cedar.as_deref()) {
        src.to_string()
    } else if cli.grimsel_schema || cli_bundle.is_some() {
        grimsel_schema_snapshot().0.to_string()
    } else {
        return Err(Error::InvalidArgs(
            "missing required `--schema <PATH>` (or pass `--grimsel-schema` / `--bundle <PATH>`)"
                .into(),
        ));
    };
    let policy_schema = PolicySchema::from_cedarschema_str(&action_schema_src)?;
    let service_schema = load_service_schema(&cli, cli_bundle.as_ref())?;
    let config = cli.build_analysis_config_for_schema(Some(&action_schema_src))?;
    let bundle_registry = cli_bundle
        .as_ref()
        .and_then(CliVerificationBundle::effective_registry);

    match &cli.command {
        Command::Validate(args) => {
            if let Some(preset_id) = args.preset.as_deref() {
                return Err(Error::InvalidArgs(format!(
                    "`validate` runs static defect checks and does not execute 4D perimeter proofs; `--preset {preset_id}` is not supported on `validate`. Run `grimsel-analyzer perimeter --preset {preset_id}` or `grimsel-analyzer analyze --preset {preset_id}` instead."
                )));
            }
            let src = resolve_policy_source(args.policy.as_deref(), cli_bundle.as_ref())?;
            let perimeter = load_perimeter_config(
                args.perimeter.as_deref(),
                None,
                args.registry.as_deref(),
                bundle_registry.as_ref(),
                false,
            )?;
            let bundle = match CompiledDogwoodBundle::from_source(
                &src,
                &service_schema,
                &policy_schema,
                &config,
            ) {
                Ok(b) => b,
                Err(err) => {
                    let report = map_validation_entry_error(err)?;
                    return Ok((EXIT_FINDING, format_report(&report, cli.format)?));
                }
            };

            let (mut findings, defect_warnings) =
                run_static_defect_checks_with_warnings(&bundle, perimeter.as_ref(), &config)
                    .await?;
            let using_bundle_source = cli_bundle.as_ref().is_some_and(|b| {
                args.policy.is_none() || b.assembled_source.as_deref() == Some(src.as_str())
            });
            if using_bundle_source && let Some(cb) = cli_bundle.as_ref() {
                if !cb.documents.is_empty()
                    && let Some(reg) = perimeter.as_ref().and_then(|p| p.registry.as_ref())
                {
                    findings.extend(check_policy_bindings_consistency_findings(
                        &cb.documents,
                        &cb.document_spans,
                        reg,
                    ));
                }
                if !cb.document_spans.is_empty() {
                    annotate_findings_with_document_spans(&mut findings, &cb.document_spans);
                }
            }
            let mut warnings = bundle.validation_warnings().to_vec();
            warnings.extend(defect_warnings);
            if perimeter.as_ref().is_some_and(perimeter_has_4d_rules) {
                warnings.push(
                    "Provided `--perimeter` contains 4D perimeter rules (identity/resource/network/flow) that `validate` does not prove; run `grimsel-analyzer perimeter` or `grimsel-analyzer analyze` to enforce them.".to_string(),
                );
            }
            let report = ValidateReport::from_findings(findings, warnings);
            let code = if report.clean { EXIT_OK } else { EXIT_FINDING };
            Ok((code, format_report(&report, cli.format)?))
        }
        Command::Perimeter(args) => {
            let src = resolve_policy_source(args.policy.as_deref(), cli_bundle.as_ref())?;
            let perimeter_cfg = load_perimeter_config(
                args.perimeter.as_deref(),
                args.preset.as_deref(),
                args.registry.as_deref(),
                bundle_registry.as_ref(),
                true,
            )?
            .ok_or_else(|| Error::InvalidArgs("missing perimeter configuration".into()))?;
            let bundle =
                CompiledDogwoodBundle::from_source(&src, &service_schema, &policy_schema, &config)?;
            let mut report = check_data_perimeter_with_cached_private_plane(
                &bundle,
                &perimeter_cfg,
                &config,
                None,
            )
            .await?;
            let using_bundle_source = cli_bundle.as_ref().is_some_and(|b| {
                args.policy.is_none() || b.assembled_source.as_deref() == Some(src.as_str())
            });
            if using_bundle_source && let Some(cb) = cli_bundle.as_ref() {
                if !cb.documents.is_empty()
                    && let Some(reg) = perimeter_cfg.registry.as_ref()
                {
                    check_policy_bindings_consistency_into_perimeter(
                        &cb.documents,
                        &cb.document_spans,
                        reg,
                        &config,
                        &mut report,
                    );
                }
                if !cb.document_spans.is_empty() {
                    annotate_perimeter_report_with_document_spans(&mut report, &cb.document_spans);
                }
            }
            let code = perimeter_exit_code_with_options(Some(&report), args.allow_bounded_bmc);
            Ok((code, format_report(&report, cli.format)?))
        }
        Command::Analyze(args) => {
            if args.summary_mode == SummaryModeArg::Zero
                && (args.export_ceiling.is_some() || args.export_static_ceiling.is_some())
            {
                return Err(Error::InvalidArgs(
                    "`--summary-mode zero` cannot be combined with `--export-ceiling` or `--export-static-ceiling`: SigmaKind::Zero only summarizes empty history (length 0) and does not satisfy the full-history over-approximation theorem Allow(P) => Allow(ceiling). Use `--summary-mode may`, `--summary-mode cond` (with `--export-static-ceiling`), or `--summary-mode all`.".into(),
                ));
            }
            let src = resolve_policy_source(args.policy.as_deref(), cli_bundle.as_ref())?;
            let perimeter_cfg = load_perimeter_config(
                args.perimeter.as_deref(),
                args.preset.as_deref(),
                args.registry.as_deref(),
                bundle_registry.as_ref(),
                false,
            )?;
            let bundle =
                CompiledDogwoodBundle::from_source(&src, &service_schema, &policy_schema, &config)?;

            let mut budget = AccessSummaryBudget::default();
            if let Some(d) = args.max_dims {
                budget.max_dims = d;
            }
            if let Some(q) = args.max_queries {
                budget.max_queries = q;
            }
            if !args.focus_dim.is_empty() {
                budget.focus_dims = Some(args.focus_dim.clone());
            }
            if !args.single_parent.is_empty() {
                budget.single_parent_types = args.single_parent.clone();
            }
            if let Some(mode) = args.minimality_mode {
                budget.minimality_mode = mode.into();
            }
            if args.no_core_refine {
                budget.enable_core_guided_refine = false;
            }
            if args.no_may_projection {
                budget.enable_zero_query_may_projection = false;
            }

            let mut summaries = Vec::new();
            let mut trace_envs = Vec::new();
            if args.summary_mode == SummaryModeArg::All && budget.enable_zero_query_may_projection {
                if args.trace.is_some() {
                    let (all_res, all_trace) =
                        summarize_all_tiers_with_trace(&bundle, &budget, &config).await?;
                    summaries.extend(all_res);
                    trace_envs.extend(all_trace.envs);
                } else {
                    summaries.extend(summarize_all_tiers(&bundle, &budget, &config).await?);
                }
            } else {
                let modes = match args.summary_mode {
                    SummaryModeArg::Zero => vec![SigmaKind::Zero],
                    SummaryModeArg::May => vec![SigmaKind::May],
                    SummaryModeArg::Cond => vec![SigmaKind::Cond],
                    SummaryModeArg::All => vec![SigmaKind::Zero, SigmaKind::May, SigmaKind::Cond],
                };
                for mode in modes {
                    if args.trace.is_some() {
                        let (mode_res, mode_trace) =
                            summarize_access_with_trace(&bundle, mode, &budget, &config).await?;
                        summaries.extend(mode_res);
                        trace_envs.extend(mode_trace.envs);
                    } else {
                        summaries.extend(summarize_access(&bundle, mode, &budget, &config).await?);
                    }
                }
            }
            if let Some(path) = args.export_ceiling.as_deref() {
                let target: Vec<_> = if args.summary_mode == SummaryModeArg::All {
                    summaries
                        .iter()
                        .filter(|s| s.sigma_kind == SigmaKind::May)
                        .cloned()
                        .collect()
                } else {
                    summaries.clone()
                };
                let ceiling_text = export_ceiling_with_options(
                    &target,
                    Some(bundle.augmented_schema()),
                    CeilingExportOptions {
                        project_temporal: false,
                        allow_single_parent_axioms: args.allow_single_parent_assumptions,
                        require_partial_store_soundness: false,
                    },
                )?;
                fs::write(path, ceiling_text).map_err(|source| Error::Io {
                    path: path.to_path_buf(),
                    source,
                })?;
            }
            if let Some(path) = args.export_static_ceiling.as_deref() {
                let target: Vec<_> = if args.summary_mode == SummaryModeArg::All {
                    summaries
                        .iter()
                        .filter(|s| s.sigma_kind == SigmaKind::Cond)
                        .cloned()
                        .collect()
                } else {
                    summaries.clone()
                };
                let ceiling_text = export_ceiling_with_options(
                    &target,
                    Some(bundle.augmented_schema()),
                    CeilingExportOptions {
                        project_temporal: true,
                        allow_single_parent_axioms: args.allow_single_parent_assumptions,
                        require_partial_store_soundness: false,
                    },
                )?;
                fs::write(path, ceiling_text).map_err(|source| Error::Io {
                    path: path.to_path_buf(),
                    source,
                })?;
            }
            if let Some(path) = args.trace.as_deref() {
                let trace_report = SaTraceReport { envs: trace_envs };
                let trace_json = serde_json::to_string_pretty(&trace_report)
                    .map_err(|e| Error::Serialization(e.to_string()))?;
                fs::write(path, trace_json).map_err(|source| Error::Io {
                    path: path.to_path_buf(),
                    source,
                })?;
            }
            let cached_private_plane = match perimeter_cfg.as_ref() {
                Some(p)
                    if p.static_exemptions.is_empty()
                        && p.registry
                            .as_ref()
                            .is_some_and(RegistryConsistencyConfig::has_private_plane_declarations) =>
                {
                    let reg = p.registry.as_ref().expect("checked is_some");
                    Some(evaluate_private_plane_consistency(&bundle, reg, &config).await?)
                }
                _ => None,
            };
            let mut perimeter = match perimeter_cfg.as_ref() {
                Some(p) => Some(
                    check_data_perimeter_with_cached_private_plane(
                        &bundle,
                        p,
                        &config,
                        cached_private_plane.as_ref(),
                    )
                    .await?,
                ),
                None => None,
            };
            let using_bundle_source = cli_bundle.as_ref().is_some_and(|b| {
                args.policy.is_none() || b.assembled_source.as_deref() == Some(src.as_str())
            });
            if using_bundle_source
                && let Some(cb) = cli_bundle.as_ref()
                && let Some(ref mut perim_report) = perimeter
            {
                if !cb.documents.is_empty()
                    && let Some(reg) = perimeter_cfg.as_ref().and_then(|p| p.registry.as_ref())
                {
                    check_policy_bindings_consistency_into_perimeter(
                        &cb.documents,
                        &cb.document_spans,
                        reg,
                        &config,
                        perim_report,
                    );
                }
                if !cb.document_spans.is_empty() {
                    annotate_perimeter_report_with_document_spans(perim_report, &cb.document_spans);
                }
            }
            let mut warnings = bundle.validation_warnings().to_vec();
            for summary in &summaries {
                if summary.truncated {
                    warnings.push(format_truncation_warning(summary, &budget));
                }
            }
            if let Some(ref p) = perimeter {
                warnings.extend(p.warnings.iter().cloned());
            }
            let code = perimeter_exit_code_with_options(perimeter.as_ref(), args.allow_bounded_bmc);
            let report = AnalyzeReport {
                summaries,
                perimeter,
                warnings,
            };
            Ok((code, format_report(&report, cli.format)?))
        }
        Command::CheckNoNewAccess(args) => {
            let existing_src = read_text(&args.existing)?;
            let new_src = read_text(&args.new)?;
            let existing = CompiledDogwoodBundle::from_source(
                &existing_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let new = CompiledDogwoodBundle::from_source(
                &new_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let schedule = make_schedule(args.update_mode, args.switch_at);
            let report = check_implies(&new, &existing, schedule, &config).await?;
            let spelling_sensitive = detect_policy_spelling_sensitivity(&new)
                || detect_policy_spelling_sensitivity(&existing);
            Ok((
                comparison_exit_code_with_options(&report, args.allow_bounded_bmc),
                format_comparison_report(&report, spelling_sensitive, cli.format)?,
            ))
        }
        Command::CheckEquivalent(args) => {
            let left_src = read_text(&args.left)?;
            let right_src = read_text(&args.right)?;
            let left = CompiledDogwoodBundle::from_source(
                &left_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let right = CompiledDogwoodBundle::from_source(
                &right_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let schedule = make_schedule(args.update_mode, args.switch_at);
            let report = check_equivalent(&left, &right, schedule, &config).await?;
            let spelling_sensitive = detect_policy_spelling_sensitivity(&left)
                || detect_policy_spelling_sensitivity(&right);
            Ok((
                comparison_exit_code_with_options(&report, args.allow_bounded_bmc),
                format_comparison_report(&report, spelling_sensitive, cli.format)?,
            ))
        }
        Command::CheckDisjoint(args) => {
            let policy_src = read_text(&args.policy)?;
            let access_src = read_text(&args.access)?;
            let policy = CompiledDogwoodBundle::from_source(
                &policy_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let access = CompiledDogwoodBundle::from_source(
                &access_src,
                &service_schema,
                &policy_schema,
                &config,
            )?;
            let report =
                check_disjoint(&policy, &access, DeploymentSchedule::ColdStart, &config).await?;
            let spelling_sensitive = detect_policy_spelling_sensitivity(&policy)
                || detect_policy_spelling_sensitivity(&access);
            Ok((
                comparison_exit_code_with_options(&report, args.allow_bounded_bmc),
                format_comparison_report(&report, spelling_sensitive, cli.format)?,
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::{DefectKind, Severity};

    #[test]
    fn cli_defaults_lock_production_gateway_strict_mode() {
        let cli = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            "schema.cedarschema",
            "validate",
            "--policy",
            "policy.dw",
        ])
        .expect("CLI 参数解析成功");

        let cfg = cli.build_analysis_config().expect("默认配置合法");
        assert_eq!(cfg.clock, ClockDiscipline::Nondecreasing);
        assert_eq!(cfg.mirror, MirrorMode::Strict);
        assert_eq!(cfg.decision_mode, DecisionMode::HostStrict);
        assert_eq!(cfg.engine_mode, EngineMode::Global);
        assert_eq!(cfg.domain, QueryDomain::TypedImageDomain);
        assert_eq!(cli.format, OutputFormat::Text);
    }

    #[test]
    fn cli_switches_and_check_implies_alias_parse() {
        let cli = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            "schema.cedarschema",
            "--clock",
            "arrival",
            "--mirror",
            "current",
            "--decision-mode",
            "cedar-raw",
            "--engine",
            "partitioned",
            "--format",
            "json",
            "check-implies",
            "--old",
            "old.dw",
            "--new",
            "new.dw",
            "--update-mode",
            "live",
            "--switch-at",
            "3",
        ])
        .expect("带全部语义开关与 check-implies 别名的 CLI 解析成功");

        let cfg = cli.build_analysis_config().expect("覆盖配置合法");
        assert_eq!(cfg.clock, ClockDiscipline::Arrival);
        assert_eq!(cfg.mirror, MirrorMode::Current);
        assert_eq!(cfg.decision_mode, DecisionMode::CedarRaw);
        assert_eq!(cfg.engine_mode, EngineMode::Partitioned);
        assert_eq!(cli.format, OutputFormat::Json);
        assert!(matches!(
            cli.command,
            Command::CheckNoNewAccess(CheckNoNewAccessArgs {
                update_mode: UpdateModeArg::Live,
                switch_at: 3,
                ..
            })
        ));
    }

    #[test]
    fn regression_m3_validate_maps_invalid_temporal_window_to_finding() {
        let report = map_validation_entry_error(Error::InvalidTemporalWindow {
            leaf_id: "__temporal_0".into(),
            detail: "窗口 `-5s` 必须为正整数".into(),
        })
        .expect("InvalidTemporalWindow 应映射为 ValidateReport");

        assert!(!report.clean);
        assert_eq!(report.findings.len(), 1);
        assert_eq!(report.findings[0].kind, DefectKind::ValidationError);
        assert_eq!(report.findings[0].severity, Severity::High);
        assert_eq!(report.findings[0].leaf_id.as_deref(), Some("__temporal_0"));
        assert_eq!(
            report.findings[0].finding_hash,
            report.findings[0].compute_hash()
        );

        let multi = map_validation_entry_error(Error::DogwoodValidation {
            errors: vec![
                "unknown attribute `foo`".into(),
                "type mismatch: expected Bool".into(),
            ],
        })
        .expect("DogwoodValidation 应映射为 ValidateReport");
        assert_eq!(multi.findings.len(), 2);
        assert_ne!(
            multi.findings[0].finding_hash, multi.findings[1].finding_hash,
            "两条不同的校验错误不得碰撞同一 finding_hash"
        );
        assert_eq!(
            multi.findings[0].finding_hash,
            multi.findings[0].compute_hash()
        );
        assert_eq!(
            multi.findings[1].finding_hash,
            multi.findings[1].compute_hash()
        );

        // 非校验错误（如解析或求解器不可用）保持返回 Err（对应 EXIT_ERROR）。
        let sys_err = map_validation_entry_error(Error::SolverNotFound("cvc5".into()));
        assert!(matches!(sys_err, Err(Error::SolverNotFound(_))));
    }

    #[test]
    fn regression_m3_comparison_report_preserves_per_env_outcomes() {
        use grimsel_symcc::{
            ComparisonKind, EnvComparisonOutcome, ProofScope, ProviderModelTier, RequestEnvSummary,
            TierLevel,
        };

        let cfg = AnalysisConfig::default();
        let proved_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier0ZeroHistory);
        let read_env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Read""#.into(),
            resource: "Demo::Account".into(),
        };
        let transfer_env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Transfer""#.into(),
            resource: "Demo::Account".into(),
        };

        let mixed = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: read_env,
                    outcome: CheckOutcome::Proved {
                        scope: proved_scope.clone(),
                    },
                },
                EnvComparisonOutcome {
                    env: transfer_env,
                    outcome: CheckOutcome::SymbolicSat {
                        scope: proved_scope,
                        required_len: 500,
                        reason: "exceeds replay budget".into(),
                        witness: None,
                    },
                },
            ],
        );

        assert!(!mixed.passed);
        assert_eq!(mixed.env_outcomes.len(), 2);
        assert!(matches!(
            mixed.env_outcomes[0].outcome,
            CheckOutcome::Proved { .. }
        ));
        assert!(matches!(
            mixed.env_outcomes[1].outcome,
            CheckOutcome::SymbolicSat { .. }
        ));
        assert_eq!(comparison_exit_code(&mixed), EXIT_FINDING);

        // 保守未决 Unknown（如 Rhai 复核降级或不支持类型保守回退）返回 EXIT_FINDING；
        // 求解器超时/异常返回 EXIT_ERROR。
        let conservative = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: mixed.env_outcomes[0].env.clone(),
                outcome: CheckOutcome::Unknown {
                    reason: "ProviderModelTier::UninterpretedCongruence 单次原生 Rhai 复核未复现候选模型".into(),
                },
            }],
        );
        assert_eq!(comparison_exit_code(&conservative), EXIT_FINDING);

        let solver_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: mixed.env_outcomes[0].env.clone(),
                outcome: CheckOutcome::Unknown {
                    reason: "cvc5 返回 unknown（可能触发 --tlimit-per 超时）".into(),
                },
            }],
        );
        assert_eq!(comparison_exit_code(&solver_timeout), EXIT_ERROR);
        assert_eq!(comparison_exit_code(&mixed), EXIT_FINDING);
    }

    #[tokio::test]
    async fn e2e_cli_check_no_new_access_and_equivalent_and_disjoint() {
        let dir =
            std::env::temp_dir().join(format!("grimsel_analyzer_cli_e2e_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let schema_path = dir.join("schema.cedarschema");
        let old_path = dir.join("old.dw");
        let new_tight_path = dir.join("new_tight.dw");
        let new_wide_path = dir.join("new_wide.dw");

        fs::write(
            &schema_path,
            r#"
            namespace Demo {
                entity Agent;
                entity Account;
                action "Approve" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { amount: Long } },
                };
                action "Transfer" appliesTo {
                    principal: [Agent],
                    resource: [Account],
                    context: { input: { amount: Long } },
                };
            }
            "#,
        )
        .expect("写 schema");
        fs::write(
            &old_path,
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 10m Demo::Action::"Approve"::request{} } };
            "#,
        )
        .expect("写 old");
        fs::write(
            &new_tight_path,
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 5m Demo::Action::"Approve"::request{} } };
            "#,
        )
        .expect("写 new_tight");
        fs::write(
            &new_wide_path,
            r#"
            permit(principal is Demo::Agent, action == Demo::Action::"Transfer", resource is Demo::Account)
            when { temporal { formerly within 20m Demo::Action::"Approve"::request{} } };
            "#,
        )
        .expect("写 new_wide");

        // 1. check-no-new-access: 5m <= 10m -> EXIT_OK
        let cli_ok = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            schema_path.to_str().unwrap(),
            "--format",
            "json",
            "check-no-new-access",
            "--existing",
            old_path.to_str().unwrap(),
            "--new",
            new_tight_path.to_str().unwrap(),
        ])
        .expect("解析 CLI");
        let (code_ok, out_ok) = execute(cli_ok).await.expect("执行 check-no-new-access");
        assert_eq!(code_ok, EXIT_OK, "收紧窗口应返回 EXIT_OK: {out_ok}");
        let parsed_ok: serde_json::Value = serde_json::from_str(&out_ok).expect("合法 JSON");
        assert_eq!(parsed_ok["passed"], true);

        // 2. check-no-new-access: 20m > 10m -> EXIT_FINDING + VerifiedReplay
        let cli_bad = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            schema_path.to_str().unwrap(),
            "--format",
            "json",
            "check-no-new-access",
            "--existing",
            old_path.to_str().unwrap(),
            "--new",
            new_wide_path.to_str().unwrap(),
        ])
        .expect("解析 CLI");
        let (code_bad, out_bad) = execute(cli_bad)
            .await
            .expect("执行反向 check-no-new-access");
        assert_eq!(
            code_bad, EXIT_FINDING,
            "放宽窗口应返回 EXIT_FINDING: {out_bad}"
        );
        let parsed_bad: serde_json::Value = serde_json::from_str(&out_bad).expect("合法 JSON");
        assert_eq!(parsed_bad["passed"], false);

        // 3. check-equivalent: old vs old -> EXIT_OK
        let cli_eq = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            schema_path.to_str().unwrap(),
            "check-equivalent",
            "--left",
            old_path.to_str().unwrap(),
            "--right",
            old_path.to_str().unwrap(),
        ])
        .expect("解析 check-equivalent");
        let (code_eq, _) = execute(cli_eq).await.expect("执行 check-equivalent");
        assert_eq!(code_eq, EXIT_OK);

        let _ = fs::remove_dir_all(&dir);
    }

    #[tokio::test]
    async fn e2e_cli_analyze_all_budget_cap_and_validate_fixtures() {
        let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");

        // 1. analyze 默认 SummaryModeArg::All 输出全部三层摘要（zero / may / cond）。
        let f01 = fixtures.join("01_zero_history_cold_start");
        let cli_all = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            f01.join("actions.cedarschema").to_str().unwrap(),
            "--event-schema",
            f01.join("events.dwschema").to_str().unwrap(),
            "--format",
            "json",
            "analyze",
            "--policy",
            f01.join("policies.dw").to_str().unwrap(),
        ])
        .expect("解析默认 analyze 命令");
        let (code_all, out_all) = execute(cli_all).await.expect("执行 analyze all");
        assert_eq!(code_all, EXIT_OK);
        let parsed: serde_json::Value = serde_json::from_str(&out_all).expect("合法 JSON");
        let summaries = parsed["summaries"].as_array().expect("summaries 数组");
        for kind in ["zero", "may", "cond"] {
            assert!(
                summaries.iter().any(|s| s["sigma_kind"] == kind),
                "默认 analyze 必须包含 sigma_kind={kind}"
            );
        }

        // 2. analyze --max-queries 1 触发预算封顶告警且不返回 EXIT_ERROR。
        let cli_cap = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            f01.join("actions.cedarschema").to_str().unwrap(),
            "--event-schema",
            f01.join("events.dwschema").to_str().unwrap(),
            "--format",
            "json",
            "analyze",
            "--policy",
            f01.join("policies.dw").to_str().unwrap(),
            "--summary-mode",
            "cond",
            "--max-queries",
            "1",
        ])
        .expect("解析带 max-queries 的 analyze");
        let (code_cap, out_cap) = execute(cli_cap).await.expect("执行超预算 analyze");
        assert_eq!(code_cap, EXIT_OK, "预算封顶不得返回 EXIT_ERROR");
        let cap_json: serde_json::Value = serde_json::from_str(&out_cap).expect("合法 JSON");
        assert!(
            cap_json["warnings"]
                .as_array()
                .is_some_and(|w| !w.is_empty()),
            "预算封顶必须写入 AnalyzeReport::warnings: {out_cap}"
        );
        assert!(out_cap.contains("budget-capped-over-approx"));

        // 3. 夹具 08/invalid_negative_window：validate 映射非正窗口为 ValidationError 并返回 EXIT_FINDING。
        let f08_bad = fixtures.join("08_quota_race_and_invalid_window/invalid_negative_window");
        let cli_bad_win = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            f08_bad.join("actions.cedarschema").to_str().unwrap(),
            "--event-schema",
            f08_bad.join("events.dwschema").to_str().unwrap(),
            "--format",
            "json",
            "validate",
            "--policy",
            f08_bad.join("policies.dw").to_str().unwrap(),
        ])
        .expect("解析负窗口 validate");
        let (code_bad_win, out_bad_win) = execute(cli_bad_win).await.expect("执行负窗口 validate");
        assert_eq!(code_bad_win, EXIT_FINDING);
        let bad_json: serde_json::Value = serde_json::from_str(&out_bad_win).expect("合法 JSON");
        assert_eq!(bad_json["clean"], false);
        assert_eq!(bad_json["findings"][0]["kind"], "ValidationError");
    }

    #[tokio::test]
    async fn e2e_cli_analyze_export_ceiling_static_ceiling_and_trace() {
        let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
        let f01 = fixtures.join("01_zero_history_cold_start");
        let pid = std::process::id();
        let tmp = std::env::temp_dir();
        let ceiling_path = tmp.join(format!("grimsel_analyzer_cli_ceiling_{pid}.cedar"));
        let static_ceiling_path =
            tmp.join(format!("grimsel_analyzer_cli_static_ceiling_{pid}.cedar"));
        let trace_path = tmp.join(format!("grimsel_analyzer_cli_trace_{pid}.json"));

        let cli = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            f01.join("actions.cedarschema").to_str().unwrap(),
            "--event-schema",
            f01.join("events.dwschema").to_str().unwrap(),
            "--format",
            "json",
            "analyze",
            "--policy",
            f01.join("policies.dw").to_str().unwrap(),
            "--summary-mode",
            "all",
            "--export-ceiling",
            ceiling_path.to_str().unwrap(),
            "--export-static-ceiling",
            static_ceiling_path.to_str().unwrap(),
            "--trace",
            trace_path.to_str().unwrap(),
        ])
        .expect("解析带 ceiling/trace 的 analyze");

        let (code, _) = execute(cli).await.expect("执行带 ceiling/trace 的 analyze");
        assert_eq!(code, EXIT_OK);

        let ceiling_src = fs::read_to_string(&ceiling_path).expect("读取 ceiling 文件");
        let static_src =
            fs::read_to_string(&static_ceiling_path).expect("读取 static ceiling 文件");
        let trace_src = fs::read_to_string(&trace_path).expect("读取 trace 文件");
        let _ = fs::remove_file(&ceiling_path);
        let _ = fs::remove_file(&static_ceiling_path);
        let _ = fs::remove_file(&trace_path);

        assert!(ceiling_src.contains("permit("));
        assert!(static_src.contains("temporal guard over-approximated:"));
        let trace_val: serde_json::Value =
            serde_json::from_str(&trace_src).expect("合法 trace JSON");
        assert!(
            trace_val["envs"]
                .as_array()
                .is_some_and(|envs| !envs.is_empty())
        );

        // --single-parent 与 --focus-dim 重复参数解析校验。
        let parsed = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            "a.cedarschema",
            "analyze",
            "--policy",
            "p.dw",
            "--single-parent",
            "Demo::Org",
            "--single-parent",
            "Demo::Team",
            "--focus-dim",
            "principal",
            "--focus-dim",
            "context.input.vpc",
        ])
        .expect("解析 --single-parent 与 --focus-dim");
        let Command::Analyze(a) = parsed.command else {
            panic!("预期 Analyze 子命令");
        };
        assert_eq!(a.single_parent, vec!["Demo::Org", "Demo::Team"]);
        assert_eq!(a.focus_dim, vec!["principal", "context.input.vpc"]);
    }

    #[test]
    fn truncation_warning_distinguishes_max_dims_timeout_and_query_budget() {
        use std::collections::BTreeMap;

        use grimsel_symcc::RequestEnvSummary;

        use crate::sa::SummaryCube;

        let env = RequestEnvSummary {
            principal: "Demo::User".into(),
            action: r#"Demo::Action::"Read""#.into(),
            resource: "Demo::Doc".into(),
        };
        let budget = AccessSummaryBudget {
            max_dims: 1,
            max_queries: 10,
            ..AccessSummaryBudget::default()
        };

        let dim_sum = AccessSummaryResult {
            env: env.clone(),
            sigma_kind: SigmaKind::Cond,
            dimensions: vec!["principal.org_id".into()],
            cubes: Vec::new(),
            queries_used: 3,
            truncated: true,
            global_minimality_certified: false,
            proof_scope: None,
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: None,
        };
        let dim_msg = format_truncation_warning(&dim_sum, &budget);
        assert!(dim_msg.contains("max_dims"));
        assert!(!dim_msg.contains("max_queries"));

        let timeout_sum = AccessSummaryResult {
            cubes: vec![SummaryCube {
                static_predicates: BTreeMap::new(),
                static_cedar_exprs: BTreeMap::new(),
                temporal_predicates: BTreeMap::new(),
                status: CubeStatus::BudgetCappedOverApprox,
                semantically_minimal: false,
                witnesses: Vec::new(),
                note: Some("求解器超时，安全过近似保留: solver timeout".into()),
            }],
            queries_used: 2,
            ..dim_sum.clone()
        };
        let timeout_msg = format_truncation_warning(&timeout_sum, &budget);
        assert!(timeout_msg.contains("solver timeout"));
        assert!(!timeout_msg.contains("max_queries"));

        let budget_sum = AccessSummaryResult {
            cubes: vec![SummaryCube {
                static_predicates: BTreeMap::new(),
                static_cedar_exprs: BTreeMap::new(),
                temporal_predicates: BTreeMap::new(),
                status: CubeStatus::BudgetCappedOverApprox,
                semantically_minimal: false,
                witnesses: Vec::new(),
                note: Some("查询达到 max_queries 上限，安全过近似保留".into()),
            }],
            queries_used: 10,
            ..dim_sum
        };
        let budget_msg = format_truncation_warning(&budget_sum, &budget);
        assert!(budget_msg.contains("max_queries"));
        assert!(budget_msg.contains("budget-capped-over-approx"));
    }

    #[test]
    fn s35_truncation_warning_reports_both_max_queries_and_max_dims() {
        use std::collections::BTreeMap;

        use grimsel_symcc::RequestEnvSummary;

        use crate::sa::SummaryCube;

        let env = RequestEnvSummary {
            principal: "Demo::User".into(),
            action: r#"Demo::Action::"Read""#.into(),
            resource: "Demo::Doc".into(),
        };
        let tight_budget = AccessSummaryBudget {
            max_dims: 1,
            max_queries: 10,
            ..AccessSummaryBudget::default()
        };
        let both_sum = AccessSummaryResult {
            env,
            sigma_kind: SigmaKind::Cond,
            dimensions: vec!["principal.org_id".into()],
            cubes: vec![SummaryCube {
                static_predicates: BTreeMap::new(),
                static_cedar_exprs: BTreeMap::new(),
                temporal_predicates: BTreeMap::new(),
                status: CubeStatus::BudgetCappedOverApprox,
                semantically_minimal: false,
                witnesses: Vec::new(),
                note: Some("查询达到 max_queries 上限，安全过近似保留".into()),
            }],
            queries_used: 10,
            truncated: true,
            global_minimality_certified: false,
            proof_scope: None,
            single_parent_axioms: Vec::new(),
            required_entity_attr_has_tests: Vec::new(),
            minimality_cert: None,
        };
        let both_msg = format_truncation_warning(&both_sum, &tight_budget);
        assert!(
            both_msg.contains("max_queries"),
            "missing max_queries: {both_msg}"
        );
        assert!(
            both_msg.contains("Budget cap warning"),
            "missing budget cap prefix: {both_msg}"
        );
        assert!(
            both_msg.contains("max_dims"),
            "must not drop max_dims when both caps trigger: {both_msg}"
        );

        let wide_dim_budget = AccessSummaryBudget {
            max_dims: 4,
            ..tight_budget
        };
        let queries_only_msg = format_truncation_warning(&both_sum, &wide_dim_budget);
        assert!(queries_only_msg.contains("max_queries"));
        assert!(!queries_only_msg.contains("max_dims"));
    }

    #[test]
    fn s35_perimeter_exit_code_distinguishes_unknown_only_from_confirmed_findings() {
        use std::collections::BTreeMap;

        use grimsel_symcc::{
            ProofScope, ProviderModelTier, RequestEnvSummary, TierLevel, TraceWitness,
            WitnessStatus,
        };

        use crate::report::{PerimeterDimension, PerimeterViolation};

        let env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Exfil""#.into(),
            resource: "Demo::Doc".into(),
        };
        assert_eq!(perimeter_exit_code(None), EXIT_OK);

        let clean = PerimeterReport {
            clean: true,
            violations: Vec::new(),
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&clean)), EXIT_OK);

        let unknown_violation = PerimeterViolation {
            dimension: PerimeterDimension::Flow,
            env: env.clone(),
            check_id: None,
            message: "solver timeout".into(),
            outcome: CheckOutcome::Unknown {
                reason: "cvc5 timeout".into(),
            },
            span: None,
        };
        let unknown_only = PerimeterReport {
            clean: false,
            violations: vec![unknown_violation.clone()],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&unknown_only)), EXIT_ERROR);

        let confirmed_cex = PerimeterReport {
            clean: false,
            violations: vec![
                unknown_violation.clone(),
                PerimeterViolation {
                    dimension: PerimeterDimension::Network,
                    env: env.clone(),
                    check_id: None,
                    message: "outside CIDR".into(),
                    outcome: CheckOutcome::Counterexample {
                        witness: TraceWitness {
                            status: WitnessStatus::VerifiedReplay,
                            schedule: DeploymentSchedule::ColdStart,
                            events: Vec::new(),
                            entities: Vec::new(),
                            provider_observations: BTreeMap::new(),
                            verdicts: Vec::new(),
                        },
                    },
                    span: None,
                },
            ],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&confirmed_cex)), EXIT_FINDING);

        let scope = ProofScope::from_config(
            &AnalysisConfig::default(),
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let mixed_symbolic = PerimeterReport {
            clean: false,
            violations: vec![
                unknown_violation,
                PerimeterViolation {
                    dimension: PerimeterDimension::Flow,
                    env,
                    check_id: None,
                    message: "symbolic violation".into(),
                    outcome: CheckOutcome::SymbolicSat {
                        scope,
                        required_len: 500,
                        reason: "over replay budget".into(),
                        witness: None,
                    },
                    span: None,
                },
            ],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&mixed_symbolic)), EXIT_FINDING);
    }

    #[test]
    fn m9_exit_codes_handle_conservative_unknown_and_mixed_cex_timeout() {
        use std::collections::BTreeMap;

        use grimsel_symcc::{
            ComparisonKind, EnvComparisonOutcome, ProofScope, ProviderModelTier, RequestEnvSummary,
            TierLevel, TraceWitness, WitnessStatus,
        };

        use crate::report::{PerimeterDimension, PerimeterViolation};

        let env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Transfer""#.into(),
            resource: "Demo::Account".into(),
        };
        let conservative_unknown = CheckOutcome::Unknown {
            reason: "ProviderModelTier::UninterpretedCongruence single native Rhai replay did not reproduce candidate model"
                .into(),
        };
        let timeout_unknown = CheckOutcome::Unknown {
            reason: "cvc5 returned unknown (possible --tlimit-per timeout)".into(),
        };
        let cex = CheckOutcome::Counterexample {
            witness: TraceWitness {
                status: WitnessStatus::VerifiedReplay,
                schedule: DeploymentSchedule::ColdStart,
                events: Vec::new(),
                entities: Vec::new(),
                provider_observations: BTreeMap::new(),
                verdicts: Vec::new(),
            },
        };
        let scope = ProofScope::from_config(
            &AnalysisConfig::default(),
            ProviderModelTier::None,
            TierLevel::Tier2ExactDecidable,
        );
        let sym_sat = CheckOutcome::SymbolicSat {
            scope: scope.clone(),
            required_len: 500,
            reason: "exceeds replay budget".into(),
            witness: None,
        };
        let proved = CheckOutcome::Proved { scope };

        let conservative_only_perim = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Flow,
                env: env.clone(),
                check_id: None,
                message: "conservative unknown".into(),
                outcome: conservative_unknown.clone(),
                span: None,
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(
            perimeter_exit_code(Some(&conservative_only_perim)),
            EXIT_FINDING
        );

        let mixed_unknown_perim = PerimeterReport {
            clean: false,
            violations: vec![
                PerimeterViolation {
                    dimension: PerimeterDimension::Flow,
                    env: env.clone(),
                    check_id: None,
                    message: "timeout".into(),
                    outcome: timeout_unknown.clone(),
                    span: None,
                },
                PerimeterViolation {
                    dimension: PerimeterDimension::Network,
                    env: env.clone(),
                    check_id: None,
                    message: "conservative".into(),
                    outcome: conservative_unknown.clone(),
                    span: None,
                },
            ],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(perimeter_exit_code(Some(&mixed_unknown_perim)), EXIT_ERROR);

        let mixed_cex_and_unknown_perim = PerimeterReport {
            clean: false,
            violations: vec![
                PerimeterViolation {
                    dimension: PerimeterDimension::Flow,
                    env: env.clone(),
                    check_id: None,
                    message: "timeout".into(),
                    outcome: timeout_unknown.clone(),
                    span: None,
                },
                PerimeterViolation {
                    dimension: PerimeterDimension::Network,
                    env: env.clone(),
                    check_id: None,
                    message: "conservative".into(),
                    outcome: conservative_unknown.clone(),
                    span: None,
                },
                PerimeterViolation {
                    dimension: PerimeterDimension::Identity,
                    env: env.clone(),
                    check_id: None,
                    message: "confirmed cex".into(),
                    outcome: cex.clone(),
                    span: None,
                },
            ],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(
            perimeter_exit_code(Some(&mixed_cex_and_unknown_perim)),
            EXIT_FINDING
        );

        let cex_and_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: timeout_unknown.clone(),
                },
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: cex,
                },
            ],
        );
        assert_eq!(comparison_exit_code(&cex_and_timeout), EXIT_FINDING);

        let sym_and_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: timeout_unknown.clone(),
                },
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: sym_sat,
                },
            ],
        );
        assert_eq!(comparison_exit_code(&sym_and_timeout), EXIT_FINDING);

        let proved_and_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: proved.clone(),
                },
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: timeout_unknown.clone(),
                },
            ],
        );
        assert_eq!(comparison_exit_code(&proved_and_timeout), EXIT_ERROR);

        let conservative_and_timeout = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: conservative_unknown.clone(),
                },
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: timeout_unknown,
                },
            ],
        );
        assert_eq!(comparison_exit_code(&conservative_and_timeout), EXIT_ERROR);

        let proved_and_conservative = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![
                EnvComparisonOutcome {
                    env: env.clone(),
                    outcome: proved,
                },
                EnvComparisonOutcome {
                    env,
                    outcome: conservative_unknown,
                },
            ],
        );
        assert_eq!(comparison_exit_code(&proved_and_conservative), EXIT_FINDING);
    }

    #[tokio::test]
    async fn p0_8_p0_12_p0_2_p0_4_cli_exit_codes_and_guards() {
        use std::collections::BTreeMap;

        use grimsel_symcc::{
            ComparisonKind, EnvComparisonOutcome, ProofScope, ProviderModelTier, RequestEnvSummary,
            TierLevel,
        };

        use crate::report::{PerimeterDimension, PerimeterViolation};

        let env = RequestEnvSummary {
            principal: "Demo::Agent".into(),
            action: r#"Demo::Action::"Transfer""#.into(),
            resource: "Demo::Account".into(),
        };
        let cfg = AnalysisConfig::default();

        // 1. 有界 Tier3BoundedK：默认 EXIT_FINDING，启用 --allow-bounded-bmc 后返回 EXIT_OK。
        let bounded_scope =
            ProofScope::from_config(&cfg, ProviderModelTier::None, TierLevel::Tier3BoundedK(2));
        let bounded_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: bounded_scope.clone(),
                },
            }],
        );
        assert!(!bounded_report.passed);
        assert!(bounded_report.inconclusive);
        assert_eq!(
            comparison_exit_code_with_options(&bounded_report, false),
            EXIT_FINDING
        );
        assert_eq!(
            comparison_exit_code_with_options(&bounded_report, true),
            EXIT_OK
        );

        let bounded_perim = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Flow,
                env: env.clone(),
                check_id: None,
                message: "Inconclusive bounded proof".into(),
                outcome: CheckOutcome::Proved {
                    scope: bounded_scope,
                },
                span: None,
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(
            perimeter_exit_code_with_options(Some(&bounded_perim), false),
            EXIT_FINDING
        );
        assert_eq!(
            perimeter_exit_code_with_options(Some(&bounded_perim), true),
            EXIT_OK
        );

        // 2. 域窄化（RequestDomain）与 ContractOverApprox：即便启用 --allow-bounded-bmc 仍返回 EXIT_FINDING。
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
                    scope: narrowed_scope.clone(),
                },
            }],
        );
        assert_eq!(
            comparison_exit_code_with_options(&narrowed_report, false),
            EXIT_FINDING
        );
        assert_eq!(
            comparison_exit_code_with_options(&narrowed_report, true),
            EXIT_FINDING
        );

        let narrowed_perim = PerimeterReport {
            clean: false,
            violations: vec![PerimeterViolation {
                dimension: PerimeterDimension::Identity,
                env: env.clone(),
                check_id: None,
                message: "Inconclusive narrowed domain".into(),
                outcome: CheckOutcome::Proved {
                    scope: narrowed_scope,
                },
                span: None,
            }],
            dimension_scopes: BTreeMap::new(),
            warnings: Vec::new(),
        };
        assert_eq!(
            perimeter_exit_code_with_options(Some(&narrowed_perim), true),
            EXIT_FINDING
        );

        let contract_scope = ProofScope::from_config(
            &cfg,
            ProviderModelTier::ContractOverApprox,
            TierLevel::Tier2ExactDecidable,
        );
        let contract_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Disjoint,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Proved {
                    scope: contract_scope,
                },
            }],
        );
        assert_eq!(
            comparison_exit_code_with_options(&contract_report, false),
            EXIT_FINDING
        );
        assert_eq!(
            comparison_exit_code_with_options(&contract_report, true),
            EXIT_FINDING
        );

        // 3. 理论未决 incomplete 映射为 EXIT_FINDING；timeout / resourceout 保持 EXIT_ERROR。
        let incomplete_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env: env.clone(),
                outcome: CheckOutcome::Unknown {
                    reason: "cvc5 returned unknown (:reason-unknown incomplete)".into(),
                },
            }],
        );
        assert_eq!(comparison_exit_code(&incomplete_report), EXIT_FINDING);

        let resourceout_report = ComparisonReport::from_env_outcomes(
            ComparisonKind::Implies,
            vec![EnvComparisonOutcome {
                env,
                outcome: CheckOutcome::Unknown {
                    reason: "cvc5 返回 unknown（:reason-unknown = resourceout，可能触发 --tlimit-per 超时）".into(),
                },
            }],
        );
        assert_eq!(comparison_exit_code(&resourceout_report), EXIT_ERROR);

        // 4. 新 CLI 选项与别名解析检查。
        let parsed_eq = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            "s.cedarschema",
            "check-equivalent",
            "--new",
            "new.dw",
            "--old",
            "old.dw",
            "--update-mode",
            "live",
            "--allow-bounded-bmc",
        ])
        .expect("check-equivalent --new/--old/--allow-bounded-bmc");
        assert!(matches!(
            parsed_eq.command,
            Command::CheckEquivalent(CheckEquivalentArgs {
                allow_bounded_bmc: true,
                update_mode: UpdateModeArg::Live,
                ..
            })
        ));

        let parsed_analyze = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            "s.cedarschema",
            "analyze",
            "--policy",
            "p.dw",
            "--allow-single-parent-assumptions",
            "--allow-bounded-bmc",
        ])
        .expect("analyze new flags");
        assert!(matches!(
            parsed_analyze.command,
            Command::Analyze(AnalyzeArgs {
                allow_single_parent_assumptions: true,
                allow_bounded_bmc: true,
                ..
            })
        ));

        // 5. 拒绝 --summary-mode zero 搭配 --export-ceiling / --export-static-ceiling。
        let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
        let f01 = fixtures.join("01_zero_history_cold_start");
        let schema_str = f01
            .join("actions.cedarschema")
            .to_str()
            .unwrap()
            .to_string();
        let events_str = f01.join("events.dwschema").to_str().unwrap().to_string();
        let policy_str = f01.join("policies.dw").to_str().unwrap().to_string();
        let dummy_out = std::env::temp_dir()
            .join(format!(
                "grimsel_analyzer_zero_ceiling_{}.cedar",
                std::process::id()
            ))
            .to_str()
            .unwrap()
            .to_string();

        for flag in ["--export-ceiling", "--export-static-ceiling"] {
            let cli_zero = Cli::try_parse_from([
                "grimsel-analyzer",
                "--schema",
                &schema_str,
                "--event-schema",
                &events_str,
                "analyze",
                "--policy",
                &policy_str,
                "--summary-mode",
                "zero",
                flag,
                &dummy_out,
            ])
            .expect("parse zero ceiling");
            let err = execute(cli_zero)
                .await
                .expect_err("zero summary mode must reject ceiling export");
            assert!(
                matches!(err, Error::InvalidArgs(_)),
                "expected InvalidArgs for {flag}, got: {err:?}"
            );
        }

        // 6. check-disjoint does not expose --update-mode or --switch-at.
        let disjoint_live_parse = Cli::try_parse_from([
            "grimsel-analyzer",
            "--schema",
            &schema_str,
            "--event-schema",
            &events_str,
            "check-disjoint",
            "--policy",
            &policy_str,
            "--access",
            &policy_str,
            "--update-mode",
            "live",
        ]);
        assert!(
            disjoint_live_parse.is_err(),
            "check-disjoint must reject --update-mode at CLI parse time"
        );
    }

    #[test]
    fn grimsel_cli_defaults_to_partitioned_and_enforces_flag_conflicts() {
        // 1. --grimsel-schema defaults engine_mode to Partitioned.
        let cli_grimsel = Cli::try_parse_from([
            "grimsel-analyzer",
            "--grimsel-schema",
            "perimeter",
            "--policy",
            "policy.dw",
        ])
        .expect("parse --grimsel-schema");
        assert_eq!(
            cli_grimsel
                .build_analysis_config()
                .expect("config")
                .engine_mode,
            EngineMode::Partitioned
        );

        // 2. --bundle defaults engine_mode to Partitioned, and --engine global overrides it.
        let cli_bundle =
            Cli::try_parse_from(["grimsel-analyzer", "--bundle", "bundle.json", "validate"])
                .expect("parse --bundle");
        assert_eq!(
            cli_bundle
                .build_analysis_config()
                .expect("config")
                .engine_mode,
            EngineMode::Partitioned
        );

        let cli_override = Cli::try_parse_from([
            "grimsel-analyzer",
            "--grimsel-schema",
            "--engine",
            "global",
            "validate",
            "--policy",
            "policy.dw",
        ])
        .expect("parse --engine global");
        assert_eq!(
            cli_override
                .build_analysis_config()
                .expect("config")
                .engine_mode,
            EngineMode::Global
        );

        // 3. --perimeter and --preset are mutually exclusive on both perimeter and analyze.
        assert!(
            Cli::try_parse_from([
                "grimsel-analyzer",
                "--grimsel-schema",
                "perimeter",
                "--policy",
                "p.dw",
                "--perimeter",
                "perim.json",
                "--preset",
                "grimsel-standard",
            ])
            .is_err(),
            "perimeter must reject simultaneous --perimeter and --preset"
        );
        assert!(
            Cli::try_parse_from([
                "grimsel-analyzer",
                "--grimsel-schema",
                "analyze",
                "--policy",
                "p.dw",
                "--perimeter",
                "perim.json",
                "--preset",
                "grimsel-standard",
            ])
            .is_err(),
            "analyze must reject simultaneous --perimeter and --preset"
        );
    }

    #[tokio::test]
    async fn validate_rejects_preset_and_offline_registry_toml_catches_disabled_resources_and_bundle_drift()
     {
        let dir = std::env::temp_dir().join(format!(
            "grimsel_analyzer_cli_registry_{}",
            std::process::id()
        ));
        let _ = fs::create_dir_all(&dir);

        let policy_path = dir.join("policy.dw");
        let policy_src = r#"
@id("read_vault")
forbid (principal, action == Box::Action::"http:request", resource)
when {
    context has dbox &&
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("res:disabled-vault")
};
@id("allow_http")
permit (principal in Box::Role::"coder", action == Box::Action::"http:request", resource);
"#;
        fs::write(&policy_path, policy_src).expect("write policy");

        // 1. validate --preset grimsel-standard MUST be rejected with an actionable redirect.
        let cli_bad_preset = Cli::try_parse_from([
            "grimsel-analyzer",
            "--grimsel-schema",
            "validate",
            "--policy",
            policy_path.to_str().unwrap(),
            "--preset",
            "grimsel-standard",
        ])
        .expect("parse validate --preset");
        let err = execute(cli_bad_preset)
            .await
            .expect_err("validate --preset must be rejected");
        let err_msg = err.to_string();
        assert!(
            matches!(err, Error::InvalidArgs(_))
                && err_msg.contains("grimsel-analyzer perimeter --preset grimsel-standard")
                && err_msg.contains("grimsel-analyzer analyze --preset grimsel-standard"),
            "validate --preset error must direct users to perimeter/analyze: {err_msg}"
        );

        // 2. Offline --registry <registry.toml> loads full Grimsel registry.toml and catches enabled = false!
        let registry_toml_path = dir.join("registry.toml");
        let registry_toml = r#"
[roles]
coder = ["reviewer"]

[[agents]]
id = "coder-1"
workspace = "ws-main"
roles = ["coder"]

[[resources]]
id = "disabled-vault"
enabled = false
match = ["http://vault.internal/*"]
tags = ["res:disabled-vault"]

[[resources]]
id = "active-secrets"
enabled = true
match = ["file:/workspace/.env"]
tags = ["secret:env:prod"]
"#;
        fs::write(&registry_toml_path, registry_toml).expect("write registry.toml");

        let cli_offline_reg = Cli::try_parse_from([
            "grimsel-analyzer",
            "--grimsel-schema",
            "--format",
            "json",
            "validate",
            "--policy",
            policy_path.to_str().unwrap(),
            "--registry",
            registry_toml_path.to_str().unwrap(),
        ])
        .expect("parse validate --registry");
        let (code, stdout) = execute(cli_offline_reg)
            .await
            .expect("validate with offline registry.toml");
        assert_eq!(
            code, EXIT_FINDING,
            "disabled resource tag must fail validate: {stdout}"
        );
        let report: ValidateReport = serde_json::from_str(&stdout).expect("decode ValidateReport");
        assert!(!report.clean);
        assert!(
            report.findings.iter().any(|f| {
                f.kind == DefectKind::ValidationError && f.message.contains("res:disabled-vault")
            }),
            "disabled resource tag `res:disabled-vault` must be flagged as undeclared: {:?}",
            report.findings
        );

        // 3. Compatible --bundle (schema_version 2.1.0) attributes document_spans across validate,
        // perimeter, and analyze, and checks PolicyBindings drift with typed runtime_controls.
        let bundle_path = dir.join("bundle.json");
        let bundle_json = serde_json::json!({
            "generation": 7,
            "model_hash": "sha256:cli_bundle_test",
            "schema_version": crate::presets::GRIMSEL_SCHEMA_VERSION,
            "assembled_source": policy_src,
            "documents": [{
                "id": "10-workspace.dw",
                "name": "Workspace Policy",
                "priority": 10,
                "enabled": true,
                "bindings": {
                    "roles": ["ghost-role"],
                    "agents": ["missing-agent"]
                }
            }],
            "document_spans": [{
                "id": "10-workspace.dw",
                "name": "Workspace Policy",
                "start_line": 1,
                "end_line": 20
            }],
            "registry": {
                "roles": { "coder": ["reviewer"] },
                "agents": [{ "id": "coder-1", "roles": ["coder"], "endpoint": "coder-1.internal:8443" }],
                "resources": [
                    { "id": "disabled-vault", "enabled": false, "tags": ["res:disabled-vault"] },
                    { "id": "active-secrets", "enabled": true, "tags": ["secret:env:prod"] }
                ]
            },
            "effective_roles": {
                "coder": ["coder", "reviewer"]
            },
            "runtime_controls": { "risk_threshold": 2 }
        });
        fs::write(
            &bundle_path,
            serde_json::to_string_pretty(&bundle_json).unwrap(),
        )
        .expect("write bundle.json");

        let cli_bundle_validate = Cli::try_parse_from([
            "grimsel-analyzer",
            "--bundle",
            bundle_path.to_str().unwrap(),
            "--format",
            "json",
            "validate",
        ])
        .expect("parse validate --bundle");
        let (bundle_code, bundle_stdout) = execute(cli_bundle_validate)
            .await
            .expect("validate with compatible bundle");
        assert_eq!(bundle_code, EXIT_FINDING);
        let bundle_report: ValidateReport =
            serde_json::from_str(&bundle_stdout).expect("decode bundle ValidateReport");
        assert!(
            bundle_report.findings.iter().any(|f| {
                f.message.contains("ghost-role")
                    && f.span
                        .as_ref()
                        .is_some_and(|s| s.document_id.as_deref() == Some("10-workspace.dw"))
            }),
            "bundle PolicyBindings drift must be reported with document attribution: {:?}",
            bundle_report.findings
        );
        assert!(
            bundle_report.findings.iter().any(|f| {
                f.message.contains("res:disabled-vault")
                    && f.span
                        .as_ref()
                        .is_some_and(|s| s.document_id.as_deref() == Some("10-workspace.dw"))
            }),
            "bundle policy findings must carry document_spans attribution: {:?}",
            bundle_report.findings
        );

        // 3b. perimeter and analyze also propagate document_spans onto every PerimeterViolation.
        let cli_bundle_perim = Cli::try_parse_from([
            "grimsel-analyzer",
            "--bundle",
            bundle_path.to_str().unwrap(),
            "--format",
            "json",
            "perimeter",
            "--preset",
            "grimsel-standard",
        ])
        .expect("parse perimeter --bundle");
        let (perim_code, perim_stdout) = execute(cli_bundle_perim)
            .await
            .expect("perimeter with compatible bundle");
        assert_eq!(perim_code, EXIT_FINDING);
        let perim_report: PerimeterReport =
            serde_json::from_str(&perim_stdout).expect("decode bundle PerimeterReport");
        assert!(
            perim_report.violations.iter().any(|v| {
                v.message.contains("ghost-role")
                    && v.span.as_ref().is_some_and(|s| {
                        s.document_id.as_deref() == Some("10-workspace.dw")
                            && s.document_name.as_deref() == Some("Workspace Policy")
                            && s.document_line == Some(1)
                    })
            }),
            "perimeter PolicyBindings violation must carry document_spans attribution: {:?}",
            perim_report.violations
        );
        assert!(
            perim_report.violations.iter().any(|v| {
                v.message.contains("res:disabled-vault")
                    && v.span.as_ref().is_some_and(|s| {
                        s.document_id.as_deref() == Some("10-workspace.dw")
                            && s.document_line.is_some()
                    })
            }),
            "perimeter registry violation must carry document_spans attribution: {:?}",
            perim_report.violations
        );

        // 4. Unsupported schema_version ("0.0.1" and "2.0.0") MUST fail with an explicit
        // compatibility error across EVERY bundle CLI subcommand (validate, perimeter, analyze,
        // check-no-new-access, check-equivalent, check-disjoint).
        for bad_ver in ["0.0.1", "2.0.0"] {
            let mut bad_bundle = bundle_json.clone();
            bad_bundle["schema_version"] = serde_json::Value::String(bad_ver.to_string());
            let bad_bundle_path = dir.join(format!("bundle_bad_{bad_ver}.json"));
            fs::write(
                &bad_bundle_path,
                serde_json::to_string_pretty(&bad_bundle).unwrap(),
            )
            .expect("write bad bundle");

            let bad_b = bad_bundle_path.to_str().unwrap();
            let p_str = policy_path.to_str().unwrap();
            let command_variants: Vec<Vec<&str>> = vec![
                vec!["grimsel-analyzer", "--bundle", bad_b, "validate"],
                vec![
                    "grimsel-analyzer",
                    "--bundle",
                    bad_b,
                    "perimeter",
                    "--preset",
                    "grimsel-standard",
                ],
                vec![
                    "grimsel-analyzer",
                    "--bundle",
                    bad_b,
                    "analyze",
                    "--summary-mode",
                    "zero",
                ],
                vec![
                    "grimsel-analyzer",
                    "--bundle",
                    bad_b,
                    "check-no-new-access",
                    "--existing",
                    p_str,
                    "--new",
                    p_str,
                ],
                vec![
                    "grimsel-analyzer",
                    "--bundle",
                    bad_b,
                    "check-equivalent",
                    "--left",
                    p_str,
                    "--right",
                    p_str,
                ],
                vec![
                    "grimsel-analyzer",
                    "--bundle",
                    bad_b,
                    "check-disjoint",
                    "--policy",
                    p_str,
                    "--access",
                    p_str,
                ],
            ];
            for argv in command_variants {
                let parsed = Cli::try_parse_from(&argv).expect("command args parse");
                let err = execute(parsed)
                    .await
                    .expect_err("unsupported schema_version must be rejected with error");
                let msg = err.to_string();
                assert!(
                    msg.contains(bad_ver) && msg.contains(crate::presets::GRIMSEL_SCHEMA_VERSION),
                    "error for {:?} must report incompatible `{bad_ver}` vs `{}`: {msg}",
                    argv,
                    crate::presets::GRIMSEL_SCHEMA_VERSION
                );
            }
        }

        // 5. Invalid typed runtime_controls (e.g., risk_threshold = 0) must fail bundle load.
        let mut bad_ctrl_bundle = bundle_json.clone();
        bad_ctrl_bundle["runtime_controls"] = serde_json::json!({ "risk_threshold": 0 });
        let bad_ctrl_path = dir.join("bundle_bad_controls.json");
        fs::write(
            &bad_ctrl_path,
            serde_json::to_string_pretty(&bad_ctrl_bundle).unwrap(),
        )
        .expect("write bad controls bundle");
        let parsed_bad_ctrl = Cli::try_parse_from([
            "grimsel-analyzer",
            "--bundle",
            bad_ctrl_path.to_str().unwrap(),
            "validate",
        ])
        .expect("parse validate bad controls");
        let ctrl_err = execute(parsed_bad_ctrl)
            .await
            .expect_err("invalid runtime_controls must be rejected");
        assert!(
            ctrl_err.to_string().contains("risk_threshold"),
            "invalid runtime_controls error should mention risk_threshold: {ctrl_err}"
        );

        let _ = fs::remove_dir_all(&dir);
    }
}
