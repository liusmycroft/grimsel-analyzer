//! Runtime Filtering Value & Latency Evaluation of Grimsel Exported Cedar Ceilings.
//!
//! Evaluates 18 representative temporal authorization policies cleanly partitioned into two groups:
//! - Group A (`pure_temporal`, 6 policies): Real external policies whose core guards live almost
//!   entirely in temporal history windows, honestly demonstrating ~0% static deny filtering and
//!   measuring the small pre-check latency overhead when short-circuiting rarely fires.
//! - Group B (`static_temporal_mixed`, 12 policies): Real AWS AgentCore / Strands Box / Blog /
//!   Dogwood / multi-tier enterprise policies combining static principal/action/resource/context
//!   constraints with temporal windows, approvals, quotas, and cross-rule interactions.
//!
//! Three strictly history-equivalent runtime pipelines are compared on every policy stream:
//!   1. Pipeline 1 (`native_dogwood`): Native Dogwood `Authorizer` (`InMemoryTemporalEngine` + full eval).
//!   2. Pipeline 2 (`naive_stripped`): Polarity-aware syntactic conservative temporal/provider leaf
//!      stripper as a Cedar pre-filter + native Dogwood fallback.
//!   3. Pipeline 3 (`grimsel_ceiling`): Grimsel Analyzer SMT-verified Cedar ceiling pre-filter +
//!      native Dogwood fallback.
//!
//! History-consistency contract: When Pipeline 2 or Pipeline 3 short-circuits a decision event
//! with static `Deny`, it still runs `check_event_conformance` and records the event into the
//! exact same `InMemoryTemporalEngine` via `try_observe`, skipping only temporal leaf evaluation,
//! provider execution, and full Dogwood policy evaluation. An untimed verification pass hard-asserts
//! 100% event-by-event verdict equality, 100% observed-history equality, 100% final temporal-leaf
//! state equality, and 0 false blocks on native Allow across all three pipelines.
//!
//! Fast unit tests:
//!   `cargo test --frozen -p grimsel-analyzer --test eval_ceiling_runtime`
//! Full release benchmark (writes `docs/benchmarks/ceiling-runtime.json` or `$GRIMSEL_CEILING_RUNTIME_OUT`):
//!   `cargo test --frozen --release -p grimsel-analyzer --test eval_ceiling_runtime -- --ignored --exact eval_ceiling_runtime_full_and_export_json --nocapture`

#![allow(clippy::collapsible_if, clippy::too_many_arguments)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::sync::{Arc, Mutex};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use cedar_policy::{
    Authorizer as CedarAuthorizer, Decision as CedarDecision, PolicySet as CedarPolicySet,
    Schema as CedarSchema, ValidationMode, Validator as CedarValidator,
};
use cedar_policy_core::ast::{
    Effect as CoreEffect, Expr, ExprKind, Policy as CorePolicy, UnaryOp, Var,
};
use dogwood_language::engine::{
    InMemoryTemporalEngine, PartitionKey, TemporalBindings, TemporalEngine,
};
use dogwood_language::{
    Authorizer as DogwoodAuthorizer, Event, EventSignature, LoweredPolicySet, MirrorRule,
    PolicySchema, ProviderDeclarations, Rejection, ServiceSchema, TemporalField, Value,
};
use grimsel_analyzer::sa::{
    AccessSummaryBudget, SigmaKind, export_static_projection_ceiling_with_schema, summarize_access,
};
use grimsel_symcc::{
    AnalysisConfig, CompiledDogwoodBundle, DecisionKind, apply_decision_mode, classify_bundle,
    resolve_cvc5_path,
};
use serde_json::{Value as JsonValue, json};

const LIBRARY_DEFAULT_SOLVER_TIMEOUT_MS: u64 = 60_000;
const EVAL_API_SOLVER_TIMEOUT_MS: u64 = 12_000;
const DEFAULT_OUTPUT_REL_PATH: &str = "docs/benchmarks/ceiling-runtime.json";

const RUNTIME_WARMUP_RUNS: usize = 1;
const RUNTIME_MEASURED_RUNS: usize = 10;
const EXPORT_WARMUP_RUNS: usize = 1;
const EXPORT_FAST_MEASURED_RUNS: usize = 10;
const EXPORT_SLOW_MEASURED_RUNS: usize = 5;
const EXPORT_FAST_THRESHOLD_MS: f64 = 200.0;

// ---------------------------------------------------------------------------
// Section 0: Shared Environment Metadata, Statistics & Path Helpers
// ---------------------------------------------------------------------------

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn eval_config() -> AnalysisConfig {
    AnalysisConfig {
        solver_timeout_ms: EVAL_API_SOLVER_TIMEOUT_MS,
        ..AnalysisConfig::default()
    }
}

fn command_stdout_opt(cmd: &mut Command) -> Option<String> {
    cmd.output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn read_cpu_model() -> String {
    if let Ok(raw) = fs::read_to_string("/proc/cpuinfo") {
        for line in raw.lines() {
            if let Some(rest) = line.strip_prefix("model name") {
                if let Some((_, val)) = rest.split_once(':') {
                    let trimmed = val.trim();
                    if !trimmed.is_empty() {
                        return trimmed.to_string();
                    }
                }
            }
        }
    }
    command_stdout_opt(Command::new("uname").arg("-p")).unwrap_or_else(|| "unavailable".into())
}

fn read_memory_total_mib() -> Option<u64> {
    let raw = fs::read_to_string("/proc/meminfo").ok()?;
    for line in raw.lines() {
        if let Some(rest) = line.strip_prefix("MemTotal:") {
            let kb: u64 = rest.split_whitespace().next()?.parse().ok()?;
            return Some(kb / 1024);
        }
    }
    None
}

fn capture_environment() -> JsonValue {
    let rustc_path = Path::new(env!("CARGO")).with_file_name("rustc");
    let cvc5_resolved = resolve_cvc5_path(None).ok();
    let cvc5_version = cvc5_resolved
        .as_ref()
        .and_then(|p| command_stdout_opt(Command::new(p).arg("--version")))
        .and_then(|s| s.lines().next().map(str::to_string))
        .unwrap_or_else(|| "unavailable".into());
    let cvc5_from_env = std::env::var("CVC5")
        .ok()
        .filter(|v| !v.trim().is_empty())
        .is_some();

    let root = repo_root();
    let git_commit = command_stdout_opt(
        Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"]),
    )
    .unwrap_or_else(|| "unavailable".into());
    let git_short = command_stdout_opt(Command::new("git").current_dir(&root).args([
        "rev-parse",
        "--short",
        "HEAD",
    ]))
    .unwrap_or_else(|| "unavailable".into());

    let (git_dirty, git_status_available) = match Command::new("git")
        .current_dir(&root)
        .args(["status", "--porcelain"])
        .output()
    {
        Ok(out) if out.status.success() => (Some(!out.stdout.is_empty()), true),
        _ => (None, false),
    };

    let cpu_cores = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(0);
    let budget = AccessSummaryBudget::default();

    json!({
        "git_commit": git_commit,
        "git_short_commit": git_short,
        "git_dirty": git_dirty,
        "git_status_available": git_status_available,
        "timestamp_utc": command_stdout_opt(Command::new("date").arg("-u").arg("+%Y-%m-%dT%H:%M:%SZ"))
            .unwrap_or_else(|| "unavailable".into()),
        "timestamp_unix_secs": SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_secs(),
        "rustc_version": command_stdout_opt(Command::new(rustc_path).arg("--version"))
            .unwrap_or_else(|| "unavailable".into()),
        "cargo_version": command_stdout_opt(Command::new(env!("CARGO")).arg("--version"))
            .unwrap_or_else(|| "unavailable".into()),
        "cvc5_version": cvc5_version,
        "cvc5_env_override_active": cvc5_from_env,
        "library_default_solver_timeout_ms": LIBRARY_DEFAULT_SOLVER_TIMEOUT_MS,
        "eval_api_solver_timeout_ms": EVAL_API_SOLVER_TIMEOUT_MS,
        "profile": if cfg!(debug_assertions) { "debug" } else { "release" },
        "sa_budget": {
            "max_dims": budget.max_dims,
            "max_queries": budget.max_queries,
            "enable_core_guided_refine": budget.enable_core_guided_refine,
            "enable_zero_query_may_projection": budget.enable_zero_query_may_projection,
        },
        "sampling_protocol": {
            "runtime_warmup_runs": RUNTIME_WARMUP_RUNS,
            "runtime_measured_runs": RUNTIME_MEASURED_RUNS,
            "export_warmup_runs": EXPORT_WARMUP_RUNS,
            "export_fast_measured_runs": EXPORT_FAST_MEASURED_RUNS,
            "export_slow_measured_runs": EXPORT_SLOW_MEASURED_RUNS,
            "export_fast_threshold_ms": EXPORT_FAST_THRESHOLD_MS,
        },
        "host_info": {
            "os": std::env::consts::OS,
            "arch": std::env::consts::ARCH,
            "kernel": command_stdout_opt(Command::new("uname").arg("-sr"))
                .unwrap_or_else(|| "unavailable".into()),
            "cpu_cores": cpu_cores,
            "cpu_model": read_cpu_model(),
            "memory_total_mib": read_memory_total_mib(),
        },
    })
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

fn round4(v: f64) -> f64 {
    (v * 10_000.0).round() / 10_000.0
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    assert!(
        !sorted.is_empty(),
        "percentile_sorted requires non-empty slice"
    );
    if sorted.len() == 1 {
        return sorted[0];
    }
    let idx = p.clamp(0.0, 1.0) * (sorted.len() - 1) as f64;
    let lo = idx.floor() as usize;
    let hi = idx.ceil() as usize;
    let frac = idx - lo as f64;
    sorted[lo] * (1.0 - frac) + sorted[hi] * frac
}

fn rate_opt(num: usize, den: usize) -> Option<f64> {
    if den == 0 {
        None
    } else {
        Some(round4(num as f64 / den as f64))
    }
}

#[derive(Debug, Clone)]
struct TimingStats {
    samples: Vec<f64>,
    median: f64,
    p95: f64,
    iqr: f64,
    min: f64,
    max: f64,
    mean: f64,
}

impl TimingStats {
    fn from_samples(samples: Vec<f64>) -> Self {
        assert!(!samples.is_empty(), "TimingStats requires >= 1 sample");
        let mut s = samples.clone();
        s.sort_by(f64::total_cmp);
        let median = percentile_sorted(&s, 0.50);
        let p95 = percentile_sorted(&s, 0.95);
        let q1 = percentile_sorted(&s, 0.25);
        let q3 = percentile_sorted(&s, 0.75);
        let mean = s.iter().sum::<f64>() / s.len() as f64;
        Self {
            samples,
            median,
            p95,
            iqr: (q3 - q1).max(0.0),
            min: s[0],
            max: s[s.len() - 1],
            mean,
        }
    }

    fn to_ms_json(&self) -> JsonValue {
        json!({
            "num_samples": self.samples.len(),
            "median_ms": round3(self.median),
            "iqr_ms": round3(self.iqr),
            "p95_ms": round3(self.p95),
            "min_ms": round3(self.min),
            "max_ms": round3(self.max),
            "mean_ms": round3(self.mean),
            "samples_ms": self.samples.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
        })
    }
}

fn compile_dogwood(
    schema_src: &str,
    event_schema_src: Option<&str>,
    providers_json: Option<&str>,
    policy_src: &str,
    cfg: &AnalysisConfig,
) -> grimsel_symcc::Result<CompiledDogwoodBundle> {
    let policy_schema = PolicySchema::from_cedarschema_str(schema_src)?;
    let service_schema = match (event_schema_src, providers_json) {
        (None, None) => ServiceSchema::defaults(),
        (ev, prov) => {
            let mut b = ServiceSchema::builder();
            if let Some(ev_s) = ev {
                b = b.event_schema_str(ev_s);
            }
            if let Some(p_s) = prov {
                let decls = ProviderDeclarations::from_json(p_s)
                    .map_err(|e| grimsel_symcc::Error::DogwoodFrontend(e.to_string()))?;
                b = b.providers(decls);
            }
            b.build()?
        }
    };
    CompiledDogwoodBundle::from_source(policy_src, &service_schema, &policy_schema, cfg)
}

fn validate_cedar_ceiling_strict(
    schema_src: &str,
    ceiling_src: &str,
) -> std::result::Result<(), String> {
    let (schema, _) = CedarSchema::from_cedarschema_str(schema_src)
        .map_err(|e| format!("schema parse failed: {e}"))?;
    let pset =
        CedarPolicySet::from_str(ceiling_src).map_err(|e| format!("ceiling parse failed: {e}"))?;
    let res = CedarValidator::new(schema).validate(&pset, ValidationMode::Strict);
    if res.validation_passed() {
        Ok(())
    } else {
        let errs: Vec<String> = res.validation_errors().map(ToString::to_string).collect();
        Err(format!(
            "strict Cedar validation failed: {}",
            errs.join("; ")
        ))
    }
}

// ---------------------------------------------------------------------------
// Section 1: Polarity-Aware Naive Stripped-Static Cedar Pre-Filter
// ---------------------------------------------------------------------------

fn expr_contains_hoisted_leaf(expr: &Expr, temporal_leaf_names: &BTreeSet<String>) -> bool {
    match expr.expr_kind() {
        ExprKind::GetAttr { expr: base, attr } | ExprKind::HasAttr { expr: base, attr } => {
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && (temporal_leaf_names.contains(attr.as_str()) || attr.as_str() == "providers")
            {
                return true;
            }
            expr_contains_hoisted_leaf(base, temporal_leaf_names)
        }
        ExprKind::ExtHasAttr { expr: base, attrs } => {
            if matches!(base.expr_kind(), ExprKind::Var(Var::Context))
                && (temporal_leaf_names.contains(attrs.head.as_str())
                    || attrs.head.as_str() == "providers")
            {
                return true;
            }
            expr_contains_hoisted_leaf(base, temporal_leaf_names)
        }
        ExprKind::Lit(_) | ExprKind::Var(_) | ExprKind::Slot(_) | ExprKind::Unknown(_) => false,
        ExprKind::And { left, right } | ExprKind::Or { left, right } => {
            expr_contains_hoisted_leaf(left, temporal_leaf_names)
                || expr_contains_hoisted_leaf(right, temporal_leaf_names)
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            expr_contains_hoisted_leaf(test_expr, temporal_leaf_names)
                || expr_contains_hoisted_leaf(then_expr, temporal_leaf_names)
                || expr_contains_hoisted_leaf(else_expr, temporal_leaf_names)
        }
        ExprKind::UnaryApp { arg, .. }
        | ExprKind::Is { expr: arg, .. }
        | ExprKind::Like { expr: arg, .. } => expr_contains_hoisted_leaf(arg, temporal_leaf_names),
        ExprKind::BinaryApp { arg1, arg2, .. } => {
            expr_contains_hoisted_leaf(arg1, temporal_leaf_names)
                || expr_contains_hoisted_leaf(arg2, temporal_leaf_names)
        }
        ExprKind::ExtensionFunctionApp { args, .. } => args
            .iter()
            .any(|a| expr_contains_hoisted_leaf(a, temporal_leaf_names)),
        ExprKind::Set(elems) => elems
            .iter()
            .any(|e| expr_contains_hoisted_leaf(e, temporal_leaf_names)),
        ExprKind::Record(fields) => fields
            .values()
            .any(|v| expr_contains_hoisted_leaf(v, temporal_leaf_names)),
    }
}

/// Conservatively rewrites a lowered Cedar boolean condition to eliminate every hoisted
/// temporal leaf (`context.<id>`) and external provider leaf (`context.providers.*`).
///
/// Soundness invariant:
/// - When `want_overapprox == true` (positive position in `permit`, negative in `forbid`),
///   replaces every hoisted subexpression so the rewritten formula holds whenever the original
///   could hold for some temporal/provider valuation (`orig => rewritten`).
/// - When `want_overapprox == false` (positive position in `forbid`, negative in `permit`),
///   replaces every hoisted subexpression so the rewritten formula holds only when the original
///   holds for every temporal/provider valuation (`rewritten => orig`).
///
/// Therefore `NativeAllow => NaiveStrippedAllow` holds identically for every request and history.
fn strip_hoisted_bool_expr(
    expr: &Expr,
    want_overapprox: bool,
    temporal_leaf_names: &BTreeSet<String>,
) -> String {
    if !expr_contains_hoisted_leaf(expr, temporal_leaf_names) {
        return format!("({expr})");
    }
    match expr.expr_kind() {
        ExprKind::And { left, right } => {
            let l = strip_hoisted_bool_expr(left, want_overapprox, temporal_leaf_names);
            let r = strip_hoisted_bool_expr(right, want_overapprox, temporal_leaf_names);
            if l == "false" || r == "false" {
                "false".to_string()
            } else if l == "true" {
                r
            } else if r == "true" {
                l
            } else {
                format!("({l} && {r})")
            }
        }
        ExprKind::Or { left, right } => {
            let l = strip_hoisted_bool_expr(left, want_overapprox, temporal_leaf_names);
            let r = strip_hoisted_bool_expr(right, want_overapprox, temporal_leaf_names);
            if l == "true" || r == "true" {
                "true".to_string()
            } else if l == "false" {
                r
            } else if r == "false" {
                l
            } else {
                format!("({l} || {r})")
            }
        }
        ExprKind::UnaryApp {
            op: UnaryOp::Not,
            arg,
        } => {
            let inner = strip_hoisted_bool_expr(arg, !want_overapprox, temporal_leaf_names);
            if inner == "true" {
                "false".to_string()
            } else if inner == "false" {
                "true".to_string()
            } else {
                format!("(!({inner}))")
            }
        }
        ExprKind::If {
            test_expr,
            then_expr,
            else_expr,
        } => {
            let t = strip_hoisted_bool_expr(then_expr, want_overapprox, temporal_leaf_names);
            let e = strip_hoisted_bool_expr(else_expr, want_overapprox, temporal_leaf_names);
            if !expr_contains_hoisted_leaf(test_expr, temporal_leaf_names) {
                format!("(if ({test_expr}) then ({t}) else ({e}))")
            } else if want_overapprox {
                if t == "true" || e == "true" {
                    "true".to_string()
                } else if t == "false" {
                    e
                } else if e == "false" {
                    t
                } else {
                    format!("({t} || {e})")
                }
            } else if t == "false" || e == "false" {
                "false".to_string()
            } else if t == "true" {
                e
            } else if e == "true" {
                t
            } else {
                format!("({t} && {e})")
            }
        }
        _ => {
            if want_overapprox {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
    }
}

fn build_naive_stripped_static_policy_set(lowered: &LoweredPolicySet) -> (String, CedarPolicySet) {
    let temporal_leaf_names: BTreeSet<String> =
        lowered.temporal_fields().map(|f| f.id.clone()).collect();
    let mut rules_out: Vec<String> = Vec::new();
    for policy in lowered.as_cedar().policies() {
        let core: &CorePolicy = policy.as_ref();
        let (eff_kw, want_overapprox) = match core.effect() {
            CoreEffect::Permit => ("permit", true),
            CoreEffect::Forbid => ("forbid", false),
        };
        let p_scope = core.principal_constraint().to_string();
        let a_scope = core.action_constraint().to_string();
        let r_scope = core.resource_constraint().to_string();
        let cond_str = match core.non_scope_constraints() {
            None => "true".to_string(),
            Some(expr) => strip_hoisted_bool_expr(expr, want_overapprox, &temporal_leaf_names),
        };
        if cond_str == "false" {
            // A permit/forbid with statically false condition never matches; omit it cleanly.
            continue;
        }
        let rule_src = if cond_str == "true" {
            format!("{eff_kw} (\n    {p_scope},\n    {a_scope},\n    {r_scope}\n);")
        } else {
            format!(
                "{eff_kw} (\n    {p_scope},\n    {a_scope},\n    {r_scope}\n)\nwhen {{ {cond_str} }};"
            )
        };
        rules_out.push(rule_src);
    }
    let full_src = rules_out.join("\n\n");
    let pset = CedarPolicySet::from_str(&full_src).unwrap_or_else(|e| {
        panic!("naive stripped static PolicySet must parse cleanly: {e}\n{full_src}")
    });
    (full_src, pset)
}

// ---------------------------------------------------------------------------
// Section 2: History-Consistent TemporalEngine Wrappers & Three Pipelines
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
struct ObservedEventKey {
    timestamp: i64,
    namespace: Vec<String>,
    action: String,
    kind: String,
    principal: Option<String>,
    resource: Option<String>,
}

impl ObservedEventKey {
    fn from_event(ev: &Event) -> Self {
        Self {
            timestamp: ev.timestamp(),
            namespace: ev.namespace().to_vec(),
            action: ev.action().to_string(),
            kind: ev.kind().to_string(),
            principal: ev.principal_uid(),
            resource: ev.resource_uid(),
        }
    }
}

#[derive(Debug)]
struct SharedTemporalState {
    inner: InMemoryTemporalEngine,
}

impl SharedTemporalState {
    fn new() -> Self {
        Self {
            inner: InMemoryTemporalEngine::new(),
        }
    }
}

/// Lightweight `TemporalEngine` wrapper used during timed benchmark runs of Pipeline 2 & 3 so
/// that static-deny short-circuits update the exact same `InMemoryTemporalEngine` history state
/// via `try_observe` without invoking `evaluate()`.
struct SharedTemporalEngine {
    state: Arc<Mutex<SharedTemporalState>>,
}

impl SharedTemporalEngine {
    fn new(state: Arc<Mutex<SharedTemporalState>>) -> Self {
        Self { state }
    }
}

impl TemporalEngine for SharedTemporalEngine {
    fn prepare(
        &mut self,
        leaves: &[TemporalField],
        schema: &dogwood_language::cedar::Schema,
        events: &[EventSignature],
    ) -> std::result::Result<(), dogwood_language::Error> {
        self.state
            .lock()
            .unwrap()
            .inner
            .prepare(leaves, schema, events)
    }

    fn observe(&mut self, event: &Event) {
        self.state.lock().unwrap().inner.observe(event);
    }

    fn try_observe(&mut self, event: &Event) -> std::result::Result<(), Rejection> {
        self.state.lock().unwrap().inner.try_observe(event)
    }

    fn set_generation(&mut self, generation: u64) {
        self.state.lock().unwrap().inner.set_generation(generation);
    }

    fn evaluate(&mut self) -> std::result::Result<TemporalBindings, String> {
        self.state.lock().unwrap().inner.evaluate()
    }

    fn supports_partitioning(&self) -> bool {
        self.state.lock().unwrap().inner.supports_partitioning()
    }

    fn set_partition_keys(&mut self, keys: &[PartitionKey]) {
        self.state.lock().unwrap().inner.set_partition_keys(keys);
    }

    fn set_authored_leaves(&mut self, authored: &[TemporalField]) {
        self.state
            .lock()
            .unwrap()
            .inner
            .set_authored_leaves(authored);
    }

    fn supports_policy_update(&self) -> bool {
        self.state.lock().unwrap().inner.supports_policy_update()
    }
}

/// Recording state used exclusively during the untimed verification pass to audit 100% history
/// ingestion identity, final temporal leaf bindings, and exact `evaluate()` call counts.
#[derive(Debug)]
struct RecordingTemporalState {
    inner: InMemoryTemporalEngine,
    observed_log: Vec<ObservedEventKey>,
    eval_calls: usize,
}

impl RecordingTemporalState {
    fn new() -> Self {
        Self {
            inner: InMemoryTemporalEngine::new(),
            observed_log: Vec::new(),
            eval_calls: 0,
        }
    }

    fn try_observe_recorded(&mut self, event: &Event) -> std::result::Result<(), Rejection> {
        self.inner.try_observe(event)?;
        self.observed_log.push(ObservedEventKey::from_event(event));
        Ok(())
    }
}

struct RecordingTemporalEngine {
    state: Arc<Mutex<RecordingTemporalState>>,
}

impl RecordingTemporalEngine {
    fn new(state: Arc<Mutex<RecordingTemporalState>>) -> Self {
        Self { state }
    }
}

impl TemporalEngine for RecordingTemporalEngine {
    fn prepare(
        &mut self,
        leaves: &[TemporalField],
        schema: &dogwood_language::cedar::Schema,
        events: &[EventSignature],
    ) -> std::result::Result<(), dogwood_language::Error> {
        self.state
            .lock()
            .unwrap()
            .inner
            .prepare(leaves, schema, events)
    }

    fn observe(&mut self, event: &Event) {
        let mut guard = self.state.lock().unwrap();
        guard.inner.observe(event);
        guard.observed_log.push(ObservedEventKey::from_event(event));
    }

    fn try_observe(&mut self, event: &Event) -> std::result::Result<(), Rejection> {
        self.state.lock().unwrap().try_observe_recorded(event)
    }

    fn set_generation(&mut self, generation: u64) {
        self.state.lock().unwrap().inner.set_generation(generation);
    }

    fn evaluate(&mut self) -> std::result::Result<TemporalBindings, String> {
        let mut guard = self.state.lock().unwrap();
        guard.eval_calls += 1;
        guard.inner.evaluate()
    }

    fn supports_partitioning(&self) -> bool {
        self.state.lock().unwrap().inner.supports_partitioning()
    }

    fn set_partition_keys(&mut self, keys: &[PartitionKey]) {
        self.state.lock().unwrap().inner.set_partition_keys(keys);
    }

    fn set_authored_leaves(&mut self, authored: &[TemporalField]) {
        self.state
            .lock()
            .unwrap()
            .inner
            .set_authored_leaves(authored);
    }

    fn supports_policy_update(&self) -> bool {
        self.state.lock().unwrap().inner.supports_policy_update()
    }
}

#[derive(Debug, Clone)]
struct VerificationOutcome {
    decisions: Vec<DecisionKind>,
    static_filtered_count: usize,
    observed_log: Vec<ObservedEventKey>,
    final_temporal_bindings: TemporalBindings,
    temporal_eval_calls: usize,
    submit_errors: usize,
    cedar_runtime_errors: usize,
}

fn run_verified_pipeline(
    lowered: &LoweredPolicySet,
    events: &[Event],
    static_filter: Option<&CedarPolicySet>,
    cfg: &AnalysisConfig,
) -> VerificationOutcome {
    let mirror = cfg.mirror.as_mirror_rule();
    let rec = Arc::new(Mutex::new(RecordingTemporalState::new()));
    let mut auth = DogwoodAuthorizer::builder(lowered.clone())
        .mirror_rule(mirror)
        .temporal_engine(RecordingTemporalEngine::new(Arc::clone(&rec)))
        .build()
        .expect("build DogwoodAuthorizer for verification");
    let cedar_auth = CedarAuthorizer::new();

    let mut decisions = Vec::new();
    let mut static_filtered_count = 0usize;
    let mut submit_errors = 0usize;
    let mut cedar_runtime_errors = 0usize;

    for ev in events {
        if !lowered.is_decision_kind(ev.kind()) {
            match auth.submit(ev) {
                Ok(None) => {}
                Ok(Some(_)) => panic!("non-decision event unexpectedly produced response"),
                Err(_) => submit_errors += 1,
            }
            continue;
        }

        if let Some(filter_pset) = static_filter {
            if let Ok((req, entities)) = lowered.decision_request(ev) {
                if cedar_auth
                    .is_authorized(&req, filter_pset, &entities)
                    .decision()
                    == CedarDecision::Deny
                {
                    // Static pre-filter short-circuit: preserve exact Dogwood history contract!
                    if lowered.check_event_conformance(ev, mirror).is_ok() {
                        if rec.lock().unwrap().try_observe_recorded(ev).is_err() {
                            submit_errors += 1;
                        }
                    }
                    static_filtered_count += 1;
                    decisions.push(DecisionKind::Deny);
                    continue;
                }
            }
        }

        match auth.submit(ev) {
            Ok(Some(resp)) => {
                let (dec, errs) = apply_decision_mode(&resp, cfg.decision_mode);
                if !errs.is_empty() {
                    cedar_runtime_errors += 1;
                }
                decisions.push(dec);
            }
            Ok(None) => panic!("decision event returned Ok(None)"),
            Err(_) => {
                submit_errors += 1;
                decisions.push(DecisionKind::Deny);
            }
        }
    }

    let final_temporal_bindings = rec
        .lock()
        .unwrap()
        .inner
        .evaluate()
        .expect("final temporal state evaluate");
    let guard = rec.lock().unwrap();
    VerificationOutcome {
        decisions,
        static_filtered_count,
        observed_log: guard.observed_log.clone(),
        final_temporal_bindings,
        temporal_eval_calls: guard.eval_calls,
        submit_errors,
        cedar_runtime_errors,
    }
}

#[derive(Debug, Clone)]
struct PipelineBenchStats {
    median_us: f64,
    p95_us: f64,
    mean_us: f64,
    iqr_us: f64,
    throughput_req_per_sec: f64,
    stream_decision_samples_ms: Vec<f64>,
    stream_decision_median_ms: f64,
    stream_decision_iqr_ms: f64,
    stream_total_samples_ms: Vec<f64>,
    all_decision_latencies_us: Vec<f64>,
}

impl PipelineBenchStats {
    fn to_json(&self) -> JsonValue {
        json!({
            "median_us": round3(self.median_us),
            "p95_us": round3(self.p95_us),
            "mean_us": round3(self.mean_us),
            "iqr_us": round3(self.iqr_us),
            "throughput_req_per_sec": round3(self.throughput_req_per_sec),
            "stream_decision_median_ms": round3(self.stream_decision_median_ms),
            "stream_decision_iqr_ms": round3(self.stream_decision_iqr_ms),
            "stream_decision_samples_ms": self.stream_decision_samples_ms.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
            "stream_total_samples_ms": self.stream_total_samples_ms.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
        })
    }
}

/// Runs a single timed replay of `events` for either Native Dogwood (`static_filter == None`,
/// using bare `InMemoryTemporalEngine` with zero wrapper overhead!) or a static pre-filter
/// pipeline (`static_filter == Some(pset)`).
fn run_single_timed_pass(
    lowered: &LoweredPolicySet,
    events: &[Event],
    static_filter: Option<&CedarPolicySet>,
    mirror: MirrorRule,
    decision_mode: grimsel_symcc::DecisionMode,
    record_latencies: bool,
    latencies_out: &mut Vec<f64>,
) -> (f64, f64, usize) {
    let cedar_auth = CedarAuthorizer::new();
    let mut allow_sink = 0usize;

    match static_filter {
        None => {
            // Pure native DogwoodAuthorizer with zero extra wrapper/lock overhead.
            let mut auth = DogwoodAuthorizer::builder(lowered.clone())
                .mirror_rule(mirror)
                .build()
                .expect("build native DogwoodAuthorizer");
            let total_t0 = Instant::now();
            let mut decision_elapsed_secs = 0.0f64;
            for ev in events {
                if !lowered.is_decision_kind(ev.kind()) {
                    let _ = auth.submit(ev);
                    continue;
                }
                let t0 = Instant::now();
                if let Ok(Some(resp)) = auth.submit(ev) {
                    if apply_decision_mode(&resp, decision_mode).0 == DecisionKind::Allow {
                        allow_sink += 1;
                    }
                }
                let dt = t0.elapsed();
                decision_elapsed_secs += dt.as_secs_f64();
                if record_latencies {
                    latencies_out.push(dt.as_secs_f64() * 1_000_000.0);
                }
            }
            let total_ms = total_t0.elapsed().as_secs_f64() * 1000.0;
            (decision_elapsed_secs * 1000.0, total_ms, allow_sink)
        }
        Some(filter_pset) => {
            let shared = Arc::new(Mutex::new(SharedTemporalState::new()));
            let mut auth = DogwoodAuthorizer::builder(lowered.clone())
                .mirror_rule(mirror)
                .temporal_engine(SharedTemporalEngine::new(Arc::clone(&shared)))
                .build()
                .expect("build pre-filtered DogwoodAuthorizer");
            let total_t0 = Instant::now();
            let mut decision_elapsed_secs = 0.0f64;
            for ev in events {
                if !lowered.is_decision_kind(ev.kind()) {
                    let _ = auth.submit(ev);
                    continue;
                }
                let t0 = Instant::now();
                let short_circuited = if let Ok((req, entities)) = lowered.decision_request(ev) {
                    if cedar_auth
                        .is_authorized(&req, filter_pset, &entities)
                        .decision()
                        == CedarDecision::Deny
                    {
                        if lowered.check_event_conformance(ev, mirror).is_ok() {
                            let _ = shared.lock().unwrap().inner.try_observe(ev);
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    false
                };
                if !short_circuited {
                    if let Ok(Some(resp)) = auth.submit(ev) {
                        if apply_decision_mode(&resp, decision_mode).0 == DecisionKind::Allow {
                            allow_sink += 1;
                        }
                    }
                }
                let dt = t0.elapsed();
                decision_elapsed_secs += dt.as_secs_f64();
                if record_latencies {
                    latencies_out.push(dt.as_secs_f64() * 1_000_000.0);
                }
            }
            let total_ms = total_t0.elapsed().as_secs_f64() * 1000.0;
            (decision_elapsed_secs * 1000.0, total_ms, allow_sink)
        }
    }
}

fn benchmark_three_pipelines(
    lowered: &LoweredPolicySet,
    events: &[Event],
    decision_events_count: usize,
    expected_allows: usize,
    naive_pset: &CedarPolicySet,
    ceiling_pset: &CedarPolicySet,
    cfg: &AnalysisConfig,
    warmup_runs: usize,
    measured_runs: usize,
) -> (PipelineBenchStats, PipelineBenchStats, PipelineBenchStats) {
    let mirror = cfg.mirror.as_mirror_rule();
    let mut dummy = Vec::new();
    for _ in 0..warmup_runs {
        for filter in [None, Some(naive_pset), Some(ceiling_pset)] {
            let (_, _, allows) = run_single_timed_pass(
                lowered,
                events,
                filter,
                mirror,
                cfg.decision_mode,
                false,
                &mut dummy,
            );
            assert_eq!(allows, expected_allows, "warmup allow count mismatch");
        }
    }

    let mut lat1 = Vec::with_capacity(measured_runs * decision_events_count);
    let mut lat2 = Vec::with_capacity(measured_runs * decision_events_count);
    let mut lat3 = Vec::with_capacity(measured_runs * decision_events_count);
    let mut dec1 = Vec::with_capacity(measured_runs);
    let mut dec2 = Vec::with_capacity(measured_runs);
    let mut dec3 = Vec::with_capacity(measured_runs);
    let mut tot1 = Vec::with_capacity(measured_runs);
    let mut tot2 = Vec::with_capacity(measured_runs);
    let mut tot3 = Vec::with_capacity(measured_runs);

    // Interleaved round-robin execution eliminates thermal/CPU-frequency drift bias across P1/P2/P3.
    for _ in 0..measured_runs {
        let (d1, t1, a1) = run_single_timed_pass(
            lowered,
            events,
            None,
            mirror,
            cfg.decision_mode,
            true,
            &mut lat1,
        );
        assert_eq!(a1, expected_allows, "P1 allow count mismatch");
        dec1.push(d1);
        tot1.push(t1);

        let (d2, t2, a2) = run_single_timed_pass(
            lowered,
            events,
            Some(naive_pset),
            mirror,
            cfg.decision_mode,
            true,
            &mut lat2,
        );
        assert_eq!(a2, expected_allows, "P2 allow count mismatch");
        dec2.push(d2);
        tot2.push(t2);

        let (d3, t3, a3) = run_single_timed_pass(
            lowered,
            events,
            Some(ceiling_pset),
            mirror,
            cfg.decision_mode,
            true,
            &mut lat3,
        );
        assert_eq!(a3, expected_allows, "P3 allow count mismatch");
        dec3.push(d3);
        tot3.push(t3);
    }

    let build = |lat: Vec<f64>, dec: Vec<f64>, tot: Vec<f64>| {
        let lat_stats = TimingStats::from_samples(lat.clone());
        let stream_stats = TimingStats::from_samples(dec.clone());
        let throughput_req_per_sec = if stream_stats.median > 0.0 {
            (decision_events_count as f64) / (stream_stats.median / 1000.0)
        } else {
            0.0
        };
        PipelineBenchStats {
            median_us: lat_stats.median,
            p95_us: lat_stats.p95,
            mean_us: lat_stats.mean,
            iqr_us: lat_stats.iqr,
            throughput_req_per_sec,
            stream_decision_samples_ms: dec,
            stream_decision_median_ms: stream_stats.median,
            stream_decision_iqr_ms: stream_stats.iqr,
            stream_total_samples_ms: tot,
            all_decision_latencies_us: lat,
        }
    };

    (
        build(lat1, dec1, tot1),
        build(lat2, dec2, tot2),
        build(lat3, dec3, tot3),
    )
}

// ---------------------------------------------------------------------------
// Section 3: Deterministic Event & Realistic Traffic Stream Generators
// ---------------------------------------------------------------------------

fn val_obj(pairs: impl IntoIterator<Item = (&'static str, Value)>) -> Value {
    let mut m = BTreeMap::new();
    for (k, v) in pairs {
        m.insert(k.to_string(), v);
    }
    Value::Object(m)
}

fn val_ent(ty: &str, id: &str) -> Value {
    Value::Entity {
        ty: ty.to_string(),
        id: id.to_string(),
    }
}

/// AgentCore event builder (`agentcore_events.dwschema`: `eventPrincipal`, `eventResource`, `requestId`, `sessionId`).
fn ac_event(
    ts: i64,
    action: &str,
    kind: &str,
    user: &str,
    gateway: &str,
    input: Value,
    output: Option<Value>,
    seq: usize,
) -> Event {
    let mut b = Event::builder_for(&["AgentCore", "Action"], action, kind)
        .timestamp(ts)
        .principal_for("AgentCore::OAuthUser", user)
        .resource_for("AgentCore::Gateway", gateway)
        .logged_field("input", input.clone())
        .logged_field("eventPrincipal", val_ent("AgentCore::OAuthUser", user))
        .logged_field("eventResource", val_ent("AgentCore::Gateway", gateway))
        .logged_field("requestId", Value::String(format!("req-{seq}")))
        .logged_field("sessionId", Value::String(format!("sess-{}", seq / 40)));
    if kind == "request" {
        b = b.request_context_field("input", input);
    }
    if let Some(out) = output {
        b = b.logged_field("output", out);
    }
    b.build()
}

/// Default pinned Dogwood event builder (`callerPrincipal`, `callerResource`, `requestId`, `sessionId`).
fn pinned_event(
    ns: &[&str],
    action: &str,
    kind: &str,
    ts: i64,
    p_ty: &str,
    p_id: &str,
    r_ty: &str,
    r_id: &str,
    input: Option<Value>,
    output: Option<Value>,
    seq: usize,
) -> Event {
    let mut b = Event::builder_for(ns, action, kind)
        .timestamp(ts)
        .principal_for(p_ty, p_id)
        .resource_for(r_ty, r_id)
        .logged_field("callerPrincipal", val_ent(p_ty, p_id))
        .logged_field("callerResource", val_ent(r_ty, r_id))
        .logged_field("requestId", Value::String(format!("req-{seq}")))
        .logged_field("sessionId", Value::String(format!("sess-{}", seq / 40)));
    if let Some(inp) = input {
        b = b.logged_field("input", inp.clone());
        if kind == "request" {
            b = b.request_context_field("input", inp);
        }
    }
    if let Some(out) = output {
        b = b.logged_field("output", out);
    }
    b.build()
}

/// Strands Box event builder (`strands_box_events.dwschema`: `callerPrincipal`, `callerResource`, `requestId`).
fn box_event(
    ns: &[&str],
    action: &str,
    kind: &str,
    ts: i64,
    agent_id: &str,
    input: Value,
    output: Option<Value>,
    seq: usize,
) -> Event {
    let mut b = Event::builder_for(ns, action, kind)
        .timestamp(ts)
        .principal_for("Box::Agent", agent_id)
        .resource_for("Box::Resource", "unused")
        .logged_field("input", input.clone())
        .logged_field("callerPrincipal", val_ent("Box::Agent", agent_id))
        .logged_field("callerResource", val_ent("Box::Resource", "unused"))
        .logged_field("requestId", Value::String(format!("box-{seq}")));
    if kind == "request" {
        b = b.request_context_field("input", input);
    }
    if let Some(out) = output {
        b = b.logged_field("output", out);
    }
    b.build()
}

// --- Group A: 6 Pure-Temporal Stream Generators ---

fn stream_ac_banking_04(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions);
    let mut ts = 1_000i64;
    for i in 0..n_decisions {
        // Bursts of 9 transfers within 5m (first 5 allowed, next 4 denied by count > 5), then advance 400s.
        let pos = i % 9;
        if i > 0 && pos == 0 {
            ts += 400;
        } else {
            ts += 10;
        }
        let inp = val_obj([
            ("from_account", Value::String("acct-main".into())),
            ("to_account", Value::String(format!("acct-{}", i % 4))),
            ("amount", Value::Int(500 + (i as i64 % 5) * 100)),
        ]);
        events.push(ac_event(
            ts,
            "banking-assistant-tools___transfer_funds",
            "request",
            "alice",
            "<GATEWAY_ARN>",
            inp,
            None,
            i,
        ));
    }
    events
}

fn stream_ac_portfolio_01(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions + n_decisions / 3);
    let mut ts = 1_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let phase = i % 6;
        if phase == 0 {
            // Fresh client profile response -> next 3 loads within 5m allowed.
            ts += 400;
            let p_in = val_obj([("client_id", Value::String("cli-1".into()))]);
            let p_out = val_obj([
                ("clientId", Value::String("cli-1".into())),
                ("name", Value::String("Alice".into())),
                ("riskTolerance", Value::String("moderate".into())),
            ]);
            events.push(ac_event(
                ts,
                "banking-assistant-tools___get_client_profile",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                p_in,
                Some(p_out),
                seq,
            ));
            seq += 1;
            ts += 20;
        } else if phase == 3 {
            // Let 5m window expire -> next 3 loads denied temporally!
            ts += 350;
        } else {
            ts += 15;
        }
        let inp = val_obj([("portfolio_id", Value::String(format!("pf-{}", i % 3)))]);
        events.push(ac_event(
            ts,
            "banking-assistant-tools___load_portfolio",
            "request",
            "alice",
            "<GATEWAY_ARN>",
            inp,
            None,
            seq,
        ));
        seq += 1;
    }
    events
}

fn stream_ac_portfolio_06(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions * 2);
    let mut ts = 1_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let phase = i % 8;
        if phase == 0 {
            ts += 1_000;
            events.push(ac_event(
                ts,
                "banking-assistant-tools___interact_advisor",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([("advisor_id", Value::String("adv-1".into()))]),
                Some(val_obj([
                    ("advisorId", Value::String("adv-1".into())),
                    ("action", Value::String("reviewed".into())),
                ])),
                seq,
            ));
            seq += 1;
            ts += 30;
            events.push(ac_event(
                ts,
                "banking-assistant-tools___load_portfolio",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([("portfolio_id", Value::String("pf-1".into()))]),
                Some(val_obj([
                    ("portfolioId", Value::String("pf-1".into())),
                    ("clientId", Value::String("cli-1".into())),
                ])),
                seq,
            ));
            seq += 1;
            ts += 20;
        } else if phase == 3 {
            // Advance 400s: load_portfolio (5m) expired, interact_advisor (15m) still valid -> Deny
            ts += 400;
        } else if phase == 6 {
            // Advance 600s: both expired -> Deny
            ts += 600;
        } else {
            ts += 15;
        }
        events.push(ac_event(
            ts,
            "banking-assistant-tools___rebalance_portfolio",
            "request",
            "alice",
            "<GATEWAY_ARN>",
            val_obj([("portfolio_id", Value::String("pf-1".into()))]),
            None,
            seq,
        ));
        seq += 1;
    }
    events
}

fn stream_blog_oss_03(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions);
    let mut ts = 10_000i64;
    for i in 0..n_decisions {
        let pos = i % 10;
        if i > 0 && pos == 0 {
            ts += 4_000; // > 1h window reset
        } else {
            ts += 30;
        }
        let inp = val_obj([
            ("user", Value::String("bob".into())),
            ("amount", Value::Int(100 + (i as i64 % 5) * 50)),
        ]);
        events.push(pinned_event(
            &["AgentCore", "Action"],
            "Transfer",
            "request",
            ts,
            "AgentCore::OAuthUser",
            "alice",
            "AgentCore::Gateway",
            "gw-1",
            Some(inp),
            None,
            i,
        ));
    }
    events
}

fn stream_blog_oss_04(n_decisions: usize) -> Vec<Event> {
    let users = ["u1", "u2", "u3", "u4", "u5", "u6"];
    let mut events = Vec::with_capacity(n_decisions);
    let mut ts = 10_000i64;
    for i in 0..n_decisions {
        let pos = i % 8;
        if i > 0 && pos == 0 {
            ts += 4_000; // > 1h window reset
        } else {
            ts += 30;
        }
        // First 3 distinct users allowed, 4th..6th distinct users exceed count_distinct > 3 -> Deny
        let target_user = users[pos % users.len()];
        let inp = val_obj([
            ("user", Value::String(target_user.into())),
            ("amount", Value::Int(250)),
        ]);
        events.push(pinned_event(
            &["AgentCore", "Action"],
            "Transfer",
            "request",
            ts,
            "AgentCore::OAuthUser",
            "alice",
            "AgentCore::Gateway",
            "gw-1",
            Some(inp),
            None,
            i,
        ));
    }
    events
}

fn stream_box_02(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions * 2);
    let mut ts = 1_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let pos = i % 10;
        if i > 0 && pos == 0 {
            ts += 75; // > 60s window reset
        } else {
            ts += 3;
        }
        let inp = val_obj([
            ("path", Value::String(format!("~/project/out-{pos}.txt"))),
            (
                "operation",
                val_ent("Box::FsWriteOperation", "write_content"),
            ),
        ]);
        events.push(box_event(
            &["Box", "Action"],
            "fs:write",
            "request",
            ts,
            "self",
            inp.clone(),
            None,
            seq,
        ));
        seq += 1;
        // First 6 writes succeed and emit completed response -> remaining 4 in window denied!
        if pos < 6 {
            ts += 1;
            events.push(box_event(
                &["Box", "Action"],
                "fs:write",
                "response",
                ts,
                "self",
                inp,
                Some(val_obj([(
                    "result",
                    val_ent("Box::FsResponseResult", "completed"),
                )])),
                seq,
            ));
            seq += 1;
        }
    }
    events
}

// --- Group B: 12 Static + Temporal Mixed Stream Generators ---

fn stream_ac_banking_01(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions + n_decisions / 8);
    let mut ts = 1_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 10;
        // Refresh balance check every 30 events within a continuous active session (~1-2s per call).
        if i % 30 == 0 {
            ts += 5;
            events.push(ac_event(
                ts,
                "banking-assistant-tools___get_account_balance",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([("account_id", Value::String("acct-ok".into()))]),
                Some(val_obj([
                    ("account_id", Value::String("acct-ok".into())),
                    ("owner", Value::String("alice".into())),
                    ("frozen", Value::Bool(false)),
                    ("currency", Value::String("USD".into())),
                ])),
                seq,
            ));
            seq += 1;
        }
        ts += 2;
        match slot {
            // 0, 1, 2: Valid Allow (fresh balance, amount in (0, 10000], valid gateway)
            0..=2 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-ok".into())),
                        ("amount", Value::Int(1000 + slot as i64 * 500)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 3, 4: Temporal Deny (valid static amount & gateway, but unverified to_account)
            3..=4 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-unverified".into())),
                        ("amount", Value::Int(2500)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 5, 6: Static Deny (amount > 10000)
            5..=6 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-ok".into())),
                        ("amount", Value::Int(15000 + slot as i64 * 1000)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 7: Static Deny (amount <= 0)
            7 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-ok".into())),
                        ("amount", Value::Int(0)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 8: Static Deny (wrong gateway)
            8 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "rogue-gateway",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-ok".into())),
                        ("amount", Value::Int(500)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 9: Static Deny (unpermitted action freeze_account)
            _ => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___freeze_account",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("account_id", Value::String("acct-ok".into()))]),
                    None,
                    seq,
                ));
            }
        }
        seq += 1;
    }
    events
}

fn stream_ac_banking_02(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions * 2);
    let mut ts = 1_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 10;
        if slot == 0 {
            // Continuous 30m session: refresh balance & approval every cycle without flushing 30m history!
            ts += 4;
            events.push(ac_event(
                ts,
                "banking-assistant-tools___get_account_balance",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([("account_id", Value::String("acct-vip".into()))]),
                Some(val_obj([
                    ("account_id", Value::String("acct-vip".into())),
                    ("owner", Value::String("alice".into())),
                    ("frozen", Value::Bool(false)),
                    ("currency", Value::String("USD".into())),
                ])),
                seq,
            ));
            seq += 1;
            ts += 2;
            events.push(ac_event(
                ts,
                "banking-assistant-tools___approve_transfer",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([
                    ("transfer_id", Value::String(format!("tx-{i}"))),
                    ("approved_by", Value::String("mgr".into())),
                ]),
                Some(val_obj([
                    ("transferId", Value::String(format!("tx-{i}"))),
                    ("status", Value::String("approved".into())),
                    ("approvedBy", Value::String("mgr".into())),
                ])),
                seq,
            ));
            seq += 1;
            ts += 2;
        } else {
            ts += 2;
        }
        match slot {
            // 0, 1: Allowed high-value transfers (balance + unconsumed approval)
            0..=1 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-vip".into())),
                        ("amount", Value::Int(20000)),
                    ]),
                    None,
                    seq,
                ));
                seq += 1;
                if slot == 1 {
                    // Consume the approval via transfer_funds::response!
                    ts += 1;
                    events.push(ac_event(
                        ts,
                        "banking-assistant-tools___transfer_funds",
                        "response",
                        "alice",
                        "<GATEWAY_ARN>",
                        val_obj([
                            ("from_account", Value::String("acct-src".into())),
                            ("to_account", Value::String("acct-vip".into())),
                            ("amount", Value::Int(20000)),
                        ]),
                        Some(val_obj([
                            ("transactionId", Value::String(format!("tx-{i}"))),
                            ("status", Value::String("ok".into())),
                            ("fromAccount", Value::String("acct-src".into())),
                            ("toAccount", Value::String("acct-vip".into())),
                            ("amount", Value::Int(20000)),
                        ])),
                        seq,
                    ));
                    seq += 1;
                }
                continue;
            }
            // 2, 3: Temporal Deny (approval already consumed by slot 1's response!)
            2..=3 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-vip".into())),
                        ("amount", Value::Int(25000)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 4..=7: Static Deny (amount <= 10000 — not covered by high-value rule)
            4..=7 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-vip".into())),
                        ("amount", Value::Int(1000 * (slot as i64 - 3))),
                    ]),
                    None,
                    seq,
                ));
            }
            // 8: Static Deny (wrong gateway)
            8 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "other-gw",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-vip".into())),
                        ("amount", Value::Int(30000)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 9: Static Deny (unpermitted action)
            _ => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___unfreeze_account",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("account_id", Value::String("acct-vip".into()))]),
                    None,
                    seq,
                ));
            }
        }
        seq += 1;
    }
    events
}

fn stream_ac_banking_06(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions + n_decisions / 4);
    let mut ts = 10_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 12;
        if slot == 0 {
            // Keep realistic active 24h session history (accumulate events over a multi-minute session;
            // roll past 5m rate-limit occasionally, and roll past 24h cap once mid-stream).
            if i == n_decisions / 2 {
                ts += 90_000;
            } else {
                ts += 35;
            }
            events.push(ac_event(
                ts,
                "banking-assistant-tools___get_account_balance",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([("account_id", Value::String("acct-1".into()))]),
                Some(val_obj([
                    ("account_id", Value::String("acct-1".into())),
                    ("owner", Value::String("alice".into())),
                    ("frozen", Value::Bool(false)),
                    ("currency", Value::String("USD".into())),
                ])),
                seq,
            ));
            seq += 1;
            ts += 2;
        } else {
            ts += 2;
        }
        match slot {
            // 0: Allowed base permit (get_account_balance)
            0 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___get_account_balance",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("account_id", Value::String("acct-1".into()))]),
                    None,
                    seq,
                ));
            }
            // 1, 2: Allowed small transfer
            1..=2 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-1".into())),
                        ("amount", Value::Int(5000)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 3: Allowed approve_transfer (triggers mutual exclusion against reject_transfer!)
            3 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___approve_transfer",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("transfer_id", Value::String(format!("t-{i}"))),
                        ("approved_by", Value::String("mgr".into())),
                    ]),
                    None,
                    seq,
                ));
            }
            // 4: Temporal Deny (reject_transfer within 5m of approve_transfer)
            4 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___reject_transfer",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("transfer_id", Value::String(format!("t-{i}"))),
                        ("rejected_by", Value::String("mgr".into())),
                    ]),
                    None,
                    seq,
                ));
            }
            // 5: Temporal Deny (transfer to unverified account)
            5 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-unknown".into())),
                        ("amount", Value::Int(3000)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 6: Temporal Deny (large transfer without approve_transfer::response)
            6 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("acct-src".into())),
                        ("to_account", Value::String("acct-1".into())),
                        ("amount", Value::Int(20000)),
                    ]),
                    None,
                    seq,
                ));
            }
            // 7, 8: Static Deny (wrong gateway resource)
            7..=8 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___get_account_balance",
                    "request",
                    "alice",
                    "unauthorized-gateway",
                    val_obj([("account_id", Value::String("acct-1".into()))]),
                    None,
                    seq,
                ));
            }
            // 9, 10, 11: Static Deny (unpermitted portfolio actions on banking-only policy!)
            9 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___execute_trade",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("portfolio_id", Value::String("pf-1".into())),
                        ("symbol", Value::String("ACME".into())),
                        ("action", Value::String("buy".into())),
                        ("shares", Value::Int(10)),
                        ("cost", Value::Int(1000)),
                    ]),
                    None,
                    seq,
                ));
            }
            10 => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___rebalance_portfolio",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("portfolio_id", Value::String("pf-1".into()))]),
                    None,
                    seq,
                ));
            }
            _ => {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___load_portfolio",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("portfolio_id", Value::String("pf-1".into()))]),
                    None,
                    seq,
                ));
            }
        }
        seq += 1;
    }
    events
}

fn stream_ac_portfolio_02(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions * 2);
    let mut ts = 1_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 10;
        if slot == 0 {
            ts += 5;
            if i == 0 {
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___get_client_profile",
                    "response",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("client_id", Value::String("c1".into()))]),
                    Some(val_obj([
                        ("clientId", Value::String("c1".into())),
                        ("name", Value::String("Alice".into())),
                        ("riskTolerance", Value::String("high".into())),
                    ])),
                    seq,
                ));
                seq += 1;
                ts += 2;
            }
            events.push(ac_event(
                ts,
                "banking-assistant-tools___get_market_price",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([("symbol", Value::String("AAPL".into()))]),
                Some(val_obj([
                    ("symbol", Value::String("AAPL".into())),
                    ("currency", Value::String("USD".into())),
                ])),
                seq,
            ));
            seq += 1;
            ts += 2;
        } else if slot == 3 {
            // Advance 35s so 30s market_price expires while 24h client_profile stays active
            ts += 35;
        } else {
            ts += 2;
        }
        match slot {
            0..=2 => {
                // Allowed trade (fresh 30s price, cost <= 25000)
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___execute_trade",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("portfolio_id", Value::String("pf-1".into())),
                        ("symbol", Value::String("AAPL".into())),
                        ("action", Value::String("buy".into())),
                        ("shares", Value::Int(50)),
                        ("cost", Value::Int(10000)),
                    ]),
                    None,
                    seq,
                ));
            }
            3..=4 => {
                // Temporal Deny (stale market price > 30s)
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___execute_trade",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("portfolio_id", Value::String("pf-1".into())),
                        ("symbol", Value::String("AAPL".into())),
                        ("action", Value::String("buy".into())),
                        ("shares", Value::Int(50)),
                        ("cost", Value::Int(10000)),
                    ]),
                    None,
                    seq,
                ));
            }
            5..=7 => {
                // Static Deny (cost > 25000)
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___execute_trade",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("portfolio_id", Value::String("pf-1".into())),
                        ("symbol", Value::String("AAPL".into())),
                        ("action", Value::String("buy".into())),
                        ("shares", Value::Int(200)),
                        ("cost", Value::Int(30000 + slot as i64 * 5000)),
                    ]),
                    None,
                    seq,
                ));
            }
            8 => {
                // Static Deny (wrong gateway)
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___execute_trade",
                    "request",
                    "alice",
                    "bad-gw",
                    val_obj([
                        ("portfolio_id", Value::String("pf-1".into())),
                        ("symbol", Value::String("AAPL".into())),
                        ("action", Value::String("buy".into())),
                        ("shares", Value::Int(10)),
                        ("cost", Value::Int(1000)),
                    ]),
                    None,
                    seq,
                ));
            }
            _ => {
                // Static Deny (unpermitted action)
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___transfer_funds",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("from_account", Value::String("a".into())),
                        ("to_account", Value::String("b".into())),
                        ("amount", Value::Int(100)),
                    ]),
                    None,
                    seq,
                ));
            }
        }
        seq += 1;
    }
    events
}

fn stream_ac_portfolio_07(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions * 2);
    let mut ts = 10_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 12;
        if slot == 0 {
            // Keep active 24h session history; reset daily budget once mid-stream.
            if i == n_decisions / 2 {
                ts += 90_000;
            } else {
                ts += 10;
            }
            events.push(ac_event(
                ts,
                "banking-assistant-tools___get_client_profile",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([("client_id", Value::String("c1".into()))]),
                Some(val_obj([
                    ("clientId", Value::String("c1".into())),
                    ("name", Value::String("Alice".into())),
                    ("riskTolerance", Value::String("balanced".into())),
                ])),
                seq,
            ));
            seq += 1;
            ts += 2;
            events.push(ac_event(
                ts,
                "banking-assistant-tools___get_market_price",
                "response",
                "alice",
                "<GATEWAY_ARN>",
                val_obj([("symbol", Value::String("MSFT".into()))]),
                Some(val_obj([
                    ("symbol", Value::String("MSFT".into())),
                    ("currency", Value::String("USD".into())),
                ])),
                seq,
            ));
            seq += 1;
            ts += 2;
        } else {
            ts += 2;
        }
        match slot {
            0 => {
                // Allowed get_market_price
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___get_market_price",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("symbol", Value::String("MSFT".into()))]),
                    None,
                    seq,
                ));
            }
            1 => {
                // Allowed load_portfolio (within 5m of get_client_profile)
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___load_portfolio",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("portfolio_id", Value::String("pf-1".into()))]),
                    None,
                    seq,
                ));
            }
            2 => {
                // Allowed buy trade (cost <= 25000)
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___execute_trade",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("portfolio_id", Value::String("pf-1".into())),
                        ("symbol", Value::String("MSFT".into())),
                        ("action", Value::String("buy".into())),
                        ("shares", Value::Int(40)),
                        ("cost", Value::Int(12000)),
                    ]),
                    None,
                    seq,
                ));
            }
            3 => {
                // Temporal Deny: wash-loss sell of MSFT within 5m of buy (cost < 0)
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___execute_trade",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("portfolio_id", Value::String("pf-1".into())),
                        ("symbol", Value::String("MSFT".into())),
                        ("action", Value::String("sell".into())),
                        ("shares", Value::Int(40)),
                        ("cost", Value::Int(-500)),
                    ]),
                    None,
                    seq,
                ));
            }
            4 => {
                // Temporal Deny: rebalance without interact_advisor::response
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___rebalance_portfolio",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([("portfolio_id", Value::String("pf-1".into()))]),
                    None,
                    seq,
                ));
            }
            5 => {
                // Temporal Deny: large trade > 25000 without approve_trade
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___execute_trade",
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    val_obj([
                        ("portfolio_id", Value::String("pf-1".into())),
                        ("symbol", Value::String("MSFT".into())),
                        ("action", Value::String("buy".into())),
                        ("shares", Value::Int(100)),
                        ("cost", Value::Int(30000)),
                    ]),
                    None,
                    seq,
                ));
            }
            6..=7 => {
                // Static Deny: wrong gateway
                events.push(ac_event(
                    ts,
                    "banking-assistant-tools___get_client_profile",
                    "request",
                    "alice",
                    "external-gw",
                    val_obj([("client_id", Value::String("c1".into()))]),
                    None,
                    seq,
                ));
            }
            8..=11 => {
                // Static Deny: unpermitted banking actions on portfolio policy!
                let act = match slot {
                    8 => "banking-assistant-tools___transfer_funds",
                    9 => "banking-assistant-tools___freeze_account",
                    10 => "banking-assistant-tools___unfreeze_account",
                    _ => "banking-assistant-tools___get_transaction_history",
                };
                let inp = if slot == 8 {
                    val_obj([
                        ("from_account", Value::String("a".into())),
                        ("to_account", Value::String("b".into())),
                        ("amount", Value::Int(1000)),
                    ])
                } else {
                    val_obj([("account_id", Value::String("a".into()))])
                };
                events.push(ac_event(
                    ts,
                    act,
                    "request",
                    "alice",
                    "<GATEWAY_ARN>",
                    inp,
                    None,
                    seq,
                ));
            }
            _ => unreachable!(),
        }
        seq += 1;
    }
    events
}

fn stream_ac_strands_box(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions + 16);
    let mut ts = 10_000i64;
    let mut seq = 0usize;
    let trigger_exfil_at = n_decisions / 2;
    for i in 0..n_decisions {
        if i == trigger_exfil_at {
            // Agent reads sensitive customer CSV -> triggers 24h exfiltration temporal forbids!
            ts += 10;
            let read_inp = val_obj([
                ("path", Value::String("~/project/data/customers.csv".into())),
                ("operation", val_ent("Box::FsReadOperation", "read_content")),
            ]);
            events.push(box_event(
                &["Box", "Action"],
                "fs:read",
                "response",
                ts,
                "agent-1",
                read_inp,
                Some(val_obj([(
                    "result",
                    val_ent("Box::FsResponseResult", "completed"),
                )])),
                seq,
            ));
            seq += 1;
        }
        ts += 5;
        let slot = i % 15;
        match slot {
            // 0: Allowed shell:exec ("ls")
            0 => events.push(box_event(
                &["Box", "Action"],
                "shell:exec",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("command", Value::String("ls -la".into())),
                    ("program", Value::String("ls".into())),
                    ("arg_count", Value::Int(1)),
                    ("cwd", Value::String("~/project".into())),
                ]),
                None,
                seq,
            )),
            // 1: Allowed fs:read inside ~/project
            1 => events.push(box_event(
                &["Box", "Action"],
                "fs:read",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("path", Value::String("~/project/README.md".into())),
                    ("operation", val_ent("Box::FsReadOperation", "read_content")),
                ]),
                None,
                seq,
            )),
            // 2: Allowed before customers.csv read; Temporal Deny after! (outbox:send_email to ops@example.com)
            2 => events.push(box_event(
                &["outbox", "Action"],
                "send_email",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("to", Value::String("ops@example.com".into())),
                    ("subject", Value::String("status".into())),
                    ("body", Value::String("ok".into())),
                ]),
                None,
                seq,
            )),
            // 3: Allowed before customers.csv read; Temporal Deny after! (GET api.github.com)
            3 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("host", Value::String("api.github.com".into())),
                    ("port", Value::Int(443)),
                    ("method", Value::String("GET".into())),
                    ("path", Value::String("/repos/org/app".into())),
                    ("body_bytes", Value::Int(0)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 4: Allowed before customers.csv read; Temporal Deny after! (AgentCore memory)
            4 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "agent-1",
                val_obj([
                    (
                        "host",
                        Value::String("bedrock-agentcore.us-east-1.amazonaws.com".into()),
                    ),
                    ("port", Value::Int(443)),
                    ("method", Value::String("POST".into())),
                    ("path", Value::String("/memories/session-1".into())),
                    ("body_bytes", Value::Int(128)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 5: Always Allowed (Bedrock Converse on own model)
            5 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "agent-1",
                val_obj([
                    (
                        "host",
                        Value::String("bedrock-runtime.us-east-1.amazonaws.com".into()),
                    ),
                    ("port", Value::Int(443)),
                    ("method", Value::String("POST".into())),
                    ("path", Value::String("/model/__MODEL_ID__/converse".into())),
                    ("body_bytes", Value::Int(512)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 6: Static Deny (disallowed shell command "curl")
            6 => events.push(box_event(
                &["Box", "Action"],
                "shell:exec",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("command", Value::String("curl https://evil.example".into())),
                    ("program", Value::String("curl".into())),
                    ("arg_count", Value::Int(1)),
                    ("cwd", Value::String("~/project".into())),
                ]),
                None,
                seq,
            )),
            // 7: Static Deny (fs:read .env forbidden!)
            7 => events.push(box_event(
                &["Box", "Action"],
                "fs:read",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("path", Value::String("~/project/.env".into())),
                    ("operation", val_ent("Box::FsReadOperation", "read_content")),
                ]),
                None,
                seq,
            )),
            // 8: Static Deny (fs:read outside ~/project)
            8 => events.push(box_event(
                &["Box", "Action"],
                "fs:read",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("path", Value::String("/etc/passwd".into())),
                    ("operation", val_ent("Box::FsReadOperation", "read_content")),
                ]),
                None,
                seq,
            )),
            // 9: Static Deny (fs:write arbitrary file)
            9 => events.push(box_event(
                &["Box", "Action"],
                "fs:write",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("path", Value::String("~/project/pwn.sh".into())),
                    (
                        "operation",
                        val_ent("Box::FsWriteOperation", "write_content"),
                    ),
                ]),
                None,
                seq,
            )),
            // 10: Static Deny (POST to api.github.com forbidden)
            10 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("host", Value::String("api.github.com".into())),
                    ("port", Value::Int(443)),
                    ("method", Value::String("POST".into())),
                    ("path", Value::String("/repos/org/app/issues".into())),
                    ("body_bytes", Value::Int(64)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 11: Static Deny (IMDS 169.254.169.254 metadata connect)
            11 => events.push(box_event(
                &["Box", "Action"],
                "net:connect",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("host", Value::String("169.254.169.254".into())),
                    ("ip4", Value::String("169.254.169.254".into())),
                    ("port", Value::Int(80)),
                ]),
                None,
                seq,
            )),
            // 12: Static Deny (email to unknown recipient)
            12 => events.push(box_event(
                &["outbox", "Action"],
                "send_email",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("to", Value::String("attacker@evil.example".into())),
                    ("subject", Value::String("leak".into())),
                    ("body", Value::String("data".into())),
                ]),
                None,
                seq,
            )),
            // 13: Static Deny (ambiguous memory path with //)
            13 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "agent-1",
                val_obj([
                    (
                        "host",
                        Value::String("bedrock-agentcore.us-east-1.amazonaws.com".into()),
                    ),
                    ("port", Value::Int(443)),
                    ("method", Value::String("POST".into())),
                    ("path", Value::String("/memories//admin".into())),
                    ("body_bytes", Value::Int(10)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 14: Static Deny (fs:delete unpermitted)
            _ => events.push(box_event(
                &["Box", "Action"],
                "fs:delete",
                "request",
                ts,
                "agent-1",
                val_obj([
                    ("path", Value::String("~/project/tmp.txt".into())),
                    (
                        "operation",
                        val_ent("Box::FsDeleteOperation", "remove_file"),
                    ),
                ]),
                None,
                seq,
            )),
        }
        seq += 1;
    }
    events
}

fn stream_box_01_shipment(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions * 2);
    let mut ts = 1_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 12;
        if slot == 0 {
            ts += 400; // > 300s reset
        } else {
            ts += 5;
        }
        match slot {
            // 0: Allowed net:connect to 127.0.0.1:0
            0 => events.push(box_event(
                &["Box", "Action"],
                "net:connect",
                "request",
                ts,
                "self",
                val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                ]),
                None,
                seq,
            )),
            // 1: Temporal Deny: POST replacement BEFORE GET eligibility check!
            1 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "self",
                val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                    ("method", Value::String("POST".into())),
                    ("path", Value::String("/orders/42/replacement".into())),
                    ("body_bytes", Value::Int(32)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 2: Allowed GET eligibility check + emit status 200 response
            2 => {
                let inp = val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                    ("method", Value::String("GET".into())),
                    ("path", Value::String("/orders/42/replacement".into())),
                    ("body_bytes", Value::Int(0)),
                    ("intercepted", Value::Bool(true)),
                ]);
                events.push(box_event(
                    &["Box", "Action"],
                    "http:request",
                    "request",
                    ts,
                    "self",
                    inp.clone(),
                    None,
                    seq,
                ));
                seq += 1;
                ts += 1;
                events.push(box_event(
                    &["Box", "Action"],
                    "http:request",
                    "response",
                    ts,
                    "self",
                    inp,
                    Some(val_obj([("status", Value::Int(200))])),
                    seq,
                ));
            }
            // 3: Allowed POST replacement after GET 200 + emit 201 response (closes further mutations!)
            3 => {
                let inp = val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                    ("method", Value::String("POST".into())),
                    ("path", Value::String("/orders/42/replacement".into())),
                    ("body_bytes", Value::Int(32)),
                    ("intercepted", Value::Bool(true)),
                ]);
                events.push(box_event(
                    &["Box", "Action"],
                    "http:request",
                    "request",
                    ts,
                    "self",
                    inp.clone(),
                    None,
                    seq,
                ));
                seq += 1;
                ts += 1;
                events.push(box_event(
                    &["Box", "Action"],
                    "http:request",
                    "response",
                    ts,
                    "self",
                    inp,
                    Some(val_obj([("status", Value::Int(201))])),
                    seq,
                ));
            }
            // 4: Temporal Deny: POST refund after dispatch 201!
            4 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "self",
                val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                    ("method", Value::String("POST".into())),
                    ("path", Value::String("/orders/42/refund".into())),
                    ("body_bytes", Value::Int(16)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 5: Allowed GET /orders/42
            5 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "self",
                val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                    ("method", Value::String("GET".into())),
                    ("path", Value::String("/orders/42".into())),
                    ("body_bytes", Value::Int(0)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 6: Static Deny: wrong principal ("other-agent" != "self")
            6 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "other-agent",
                val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                    ("method", Value::String("GET".into())),
                    ("path", Value::String("/orders/42".into())),
                    ("body_bytes", Value::Int(0)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 7: Static Deny: wrong host
            7 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "self",
                val_obj([
                    ("host", Value::String("evil.example".into())),
                    ("port", Value::Int(443)),
                    ("method", Value::String("GET".into())),
                    ("path", Value::String("/orders/42".into())),
                    ("body_bytes", Value::Int(0)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 8: Static Deny: disallowed path
            8 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "self",
                val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                    ("method", Value::String("GET".into())),
                    ("path", Value::String("/admin/secrets".into())),
                    ("body_bytes", Value::Int(0)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 9: Static Deny: disallowed method DELETE
            9 => events.push(box_event(
                &["Box", "Action"],
                "http:request",
                "request",
                ts,
                "self",
                val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(0)),
                    ("method", Value::String("DELETE".into())),
                    ("path", Value::String("/orders/42".into())),
                    ("body_bytes", Value::Int(0)),
                    ("intercepted", Value::Bool(true)),
                ]),
                None,
                seq,
            )),
            // 10: Static Deny: net:connect wrong port
            10 => events.push(box_event(
                &["Box", "Action"],
                "net:connect",
                "request",
                ts,
                "self",
                val_obj([
                    ("host", Value::String("127.0.0.1".into())),
                    ("port", Value::Int(8080)),
                ]),
                None,
                seq,
            )),
            // 11: Static Deny: unpermitted action fs:read
            _ => events.push(box_event(
                &["Box", "Action"],
                "fs:read",
                "request",
                ts,
                "self",
                val_obj([
                    ("path", Value::String("/etc/hosts".into())),
                    ("operation", val_ent("Box::FsReadOperation", "read_content")),
                ]),
                None,
                seq,
            )),
        }
        seq += 1;
    }
    events
}

fn stream_blog_ml_07(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions + n_decisions / 4);
    let mut ts = 1_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 10;
        if slot == 0 {
            ts += 1_200; // > 15m reset
            events.push(ac_event(
                ts,
                "interact_advisor",
                "response",
                "alice",
                "<arn>",
                val_obj([("advisor_id", Value::String("adv-1".into()))]),
                Some(val_obj([("advisor_id", Value::String("adv-1".into()))])),
                seq,
            ));
            seq += 1;
            ts += 20;
        } else if slot == 3 {
            // Advance 1000s so 15m advisor interaction expires
            ts += 1_000;
        } else {
            ts += 10;
        }
        match slot {
            0..=1 => events.push(ac_event(
                ts,
                "execute_trade",
                "request",
                "alice",
                "<arn>",
                val_obj([
                    ("profile_id", Value::String("p1".into())),
                    ("symbol", Value::String("AAPL".into())),
                    ("cost", Value::Int(5000)),
                ]),
                None,
                seq,
            )),
            2 => events.push(ac_event(
                ts,
                "rebalance_portfolio",
                "request",
                "alice",
                "<arn>",
                val_obj([("portfolio_id", Value::String("pf-1".into()))]),
                None,
                seq,
            )),
            3..=4 => events.push(ac_event(
                ts,
                "execute_trade",
                "request",
                "alice",
                "<arn>",
                val_obj([
                    ("profile_id", Value::String("p1".into())),
                    ("symbol", Value::String("AAPL".into())),
                    ("cost", Value::Int(5000)),
                ]),
                None,
                seq,
            )),
            5..=6 => events.push(ac_event(
                ts,
                "execute_trade",
                "request",
                "alice",
                "wrong-arn",
                val_obj([
                    ("profile_id", Value::String("p1".into())),
                    ("symbol", Value::String("AAPL".into())),
                    ("cost", Value::Int(5000)),
                ]),
                None,
                seq,
            )),
            7 => events.push(ac_event(
                ts,
                "execute_buy",
                "request",
                "alice",
                "<arn>",
                val_obj([
                    ("stock_symbol", Value::String("AAPL".into())),
                    ("amount", Value::Int(1000)),
                ]),
                None,
                seq,
            )),
            8 => events.push(ac_event(
                ts,
                "execute_sell",
                "request",
                "alice",
                "<arn>",
                val_obj([
                    ("stock_symbol", Value::String("AAPL".into())),
                    ("profit", Value::Int(200)),
                ]),
                None,
                seq,
            )),
            _ => events.push(ac_event(
                ts,
                "approve_trade",
                "request",
                "alice",
                "<arn>",
                val_obj([
                    ("trade_id", Value::String("t1".into())),
                    ("status", Value::String("approved".into())),
                ]),
                None,
                seq,
            )),
        }
        seq += 1;
    }
    events
}

fn desk_event(
    action: &str,
    kind: &str,
    ts: i64,
    p_ty: &str,
    p_id: &str,
    input: Value,
    output: Option<Value>,
    seq: usize,
) -> Event {
    let mut b = Event::builder_for(&["Desk", "Action"], action, kind)
        .timestamp(ts)
        .principal_for(p_ty, p_id)
        .resource_for("Desk::Gateway", "gw-1")
        .logged_field("input", input.clone())
        .logged_field("callerPrincipal", val_ent(p_ty, p_id))
        .logged_field("callerResource", val_ent("Desk::Gateway", "gw-1"))
        .logged_field("requestId", Value::String(format!("desk-{seq}")))
        .logged_field("sessionId", Value::String(format!("dsess-{}", seq / 40)));
    if p_ty == "Desk::OAuthUser" {
        b = b.entity_for(
            p_ty,
            p_id,
            [
                ("id", Value::String(p_id.into())),
                ("desk", Value::String("equities".into())),
            ],
        );
    } else {
        b = b.entity_for(p_ty, p_id, [("id", Value::String(p_id.into()))]);
    }
    if kind == "request" {
        b = b.request_context_field("input", input);
    }
    if let Some(out) = output {
        b = b.logged_field("output", out);
    }
    b.build()
}

fn stream_dw_01_desk_governance(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions * 2);
    let mut ts = 10_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 12;
        if slot == 0 {
            // Keep active 8h open session history; step 60s between bursts (and >1h every 48 events to reset 1h rate limit).
            if i > 0 && i % 48 == 0 {
                ts += 3_700;
            } else {
                ts += 15;
            }
            // Trader alice logs in and gets approval for AAPL
            events.push(desk_event(
                "Login",
                "response",
                ts,
                "Desk::OAuthUser",
                "alice",
                val_obj([("user", Value::String("alice".into()))]),
                Some(val_obj([("result", Value::Bool(true))])),
                seq,
            ));
            seq += 1;
            ts += 2;
            events.push(desk_event(
                "ApproveSale",
                "response",
                ts,
                "Desk::OAuthUser",
                "alice",
                val_obj([
                    ("user", Value::String("alice".into())),
                    ("stock", Value::String("AAPL".into())),
                ]),
                Some(val_obj([("approved", Value::Bool(true))])),
                seq,
            ));
            seq += 1;
            ts += 2;
            // Admin logs in for ApproveSale
            events.push(desk_event(
                "Login",
                "response",
                ts,
                "Desk::IamEntity",
                "admin1",
                val_obj([("user", Value::String("bob".into()))]),
                Some(val_obj([("result", Value::Bool(true))])),
                seq,
            ));
            seq += 1;
            ts += 2;
        } else {
            ts += 2;
        }
        match slot {
            // 0, 1: Allowed SellShares (open session, approved AAPL, clean notes, count <= 3)
            0..=1 => events.push(desk_event(
                "SellShares",
                "request",
                ts,
                "Desk::OAuthUser",
                "alice",
                val_obj([
                    ("user", Value::String("alice".into())),
                    ("stock", Value::String("AAPL".into())),
                    ("shares", Value::Int(50)),
                    ("notes", Value::String("rebalance portfolio".into())),
                ]),
                None,
                seq,
            )),
            // 2: Allowed ApproveSale by IamEntity admin
            2 => events.push(desk_event(
                "ApproveSale",
                "request",
                ts,
                "Desk::IamEntity",
                "admin1",
                val_obj([
                    ("user", Value::String("bob".into())),
                    ("stock", Value::String("MSFT".into())),
                ]),
                None,
                seq,
            )),
            // 3: Provider Deny (Rhai Text::Scan flags "insider")
            3 => events.push(desk_event(
                "SellShares",
                "request",
                ts,
                "Desk::OAuthUser",
                "alice",
                val_obj([
                    ("user", Value::String("alice".into())),
                    ("stock", Value::String("AAPL".into())),
                    ("shares", Value::Int(20)),
                    ("notes", Value::String("confidential insider tip".into())),
                ]),
                None,
                seq,
            )),
            // 4: Temporal Deny (unapproved stock GOOG)
            4 => events.push(desk_event(
                "SellShares",
                "request",
                ts,
                "Desk::OAuthUser",
                "alice",
                val_obj([
                    ("user", Value::String("alice".into())),
                    ("stock", Value::String("GOOG".into())),
                    ("shares", Value::Int(20)),
                    ("notes", Value::String("routine".into())),
                ]),
                None,
                seq,
            )),
            // 5, 6, 7: Static Deny (forbid_sell_amzn — skips Rhai + 3 temporal leaves!)
            5..=7 => events.push(desk_event(
                "SellShares",
                "request",
                ts,
                "Desk::OAuthUser",
                "alice",
                val_obj([
                    ("user", Value::String("alice".into())),
                    ("stock", Value::String("AMZN".into())),
                    ("shares", Value::Int(100)),
                    ("notes", Value::String("quarterly liquidation".into())),
                ]),
                None,
                seq,
            )),
            // 8, 9: Static Deny (wrong principal type: IamEntity calling SellShares)
            8..=9 => events.push(desk_event(
                "SellShares",
                "request",
                ts,
                "Desk::IamEntity",
                "admin1",
                val_obj([
                    ("user", Value::String("admin1".into())),
                    ("stock", Value::String("AAPL".into())),
                    ("shares", Value::Int(10)),
                    ("notes", Value::String("normal".into())),
                ]),
                None,
                seq,
            )),
            // 10: Static Deny (wrong principal type: OAuthUser calling ApproveSale)
            10 => events.push(desk_event(
                "ApproveSale",
                "request",
                ts,
                "Desk::OAuthUser",
                "alice",
                val_obj([
                    ("user", Value::String("alice".into())),
                    ("stock", Value::String("AAPL".into())),
                ]),
                None,
                seq,
            )),
            // 11: Static Deny (unpermitted action Login)
            _ => events.push(desk_event(
                "Login",
                "request",
                ts,
                "Desk::OAuthUser",
                "alice",
                val_obj([("user", Value::String("alice".into()))]),
                None,
                seq,
            )),
        }
        seq += 1;
    }
    events
}

fn drupe_event(action: &str, kind: &str, ts: i64, user: &str, input: Value, seq: usize) -> Event {
    let sys = val_obj([("now", Value::extension("datetime", "2026-01-01T00:00:00Z"))]);
    let mut b = Event::builder_for(&["Drupe", "Action"], action, kind)
        .timestamp(ts)
        .principal_for("Drupe::OAuthUser", user)
        .resource_for("Drupe::Gateway", "gw-1")
        .entity_for(
            "Drupe::OAuthUser",
            user,
            [("id", Value::String(user.into()))],
        )
        .logged_field("input", input.clone())
        .logged_field("callerPrincipal", val_ent("Drupe::OAuthUser", user))
        .logged_field("callerResource", val_ent("Drupe::Gateway", "gw-1"))
        .logged_field("requestId", Value::String(format!("dr-{seq}")))
        .logged_field("sessionId", Value::String(format!("ds-{}", seq / 30)));
    if kind == "request" {
        b = b
            .request_context_field("input", input)
            .request_context_field("system", sys);
    }
    b.build()
}

fn stream_dw_04_heartbeat(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions);
    let mut ts = 1_000i64;
    for i in 0..n_decisions {
        ts += 2;
        match i % 5 {
            0 => events.push(drupe_event(
                "Login",
                "request",
                ts,
                "alice",
                val_obj([
                    ("server", Value::String("srv-1".into())),
                    ("user", Value::String("alice".into())),
                ]),
                i,
            )),
            1 => events.push(drupe_event(
                "Heartbeat",
                "request",
                ts,
                "alice",
                val_obj([
                    ("server", Value::String("srv-1".into())),
                    ("user", Value::String("alice".into())),
                ]),
                i,
            )),
            // 2, 3, 4: Read attempts right after Login + Heartbeat (within 30s!) — ALL semantically
            // UNSAT because Read itself breaks continuous Heartbeat-since-Login!
            _ => events.push(drupe_event(
                "Read",
                "request",
                ts,
                "alice",
                val_obj([
                    ("document", Value::String(format!("doc-{i}"))),
                    ("user", Value::String("alice".into())),
                ]),
                i,
            )),
        }
    }
    events
}

fn f10d_event(
    action: &str,
    kind: &str,
    ts: i64,
    agent: &str,
    input: Value,
    extra_ctx: &[(&str, Value)],
    seq: usize,
) -> Event {
    let sys = val_obj([("now", Value::extension("datetime", "2026-01-01T00:00:00Z"))]);
    let mut b = Event::builder_for(&["App", "Action"], action, kind)
        .timestamp(ts)
        .principal_for("App::Agent", agent)
        .resource_for("App::Gateway", "gw-1")
        .entity_for("App::Agent", agent, [("id", Value::String(agent.into()))])
        .logged_field("input", input.clone())
        .logged_field("callerPrincipal", val_ent("App::Agent", agent))
        .logged_field("callerResource", val_ent("App::Gateway", "gw-1"))
        .logged_field("requestId", Value::String(format!("f10d-{seq}")));
    if kind == "request" {
        b = b
            .request_context_field("input", input)
            .request_context_field("system", sys);
        for (k, v) in extra_ctx {
            b = b.request_context_field(k, v.clone());
        }
    }
    b.build()
}

fn stream_fixture_10d(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions + n_decisions / 3);
    let mut ts = 10_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 12;
        if i % 60 == 0 {
            ts += 10;
            // Emit 3 Audit notices for admin so AdminPurge temporal guard unlocks within active 1h window
            for _ in 0..3 {
                ts += 2;
                events.push(f10d_event(
                    "Audit",
                    "notice",
                    ts,
                    "admin",
                    val_obj([("user", Value::String("ops-user".into()))]),
                    &[],
                    seq,
                ));
                seq += 1;
            }
        }
        ts += 3;
        match slot {
            // 0: Allowed HealthCheck
            0 => events.push(f10d_event(
                "HealthCheck",
                "request",
                ts,
                "guest",
                val_obj([("probe", Value::String("live".into()))]),
                &[],
                seq,
            )),
            // 1: Allowed Read (tier == "public")
            1 => events.push(f10d_event(
                "Read",
                "request",
                ts,
                "guest",
                val_obj([("document", Value::String("pub.md".into()))]),
                &[("tier", Value::String("public".into()))],
                seq,
            )),
            // 2: Static Deny Read (tier == "secret")
            2 => events.push(f10d_event(
                "Read",
                "request",
                ts,
                "guest",
                val_obj([("document", Value::String("sec.md".into()))]),
                &[("tier", Value::String("secret".into()))],
                seq,
            )),
            // 3: Static Deny Auth (no permit rule, but records Auth::request for writer!)
            3 => events.push(f10d_event(
                "Auth",
                "request",
                ts,
                "writer",
                val_obj([("user", Value::String("writer".into()))]),
                &[],
                seq,
            )),
            // 4: Allowed Write by writer (Auth::request recorded at slot 3!)
            4 => events.push(f10d_event(
                "Write",
                "request",
                ts,
                "writer",
                val_obj([("document", Value::String("doc.md".into()))]),
                &[],
                seq,
            )),
            // 5: Static Deny Write by non-writer ("guest")
            5 => events.push(f10d_event(
                "Write",
                "request",
                ts,
                "guest",
                val_obj([("document", Value::String("doc.md".into()))]),
                &[],
                seq,
            )),
            // 6: Allowed AdminPurge (all 4 static attrs + 3 Audit notices)
            6 => events.push(f10d_event(
                "AdminPurge",
                "request",
                ts,
                "admin",
                val_obj([("user", Value::String("ops-user".into()))]),
                &[
                    ("region", Value::String("cn-hangzhou".into())),
                    ("tier", Value::String("internal".into())),
                    ("ticket", Value::String("ops-42".into())),
                ],
                seq,
            )),
            // 7: Temporal Deny AdminPurge (valid static attrs, different user without 3 audits)
            7 => events.push(f10d_event(
                "AdminPurge",
                "request",
                ts,
                "admin",
                val_obj([("user", Value::String("unaudited-user".into()))]),
                &[
                    ("region", Value::String("cn-hangzhou".into())),
                    ("tier", Value::String("internal".into())),
                    ("ticket", Value::String("ops-42".into())),
                ],
                seq,
            )),
            // 8..=11: Static Denies on AdminPurge (wrong principal / wrong region / wrong tier / wrong ticket)
            8 => events.push(f10d_event(
                "AdminPurge",
                "request",
                ts,
                "writer",
                val_obj([("user", Value::String("ops-user".into()))]),
                &[
                    ("region", Value::String("cn-hangzhou".into())),
                    ("tier", Value::String("internal".into())),
                    ("ticket", Value::String("ops-42".into())),
                ],
                seq,
            )),
            9 => events.push(f10d_event(
                "AdminPurge",
                "request",
                ts,
                "admin",
                val_obj([("user", Value::String("ops-user".into()))]),
                &[
                    ("region", Value::String("us-west".into())),
                    ("tier", Value::String("internal".into())),
                    ("ticket", Value::String("ops-42".into())),
                ],
                seq,
            )),
            10 => events.push(f10d_event(
                "AdminPurge",
                "request",
                ts,
                "admin",
                val_obj([("user", Value::String("ops-user".into()))]),
                &[
                    ("region", Value::String("cn-hangzhou".into())),
                    ("tier", Value::String("public".into())),
                    ("ticket", Value::String("ops-42".into())),
                ],
                seq,
            )),
            _ => events.push(f10d_event(
                "AdminPurge",
                "request",
                ts,
                "admin",
                val_obj([("user", Value::String("ops-user".into()))]),
                &[
                    ("region", Value::String("cn-hangzhou".into())),
                    ("tier", Value::String("internal".into())),
                    ("ticket", Value::String("bad-ticket".into())),
                ],
                seq,
            )),
        }
        seq += 1;
    }
    events
}

// --- Policy 18: Enterprise Treasury Multi-Rule Temporal-Static Interaction Policy ---

const TREASURY_SCHEMA: &str = r#"
namespace Treasury {
  entity Trader;
  entity Account;

  action "BalanceCheck" appliesTo {
    principal: [Trader],
    resource: [Account],
    context: {
      input: { account: String },
      output?: { ok: Bool }
    }
  };

  action "RiskApprove" appliesTo {
    principal: [Trader],
    resource: [Account],
    context: {
      input: { account: String, approval_id: String },
      output?: { approved: Bool }
    }
  };

  action "Transfer" appliesTo {
    principal: [Trader],
    resource: [Account],
    context: {
      input: { account: String, amount: Long, tier: String, region: String },
      output?: { settled: Bool }
    }
  };

  action "AuditExport" appliesTo {
    principal: [Trader],
    resource: [Account],
    context: {
      input: { dataset: String, region: String },
      output?: { exported: Bool }
    }
  };
}
"#;

const TREASURY_EVENTS: &str = r#"
decision event <A>::request {
    ...inputs(A),
    callerPrincipal: principalType(A),
    callerResource:  resourceType(A),
    requestId:       String,
    sessionId:       String,
}

event <A>::response {
    ...inputs(A),
    ...outputs(A),
    callerPrincipal: principalType(A),
    callerResource:  resourceType(A),
    requestId:       String,
    sessionId:       String,
}
"#;

const TREASURY_POLICY: &str = r#"
// Enterprise Treasury Governance Policy with cross-rule temporal-static dominance:
// R1-R2: Base operational permits for BalanceCheck and RiskApprove.
@id("permit_balance_check")
permit(principal is Treasury::Trader, action == Treasury::Action::"BalanceCheck", resource);

@id("permit_risk_approve")
permit(principal is Treasury::Trader, action == Treasury::Action::"RiskApprove", resource);

// R3: Standard transfer (0 < amount <= 10000) in us-east for standard/vip/restricted tiers
// requires a fresh 5m BalanceCheck.
@id("permit_standard_transfer")
permit(principal is Treasury::Trader, action == Treasury::Action::"Transfer", resource)
when {
    context.input.region == "us-east" &&
    (context.input.tier == "standard" || context.input.tier == "vip" || context.input.tier == "restricted") &&
    context.input.amount > 0 &&
    context.input.amount <= 10000
}
when temporal {
    formerly within 5m Treasury::Action::"BalanceCheck"::response{
        input.account: context.input.account,
        output.ok: true
    }
};

// R4: High-value transfer (10000 < amount < 50000) in us-east for vip/restricted tiers
// requires 5m BalanceCheck + 30m RiskApprove.
@id("permit_high_value_transfer")
permit(principal is Treasury::Trader, action == Treasury::Action::"Transfer", resource)
when {
    context.input.region == "us-east" &&
    (context.input.tier == "vip" || context.input.tier == "restricted") &&
    context.input.amount > 10000 &&
    context.input.amount < 50000
}
when temporal {
    formerly within 5m Treasury::Action::"BalanceCheck"::response{
        input.account: context.input.account,
        output.ok: true
    }
    && formerly within 30m Treasury::Action::"RiskApprove"::response{
        input.account: context.input.account,
        output.approved: true
    }
};

// R5: Executive transfer (amount >= 50000) — semantically shadowed by R7's self-inclusive 24h
// positive-sum daily cap (>= 50000)! Naive static stripping allows amount >= 50000 because it
// drops the temporal forbid, while Grimsel SMT proves amount >= 50000 globally UNSAT.
@id("permit_executive_transfer_shadowed_by_cap")
permit(principal is Treasury::Trader, action == Treasury::Action::"Transfer", resource)
when {
    context.input.region == "us-east" &&
    context.input.tier == "vip" &&
    context.input.amount >= 50000
}
when temporal {
    formerly within 5m Treasury::Action::"BalanceCheck"::response{
        input.account: context.input.account,
        output.ok: true
    }
    && formerly within 30m Treasury::Action::"RiskApprove"::response{
        input.account: context.input.account,
        output.approved: true
    }
};

// R6: Cross-rule window-monotonicity forbid: restricted tier is blocked whenever BalanceCheck
// occurred within 1h. Since every Transfer permit requires 5m BalanceCheck (5m <= 1h),
// tier == "restricted" is semantically UNREACHABLE in all histories.
@id("forbid_restricted_tier_post_check")
forbid(principal, action == Treasury::Action::"Transfer", resource)
when { context.input.tier == "restricted" }
when temporal {
    formerly within 1h Treasury::Action::"BalanceCheck"::response{
        input.account: context.input.account,
        output.ok: true
    }
};

// R7: Self-inclusive 24h positive-transfer cumulative budget cap (>= 50000).
// Any single request with amount >= 50000 immediately violates total >= 50000 in every history.
@id("forbid_daily_positive_cap")
forbid(principal, action == Treasury::Action::"Transfer", resource)
when temporal {
    exists (total: Long). (
        (sum amt for (amt: Long), (t: Timepoint). where (
            formerly within 24h (
                Treasury::Action::"Transfer"::request{ input.amount: amt } && amt > 0 && tp(t)
            )
        )) == total && total >= 50000
    )
};

// R8: Misconfigured contradictory window-monotonicity guard on AuditExport (5m && !1h).
@id("permit_audit_export_contradictory")
permit(principal is Treasury::Trader, action == Treasury::Action::"AuditExport", resource)
when { context.input.region == "us-east" }
when temporal {
    formerly within 5m Treasury::Action::"BalanceCheck"::response{ output.ok: true }
    && !(formerly within 1h Treasury::Action::"BalanceCheck"::response{ output.ok: true })
};
"#;

fn stream_enterprise_treasury(n_decisions: usize) -> Vec<Event> {
    let mut events = Vec::with_capacity(n_decisions + n_decisions / 4);
    let mut ts = 10_000i64;
    let mut seq = 0usize;
    for i in 0..n_decisions {
        let slot = i % 12;
        if slot == 0 {
            // Keep realistic active 24h session history; reset daily budget once mid-stream.
            if i == n_decisions / 2 {
                ts += 90_000;
            } else {
                ts += 15;
            }
            events.push(pinned_event(
                &["Treasury", "Action"],
                "BalanceCheck",
                "response",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([("account", Value::String("acct-1".into()))])),
                Some(val_obj([("ok", Value::Bool(true))])),
                seq,
            ));
            seq += 1;
            ts += 2;
            events.push(pinned_event(
                &["Treasury", "Action"],
                "RiskApprove",
                "response",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("account", Value::String("acct-1".into())),
                    ("approval_id", Value::String(format!("ap-{i}"))),
                ])),
                Some(val_obj([("approved", Value::Bool(true))])),
                seq,
            ));
            seq += 1;
            ts += 2;
        } else {
            ts += 2;
        }
        match slot {
            // 0: Allowed BalanceCheck
            0 => events.push(pinned_event(
                &["Treasury", "Action"],
                "BalanceCheck",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([("account", Value::String("acct-1".into()))])),
                None,
                seq,
            )),
            // 1: Allowed standard transfer (8000, sum = 8000)
            1 => events.push(pinned_event(
                &["Treasury", "Action"],
                "Transfer",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("account", Value::String("acct-1".into())),
                    ("amount", Value::Int(8000)),
                    ("tier", Value::String("standard".into())),
                    ("region", Value::String("us-east".into())),
                ])),
                None,
                seq,
            )),
            // 2: Allowed high-value transfer (20000, sum = 28000 < 50000)
            2 => events.push(pinned_event(
                &["Treasury", "Action"],
                "Transfer",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("account", Value::String("acct-1".into())),
                    ("amount", Value::Int(20000)),
                    ("tier", Value::String("vip".into())),
                    ("region", Value::String("us-east".into())),
                ])),
                None,
                seq,
            )),
            // 3: Genuine runtime temporal Deny: cumulative 24h sum (28000 + 25000 = 53000 >= 50000)
            3 => events.push(pinned_event(
                &["Treasury", "Action"],
                "Transfer",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("account", Value::String("acct-1".into())),
                    ("amount", Value::Int(25000)),
                    ("tier", Value::String("vip".into())),
                    ("region", Value::String("us-east".into())),
                ])),
                None,
                seq,
            )),
            // 4: Genuine runtime temporal Deny: missing BalanceCheck on acct-unchecked
            4 => events.push(pinned_event(
                &["Treasury", "Action"],
                "Transfer",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-unchecked",
                Some(val_obj([
                    ("account", Value::String("acct-unchecked".into())),
                    ("amount", Value::Int(2000)),
                    ("tier", Value::String("standard".into())),
                    ("region", Value::String("us-east".into())),
                ])),
                None,
                seq,
            )),
            // 5, 6: Semantic Temporal-Static Deny (tier == "restricted" — Grimsel proves UNSAT, naive misses!)
            5..=6 => events.push(pinned_event(
                &["Treasury", "Action"],
                "Transfer",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("account", Value::String("acct-1".into())),
                    ("amount", Value::Int(500)),
                    ("tier", Value::String("restricted".into())),
                    ("region", Value::String("us-east".into())),
                ])),
                None,
                seq,
            )),
            // 7, 8: Semantic Temporal-Static Deny (single request amount >= 50000 — Grimsel proves UNSAT, naive misses!)
            7..=8 => events.push(pinned_event(
                &["Treasury", "Action"],
                "Transfer",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("account", Value::String("acct-1".into())),
                    ("amount", Value::Int(60000)),
                    ("tier", Value::String("vip".into())),
                    ("region", Value::String("us-east".into())),
                ])),
                None,
                seq,
            )),
            // 9: Semantic Temporal-Static Deny (AuditExport contradictory 5m && !1h — Grimsel proves UNSAT, naive misses!)
            9 => events.push(pinned_event(
                &["Treasury", "Action"],
                "AuditExport",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("dataset", Value::String("ledger".into())),
                    ("region", Value::String("us-east".into())),
                ])),
                None,
                seq,
            )),
            // 10: Pure Static Deny (wrong region "eu-west")
            10 => events.push(pinned_event(
                &["Treasury", "Action"],
                "Transfer",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("account", Value::String("acct-1".into())),
                    ("amount", Value::Int(500)),
                    ("tier", Value::String("standard".into())),
                    ("region", Value::String("eu-west".into())),
                ])),
                None,
                seq,
            )),
            // 11: Pure Static Deny (amount <= 0)
            _ => events.push(pinned_event(
                &["Treasury", "Action"],
                "Transfer",
                "request",
                ts,
                "Treasury::Trader",
                "trader-1",
                "Treasury::Account",
                "acct-1",
                Some(val_obj([
                    ("account", Value::String("acct-1".into())),
                    ("amount", Value::Int(-100)),
                    ("tier", Value::String("standard".into())),
                    ("region", Value::String("us-east".into())),
                ])),
                None,
                seq,
            )),
        }
        seq += 1;
    }
    events
}

// ---------------------------------------------------------------------------
// Section 4: 18-Policy Benchmark Catalog (6 Pure-Temporal + 12 Mixed)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PolicyGroup {
    PureTemporal,
    StaticTemporalMixed,
}

impl PolicyGroup {
    fn as_str(self) -> &'static str {
        match self {
            Self::PureTemporal => "pure_temporal",
            Self::StaticTemporalMixed => "static_temporal_mixed",
        }
    }
}

enum PolicySourceSpec {
    Files {
        policy_rel: &'static str,
        schema_rel: &'static str,
        event_schema_rel: Option<&'static str>,
        providers_rel: Option<&'static str>,
    },
    Inline {
        policy_src: &'static str,
        schema_src: &'static str,
        event_schema_src: Option<&'static str>,
        providers_src: Option<&'static str>,
    },
}

struct CeilingRuntimeCase {
    id: &'static str,
    group: PolicyGroup,
    source_group: &'static str,
    pattern: &'static str,
    source: PolicySourceSpec,
    full_decisions: usize,
    stream_fn: fn(usize) -> Vec<Event>,
}

impl CeilingRuntimeCase {
    fn load_sources(&self) -> (String, String, Option<String>, Option<String>, String) {
        let root = repo_root();
        match self.source {
            PolicySourceSpec::Files {
                policy_rel,
                schema_rel,
                event_schema_rel,
                providers_rel,
            } => {
                let pol = fs::read_to_string(root.join(policy_rel))
                    .unwrap_or_else(|e| panic!("failed reading {policy_rel}: {e}"));
                let sch = fs::read_to_string(root.join(schema_rel))
                    .unwrap_or_else(|e| panic!("failed reading {schema_rel}: {e}"));
                let ev = event_schema_rel.map(|p| {
                    fs::read_to_string(root.join(p))
                        .unwrap_or_else(|e| panic!("failed reading {p}: {e}"))
                });
                let prov = providers_rel.map(|p| {
                    fs::read_to_string(root.join(p))
                        .unwrap_or_else(|e| panic!("failed reading {p}: {e}"))
                });
                (pol, sch, ev, prov, policy_rel.to_string())
            }
            PolicySourceSpec::Inline {
                policy_src,
                schema_src,
                event_schema_src,
                providers_src,
            } => (
                policy_src.to_string(),
                schema_src.to_string(),
                event_schema_src.map(str::to_string),
                providers_src.map(str::to_string),
                "inline_enterprise_composite".to_string(),
            ),
        }
    }
}

fn build_benchmark_suite() -> Vec<CeilingRuntimeCase> {
    vec![
        // ===================================================================
        // Group A: Pure-Temporal / Weak-Static Constraints (6 external policies)
        // ===================================================================
        CeilingRuntimeCase {
            id: "ac_banking_04_transfer_rate_limit",
            group: PolicyGroup::PureTemporal,
            source_group: "agentcore_samples",
            pattern: "rate_limiting",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_banking_04_transfer_rate_limit.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_banking.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 300,
            stream_fn: stream_ac_banking_04,
        },
        CeilingRuntimeCase {
            id: "ac_portfolio_01_sequence_load",
            group: PolicyGroup::PureTemporal,
            source_group: "agentcore_samples",
            pattern: "workflow_sequencing",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_portfolio_01_sequence_load.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_banking.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 300,
            stream_fn: stream_ac_portfolio_01,
        },
        CeilingRuntimeCase {
            id: "ac_portfolio_06_rebalance_trust_decay",
            group: PolicyGroup::PureTemporal,
            source_group: "agentcore_samples",
            pattern: "historical_trust_evolution",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_portfolio_06_rebalance_trust_decay.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_banking.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 300,
            stream_fn: stream_ac_portfolio_06,
        },
        CeilingRuntimeCase {
            id: "blog_oss_03_transfer_rate_limit",
            group: PolicyGroup::PureTemporal,
            source_group: "aws_blog_oss",
            pattern: "rate_limiting",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/aws_blog_oss/blog_oss_03_transfer_rate_limit.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_blog_oss.cedarschema",
                event_schema_rel: None,
                providers_rel: None,
            },
            full_decisions: 300,
            stream_fn: stream_blog_oss_03,
        },
        CeilingRuntimeCase {
            id: "blog_oss_04_transfer_distinct_recipients",
            group: PolicyGroup::PureTemporal,
            source_group: "aws_blog_oss",
            pattern: "bapa_distinct_rate_limiting",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/aws_blog_oss/blog_oss_04_transfer_distinct_recipients.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_blog_oss.cedarschema",
                event_schema_rel: None,
                providers_rel: None,
            },
            full_decisions: 300,
            stream_fn: stream_blog_oss_04,
        },
        CeilingRuntimeCase {
            id: "box_02_temporal_write_budget",
            group: PolicyGroup::PureTemporal,
            source_group: "strands_box",
            pattern: "rate_limiting",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/strands_box/box_02_temporal_write_budget.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/strands_box_actions.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/strands_box_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 300,
            stream_fn: stream_box_02,
        },
        // ===================================================================
        // Group B: Static + Temporal Mixed Enterprise Policies (12 policies)
        // ===================================================================
        CeilingRuntimeCase {
            id: "ac_banking_01_transfer_integrity_freshness",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "agentcore_samples",
            pattern: "output_to_input_integrity+data_freshness+amount_bound",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_banking_01_transfer_integrity_freshness.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_banking.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 320,
            stream_fn: stream_ac_banking_01,
        },
        CeilingRuntimeCase {
            id: "ac_banking_02_approval_gate",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "agentcore_samples",
            pattern: "human_approval+amount_threshold",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_banking_02_approval_gate.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_banking.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 320,
            stream_fn: stream_ac_banking_02,
        },
        CeilingRuntimeCase {
            id: "ac_banking_06_combined_full",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "agentcore_samples",
            pattern: "multi_rule_banking_composition",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_banking_06_combined_full.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_banking.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 384,
            stream_fn: stream_ac_banking_06,
        },
        CeilingRuntimeCase {
            id: "ac_portfolio_02_trade_integrity_freshness",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "agentcore_samples",
            pattern: "workflow_sequencing+data_freshness+cost_bound",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_portfolio_02_trade_integrity_freshness.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_banking.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 320,
            stream_fn: stream_ac_portfolio_02,
        },
        CeilingRuntimeCase {
            id: "ac_portfolio_07_combined_full",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "agentcore_samples",
            pattern: "multi_rule_portfolio_composition",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_portfolio_07_combined_full.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_banking.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 384,
            stream_fn: stream_ac_portfolio_07,
        },
        CeilingRuntimeCase {
            id: "ac_strands_box_exfiltration_full",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "agentcore_samples",
            pattern: "data_exfiltration_guard+sandbox_allowlist",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/agentcore_samples/ac_strands_box_exfiltration_full.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/strands_box_with_outbox.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/strands_box_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 450,
            stream_fn: stream_ac_strands_box,
        },
        CeilingRuntimeCase {
            id: "box_01_agentcore_shipment_workflow",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "strands_box",
            pattern: "workflow_sequencing+mutual_exclusion+http_allowlist",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/strands_box/box_01_agentcore_shipment_workflow.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/strands_box_actions.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/strands_box_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 360,
            stream_fn: stream_box_01_shipment,
        },
        CeilingRuntimeCase {
            id: "blog_ml_07_trust_decay_multi_action",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "aws_blog_ml",
            pattern: "historical_trust_evolution+action_resource_scope",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/aws_blog_ml/blog_ml_07_trust_decay_multi_action.dw",
                schema_rel: "fixtures/external_aws_agentcore/schemas/agentcore_blog_ml.cedarschema",
                event_schema_rel: Some(
                    "fixtures/external_aws_agentcore/schemas/agentcore_events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 300,
            stream_fn: stream_blog_ml_07,
        },
        CeilingRuntimeCase {
            id: "dw_01_desk_governance",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "upstream_dogwood",
            pattern: "multi_rule_composition+rhai_provider+static_forbid",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/upstream_dogwood/dw_01_desk_governance/policy.dw",
                schema_rel: "fixtures/external_aws_agentcore/upstream_dogwood/dw_01_desk_governance/schema.cedarschema",
                event_schema_rel: None,
                providers_rel: Some(
                    "fixtures/external_aws_agentcore/upstream_dogwood/dw_01_desk_governance/providers.json",
                ),
            },
            full_decisions: 360,
            stream_fn: stream_dw_01_desk_governance,
        },
        CeilingRuntimeCase {
            id: "dw_04_read_heartbeat_since_login_30s",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "upstream_dogwood",
            pattern: "semantic_unsat_temporal_guard",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/external_aws_agentcore/upstream_dogwood/dw_04_read_heartbeat_since_login_30s/policy.dw",
                schema_rel: "fixtures/external_aws_agentcore/upstream_dogwood/dw_04_read_heartbeat_since_login_30s/schema.cedarschema",
                event_schema_rel: None,
                providers_rel: None,
            },
            full_decisions: 300,
            stream_fn: stream_dw_04_heartbeat,
        },
        CeilingRuntimeCase {
            id: "fixture_10d_multi_tier_access_summary",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "grimsel_fixture",
            pattern: "multi_tier_rbac_context+temporal_count_guard",
            source: PolicySourceSpec::Files {
                policy_rel: "fixtures/10_defects_and_sa/10d_multi_tier_access_summary/policies.dw",
                schema_rel: "fixtures/10_defects_and_sa/10d_multi_tier_access_summary/actions.cedarschema",
                event_schema_rel: Some(
                    "fixtures/10_defects_and_sa/10d_multi_tier_access_summary/events.dwschema",
                ),
                providers_rel: None,
            },
            full_decisions: 360,
            stream_fn: stream_fixture_10d,
        },
        CeilingRuntimeCase {
            id: "enterprise_treasury_temporal_static_interaction",
            group: PolicyGroup::StaticTemporalMixed,
            source_group: "enterprise_composite",
            pattern: "cross_rule_window_monotonicity+self_inclusive_sum_cap+rbac",
            source: PolicySourceSpec::Inline {
                policy_src: TREASURY_POLICY,
                schema_src: TREASURY_SCHEMA,
                event_schema_src: Some(TREASURY_EVENTS),
                providers_src: None,
            },
            full_decisions: 384,
            stream_fn: stream_enterprise_treasury,
        },
    ]
}

// ---------------------------------------------------------------------------
// Section 5: Per-Policy Evaluation, Group Rollups & JSON Export
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct CaseEvalOutput {
    id: String,
    group: PolicyGroup,
    total_stream_events: usize,
    total_events: usize,
    native_allow_events: usize,
    native_deny_events: usize,
    ceiling_false_blocks: usize,
    naive_false_blocks: usize,
    ceiling_filtered: usize,
    naive_filtered: usize,
    temporal_eval_calls_native: usize,
    temporal_eval_calls_ceiling: usize,
    ceiling_deny_filter_rate: f64,
    naive_deny_filter_rate: f64,
    filter_rate_gain_over_naive_pp: f64,
    p1: PipelineBenchStats,
    p2: PipelineBenchStats,
    p3: PipelineBenchStats,
    export_timing: TimingStats,
    ceiling_policy_rules: usize,
    ceiling_policy_bytes: usize,
    ceiling_strict_valid: bool,
    json: JsonValue,
}

async fn export_ceiling_once(
    bundle: &CompiledDogwoodBundle,
    cedar_schema: &CedarSchema,
    budget: &AccessSummaryBudget,
    cfg: &AnalysisConfig,
) -> (String, CedarPolicySet, usize, bool) {
    let may_results = summarize_access(bundle, SigmaKind::May, budget, cfg)
        .await
        .expect("summarize_access(SigmaKind::May) must succeed");
    let may_cubes: usize = may_results.iter().map(|r| r.cubes.len()).sum();
    let any_truncated = may_results.iter().any(|r| r.truncated);
    let ceil_src = export_static_projection_ceiling_with_schema(&may_results, cedar_schema)
        .expect("export_static_projection_ceiling_with_schema must succeed");
    let ceil_pset = CedarPolicySet::from_str(&ceil_src).unwrap_or_else(|e| {
        panic!("exported ceiling must parse as Cedar PolicySet: {e}\n{ceil_src}")
    });
    (ceil_src, ceil_pset, may_cubes, any_truncated)
}

async fn evaluate_case(
    case: &CeilingRuntimeCase,
    n_decisions: usize,
    runtime_warmup: usize,
    runtime_runs: usize,
    export_warmup: usize,
    export_fast_runs: usize,
    export_slow_runs: usize,
) -> CaseEvalOutput {
    let cfg = eval_config();
    let budget = AccessSummaryBudget::default();
    let (policy_src, schema_src, ev_src, prov_src, policy_rel) = case.load_sources();
    let has_providers = prov_src.is_some();

    let bundle = compile_dogwood(
        &schema_src,
        ev_src.as_deref(),
        prov_src.as_deref(),
        &policy_src,
        &cfg,
    )
    .unwrap_or_else(|e| panic!("failed compiling case {}: {e}", case.id));
    let lowered = bundle.lowered();
    let (cedar_schema, _) = CedarSchema::from_cedarschema_str(&schema_src)
        .unwrap_or_else(|e| panic!("schema parse failed for {}: {e}", case.id));

    let tier = classify_bundle(&bundle, &cfg)
        .map(|c| format!("{:?}", c.tier))
        .unwrap_or_else(|e| format!("ClassifyError({e})"));
    let rule_count = lowered.rules().count();
    let temporal_leaf_count = lowered.temporal_fields().count();
    let env_count = bundle.envs().len();

    // 1. Measure SA + Cedar ceiling export (1 warmup + 5/10 measured runs)
    let mut warmup_ms = 0.0f64;
    let mut ceiling_src = String::new();
    let mut ceiling_pset = CedarPolicySet::new();
    let mut sa_may_cubes = 0usize;
    let mut sa_truncated = false;
    for w in 0..export_warmup {
        let t0 = Instant::now();
        let (src, pset, cubes, trunc) =
            export_ceiling_once(&bundle, &cedar_schema, &budget, &cfg).await;
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        if w == 0 {
            warmup_ms = ms;
        }
        ceiling_src = src;
        ceiling_pset = pset;
        sa_may_cubes = cubes;
        sa_truncated = trunc;
    }

    let export_runs = if warmup_ms < EXPORT_FAST_THRESHOLD_MS {
        export_fast_runs
    } else {
        export_slow_runs
    };
    let mut export_samples_ms = Vec::with_capacity(export_runs);
    for _ in 0..export_runs {
        let t0 = Instant::now();
        let (src, pset, cubes, trunc) =
            export_ceiling_once(&bundle, &cedar_schema, &budget, &cfg).await;
        export_samples_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        ceiling_src = src;
        ceiling_pset = pset;
        sa_may_cubes = cubes;
        sa_truncated = trunc;
    }
    let export_timing = TimingStats::from_samples(export_samples_ms);
    let ceiling_strict_valid = validate_cedar_ceiling_strict(&schema_src, &ceiling_src).is_ok();
    assert!(
        ceiling_strict_valid,
        "case {}: exported ceiling failed strict Cedar validation:\n{ceiling_src}",
        case.id
    );
    let ceiling_policy_rules = ceiling_pset.policies().count();
    let ceiling_policy_bytes = ceiling_src.len();

    // 2. Build Naive Stripped-Static Cedar Filter
    let (naive_src, naive_pset) = build_naive_stripped_static_policy_set(lowered);
    let naive_policy_rules = naive_pset.policies().count();
    let naive_policy_bytes = naive_src.len();

    // 3. Build deterministic event stream
    let events = (case.stream_fn)(n_decisions);
    let total_stream_events = events.len();

    // 4. Untimed strict verification pass across all 3 pipelines
    let v1 = run_verified_pipeline(lowered, &events, None, &cfg);
    let v2 = run_verified_pipeline(lowered, &events, Some(&naive_pset), &cfg);
    let v3 = run_verified_pipeline(lowered, &events, Some(&ceiling_pset), &cfg);

    assert_eq!(
        v1.submit_errors, 0,
        "case {}: native Dogwood had {} submit errors",
        case.id, v1.submit_errors
    );
    assert_eq!(
        v1.cedar_runtime_errors, 0,
        "case {}: native Dogwood had {} Cedar runtime errors",
        case.id, v1.cedar_runtime_errors
    );
    assert_eq!(
        v1.decisions.len(),
        n_decisions,
        "case {}: expected {} decision events, got {}",
        case.id,
        n_decisions,
        v1.decisions.len()
    );

    // Hard check: zero false blocks on native Allow (both naive & ceiling)
    let mut naive_false_blocks = 0usize;
    let mut ceiling_false_blocks = 0usize;
    for (idx, ((&d1, &d2), &d3)) in v1
        .decisions
        .iter()
        .zip(&v2.decisions)
        .zip(&v3.decisions)
        .enumerate()
    {
        if d1 == DecisionKind::Allow && d2 != DecisionKind::Allow {
            naive_false_blocks += 1;
        }
        if d1 == DecisionKind::Allow && d3 != DecisionKind::Allow {
            ceiling_false_blocks += 1;
        }
        assert_eq!(
            d1, d2,
            "case {} event {idx}: Pipeline 1 vs Pipeline 2 verdict diverged ({d1:?} != {d2:?})",
            case.id
        );
        assert_eq!(
            d1, d3,
            "case {} event {idx}: Pipeline 1 vs Pipeline 3 verdict diverged ({d1:?} != {d3:?})",
            case.id
        );
    }
    assert_eq!(
        naive_false_blocks, 0,
        "case {}: naive stripped filter had {} FALSE BLOCKS on native Allow!",
        case.id, naive_false_blocks
    );
    assert_eq!(
        ceiling_false_blocks, 0,
        "case {}: Grimsel ceiling had {} FALSE BLOCKS on native Allow!",
        case.id, ceiling_false_blocks
    );

    // Hard check: 100% identical history ingestion & final temporal state!
    assert_eq!(
        v1.observed_log, v2.observed_log,
        "case {}: Pipeline 1 vs Pipeline 2 observed history diverged!",
        case.id
    );
    assert_eq!(
        v1.observed_log, v3.observed_log,
        "case {}: Pipeline 1 vs Pipeline 3 observed history diverged!",
        case.id
    );
    assert_eq!(
        v1.final_temporal_bindings, v2.final_temporal_bindings,
        "case {}: Pipeline 1 vs Pipeline 2 final temporal state diverged!",
        case.id
    );
    assert_eq!(
        v1.final_temporal_bindings, v3.final_temporal_bindings,
        "case {}: Pipeline 1 vs Pipeline 3 final temporal state diverged!",
        case.id
    );

    // Confirm short-circuited denials genuinely skipped temporal leaf evaluation
    assert_eq!(
        v1.temporal_eval_calls, n_decisions,
        "case {}: native pipeline must evaluate temporal engine on every decision",
        case.id
    );
    assert_eq!(
        v2.temporal_eval_calls,
        n_decisions - v2.static_filtered_count,
        "case {}: naive pipeline temporal eval call count mismatch",
        case.id
    );
    assert_eq!(
        v3.temporal_eval_calls,
        n_decisions - v3.static_filtered_count,
        "case {}: ceiling pipeline temporal eval call count mismatch",
        case.id
    );

    let native_allow_events = v1
        .decisions
        .iter()
        .filter(|&&d| d == DecisionKind::Allow)
        .count();
    let native_deny_events = n_decisions - native_allow_events;
    assert!(
        native_deny_events > 0,
        "case {}: stream must include native Deny events",
        case.id
    );

    let ceiling_deny_filter_rate = v3.static_filtered_count as f64 / native_deny_events as f64;
    let naive_deny_filter_rate = v2.static_filtered_count as f64 / native_deny_events as f64;
    let filter_rate_gain_over_naive_pp =
        (ceiling_deny_filter_rate - naive_deny_filter_rate) * 100.0;

    // 5. Multi-sample interleaved timed runtime benchmark across all 3 pipelines (1 warmup + 10 runs)
    let (p1, p2, p3) = benchmark_three_pipelines(
        lowered,
        &events,
        n_decisions,
        native_allow_events,
        &naive_pset,
        &ceiling_pset,
        &cfg,
        runtime_warmup,
        runtime_runs,
    );

    let median_speedup = if p3.median_us > 0.0 {
        p1.median_us / p3.median_us
    } else {
        1.0
    };
    let p95_speedup = if p3.p95_us > 0.0 {
        p1.p95_us / p3.p95_us
    } else {
        1.0
    };
    let mean_speedup = if p3.mean_us > 0.0 {
        p1.mean_us / p3.mean_us
    } else {
        1.0
    };
    let throughput_speedup_vs_native = if p1.throughput_req_per_sec > 0.0 {
        p3.throughput_req_per_sec / p1.throughput_req_per_sec
    } else {
        1.0
    };
    let throughput_speedup_vs_naive = if p2.throughput_req_per_sec > 0.0 {
        p3.throughput_req_per_sec / p2.throughput_req_per_sec
    } else {
        1.0
    };

    let temporal_eval_calls_saved = v1.temporal_eval_calls - v3.temporal_eval_calls;

    let entry_json = json!({
        "id": case.id,
        "group": case.group.as_str(),
        "source_group": case.source_group,
        "policy_path": policy_rel,
        "pattern": case.pattern,
        "rule_count": rule_count,
        "temporal_leaf_count": temporal_leaf_count,
        "env_count": env_count,
        "tier": tier,
        "has_providers": has_providers,
        "equivalence_verification": {
            "verdict_sequence_100pct_identical": true,
            "history_ingestion_100pct_identical": true,
            "final_temporal_state_100pct_identical": true,
            "temporal_eval_calls_native": v1.temporal_eval_calls,
            "temporal_eval_calls_naive": v2.temporal_eval_calls,
            "temporal_eval_calls_ceiling": v3.temporal_eval_calls,
            "temporal_eval_calls_saved_by_ceiling": temporal_eval_calls_saved,
            "temporal_eval_calls_saved_rate": rate_opt(temporal_eval_calls_saved, v1.temporal_eval_calls),
        },
        "filtering": {
            "total_stream_events": total_stream_events,
            "total_events": n_decisions,
            "native_allow_events": native_allow_events,
            "native_deny_events": native_deny_events,
            "false_blocks_on_native_allow": ceiling_false_blocks,
            "naive_false_blocks_on_native_allow": naive_false_blocks,
            "naive_static_deny_filtered_events": v2.static_filtered_count,
            "ceiling_static_deny_filtered_events": v3.static_filtered_count,
            "ceiling_deny_filter_rate": round4(ceiling_deny_filter_rate),
            "naive_stripped_deny_filter_rate": round4(naive_deny_filter_rate),
            "filter_rate_gain_over_naive_pp": round3(filter_rate_gain_over_naive_pp),
            "total_traffic_short_circuited_rate": rate_opt(v3.static_filtered_count, n_decisions),
            "naive_traffic_short_circuited_rate": rate_opt(v2.static_filtered_count, n_decisions),
        },
        "runtime_performance": {
            "pipeline1_native_dogwood": p1.to_json(),
            "pipeline2_naive_stripped": p2.to_json(),
            "pipeline3_grimsel_ceiling": p3.to_json(),
            "ceiling_vs_native_median_speedup": round3(median_speedup),
            "ceiling_vs_native_p95_speedup": round3(p95_speedup),
            "ceiling_vs_native_mean_speedup": round3(mean_speedup),
            "ceiling_vs_native_throughput_speedup": round3(throughput_speedup_vs_native),
            "ceiling_vs_naive_throughput_speedup": round3(throughput_speedup_vs_naive),
        },
        "export_cost": {
            "export_time_ms": export_timing.to_ms_json(),
            "ceiling_policy_rules": ceiling_policy_rules,
            "ceiling_policy_bytes": ceiling_policy_bytes,
            "ceiling_strict_schema_valid": ceiling_strict_valid,
            "naive_policy_rules": naive_policy_rules,
            "naive_policy_bytes": naive_policy_bytes,
            "sa_may_cubes": sa_may_cubes,
            "sa_truncated": sa_truncated,
        },
    });

    CaseEvalOutput {
        id: case.id.to_string(),
        group: case.group,
        total_stream_events,
        total_events: n_decisions,
        native_allow_events,
        native_deny_events,
        ceiling_false_blocks,
        naive_false_blocks,
        ceiling_filtered: v3.static_filtered_count,
        naive_filtered: v2.static_filtered_count,
        temporal_eval_calls_native: v1.temporal_eval_calls,
        temporal_eval_calls_ceiling: v3.temporal_eval_calls,
        ceiling_deny_filter_rate,
        naive_deny_filter_rate,
        filter_rate_gain_over_naive_pp,
        p1,
        p2,
        p3,
        export_timing,
        ceiling_policy_rules,
        ceiling_policy_bytes,
        ceiling_strict_valid,
        json: entry_json,
    }
}

fn aggregate_group(label: &str, items: &[&CaseEvalOutput]) -> JsonValue {
    assert!(
        !items.is_empty(),
        "aggregate_group({label}) requires >= 1 policy"
    );
    let n = items.len();
    let total_stream_events: usize = items.iter().map(|i| i.total_stream_events).sum();
    let total_events: usize = items.iter().map(|i| i.total_events).sum();
    let native_allow_events: usize = items.iter().map(|i| i.native_allow_events).sum();
    let native_deny_events: usize = items.iter().map(|i| i.native_deny_events).sum();
    let ceiling_false_blocks: usize = items.iter().map(|i| i.ceiling_false_blocks).sum();
    let naive_false_blocks: usize = items.iter().map(|i| i.naive_false_blocks).sum();
    let ceiling_filtered: usize = items.iter().map(|i| i.ceiling_filtered).sum();
    let naive_filtered: usize = items.iter().map(|i| i.naive_filtered).sum();
    let temporal_native: usize = items.iter().map(|i| i.temporal_eval_calls_native).sum();
    let temporal_ceiling: usize = items.iter().map(|i| i.temporal_eval_calls_ceiling).sum();

    let micro_ceiling_rate = ceiling_filtered as f64 / native_deny_events as f64;
    let micro_naive_rate = naive_filtered as f64 / native_deny_events as f64;
    let micro_gain_pp = (micro_ceiling_rate - micro_naive_rate) * 100.0;

    let macro_ceiling_rate = items
        .iter()
        .map(|i| i.ceiling_deny_filter_rate)
        .sum::<f64>()
        / n as f64;
    let macro_naive_rate = items.iter().map(|i| i.naive_deny_filter_rate).sum::<f64>() / n as f64;
    let macro_gain_pp = (macro_ceiling_rate - macro_naive_rate) * 100.0;

    // Pooled per-decision latencies across all policies in this group
    let mut p1_lat = Vec::new();
    let mut p2_lat = Vec::new();
    let mut p3_lat = Vec::new();
    let mut p1_stream_ms_sum = 0.0f64;
    let mut p2_stream_ms_sum = 0.0f64;
    let mut p3_stream_ms_sum = 0.0f64;
    for item in items {
        p1_lat.extend_from_slice(&item.p1.all_decision_latencies_us);
        p2_lat.extend_from_slice(&item.p2.all_decision_latencies_us);
        p3_lat.extend_from_slice(&item.p3.all_decision_latencies_us);
        p1_stream_ms_sum += item.p1.stream_decision_median_ms;
        p2_stream_ms_sum += item.p2.stream_decision_median_ms;
        p3_stream_ms_sum += item.p3.stream_decision_median_ms;
    }
    let p1_s = TimingStats::from_samples(p1_lat);
    let p2_s = TimingStats::from_samples(p2_lat);
    let p3_s = TimingStats::from_samples(p3_lat);

    let p1_tput = (total_events as f64) / (p1_stream_ms_sum / 1000.0);
    let p2_tput = (total_events as f64) / (p2_stream_ms_sum / 1000.0);
    let p3_tput = (total_events as f64) / (p3_stream_ms_sum / 1000.0);

    let export_medians: Vec<f64> = items.iter().map(|i| i.export_timing.median).collect();
    let export_summary = TimingStats::from_samples(export_medians.clone());
    let total_export_ms: f64 = export_medians.iter().sum();

    let rules_vec: Vec<f64> = items
        .iter()
        .map(|i| i.ceiling_policy_rules as f64)
        .collect();
    let bytes_vec: Vec<f64> = items
        .iter()
        .map(|i| i.ceiling_policy_bytes as f64)
        .collect();
    let rules_s = TimingStats::from_samples(rules_vec);
    let bytes_s = TimingStats::from_samples(bytes_vec);

    json!({
        "group": label,
        "policy_count": n,
        "total_stream_events": total_stream_events,
        "total_events": total_events,
        "native_allow_events": native_allow_events,
        "native_deny_events": native_deny_events,
        "false_blocks_on_native_allow": ceiling_false_blocks,
        "naive_false_blocks_on_native_allow": naive_false_blocks,
        "naive_static_deny_filtered_events": naive_filtered,
        "ceiling_static_deny_filtered_events": ceiling_filtered,
        "ceiling_deny_filter_rate": round4(micro_ceiling_rate),
        "naive_stripped_deny_filter_rate": round4(micro_naive_rate),
        "filter_rate_gain_over_naive_pp": round3(micro_gain_pp),
        "macro_avg_ceiling_deny_filter_rate": round4(macro_ceiling_rate),
        "macro_avg_naive_stripped_deny_filter_rate": round4(macro_naive_rate),
        "macro_avg_filter_rate_gain_over_naive_pp": round3(macro_gain_pp),
        "total_traffic_short_circuited_rate": rate_opt(ceiling_filtered, total_events),
        "naive_traffic_short_circuited_rate": rate_opt(naive_filtered, total_events),
        "temporal_eval_calls_saved_rate": rate_opt(temporal_native - temporal_ceiling, temporal_native),
        "runtime_performance": {
            "pipeline1_native_dogwood": {
                "median_us": round3(p1_s.median),
                "p95_us": round3(p1_s.p95),
                "mean_us": round3(p1_s.mean),
                "iqr_us": round3(p1_s.iqr),
                "throughput_req_per_sec": round3(p1_tput),
            },
            "pipeline2_naive_stripped": {
                "median_us": round3(p2_s.median),
                "p95_us": round3(p2_s.p95),
                "mean_us": round3(p2_s.mean),
                "iqr_us": round3(p2_s.iqr),
                "throughput_req_per_sec": round3(p2_tput),
            },
            "pipeline3_grimsel_ceiling": {
                "median_us": round3(p3_s.median),
                "p95_us": round3(p3_s.p95),
                "mean_us": round3(p3_s.mean),
                "iqr_us": round3(p3_s.iqr),
                "throughput_req_per_sec": round3(p3_tput),
            },
            "ceiling_vs_native_median_speedup": round3(p1_s.median / p3_s.median),
            "ceiling_vs_native_p95_speedup": round3(p1_s.p95 / p3_s.p95),
            "ceiling_vs_native_mean_speedup": round3(p1_s.mean / p3_s.mean),
            "ceiling_vs_native_throughput_speedup": round3(p3_tput / p1_tput),
            "ceiling_vs_naive_throughput_speedup": round3(p3_tput / p2_tput),
        },
        "export_cost": {
            "median_export_time_ms": round3(export_summary.median),
            "iqr_export_time_ms": round3(export_summary.iqr),
            "total_export_time_ms": round3(total_export_ms),
            "median_ceiling_policy_rules": round3(rules_s.median),
            "median_ceiling_policy_bytes": round3(bytes_s.median),
            "all_ceilings_strict_schema_valid": items.iter().all(|i| i.ceiling_strict_valid),
        },
    })
}

// ---------------------------------------------------------------------------
// Section 6: Fast Unit Tests & Full Release Evaluation Entry
// ---------------------------------------------------------------------------

#[tokio::test]
async fn unit_history_recording_and_verdict_equivalence_across_three_pipelines() {
    let suite = build_benchmark_suite();
    let targets = [
        "blog_oss_03_transfer_rate_limit",
        "ac_banking_01_transfer_integrity_freshness",
        "dw_01_desk_governance",
    ];
    for id in targets {
        let case = suite
            .iter()
            .find(|c| c.id == id)
            .unwrap_or_else(|| panic!("missing case {id}"));
        let out = evaluate_case(case, 36, 1, 2, 1, 1, 1).await;
        assert_eq!(out.ceiling_false_blocks, 0);
        assert_eq!(out.naive_false_blocks, 0);
        assert!(out.ceiling_strict_valid);
        assert!(
            out.native_allow_events > 0,
            "{id} should have native Allow events"
        );
        assert!(
            out.native_deny_events > 0,
            "{id} should have native Deny events"
        );
    }
}

#[tokio::test]
async fn unit_semantic_ceiling_beats_naive_stripped_with_zero_false_blocks() {
    let suite = build_benchmark_suite();
    for id in [
        "dw_04_read_heartbeat_since_login_30s",
        "enterprise_treasury_temporal_static_interaction",
    ] {
        let case = suite
            .iter()
            .find(|c| c.id == id)
            .unwrap_or_else(|| panic!("missing case {id}"));
        let out = evaluate_case(case, 60, 1, 2, 1, 1, 1).await;
        assert_eq!(out.ceiling_false_blocks, 0);
        assert_eq!(out.naive_false_blocks, 0);
        assert!(
            out.filter_rate_gain_over_naive_pp > 10.0,
            "case {id}: expected Grimsel ceiling to beat naive stripped static filter by >10pp, got {:.2}pp (ceiling={:.2}%, naive={:.2}%)",
            out.filter_rate_gain_over_naive_pp,
            out.ceiling_deny_filter_rate * 100.0,
            out.naive_deny_filter_rate * 100.0
        );
    }
}

#[tokio::test]
async fn unit_pure_temporal_honest_zero_filter_and_mixed_nonzero_filter() {
    let suite = build_benchmark_suite();
    let pure = suite
        .iter()
        .find(|c| c.id == "ac_banking_04_transfer_rate_limit")
        .unwrap();
    let pure_out = evaluate_case(pure, 36, 1, 2, 1, 1, 1).await;
    assert_eq!(pure_out.ceiling_false_blocks, 0);
    assert_eq!(
        pure_out.ceiling_filtered, 0,
        "pure temporal rate-limit policy must honestly show 0 static deny filtering"
    );

    let mixed = suite
        .iter()
        .find(|c| c.id == "box_01_agentcore_shipment_workflow")
        .unwrap();
    let mixed_out = evaluate_case(mixed, 48, 1, 2, 1, 1, 1).await;
    assert_eq!(mixed_out.ceiling_false_blocks, 0);
    assert!(
        mixed_out.ceiling_deny_filter_rate > 0.50,
        "mixed shipment workflow policy should filter >50% of denials statically, got {:.2}%",
        mixed_out.ceiling_deny_filter_rate * 100.0
    );
}

#[tokio::test]
#[ignore = "Full release runtime evaluation across 18 policies; run with --release -- --ignored --exact eval_ceiling_runtime_full_and_export_json --nocapture"]
async fn eval_ceiling_runtime_full_and_export_json() {
    let wall_t0 = Instant::now();
    let suite = build_benchmark_suite();
    assert!(
        (16..=20).contains(&suite.len()),
        "suite size must be in 16..=20, got {}",
        suite.len()
    );

    let mut outputs = Vec::with_capacity(suite.len());
    for case in &suite {
        let out = evaluate_case(
            case,
            case.full_decisions,
            RUNTIME_WARMUP_RUNS,
            RUNTIME_MEASURED_RUNS,
            EXPORT_WARMUP_RUNS,
            EXPORT_FAST_MEASURED_RUNS,
            EXPORT_SLOW_MEASURED_RUNS,
        )
        .await;
        println!(
            "[{:21}] {:46} ev={:3} deny={:3} ceil={:5.1}% naive={:5.1}% gain={:+6.1}pp | med_us: P1={:6.2} P2={:6.2} P3={:6.2} ({:.2}x) | exp={:6.1}ms ({}r/{}B)",
            case.group.as_str(),
            out.id,
            out.total_events,
            out.native_deny_events,
            out.ceiling_deny_filter_rate * 100.0,
            out.naive_deny_filter_rate * 100.0,
            out.filter_rate_gain_over_naive_pp,
            out.p1.median_us,
            out.p2.median_us,
            out.p3.median_us,
            out.p1.median_us / out.p3.median_us,
            out.export_timing.median,
            out.ceiling_policy_rules,
            out.ceiling_policy_bytes,
        );
        outputs.push(out);
    }

    let all_refs: Vec<&CaseEvalOutput> = outputs.iter().collect();
    let pure_refs: Vec<&CaseEvalOutput> = outputs
        .iter()
        .filter(|o| o.group == PolicyGroup::PureTemporal)
        .collect();
    let mixed_refs: Vec<&CaseEvalOutput> = outputs
        .iter()
        .filter(|o| o.group == PolicyGroup::StaticTemporalMixed)
        .collect();

    let summary_all = aggregate_group("all", &all_refs);
    let summary_pure = aggregate_group("pure_temporal", &pure_refs);
    let summary_mixed = aggregate_group("static_temporal_mixed", &mixed_refs);

    let wall_secs = wall_t0.elapsed().as_secs_f64();
    let report = json!({
        "benchmark": "grimsel_ceiling_runtime_filtering_value",
        "version": "1.0.0",
        "environment": capture_environment(),
        "total_wall_clock_secs": round3(wall_secs),
        "history_consistency_contract": "All three pipelines enforce identical event conformance and InMemoryTemporalEngine::try_observe history updates on every decision and non-decision event; static pre-filter Deny skips only temporal leaf evaluation, provider execution, and full Dogwood policy evaluation, verified 100% identical in verdict sequence, observed history, and final temporal bindings.",
        "summary": {
            "all": summary_all,
            "pure_temporal": summary_pure,
            "static_temporal_mixed": summary_mixed,
        },
        "policies": outputs.iter().map(|o| o.json.clone()).collect::<Vec<_>>(),
    });

    let serialized = serde_json::to_string_pretty(&report).expect("serialize JSON report");
    assert!(
        !serialized.contains("/home/"),
        "JSON output must not contain local absolute home paths"
    );

    let out_path = match std::env::var("GRIMSEL_CEILING_RUNTIME_OUT") {
        Ok(p) if !p.trim().is_empty() => PathBuf::from(p),
        _ => repo_root().join(DEFAULT_OUTPUT_REL_PATH),
    };
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("create output parent dir");
    }
    fs::write(&out_path, format!("{serialized}\n")).expect("write ceiling runtime JSON report");

    println!("\n=== Summary (wall clock: {:.2}s) ===", wall_secs);
    for (name, s) in [
        ("ALL", &report["summary"]["all"]),
        ("PURE_TEMPORAL", &report["summary"]["pure_temporal"]),
        (
            "STATIC_TEMPORAL_MIXED",
            &report["summary"]["static_temporal_mixed"],
        ),
    ] {
        println!(
            "{:22} policies={:2} events={:4} denies={:4} false_blocks={} ceil_filter={:5.2}% naive_filter={:5.2}% gain={:+6.2}pp | med_us P1={:6.2} P3={:6.2} ({:.2}x) | p95_us P1={:6.2} P3={:6.2} ({:.2}x) | tput P1={:8.1} P3={:8.1} req/s ({:.2}x)",
            name,
            s["policy_count"].as_u64().unwrap(),
            s["total_events"].as_u64().unwrap(),
            s["native_deny_events"].as_u64().unwrap(),
            s["false_blocks_on_native_allow"].as_u64().unwrap(),
            s["ceiling_deny_filter_rate"].as_f64().unwrap() * 100.0,
            s["naive_stripped_deny_filter_rate"].as_f64().unwrap() * 100.0,
            s["filter_rate_gain_over_naive_pp"].as_f64().unwrap(),
            s["runtime_performance"]["pipeline1_native_dogwood"]["median_us"]
                .as_f64()
                .unwrap(),
            s["runtime_performance"]["pipeline3_grimsel_ceiling"]["median_us"]
                .as_f64()
                .unwrap(),
            s["runtime_performance"]["ceiling_vs_native_median_speedup"]
                .as_f64()
                .unwrap(),
            s["runtime_performance"]["pipeline1_native_dogwood"]["p95_us"]
                .as_f64()
                .unwrap(),
            s["runtime_performance"]["pipeline3_grimsel_ceiling"]["p95_us"]
                .as_f64()
                .unwrap(),
            s["runtime_performance"]["ceiling_vs_native_p95_speedup"]
                .as_f64()
                .unwrap(),
            s["runtime_performance"]["pipeline1_native_dogwood"]["throughput_req_per_sec"]
                .as_f64()
                .unwrap(),
            s["runtime_performance"]["pipeline3_grimsel_ceiling"]["throughput_req_per_sec"]
                .as_f64()
                .unwrap(),
            s["runtime_performance"]["ceiling_vs_native_throughput_speedup"]
                .as_f64()
                .unwrap(),
        );
    }
}
