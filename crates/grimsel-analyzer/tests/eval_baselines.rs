//! Independent External AWS/Dogwood Corpus Evaluation & Three Independent Baselines (T3).
//!
//! Directly supports RQ5, RQ6, and RQ7:
//! - RQ5: Global unbounded proof gain over upstream `cedar-policy-symcc` + internal static SA
//!        ablation (Baseline 1) and fixed-K Bounded Model Checking `K in {2, 4, 8, 16}` (Baseline 2).
//! - RQ6: Support rate, certified decidability routing coverage, proven cold-start separation,
//!        schema-validated ceiling export, and static defect diagnostics on independent external
//!        AWS AgentCore / Strands Box / Dogwood policies (`fixtures/external_aws_agentcore/`,
//!        strictly separated from 320 deduplicated systematic parameter/structure stress variants).
//! - RQ7: Over-approximation precision & slack attribution for `Sigma_zero`, `Sigma_may`,
//!        `Sigma_cond`, and exported Cedar ceilings via a 100%-exhaustive finite-domain ground-truth
//!        oracle over 108 unique policies (Baseline 3), jointly verifying 0 false negatives,
//!        independent M1/M2 minimality on the exact finite domain, and Theorem 3.4 zero-query
//!        projection set equivalence (strictly separated from pure-Cedar reuse).
//!
//! Normal unit & smoke tests:
//!   `cargo test -p grimsel-analyzer --test eval_baselines`
//! Full release evaluation (writes `docs/benchmarks/baselines.json` or `$GRIMSEL_BASELINES_OUT`):
//!   `cargo test --release -p grimsel-analyzer --test eval_baselines -- --ignored --exact eval_all_baselines_and_export_json --nocapture`

#![recursion_limit = "256"]
#![allow(
    clippy::collapsible_if,
    clippy::doc_overindented_list_items,
    clippy::too_many_arguments,
    clippy::type_complexity,
    clippy::wrong_self_convention
)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::future::Future;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use cedar_policy::{
    Authorizer as CedarAuthorizer, Context as CedarContext, Decision as CedarDecision, Effect,
    Entities as CedarEntities, EntityUid, PolicySet as CedarPolicySet, Request as CedarRequest,
    Schema as CedarSchema, ValidationMode, Validator as CedarValidator,
};
use cedar_policy_symcc::{
    CedarSymCompiler, CompiledPolicySet as UpstreamCompiledPolicySet, term_factory,
};
use dogwood_language::engine::{InMemoryTemporalEngine, TemporalEngine};
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, CmpOp, Condition, ConditionKind, Predicate as TemporalPredicate,
    Term as TemporalTerm, WithinSpec,
};
use dogwood_language::{
    Authorizer as DogwoodAuthorizer, Event, PolicySchema, ProviderDeclarations, ServiceSchema,
    Value,
};
use grimsel_analyzer::perimeter::run_static_defect_checks_with_warnings;
use grimsel_analyzer::report::{DefectFinding, DefectKind};
use grimsel_analyzer::sa::{
    AccessSummaryBudget, AccessSummaryResult, CeilingExportOptions, CubeStatus, DimensionTrace,
    EnvTrace, MinimalityMode, SaTraceReport, SigmaKind, SummaryCube, TOP_LABEL,
    export_ceiling_with_options, export_static_projection_ceiling_with_schema, summarize_access,
    summarize_all_tiers_with_trace,
};
use grimsel_symcc::encoder::tier3::{Tier3EncodedMeta, encode_tier3_bounded};
use grimsel_symcc::encoder::{
    CedarBridge, EventUniverse, SmtEmitter, SymPayload, SymVal, TemporalSort,
    build_cedar_anchor_plan, emit_dual_side_cedar_bridge, emit_provider_constraints,
};
use grimsel_symcc::sexpr::{
    TopLevelItem, collect_literal_entities_from_items, decode_smt_string,
    index_cedar_items_with_schema, rename_cedar_block,
};
use grimsel_symcc::{
    AnalysisConfig, BoundCertificate, CheckOutcome, ClockDiscipline, CompiledBaseScript,
    CompiledDogwoodBundle, Cvc5ProcessConfig, DecidableFragment, DecisionKind, DecisionMode,
    DeploymentSchedule, JoinedProxySolver, ProxyCheckResult, ReplayVerifier, RequestEnvSummary,
    TierLevel, TraceWitness, WitnessStatus, apply_decision_mode, capture_cedar_block,
    check_always_denies, check_disjoint, check_equivalent, check_implies, classify_bundle,
    resolve_cvc5_path,
};
use serde::Deserialize;
use serde_json::{Value as JsonValue, json};

const EVAL_SOLVER_TIMEOUT_MS: u64 = 12_000;
const BMC_SOLVER_TIMEOUT_MS: u64 = 12_000;
const LIBRARY_DEFAULT_SOLVER_TIMEOUT_MS: u64 = 60_000;
const WARMUP_RUNS: usize = 1;
const DEFAULT_MIN_MEASURED_RUNS: usize = 5;
const DEFAULT_FAST_MEASURED_RUNS: usize = 10;
const FAST_CASE_THRESHOLD_MS: f64 = 250.0;
const BMC_KS: [usize; 6] = [2, 4, 8, 16, 20, 32];

// ---------------------------------------------------------------------------
// Section 0: Shared Environment Metadata (T03-13), Statistics & Helpers
// ---------------------------------------------------------------------------

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn external_corpus_dir() -> PathBuf {
    repo_root().join("fixtures/external_aws_agentcore")
}

fn eval_config() -> AnalysisConfig {
    AnalysisConfig {
        solver_timeout_ms: EVAL_SOLVER_TIMEOUT_MS,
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

#[derive(Debug, Clone, Copy)]
struct EvalSamplingConfig {
    warmup_runs: usize,
    min_runs: usize,
    fast_runs: usize,
    fast_threshold_ms: f64,
    is_smoke: bool,
}

impl EvalSamplingConfig {
    fn smoke() -> Self {
        Self {
            warmup_runs: 0,
            min_runs: 1,
            fast_runs: 1,
            fast_threshold_ms: FAST_CASE_THRESHOLD_MS,
            is_smoke: true,
        }
    }

    fn from_env() -> Self {
        if std::env::var("EVAL_SMOKE").ok().as_deref() == Some("1") {
            return Self::smoke();
        }
        let min_runs = std::env::var("EVAL_MIN_RUNS")
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
            .map(|n| n.max(1))
            .unwrap_or(DEFAULT_MIN_MEASURED_RUNS);
        let fast_runs = if let Some(explicit) = std::env::var("EVAL_FAST_RUNS")
            .ok()
            .and_then(|s| s.trim().parse::<usize>().ok())
        {
            explicit.max(min_runs)
        } else if std::env::var_os("EVAL_MIN_RUNS").is_some()
            && min_runs < DEFAULT_MIN_MEASURED_RUNS
        {
            min_runs
        } else {
            DEFAULT_FAST_MEASURED_RUNS.max(min_runs)
        };
        Self {
            warmup_runs: WARMUP_RUNS,
            min_runs,
            fast_runs,
            fast_threshold_ms: FAST_CASE_THRESHOLD_MS,
            is_smoke: false,
        }
    }

    fn runs_for_warmup_ms(&self, warmup_ms: f64) -> usize {
        if self.is_smoke {
            return self.min_runs.max(1);
        }
        if warmup_ms < self.fast_threshold_ms {
            self.fast_runs
        } else {
            self.min_runs
        }
    }

    fn to_json(&self) -> JsonValue {
        json!({
            "warmup_runs": self.warmup_runs,
            "min_runs": self.min_runs,
            "fast_runs": self.fast_runs,
            "fast_threshold_ms": self.fast_threshold_ms,
            "is_smoke": self.is_smoke,
        })
    }
}

fn capture_environment(solver_timeout_ms: u64, sampling: EvalSamplingConfig) -> JsonValue {
    let lib_default_timeout = AnalysisConfig::default().solver_timeout_ms;
    assert_eq!(
        lib_default_timeout, LIBRARY_DEFAULT_SOLVER_TIMEOUT_MS,
        "AnalysisConfig::default().solver_timeout_ms must match documented 60,000 ms library default"
    );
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

    // T03-13: Distinguish command failure (`git_dirty = null`, `git_status_available = false`)
    // from an actual clean working tree (`git_dirty = false`).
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
        "single_query_solver_timeout_ms": solver_timeout_ms,
        "solver_timeout_ms": solver_timeout_ms,
        "bmc_single_query_solver_timeout_ms": BMC_SOLVER_TIMEOUT_MS,
        "bmc_solver_timeout_ms": BMC_SOLVER_TIMEOUT_MS,
        "library_default_solver_timeout_ms": lib_default_timeout,
        "timeout_disclosure": "Evaluation script explicitly overrides AnalysisConfig::default().solver_timeout_ms (60000 ms in grimsel-symcc/src/config.rs:285-302) to 12000 ms per single cvc5 query (--tlimit-per); wall_clock_ms reports end-to-end multi-query analysis latency.",
        "sampling_policy": sampling.to_json(),
        "profile": if cfg!(debug_assertions) { "debug" } else { "release" },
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

/// T03-09: Returns `None` (serialized as JSON `null`) when `den == 0` instead of silently emitting `0.0`.
fn rate_opt(num: usize, den: usize) -> Option<f64> {
    if den == 0 {
        None
    } else {
        Some(round4(num as f64 / den as f64))
    }
}

fn is_non_timeout_conservative_reason(reason: &str) -> bool {
    let low = reason.to_ascii_lowercase();
    reason.contains("UninterpretedCongruence")
        || reason.contains("conservative fallback")
        || reason.contains("conservatively downgraded")
        || reason.contains("Tier-1 over-approximation satisfiable")
        || reason.contains("platform_contract:")
        || low.contains("theory inconclusive")
        || low.contains("incomplete")
}

fn reason_indicates_timeout(text: &str) -> bool {
    if is_non_timeout_conservative_reason(text) {
        return false;
    }
    let low = text.to_ascii_lowercase();
    let trimmed = low.trim();
    low.contains("timeout")
        || low.contains("timed out")
        || low.contains("tlimit")
        || low.contains("resourceout")
        || low.contains("memout")
        || low.contains("time limit")
        || low.contains("possible --tlimit-per timeout")
        || (low.contains("cvc5 returned unknown") && !low.contains("theory inconclusive"))
        || trimmed == "solver unknown"
}

fn sa_trace_has_timeout(trace: &SaTraceReport) -> bool {
    trace.envs.iter().any(|env| {
        env.steps.iter().any(|s| {
            matches!(
                s.outcome.as_str(),
                "timeout_handoff_bfs" | "timeout_approximate"
            )
        })
    })
}

fn sa_summaries_have_timeout(summaries: &[AccessSummaryResult]) -> bool {
    summaries.iter().any(|s| {
        s.cubes
            .iter()
            .any(|c| c.note.as_deref().is_some_and(reason_indicates_timeout))
    })
}

fn check_outcome_has_timeout(o: &CheckOutcome) -> bool {
    matches!(
        o,
        CheckOutcome::Unknown { reason }
            if !o.is_conservative_unknown() && reason_indicates_timeout(reason)
    )
}

#[derive(Debug, Clone)]
struct SampleVerdict {
    verdict_key: String,
    timed_out: bool,
    non_timeout_unknown: bool,
    errored: bool,
}

impl SampleVerdict {
    fn ok(key: impl Into<String>) -> Self {
        Self {
            verdict_key: key.into(),
            timed_out: false,
            non_timeout_unknown: false,
            errored: false,
        }
    }
}

#[derive(Debug, Clone)]
struct TimingStats {
    samples_ms: Vec<f64>,
    median_ms: f64,
    iqr_ms: f64,
    min_ms: f64,
    max_ms: f64,
    mean_ms: f64,
}

impl TimingStats {
    fn from_samples(samples: Vec<f64>) -> Self {
        assert!(!samples.is_empty(), "TimingStats requires >= 1 sample");
        let mut s = samples.clone();
        s.sort_by(f64::total_cmp);
        let median_ms = percentile_sorted(&s, 0.50);
        let q1 = percentile_sorted(&s, 0.25);
        let q3 = percentile_sorted(&s, 0.75);
        let mean_ms = s.iter().sum::<f64>() / s.len() as f64;
        Self {
            samples_ms: samples,
            median_ms,
            iqr_ms: (q3 - q1).max(0.0),
            min_ms: s[0],
            max_ms: s[s.len() - 1],
            mean_ms,
        }
    }

    fn to_json(&self) -> JsonValue {
        json!({
            "median_ms": round3(self.median_ms),
            "iqr_ms": round3(self.iqr_ms),
            "min_ms": round3(self.min_ms),
            "max_ms": round3(self.max_ms),
            "mean_ms": round3(self.mean_ms),
            "samples_ms": self.samples_ms.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
        })
    }
}

#[derive(Debug, Clone)]
struct EvalTimingStats {
    timing: TimingStats,
    warmup_runs: usize,
    warmup_ms: Option<f64>,
    measured_runs: usize,
    timeout_count: usize,
    unknown_count: usize,
    error_count: usize,
    ok_count: usize,
    verdict_consistent: bool,
    distinct_verdicts: Vec<String>,
}

impl EvalTimingStats {
    fn to_json(&self) -> JsonValue {
        json!({
            "median_ms": round3(self.timing.median_ms),
            "iqr_ms": round3(self.timing.iqr_ms),
            "min_ms": round3(self.timing.min_ms),
            "max_ms": round3(self.timing.max_ms),
            "mean_ms": round3(self.timing.mean_ms),
            "samples_ms": self.timing.samples_ms.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
            "warmup_runs": self.warmup_runs,
            "warmup_ms": self.warmup_ms.map(round3),
            "measured_runs": self.measured_runs,
            "timeout_count": self.timeout_count,
            "unknown_count": self.unknown_count,
            "error_count": self.error_count,
            "ok_count": self.ok_count,
            "verdict_consistent": self.verdict_consistent,
            "distinct_verdicts": self.distinct_verdicts,
        })
    }
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    if sorted.len() == 1 {
        return sorted[0];
    }
    let idx = p * (sorted.len() - 1) as f64;
    let lo = idx.floor() as usize;
    let hi = idx.ceil() as usize;
    if lo == hi {
        sorted[lo]
    } else {
        let frac = idx - lo as f64;
        sorted[lo] * (1.0 - frac) + sorted[hi] * frac
    }
}

async fn measure_adaptive_async<T, F, Fut, C>(
    sampling: EvalSamplingConfig,
    mut f: F,
    classify: C,
) -> (EvalTimingStats, Vec<T>)
where
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
    C: Fn(&T) -> SampleVerdict,
{
    let mut warmup_ms = None;
    let mut distinct_set: BTreeSet<String> = BTreeSet::new();
    for w_idx in 0..sampling.warmup_runs {
        let wt0 = Instant::now();
        let w_res = f().await;
        let elapsed = wt0.elapsed().as_secs_f64() * 1000.0;
        if w_idx == 0 {
            warmup_ms = Some(elapsed);
        }
        distinct_set.insert(classify(&w_res).verdict_key);
    }

    let runs = sampling.runs_for_warmup_ms(warmup_ms.unwrap_or(0.0));
    let mut samples = Vec::with_capacity(runs);
    let mut results = Vec::with_capacity(runs);
    let mut timeout_count = 0usize;
    let mut unknown_count = 0usize;
    let mut error_count = 0usize;
    let mut ok_count = 0usize;

    for _ in 0..runs {
        let t0 = Instant::now();
        let res = f().await;
        let elapsed = t0.elapsed().as_secs_f64() * 1000.0;
        let v = classify(&res);
        distinct_set.insert(v.verdict_key);
        if v.timed_out {
            timeout_count += 1;
        } else if v.errored {
            error_count += 1;
        } else if v.non_timeout_unknown {
            unknown_count += 1;
        } else {
            ok_count += 1;
        }
        samples.push(elapsed);
        results.push(res);
    }

    let timing = TimingStats::from_samples(samples);
    let distinct_verdicts: Vec<String> = distinct_set.into_iter().collect();
    let stats = EvalTimingStats {
        timing,
        warmup_runs: sampling.warmup_runs,
        warmup_ms,
        measured_runs: runs,
        timeout_count,
        unknown_count,
        error_count,
        ok_count,
        verdict_consistent: distinct_verdicts.len() == 1,
        distinct_verdicts,
    };
    (stats, results)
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

fn tier_name(t: TierLevel) -> String {
    match t {
        TierLevel::Tier0ZeroHistory => "Tier0ZeroHistory".into(),
        TierLevel::Tier1AbstractOver => "Tier1AbstractOver".into(),
        TierLevel::Tier2ExactDecidable => "Tier2ExactDecidable".into(),
        TierLevel::Tier3BoundedK(k) => format!("Tier3BoundedK({k})"),
    }
}

fn fragment_name(f: Option<&DecidableFragment>) -> String {
    match f {
        None => "None".into(),
        Some(DecidableFragment::FlatMultiplicity) => "FlatMultiplicity".into(),
        Some(DecidableFragment::BapaDistinct { .. }) => "BapaDistinct".into(),
        Some(DecidableFragment::SmallTraceMem0 { .. }) => "SmallTraceMem0".into(),
        Some(DecidableFragment::PropositionalClockMonitor { .. }) => {
            "PropositionalClockMonitor".into()
        }
        Some(DecidableFragment::ParikhTerminal { .. }) => "ParikhTerminal".into(),
        Some(DecidableFragment::PropositionalAutomaton) => "PropositionalAutomaton".into(),
        Some(DecidableFragment::HorizonDensityBounded { .. }) => "HorizonDensityBounded".into(),
    }
}

fn bound_cert_name(c: Option<&BoundCertificate>) -> String {
    match c {
        None => "None".into(),
        Some(BoundCertificate::ZeroHistory) => "ZeroHistory".into(),
        Some(BoundCertificate::ConvexBox { .. }) => "ConvexBox".into(),
        Some(BoundCertificate::IntegerCone { .. }) => "IntegerCone".into(),
        Some(BoundCertificate::ExistsCountFinite { .. }) => "ExistsCountFinite".into(),
        Some(BoundCertificate::BapaDistinct { .. }) => "BapaDistinct".into(),
        Some(BoundCertificate::SmallTraceMem0 { .. }) => "SmallTraceMem0".into(),
        Some(BoundCertificate::ClockMonitorDta { .. }) => "ClockMonitorDta".into(),
        Some(BoundCertificate::ParikhTerminal { .. }) => "ParikhTerminal".into(),
        Some(BoundCertificate::HorizonDensity { .. }) => "HorizonDensity".into(),
        Some(BoundCertificate::BoundedFallback { max_history_k }) => {
            format!("BoundedFallback(K={max_history_k})")
        }
    }
}

fn outcome_label(o: &CheckOutcome) -> &'static str {
    match o {
        CheckOutcome::Proved { scope } => {
            if scope.is_unbounded_global_proof() {
                "VerifiedUnbounded"
            } else {
                "BoundedProved"
            }
        }
        CheckOutcome::Counterexample { witness } => {
            if witness.status == WitnessStatus::VerifiedReplay {
                "CounterexampleVerifiedReplay"
            } else {
                "CounterexampleUnverified"
            }
        }
        CheckOutcome::SymbolicSat { .. } => "SymbolicSat",
        CheckOutcome::Unknown { .. } => "Unknown",
    }
}

fn outcome_is_unbounded_verified(o: &CheckOutcome) -> bool {
    matches!(o, CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof())
}

fn outcome_is_replayed_counterexample(o: &CheckOutcome) -> bool {
    matches!(
        o,
        CheckOutcome::Counterexample { witness } if witness.status == WitnessStatus::VerifiedReplay
    )
}

fn outcome_replayed_trace_len(o: &CheckOutcome) -> Option<usize> {
    match o {
        CheckOutcome::Counterexample { witness }
            if witness.status == WitnessStatus::VerifiedReplay =>
        {
            Some(witness.events.len())
        }
        _ => None,
    }
}

fn outcome_symbolic_required_len(o: &CheckOutcome) -> Option<usize> {
    match o {
        CheckOutcome::SymbolicSat { required_len, .. } => usize::try_from(*required_len).ok(),
        _ => None,
    }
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
// Section 1: Independent External AWS AgentCore / Strands Box / Dogwood Corpus
// (T03-10, T03-11)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Deserialize)]
struct ExternalManifest {
    corpus: String,
    total_entries: usize,
    distinct_logical_policies: usize,
    entries: Vec<ExternalEntry>,
    #[serde(default)]
    companion_audit_fixtures: Vec<CompanionAuditFixture>,
}

#[derive(Debug, Clone, Deserialize)]
struct CompanionAuditFixture {
    id: String,
    role: String,
    excluded_from_primary_43_corpus: bool,
    paired_primary_entry_id: String,
    policy: String,
    schema: String,
    event_schema: Option<String>,
    providers: Option<String>,
    source_url: String,
    source_commit: String,
    source_path: String,
    audit_purpose: String,
}

#[derive(Debug, Clone, Deserialize)]
struct ExternalEntry {
    id: String,
    policy: String,
    schema: String,
    event_schema: Option<String>,
    providers: Option<String>,
    source_group: String,
    source_url: String,
    source_commit: String,
    source_path: String,
    pattern: String,
    adapted: bool,
    adaptation_diff: String,
    expected_compiles: bool,
    verbatim_note: String,
}

fn load_external_manifest() -> ExternalManifest {
    let raw = fs::read_to_string(external_corpus_dir().join("manifest.json"))
        .expect("read external_aws_agentcore/manifest.json");
    serde_json::from_str(&raw).expect("valid external manifest json")
}

fn compile_external_entry(
    entry: &ExternalEntry,
    cfg: &AnalysisConfig,
) -> grimsel_symcc::Result<(CompiledDogwoodBundle, String)> {
    let base = external_corpus_dir();
    let policy_src = fs::read_to_string(base.join(&entry.policy))
        .unwrap_or_else(|e| panic!("read policy {}: {e}", entry.policy));
    let schema_src = fs::read_to_string(base.join(&entry.schema))
        .unwrap_or_else(|e| panic!("read schema {}: {e}", entry.schema));
    let event_src = entry.event_schema.as_ref().map(|p| {
        fs::read_to_string(base.join(p)).unwrap_or_else(|e| panic!("read event schema {p}: {e}"))
    });
    let prov_src = entry.providers.as_ref().map(|p| {
        fs::read_to_string(base.join(p)).unwrap_or_else(|e| panic!("read providers {p}: {e}"))
    });
    let bundle = compile_dogwood(
        &schema_src,
        event_src.as_deref(),
        prov_src.as_deref(),
        &policy_src,
        cfg,
    )?;
    Ok((bundle, schema_src))
}

fn is_composed_external_view(id: &str) -> bool {
    matches!(
        id,
        "ac_banking_06_combined_full" | "ac_portfolio_07_combined_full"
    )
}

fn policy_references_leaf(policy_text: &str, leaf_id: &str) -> bool {
    let bracket_pat = format!("context[\"{leaf_id}\"]");
    if policy_text.contains(&bracket_pat) {
        return true;
    }
    let dot_pat = format!("context.{leaf_id}");
    let mut rest = policy_text;
    while let Some(pos) = rest.find(&dot_pat) {
        let after = &rest[pos + dot_pat.len()..];
        let boundary_ok = after
            .chars()
            .next()
            .is_none_or(|ch| !ch.is_ascii_alphanumeric() && ch != '_');
        if boundary_ok {
            return true;
        }
        rest = after;
    }
    false
}

#[derive(Debug, Clone)]
struct ParsedDefectWarning {
    raw: String,
    defect_kind: String,
    policy_id: Option<String>,
    leaf_id: Option<String>,
    scope: Option<String>,
    is_timeout: bool,
    is_bounded_only: bool,
    reason: String,
}

impl ParsedDefectWarning {
    fn parse(raw: &str) -> Self {
        let defect_kind = raw
            .split_once('[')
            .and_then(|(_, rest)| rest.split_once(']'))
            .map(|(k, _)| k.trim().to_string())
            .unwrap_or_else(|| "Unknown".to_string());
        let policy_id = raw.split_once("policy=").map(|(_, rest)| {
            rest.split(|c: char| c.is_whitespace() || c == ':')
                .next()
                .unwrap_or("")
                .to_string()
        });
        let leaf_id = raw.split_once("leaf=").map(|(_, rest)| {
            rest.split(|c: char| c.is_whitespace() || c == ':')
                .next()
                .unwrap_or("")
                .to_string()
        });
        let (scope, reason) = if let Some((_, rest)) = raw.split_once(" @ ") {
            if let Some((sc, r)) = rest.split_once(": ") {
                (Some(sc.trim().to_string()), r.trim().to_string())
            } else {
                (Some(rest.trim().to_string()), raw.to_string())
            }
        } else {
            (
                None,
                raw.rsplit_once(": ")
                    .map(|(_, r)| r.trim().to_string())
                    .unwrap_or_else(|| raw.to_string()),
            )
        };
        let is_timeout = reason_indicates_timeout(raw);
        let low = raw.to_ascii_lowercase();
        let is_bounded_only = !is_timeout
            && (low.contains("bounded proof only")
                || low.contains("cannot globally prove")
                || low.contains("boundedfallback")
                || low.contains("tier3boundedk"));
        Self {
            raw: raw.to_string(),
            defect_kind,
            policy_id,
            leaf_id,
            scope,
            is_timeout,
            is_bounded_only,
            reason,
        }
    }

    fn to_json(&self) -> JsonValue {
        json!({
            "defect_kind": self.defect_kind,
            "policy_id": self.policy_id,
            "leaf_id": self.leaf_id,
            "scope": self.scope,
            "is_timeout": self.is_timeout,
            "is_bounded_only": self.is_bounded_only,
            "reason": self.reason,
            "raw": self.raw,
        })
    }
}

#[derive(Debug, Clone)]
struct DefectCheckSummary {
    completed_checks: usize,
    inconclusive_checks: usize,
    total_checks: usize,
    raw_warning_count: usize,
    timeout_warning_count: usize,
    bounded_warning_count: usize,
    parsed_warnings: Vec<ParsedDefectWarning>,
}

fn summarize_defect_checks_and_warnings(
    bundle: &CompiledDogwoodBundle,
    warnings: &[String],
) -> DefectCheckSummary {
    let leaf_ids: Vec<&str> = bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    let mut obligations: BTreeSet<(String, String, Option<String>)> = BTreeSet::new();
    let mut has_static_permit = false;
    let mut temporal_permits = Vec::new();

    for policy in bundle.lowered().as_cedar().policies() {
        let pid = policy.id().to_string();
        let ptxt = policy.to_string();
        let referenced: Vec<String> = leaf_ids
            .iter()
            .filter(|lid| policy_references_leaf(&ptxt, lid))
            .map(|s| (*s).to_string())
            .collect();
        if !referenced.is_empty() {
            if referenced.len() >= 2 {
                obligations.insert(("UnsatisfiableTemporalGuard".into(), pid.clone(), None));
            }
            for lid in &referenced {
                obligations.insert((
                    "UnsatisfiableTemporalGuard".into(),
                    pid.clone(),
                    Some(lid.clone()),
                ));
                obligations.insert((
                    "RedundantTemporalGuard".into(),
                    pid.clone(),
                    Some(lid.clone()),
                ));
            }
            if policy.effect() == Effect::Permit {
                temporal_permits.push(pid.clone());
            }
        } else if policy.effect() == Effect::Permit {
            has_static_permit = true;
        }
        if policy.effect() == Effect::Forbid {
            obligations.insert(("ShadowedForbid".into(), pid, None));
        }
    }
    if has_static_permit {
        for pid in temporal_permits {
            obligations.insert((
                "UnconditionalPermitBypassingTemporalGuard".into(),
                pid,
                None,
            ));
        }
    }

    let parsed_warnings: Vec<ParsedDefectWarning> = warnings
        .iter()
        .map(|w| ParsedDefectWarning::parse(w))
        .collect();
    let mut inconclusive_units: BTreeSet<(String, String, Option<String>)> = BTreeSet::new();
    let mut extra_inconclusive = 0usize;

    for pw in &parsed_warnings {
        if let Some(pid) = pw.policy_id.as_ref() {
            if pw.defect_kind == "TemporalGuardDegeneracy" {
                let u1 = (
                    "UnsatisfiableTemporalGuard".into(),
                    pid.clone(),
                    pw.leaf_id.clone(),
                );
                let u2 = (
                    "RedundantTemporalGuard".into(),
                    pid.clone(),
                    pw.leaf_id.clone(),
                );
                let mut matched = false;
                if obligations.contains(&u1) {
                    inconclusive_units.insert(u1);
                    matched = true;
                }
                if obligations.contains(&u2) {
                    inconclusive_units.insert(u2);
                    matched = true;
                }
                if !matched {
                    extra_inconclusive += 1;
                }
            } else {
                let unit = (pw.defect_kind.clone(), pid.clone(), pw.leaf_id.clone());
                if obligations.contains(&unit) {
                    inconclusive_units.insert(unit);
                } else {
                    let rule_unit = (pw.defect_kind.clone(), pid.clone(), None);
                    if obligations.contains(&rule_unit) {
                        inconclusive_units.insert(rule_unit);
                    } else {
                        extra_inconclusive += 1;
                    }
                }
            }
        } else {
            extra_inconclusive += 1;
        }
    }

    let total_checks = obligations.len() + extra_inconclusive;
    let inconclusive_checks = inconclusive_units.len() + extra_inconclusive;
    let completed_checks = total_checks.saturating_sub(inconclusive_checks);
    let timeout_warning_count = parsed_warnings.iter().filter(|w| w.is_timeout).count();
    let bounded_warning_count = parsed_warnings.iter().filter(|w| w.is_bounded_only).count();

    DefectCheckSummary {
        completed_checks,
        inconclusive_checks,
        total_checks,
        raw_warning_count: parsed_warnings.len(),
        timeout_warning_count,
        bounded_warning_count,
        parsed_warnings,
    }
}

#[derive(Debug, Clone)]
struct ExternalPolicyRunResult {
    rule_count: usize,
    temporal_leaves: usize,
    env_count: usize,
    tier: String,
    fragment: String,
    bound_certificate: String,
    is_unbounded: bool,
    ad_status: String,
    ad_replayed_len: Option<usize>,
    ad_sym_len: Option<usize>,
    sa_ok: bool,
    sa_error: Option<String>,
    zero_cubes: Option<usize>,
    may_cubes: Option<usize>,
    cond_cubes: Option<usize>,
    zero_queries: Option<usize>,
    may_queries: Option<usize>,
    cond_queries: Option<usize>,
    sa_truncated: Option<bool>,
    sa_all_minimal: Option<bool>,
    cold_start_proven_separated: bool,
    cold_start_overapprox_only: bool,
    ceiling_exported: bool,
    ceiling_strict_valid: bool,
    ceiling_error: Option<String>,
    defects_ok: bool,
    defects_error: Option<String>,
    findings: Vec<DefectFinding>,
    defect_audit: DefectCheckSummary,
    any_timeout: bool,
    any_unknown: bool,
    compile_ms: f64,
    classify_ms: f64,
    ad_ms: f64,
    sa_ms: f64,
    defects_ms: f64,
}

async fn run_external_entry_once(
    entry: &ExternalEntry,
    budget: &AccessSummaryBudget,
    cfg: &AnalysisConfig,
) -> ExternalPolicyRunResult {
    let tc0 = Instant::now();
    let (bundle, schema_src) =
        compile_external_entry(entry, cfg).expect("compilable external entry");
    let compile_ms = tc0.elapsed().as_secs_f64() * 1000.0;

    let c0 = Instant::now();
    let cert = classify_bundle(&bundle, cfg).expect("classify_bundle");
    let classify_ms = c0.elapsed().as_secs_f64() * 1000.0;
    let t_name = tier_name(cert.tier);
    let f_name = fragment_name(cert.fragment.as_ref());
    let b_name = bound_cert_name(cert.bound_certificate.as_ref());
    let is_unbounded = cert
        .bound_certificate
        .as_ref()
        .is_some_and(BoundCertificate::is_unbounded_complete);

    let ad_t0 = Instant::now();
    let ad_out = check_always_denies(&bundle, cfg).await;
    let ad_ms = ad_t0.elapsed().as_secs_f64() * 1000.0;
    let mut any_timeout = false;
    let mut any_unknown = false;
    let (ad_status, ad_replayed_len, ad_sym_len) = match &ad_out {
        Ok(o) => {
            if check_outcome_has_timeout(o) {
                any_timeout = true;
            } else if matches!(o, CheckOutcome::Unknown { .. }) {
                any_unknown = true;
            }
            (
                outcome_label(o).to_string(),
                outcome_replayed_trace_len(o),
                outcome_symbolic_required_len(o),
            )
        }
        Err(e) => {
            if reason_indicates_timeout(&e.to_string()) {
                any_timeout = true;
            }
            (format!("Error({e})"), None, None)
        }
    };

    let sa_t0 = Instant::now();
    let sa_res = summarize_all_tiers_with_trace(&bundle, budget, cfg).await;
    let sa_ms = sa_t0.elapsed().as_secs_f64() * 1000.0;

    let (
        sa_ok,
        sa_error,
        zero_cubes,
        may_cubes,
        cond_cubes,
        zero_queries,
        may_queries,
        cond_queries,
        sa_truncated,
        sa_all_minimal,
        cold_start_proven_separated,
        cold_start_overapprox_only,
        ceiling_exported,
        ceiling_strict_valid,
        ceiling_error,
    ) = match sa_res {
        Err(e) => {
            if reason_indicates_timeout(&e.to_string()) {
                any_timeout = true;
            }
            (
                false,
                Some(e.to_string()),
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                None,
                false,
                false,
                false,
                false,
                Some(format!("SA failed before ceiling export: {e}")),
            )
        }
        Ok((tiers, trace)) => {
            if sa_trace_has_timeout(&trace) || sa_summaries_have_timeout(&tiers) {
                any_timeout = true;
            }
            let mut zero_by_env: BTreeMap<RequestEnvSummary, &AccessSummaryResult> =
                BTreeMap::new();
            let mut may_by_env: BTreeMap<RequestEnvSummary, &AccessSummaryResult> = BTreeMap::new();
            let mut cond_by_env: BTreeMap<RequestEnvSummary, &AccessSummaryResult> =
                BTreeMap::new();

            for r in &tiers {
                match r.sigma_kind {
                    SigmaKind::Zero => {
                        zero_by_env.insert(r.env.clone(), r);
                    }
                    SigmaKind::May => {
                        may_by_env.insert(r.env.clone(), r);
                    }
                    SigmaKind::Cond => {
                        cond_by_env.insert(r.env.clone(), r);
                    }
                }
            }
            assert_eq!(
                zero_by_env.len(),
                may_by_env.len(),
                "Sigma_zero and Sigma_may must cover identical RequestEnv sets"
            );
            assert_eq!(
                may_by_env.len(),
                cond_by_env.len(),
                "Sigma_may and Sigma_cond must cover identical RequestEnv sets"
            );

            let zc: usize = zero_by_env.values().map(|r| r.cubes.len()).sum();
            let mc: usize = may_by_env.values().map(|r| r.cubes.len()).sum();
            let cc: usize = cond_by_env.values().map(|r| r.cubes.len()).sum();
            let zq: usize = zero_by_env.values().map(|r| r.queries_used).sum();
            let mq: usize = may_by_env.values().map(|r| r.queries_used).sum();
            let cq: usize = cond_by_env.values().map(|r| r.queries_used).sum();
            let any_trunc = tiers.iter().any(|r| r.truncated);
            let all_min = tiers.iter().all(|r| r.global_minimality_certified);

            let mut proven_sep = false;
            let mut overapprox_sep = false;
            for (env_key, zr) in &zero_by_env {
                let mr = may_by_env
                    .get(env_key)
                    .expect("matched RequestEnv in Sigma_may");
                if !zr.truncated && zr.cubes.is_empty() && !mr.cubes.is_empty() {
                    let has_verified_replay_cube = mr.cubes.iter().any(|cube| {
                        cube.status == CubeStatus::VerifiedIrreducible
                            && cube
                                .witnesses
                                .iter()
                                .any(|w| w.status == WitnessStatus::VerifiedReplay)
                    });
                    if has_verified_replay_cube {
                        proven_sep = true;
                    } else {
                        overapprox_sep = true;
                    }
                }
            }

            let may_slice: Vec<AccessSummaryResult> =
                may_by_env.values().map(|r| (*r).clone()).collect();
            let (c_exp, c_valid, c_err) = match CedarSchema::from_cedarschema_str(&schema_src) {
                Err(e) => (false, false, Some(format!("schema parse error: {e}"))),
                Ok((cedar_schema, _)) => {
                    match export_static_projection_ceiling_with_schema(&may_slice, &cedar_schema) {
                        Err(e) => (false, false, Some(format!("export failed: {e}"))),
                        Ok(ceil_src) => match validate_cedar_ceiling_strict(&schema_src, &ceil_src)
                        {
                            Ok(()) => (true, true, None),
                            Err(ve) => (true, false, Some(ve)),
                        },
                    }
                }
            };

            (
                true,
                None,
                Some(zc),
                Some(mc),
                Some(cc),
                Some(zq),
                Some(mq),
                Some(cq),
                Some(any_trunc),
                Some(all_min),
                proven_sep,
                !proven_sep && overapprox_sep,
                c_exp,
                c_valid,
                c_err,
            )
        }
    };

    // Switch to run_static_defect_checks_with_warnings to preserve every bounded/timeout warning!
    let def_t0 = Instant::now();
    let defects_res = run_static_defect_checks_with_warnings(&bundle, None, cfg).await;
    let defects_ms = def_t0.elapsed().as_secs_f64() * 1000.0;
    let (defects_ok, defects_error, findings, defect_audit) = match defects_res {
        Ok((findings, warnings)) => {
            let audit = summarize_defect_checks_and_warnings(&bundle, &warnings);
            if audit.timeout_warning_count > 0 {
                any_timeout = true;
            }
            if audit.inconclusive_checks > audit.timeout_warning_count {
                any_unknown = true;
            }
            (true, None, findings, audit)
        }
        Err(e) => {
            if reason_indicates_timeout(&e.to_string()) {
                any_timeout = true;
            }
            (
                false,
                Some(e.to_string()),
                Vec::new(),
                DefectCheckSummary {
                    completed_checks: 0,
                    inconclusive_checks: 0,
                    total_checks: 0,
                    raw_warning_count: 0,
                    timeout_warning_count: 0,
                    bounded_warning_count: 0,
                    parsed_warnings: Vec::new(),
                },
            )
        }
    };

    ExternalPolicyRunResult {
        rule_count: bundle.lowered().as_cedar().policies().count(),
        temporal_leaves: bundle.executable_leaves().len(),
        env_count: bundle.envs().len(),
        tier: t_name,
        fragment: f_name,
        bound_certificate: b_name,
        is_unbounded,
        ad_status,
        ad_replayed_len,
        ad_sym_len,
        sa_ok,
        sa_error,
        zero_cubes,
        may_cubes,
        cond_cubes,
        zero_queries,
        may_queries,
        cond_queries,
        sa_truncated,
        sa_all_minimal,
        cold_start_proven_separated,
        cold_start_overapprox_only,
        ceiling_exported,
        ceiling_strict_valid,
        ceiling_error,
        defects_ok,
        defects_error,
        findings,
        defect_audit,
        any_timeout,
        any_unknown,
        compile_ms,
        classify_ms,
        ad_ms,
        sa_ms,
        defects_ms,
    }
}

async fn evaluate_external_corpus(
    entries: &[ExternalEntry],
    cfg: &AnalysisConfig,
    sampling: EvalSamplingConfig,
    run_full_sa_and_defects: bool,
) -> JsonValue {
    let mut rows = Vec::with_capacity(entries.len());
    let mut compiled_count = 0usize;
    let mut compile_failed_count = 0usize;
    let mut verbatim_total = 0usize;
    let mut verbatim_compiled = 0usize;
    let mut standalone_entries_total = 0usize;
    let mut composed_views_total = 0usize;
    let mut unbounded_certified_count = 0usize;
    let mut sa_succeeded_count = 0usize;
    let mut sa_failed_count = 0usize;
    let mut cold_start_proven_separated_count = 0usize;
    let mut cold_start_overapprox_only_count = 0usize;
    let mut ceiling_exported_count = 0usize;
    let mut ceiling_strict_valid_count = 0usize;
    let mut ceiling_failed_count = 0usize;
    let mut defect_policies_count = 0usize;
    let mut analysis_yield_count = 0usize;
    let mut certified_upstream_defect_count = 0usize;
    let mut fixture_context_defect_count = 0usize;
    let mut defect_check_completed_total = 0usize;
    let mut defect_check_inconclusive_total = 0usize;
    let mut defect_raw_warnings_total = 0usize;
    let mut defect_warnings_timeout_total = 0usize;
    let mut defect_warnings_bounded_total = 0usize;
    let mut policies_with_defect_warnings_count = 0usize;
    let mut total_timeouts = 0usize;
    let mut all_verdicts_consistent = true;

    let mut tier_dist: BTreeMap<String, usize> = BTreeMap::new();
    let mut fragment_dist: BTreeMap<String, usize> = BTreeMap::new();
    let mut source_group_stats: BTreeMap<String, (usize, usize, usize)> = BTreeMap::new();
    let mut pattern_stats: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    let mut defects_by_kind: BTreeMap<String, usize> = BTreeMap::new();
    let mut all_wall_clock_medians_ms = Vec::new();

    let budget = AccessSummaryBudget {
        max_dims: 8,
        max_queries: 128,
        enable_core_guided_refine: true,
        enable_zero_query_may_projection: true,
        ..AccessSummaryBudget::default()
    };

    for entry in entries {
        if !entry.adapted {
            verbatim_total += 1;
        }
        let is_composed = is_composed_external_view(&entry.id);
        if is_composed {
            composed_views_total += 1;
        } else {
            standalone_entries_total += 1;
        }
        let sg = source_group_stats
            .entry(entry.source_group.clone())
            .or_insert((0, 0, 0));
        sg.0 += 1;
        let ps = pattern_stats.entry(entry.pattern.clone()).or_insert((0, 0));
        ps.0 += 1;

        match compile_external_entry(entry, cfg) {
            Err(err) => {
                compile_failed_count += 1;
                rows.push(json!({
                    "id": entry.id,
                    "source_group": entry.source_group,
                    "entry_role": if is_composed { "composed_policy_set_view" } else { "standalone_source_entry" },
                    "pattern": entry.pattern,
                    "adapted": entry.adapted,
                    "adaptation_diff": entry.adaptation_diff,
                    "compiled": false,
                    "compile_error": err.to_string(),
                    "verbatim_note": entry.verbatim_note,
                }));
            }
            Ok((bundle_probe, _schema_probe)) => {
                compiled_count += 1;
                if !entry.adapted {
                    verbatim_compiled += 1;
                }
                sg.1 += 1;
                ps.1 += 1;

                if !run_full_sa_and_defects {
                    let cert = classify_bundle(&bundle_probe, cfg).expect("classify_bundle");
                    let t_name = tier_name(cert.tier);
                    let f_name = fragment_name(cert.fragment.as_ref());
                    let b_name = bound_cert_name(cert.bound_certificate.as_ref());
                    let is_unbounded = cert
                        .bound_certificate
                        .as_ref()
                        .is_some_and(BoundCertificate::is_unbounded_complete);
                    if is_unbounded {
                        unbounded_certified_count += 1;
                        sg.2 += 1;
                    }
                    *tier_dist.entry(t_name.clone()).or_insert(0) += 1;
                    *fragment_dist.entry(f_name.clone()).or_insert(0) += 1;
                    rows.push(json!({
                        "id": entry.id,
                        "source_group": entry.source_group,
                        "entry_role": if is_composed { "composed_policy_set_view" } else { "standalone_source_entry" },
                        "pattern": entry.pattern,
                        "adapted": entry.adapted,
                        "adaptation_diff": entry.adaptation_diff,
                        "compiled": true,
                        "rule_count": bundle_probe.lowered().as_cedar().policies().count(),
                        "temporal_leaves": bundle_probe.executable_leaves().len(),
                        "env_count": bundle_probe.envs().len(),
                        "tier": t_name,
                        "fragment": f_name,
                        "bound_certificate": b_name,
                        "is_unbounded_certified": is_unbounded,
                    }));
                    continue;
                }

                let (wall_stats, run_results) = measure_adaptive_async(
                    sampling,
                    || run_external_entry_once(entry, &budget, cfg),
                    |r| {
                        let def_sig: Vec<String> = r
                            .findings
                            .iter()
                            .map(|f| format!("{:?}:{:?}", f.kind, f.policy_id))
                            .collect();
                        SampleVerdict {
                            verdict_key: format!(
                                "{}|{}|z={:?}|m={:?}|c={:?}|ceil={}|def={:?}|inc={}",
                                r.tier,
                                r.ad_status,
                                r.zero_cubes,
                                r.may_cubes,
                                r.cond_cubes,
                                r.ceiling_strict_valid,
                                def_sig,
                                r.defect_audit.inconclusive_checks,
                            ),
                            timed_out: r.any_timeout,
                            non_timeout_unknown: !r.any_timeout && r.any_unknown,
                            errored: !r.sa_ok || !r.defects_ok,
                        }
                    },
                )
                .await;

                let last = run_results.last().unwrap();
                let compile_stats =
                    TimingStats::from_samples(run_results.iter().map(|r| r.compile_ms).collect());
                let classify_stats =
                    TimingStats::from_samples(run_results.iter().map(|r| r.classify_ms).collect());
                let ad_stats =
                    TimingStats::from_samples(run_results.iter().map(|r| r.ad_ms).collect());
                let sa_stats =
                    TimingStats::from_samples(run_results.iter().map(|r| r.sa_ms).collect());
                let def_stats =
                    TimingStats::from_samples(run_results.iter().map(|r| r.defects_ms).collect());

                if last.is_unbounded {
                    unbounded_certified_count += 1;
                    sg.2 += 1;
                }
                *tier_dist.entry(last.tier.clone()).or_insert(0) += 1;
                *fragment_dist.entry(last.fragment.clone()).or_insert(0) += 1;

                if last.sa_ok {
                    sa_succeeded_count += 1;
                } else {
                    sa_failed_count += 1;
                }
                if last.cold_start_proven_separated {
                    cold_start_proven_separated_count += 1;
                } else if last.cold_start_overapprox_only {
                    cold_start_overapprox_only_count += 1;
                }
                if last.ceiling_exported {
                    ceiling_exported_count += 1;
                }
                if last.ceiling_strict_valid {
                    ceiling_strict_valid_count += 1;
                } else {
                    ceiling_failed_count += 1;
                }

                if last.sa_ok && last.ceiling_strict_valid && last.defects_ok {
                    analysis_yield_count += 1;
                }

                if !last.findings.is_empty() {
                    defect_policies_count += 1;
                }
                let mut policy_has_upstream_defect = false;
                let mut policy_has_fixture_context_defect = false;
                let defect_list: Vec<JsonValue> = last
                    .findings
                    .iter()
                    .map(|f| {
                        let k = format!("{:?}", f.kind);
                        *defects_by_kind.entry(k.clone()).or_insert(0) += 1;
                        let verified_witnesses = f
                            .witnesses
                            .iter()
                            .filter(|w| w.status == WitnessStatus::VerifiedReplay)
                            .count();
                        let scope_unbounded = f
                            .proof_scope
                            .as_ref()
                            .is_some_and(|s| s.is_unbounded_global_proof());
                        let finding_origin = if entry.id == "ac_strands_box_exfiltration_full"
                            && f.kind == DefectKind::ShadowedForbid
                        {
                            policy_has_fixture_context_defect = true;
                            "fixture_context_omission"
                        } else {
                            policy_has_upstream_defect = true;
                            "certified_upstream_defect"
                        };
                        json!({
                            "kind": k,
                            "severity": format!("{:?}", f.severity),
                            "policy_id": f.policy_id,
                            "leaf_id": f.leaf_id,
                            "message": f.message,
                            "witness_count": f.witnesses.len(),
                            "verified_replay_witness_count": verified_witnesses,
                            "proof_scope_unbounded": scope_unbounded,
                            "finding_origin": finding_origin,
                        })
                    })
                    .collect();
                if policy_has_upstream_defect {
                    certified_upstream_defect_count += 1;
                }
                if policy_has_fixture_context_defect {
                    fixture_context_defect_count += 1;
                }

                defect_check_completed_total += last.defect_audit.completed_checks;
                defect_check_inconclusive_total += last.defect_audit.inconclusive_checks;
                defect_raw_warnings_total += last.defect_audit.raw_warning_count;
                defect_warnings_timeout_total += last.defect_audit.timeout_warning_count;
                defect_warnings_bounded_total += last.defect_audit.bounded_warning_count;
                if last.defect_audit.raw_warning_count > 0 {
                    policies_with_defect_warnings_count += 1;
                }

                total_timeouts += wall_stats.timeout_count;
                all_verdicts_consistent &= wall_stats.verdict_consistent;
                all_wall_clock_medians_ms.push(wall_stats.timing.median_ms);

                rows.push(json!({
                    "id": entry.id,
                    "source_group": entry.source_group,
                    "entry_role": if is_composed { "composed_policy_set_view" } else { "standalone_source_entry" },
                    "pattern": entry.pattern,
                    "adapted": entry.adapted,
                    "adaptation_diff": entry.adaptation_diff,
                    "compiled": true,
                    "rule_count": last.rule_count,
                    "temporal_leaves": last.temporal_leaves,
                    "env_count": last.env_count,
                    "tier": last.tier,
                    "fragment": last.fragment,
                    "bound_certificate": last.bound_certificate,
                    "is_unbounded_certified": last.is_unbounded,
                    "always_denies_status": last.ad_status,
                    "always_denies_replayed_trace_len": last.ad_replayed_len,
                    "always_denies_symbolic_required_len": last.ad_sym_len,
                    "sa_ok": last.sa_ok,
                    "sa_error": last.sa_error,
                    "sigma_zero_cubes": last.zero_cubes,
                    "sigma_may_cubes": last.may_cubes,
                    "sigma_cond_cubes": last.cond_cubes,
                    "sigma_zero_queries": last.zero_queries,
                    "sigma_may_queries": last.may_queries,
                    "sigma_cond_queries": last.cond_queries,
                    "sa_truncated": last.sa_truncated,
                    "sa_all_minimal": last.sa_all_minimal,
                    "cold_start_proven_separated": last.cold_start_proven_separated,
                    "cold_start_overapprox_only_separated": last.cold_start_overapprox_only,
                    "ceiling_exported": last.ceiling_exported,
                    "ceiling_strict_valid": last.ceiling_strict_valid,
                    "ceiling_error": last.ceiling_error,
                    "defects_ok": last.defects_ok,
                    "defects_error": last.defects_error,
                    "findings": defect_list,
                    "completed_checks": last.defect_audit.completed_checks,
                    "inconclusive_checks": last.defect_audit.inconclusive_checks,
                    "total_checks": last.defect_audit.total_checks,
                    "raw_warning_count": last.defect_audit.raw_warning_count,
                    "timeout_warning_count": last.defect_audit.timeout_warning_count,
                    "bounded_warning_count": last.defect_audit.bounded_warning_count,
                    "warnings": last.defect_audit.parsed_warnings.iter().map(ParsedDefectWarning::to_json).collect::<Vec<_>>(),
                    "wall_clock_ms": round3(wall_stats.timing.median_ms),
                    "wall_clock_timing": wall_stats.to_json(),
                    "stage_timings_ms": {
                        "compile": compile_stats.to_json(),
                        "classify": classify_stats.to_json(),
                        "always_denies": ad_stats.to_json(),
                        "sa": sa_stats.to_json(),
                        "defects": def_stats.to_json(),
                    },
                    "timeout_count": wall_stats.timeout_count,
                    "verdict_consistent": wall_stats.verdict_consistent,
                }));
            }
        }
    }

    let source_group_json: BTreeMap<String, JsonValue> = source_group_stats
        .into_iter()
        .map(|(k, (tot, comp, unb))| {
            (
                k,
                json!({
                    "total": tot,
                    "compiled": comp,
                    "unbounded_certified": unb,
                    "support_rate": rate_opt(comp, tot),
                    "unbounded_rate_of_compiled": rate_opt(unb, comp),
                }),
            )
        })
        .collect();
    let pattern_json: BTreeMap<String, JsonValue> = pattern_stats
        .into_iter()
        .map(|(k, (tot, comp))| (k, json!({ "total": tot, "compiled": comp })))
        .collect();

    let latency_stats = if all_wall_clock_medians_ms.is_empty() {
        json!(null)
    } else {
        TimingStats::from_samples(all_wall_clock_medians_ms).to_json()
    };
    let defect_check_total = defect_check_completed_total + defect_check_inconclusive_total;

    json!({
        "corpus": "external_aws_agentcore",
        "strictly_independent_external": true,
        "summary": {
            "total_entries": entries.len(),
            "standalone_source_entries": standalone_entries_total,
            "composed_policy_set_views": composed_views_total,
            "compiled_count": compiled_count,
            "compile_failed_count": compile_failed_count,
            "compile_support_rate": rate_opt(compiled_count, entries.len()),
            "verbatim_entries": verbatim_total,
            "verbatim_compiled": verbatim_compiled,
            "verbatim_support_rate": rate_opt(verbatim_compiled, verbatim_total),
            "unbounded_certified_count": unbounded_certified_count,
            "unbounded_certified_rate_of_compiled": rate_opt(unbounded_certified_count, compiled_count),
            "sa_succeeded_count": sa_succeeded_count,
            "sa_failed_count": sa_failed_count,
            "analysis_yield_count": analysis_yield_count,
            "analysis_yield_rate_of_compiled": rate_opt(analysis_yield_count, compiled_count),
            "cold_start_separation_count": cold_start_proven_separated_count,
            "cold_start_proven_separated_policies": cold_start_proven_separated_count,
            "cold_start_overapprox_only_policies": cold_start_overapprox_only_count,
            "ceiling_exported_count": ceiling_exported_count,
            "ceiling_strict_valid_count": ceiling_strict_valid_count,
            "ceiling_failed_count": ceiling_failed_count,
            "ceiling_strict_valid_rate_of_compiled": rate_opt(ceiling_strict_valid_count, compiled_count),
            "policies_with_defects": defect_policies_count,
            "certified_upstream_defect_count": certified_upstream_defect_count,
            "fixture_context_defect_count": fixture_context_defect_count,
            "defects_by_kind": defects_by_kind,
            "defect_check_completed_total": defect_check_completed_total,
            "defect_check_inconclusive_total": defect_check_inconclusive_total,
            "defect_check_total": defect_check_total,
            "defect_check_inconclusive_rate": rate_opt(defect_check_inconclusive_total, defect_check_total),
            "defect_raw_warnings_total": defect_raw_warnings_total,
            "defect_warnings_timeout_total": defect_warnings_timeout_total,
            "defect_warnings_bounded_total": defect_warnings_bounded_total,
            "policies_with_defect_warnings_count": policies_with_defect_warnings_count,
            "total_timeouts": total_timeouts,
            "all_verdicts_consistent": all_verdicts_consistent,
            "tier_distribution": tier_dist,
            "fragment_distribution": fragment_dist,
            "by_source_group": source_group_json,
            "by_pattern": pattern_json,
            "per_policy_wall_clock_ms": latency_stats,
        },
        "entries": rows,
    })
}

// ---------------------------------------------------------------------------
// Section 1B: Deep Audit #1 — Dogwood `read_heartbeat_since_login_30s`
// ---------------------------------------------------------------------------

fn make_drupe_heartbeat_event(action: &str, ts: i64, req_id: &str) -> Event {
    let dt_str = format!("1970-01-01T00:00:{ts:02}Z");
    let mut input_map = BTreeMap::new();
    input_map.insert("user".into(), Value::String("alice".into()));
    if action == "Read" {
        input_map.insert("document".into(), Value::String("doc1".into()));
    } else {
        input_map.insert("server".into(), Value::String("s1".into()));
    }
    let input_val = Value::Object(input_map);

    let mut sys_map = BTreeMap::new();
    sys_map.insert("now".into(), Value::extension("datetime", &dt_str));
    let sys_val = Value::Object(sys_map);

    Event::builder_for(&["Drupe", "Action"], action, "request")
        .timestamp(ts)
        .principal_for("Drupe::OAuthUser", "alice")
        .resource_for("Drupe::Gateway", "gw1")
        .request_context_field("input", input_val.clone())
        .request_context_field("system", sys_val)
        .logged_field("input", input_val)
        .logged_field(
            "callerPrincipal",
            Value::Entity {
                ty: "Drupe::OAuthUser".into(),
                id: "alice".into(),
            },
        )
        .logged_field(
            "callerResource",
            Value::Entity {
                ty: "Drupe::Gateway".into(),
                id: "gw1".into(),
            },
        )
        .logged_field("requestId", Value::String(req_id.into()))
        .build()
}

fn eval_native_heartbeat_trace(
    bundle: &CompiledDogwoodBundle,
    steps: &[(&str, i64)],
    mode: DecisionMode,
) -> (DecisionKind, Vec<JsonValue>) {
    let mut auth = DogwoodAuthorizer::new(bundle.lowered().clone());
    let mut step_records = Vec::with_capacity(steps.len());
    let mut last_decision = DecisionKind::Deny;
    for (idx, &(act, ts)) in steps.iter().enumerate() {
        let ev = make_drupe_heartbeat_event(act, ts, &format!("u{}", idx + 1));
        let resp = auth
            .submit(&ev)
            .unwrap_or_else(|e| {
                panic!("native heartbeat trace step {idx} ({act}@{ts}s) rejected: {e:?}")
            })
            .expect("decision event must produce Authorization Response");
        let (dec, errs) = apply_decision_mode(&resp, mode);
        assert!(
            errs.is_empty(),
            "unexpected Cedar error on heartbeat trace step {idx} ({act}@{ts}s): {errs:?}"
        );
        last_decision = dec;
        step_records.push(json!({
            "step": idx,
            "action": act,
            "timestamp_s": ts,
            "decision": dec.to_string(),
        }));
    }
    (last_decision, step_records)
}

async fn evaluate_heartbeat_defect_case_study(cfg: &AnalysisConfig) -> JsonValue {
    let base = external_corpus_dir().join("upstream_dogwood/dw_04_read_heartbeat_since_login_30s");
    let orig_policy_src = fs::read_to_string(base.join("policy.dw")).expect("read dw_04 policy.dw");
    let schema_src =
        fs::read_to_string(base.join("schema.cedarschema")).expect("read dw_04 schema");

    // Repaired policy faithful to upstream README intent (valid Dogwood temporal syntax — no `||`,
    // and top-level unnested so Grimsel certifies unbounded completeness via SmallTraceMem0):
    // At a Read::request decision point, require that (1) a Login by the same user occurred within 30s,
    // and (2) a Heartbeat by the same user occurred within 30s with no subsequent Login after it
    // (i.e., a fresh Heartbeat within 30s since the most recent Login).
    let repaired_policy_src = r#"@id("read_heartbeat_since_login_30s_repaired")
permit (
    principal,
    action == Drupe::Action::"Read",
    resource
)
when temporal {
    formerly within 30s Drupe::Action::"Login"::request{ input.user: context.input.user }
    && (!Drupe::Action::"Login"::request{ input.user: context.input.user }
        since within 30s
        Drupe::Action::"Heartbeat"::request{ input.user: context.input.user })
};
"#;

    let orig_bundle = compile_dogwood(&schema_src, None, None, &orig_policy_src, cfg)
        .expect("compile original heartbeat policy");
    let repaired_bundle = compile_dogwood(&schema_src, None, None, repaired_policy_src, cfg)
        .expect("compile repaired heartbeat policy");

    let traces: [(&str, &str, DecisionKind, &[(&str, i64)]); 3] = [
        (
            "trace_1_in_window_15s",
            "Login@0s, Heartbeat@10s, Read@15s (well inside 30s window; README intent: Allow)",
            DecisionKind::Allow,
            &[("Login", 0), ("Heartbeat", 10), ("Read", 15)],
        ),
        (
            "trace_2_boundary_29s",
            "Login@0s, Heartbeat@10s, Heartbeat@20s, Read@29s (boundary inside 30s window; README intent: Allow)",
            DecisionKind::Allow,
            &[
                ("Login", 0),
                ("Heartbeat", 10),
                ("Heartbeat", 20),
                ("Read", 29),
            ],
        ),
        (
            "trace_3_upstream_expired_32s",
            "Login@0s, Heartbeat@10s, Heartbeat@20s, Heartbeat@30s, Read@32s (reproduces upstream trace.log 30s expiration; README intent: Deny)",
            DecisionKind::Deny,
            &[
                ("Login", 0),
                ("Heartbeat", 10),
                ("Heartbeat", 20),
                ("Heartbeat", 30),
                ("Read", 32),
            ],
        ),
    ];

    let mut trace_rows = Vec::with_capacity(traces.len());
    for (tid, desc, expected_intent, steps) in traces {
        let (orig_verdict, orig_steps) =
            eval_native_heartbeat_trace(&orig_bundle, steps, cfg.decision_mode);
        let (rep_verdict, rep_steps) =
            eval_native_heartbeat_trace(&repaired_bundle, steps, cfg.decision_mode);
        assert_eq!(
            orig_verdict,
            DecisionKind::Deny,
            "original buggy policy must deny {tid} even inside 30s window"
        );
        assert_eq!(
            rep_verdict, expected_intent,
            "repaired policy must match README intent on {tid}"
        );
        trace_rows.push(json!({
            "id": tid,
            "description": desc,
            "expected_readme_intent": expected_intent.to_string(),
            "original_policy_verdict": orig_verdict.to_string(),
            "repaired_policy_verdict": rep_verdict.to_string(),
            "original_steps": orig_steps,
            "repaired_steps": rep_steps,
        }));
    }

    // Extra regression guards:
    // (a) Read without any Heartbeat (Login@0s, Read@15s) must stay Deny;
    // (b) Heartbeat before Login (Heartbeat@0s, Login@10s, Read@15s) must stay Deny.
    let (no_hb_rep_verdict, _) = eval_native_heartbeat_trace(
        &repaired_bundle,
        &[("Login", 0), ("Read", 15)],
        cfg.decision_mode,
    );
    assert_eq!(
        no_hb_rep_verdict,
        DecisionKind::Deny,
        "repaired policy must still deny Read when no Heartbeat has occurred since Login"
    );
    let (pre_login_hb_verdict, _) = eval_native_heartbeat_trace(
        &repaired_bundle,
        &[("Heartbeat", 0), ("Login", 10), ("Read", 15)],
        cfg.decision_mode,
    );
    assert_eq!(
        pre_login_hb_verdict,
        DecisionKind::Deny,
        "repaired policy must deny Read when Heartbeat occurred only before the most recent Login"
    );

    // Formal verification before vs after repair
    let orig_cert = classify_bundle(&orig_bundle, cfg).expect("classify orig heartbeat");
    let orig_ad = check_always_denies(&orig_bundle, cfg)
        .await
        .expect("always_denies orig heartbeat");
    let (orig_defects, orig_warnings) =
        run_static_defect_checks_with_warnings(&orig_bundle, None, cfg)
            .await
            .expect("defects orig heartbeat");

    let rep_cert = classify_bundle(&repaired_bundle, cfg).expect("classify repaired heartbeat");
    let rep_ad = check_always_denies(&repaired_bundle, cfg)
        .await
        .expect("always_denies repaired heartbeat");
    let (rep_defects, rep_warnings) =
        run_static_defect_checks_with_warnings(&repaired_bundle, None, cfg)
            .await
            .expect("defects repaired heartbeat");

    let orig_has_unb_unsat_guard = orig_defects.iter().any(|f| {
        f.kind == DefectKind::UnsatisfiableTemporalGuard
            && f.proof_scope
                .as_ref()
                .is_some_and(|s| s.is_unbounded_global_proof())
    });
    assert!(
        orig_has_unb_unsat_guard,
        "original dw_04 must report unbounded UnsatisfiableTemporalGuard"
    );
    assert!(
        outcome_is_unbounded_verified(&orig_ad),
        "original dw_04 must be unboundedly proved AlwaysDenies"
    );
    assert!(
        outcome_is_replayed_counterexample(&rep_ad),
        "repaired heartbeat policy must be proved reachable with VerifiedReplay witness"
    );
    assert!(
        rep_defects.is_empty(),
        "repaired heartbeat policy must have 0 static defects, got {:?}",
        rep_defects
    );

    let budget = AccessSummaryBudget {
        max_dims: 8,
        max_queries: 128,
        ..AccessSummaryBudget::default()
    };
    let (rep_tiers, _) = summarize_all_tiers_with_trace(&repaired_bundle, &budget, cfg)
        .await
        .expect("SA repaired heartbeat");
    let rep_zero_cubes: usize = rep_tiers
        .iter()
        .filter(|r| r.sigma_kind == SigmaKind::Zero)
        .map(|r| r.cubes.len())
        .sum();
    let rep_may_cubes: usize = rep_tiers
        .iter()
        .filter(|r| r.sigma_kind == SigmaKind::May)
        .map(|r| r.cubes.len())
        .sum();
    let rep_unbounded_complete = rep_cert
        .bound_certificate
        .as_ref()
        .is_some_and(BoundCertificate::is_unbounded_complete);
    let rep_sa_untruncated = rep_tiers.iter().all(|r| !r.truncated);

    json!({
        "case_id": "dw_04_read_heartbeat_since_login_30s",
        "classification": "certified_upstream_semantic_defect",
        "root_cause": "Under Dogwood since semantics, `Heartbeat::request since within 30s Login::request` evaluated at a `Read::request` decision point requires the current decision event itself to satisfy either `Heartbeat::request` or `Login::request`, making the rule unconditionally unsatisfiable across all histories even within the 30s window.",
        "native_dogwood_traces": trace_rows,
        "no_heartbeat_regression_check": {
            "trace": "Login@0s, Read@15s",
            "repaired_policy_verdict": no_hb_rep_verdict.to_string(),
        },
        "pre_login_heartbeat_regression_check": {
            "trace": "Heartbeat@0s, Login@10s, Read@15s",
            "repaired_policy_verdict": pre_login_hb_verdict.to_string(),
        },
        "before_repair": {
            "tier": tier_name(orig_cert.tier),
            "fragment": fragment_name(orig_cert.fragment.as_ref()),
            "bound_certificate": bound_cert_name(orig_cert.bound_certificate.as_ref()),
            "unbounded_certified": orig_cert.bound_certificate.as_ref().is_some_and(BoundCertificate::is_unbounded_complete),
            "always_denies_status": outcome_label(&orig_ad),
            "defect_count": orig_defects.len(),
            "has_unbounded_unsatisfiable_temporal_guard": orig_has_unb_unsat_guard,
            "warning_count": orig_warnings.len(),
            "warnings": orig_warnings,
        },
        "after_repair": {
            "repaired_policy": repaired_policy_src,
            "tier": tier_name(rep_cert.tier),
            "fragment": fragment_name(rep_cert.fragment.as_ref()),
            "bound_certificate": bound_cert_name(rep_cert.bound_certificate.as_ref()),
            "unbounded_certified": rep_unbounded_complete,
            "always_denies_status": outcome_label(&rep_ad),
            "always_denies_replayed_trace_len": outcome_replayed_trace_len(&rep_ad),
            "sigma_zero_cubes": rep_zero_cubes,
            "sigma_may_cubes": rep_may_cubes,
            "sa_untruncated": rep_sa_untruncated,
            "defect_count": rep_defects.len(),
            "warning_count": rep_warnings.len(),
            "warnings": rep_warnings,
        },
    })
}

// ---------------------------------------------------------------------------
// Section 1C: Deep Audit #2 — AWS Strands Box `ShadowedForbid` 3-Way Audit
// ---------------------------------------------------------------------------

fn strip_rule_block_by_id(policy_src: &str, rule_id: &str) -> String {
    let marker = format!("@id(\"{rule_id}\")");
    let start = policy_src
        .find(&marker)
        .unwrap_or_else(|| panic!("rule marker `{marker}` not found in policy source"));
    let rest = &policy_src[start..];
    let end_rel = rest
        .find("};")
        .map(|i| i + 2)
        .unwrap_or_else(|| panic!("closing `}};` not found for rule `{rule_id}`"));
    let mut out = String::with_capacity(policy_src.len());
    out.push_str(&policy_src[..start]);
    out.push_str(&rest[end_rel..]);
    out
}

async fn evaluate_strands_box_shadowed_forbid_audit(cfg: &AnalysisConfig) -> JsonValue {
    let base = external_corpus_dir();
    let manifest = load_external_manifest();
    let companion = manifest
        .companion_audit_fixtures
        .iter()
        .find(|c| c.id == "ac_strands_box_exfiltration_with_profile_spawn")
        .expect(
            "companion fixture ac_strands_box_exfiltration_with_profile_spawn in manifest.json",
        );
    assert!(companion.excluded_from_primary_43_corpus);
    assert_eq!(
        companion.paired_primary_entry_id,
        "ac_strands_box_exfiltration_full"
    );

    let schema_src =
        fs::read_to_string(base.join(&companion.schema)).expect("read strands box schema");
    let event_src = companion
        .event_schema
        .as_ref()
        .map(|p| fs::read_to_string(base.join(p)).expect("read strands box event schema"));
    let provider_src = companion
        .providers
        .as_ref()
        .map(|p| fs::read_to_string(base.join(p)).expect("read strands box providers"));

    // Variant A: Original standalone fixture (missing Box profile-generated `mcp_outbox_spawn`)
    let variant_a_src =
        fs::read_to_string(base.join("agentcore_samples/ac_strands_box_exfiltration_full.dw"))
            .expect("read Variant A strands box fixture");
    // Variant A without `shell_spawn_only_outbox`
    let variant_a_no_forbid_src = strip_rule_block_by_id(&variant_a_src, "shell_spawn_only_outbox");

    // Variant B: Complete Box profile policy adding generated `mcp_outbox_spawn` + `mcp_outbox_call`
    //            matching strands-agents/box@1cdb383 crates/cli/profile/src/compile.rs:498-554
    let variant_b_src = fs::read_to_string(base.join(&companion.policy))
        .expect("read Variant B strands box companion fixture");

    // Variant C: Variant B with `shell_spawn_only_outbox` removed
    let variant_c_src = strip_rule_block_by_id(&variant_b_src, "shell_spawn_only_outbox");

    let bundle_a = compile_dogwood(
        &schema_src,
        event_src.as_deref(),
        provider_src.as_deref(),
        &variant_a_src,
        cfg,
    )
    .expect("compile Variant A");
    let bundle_a_nf = compile_dogwood(
        &schema_src,
        event_src.as_deref(),
        provider_src.as_deref(),
        &variant_a_no_forbid_src,
        cfg,
    )
    .expect("compile Variant A without forbid");
    let bundle_b = compile_dogwood(
        &schema_src,
        event_src.as_deref(),
        provider_src.as_deref(),
        &variant_b_src,
        cfg,
    )
    .expect("compile Variant B");
    let bundle_c = compile_dogwood(
        &schema_src,
        event_src.as_deref(),
        provider_src.as_deref(),
        &variant_c_src,
        cfg,
    )
    .expect("compile Variant C");

    let target_pid_a: String = bundle_a
        .lowered()
        .as_cedar()
        .policies()
        .find(|p| p.annotation("id") == Some("shell_spawn_only_outbox"))
        .expect("shell_spawn_only_outbox in Variant A")
        .id()
        .to_string();
    let target_pid_b: String = bundle_b
        .lowered()
        .as_cedar()
        .policies()
        .find(|p| p.annotation("id") == Some("shell_spawn_only_outbox"))
        .expect("shell_spawn_only_outbox in Variant B")
        .id()
        .to_string();

    let (def_a, warn_a) = run_static_defect_checks_with_warnings(&bundle_a, None, cfg)
        .await
        .expect("defects Variant A");
    let (def_b, warn_b) = run_static_defect_checks_with_warnings(&bundle_b, None, cfg)
        .await
        .expect("defects Variant B");
    let (def_c, warn_c) = run_static_defect_checks_with_warnings(&bundle_c, None, cfg)
        .await
        .expect("defects Variant C");

    let eq_a_vs_a_nf =
        check_equivalent(&bundle_a, &bundle_a_nf, DeploymentSchedule::ColdStart, cfg)
            .await
            .expect("check_equivalent A vs A_without_forbid");
    let eq_b_vs_c = check_equivalent(&bundle_b, &bundle_c, DeploymentSchedule::ColdStart, cfg)
        .await
        .expect("check_equivalent B vs C");
    let imp_b_in_c = check_implies(&bundle_b, &bundle_c, DeploymentSchedule::ColdStart, cfg)
        .await
        .expect("check_implies B => C");
    let imp_c_in_b = check_implies(&bundle_c, &bundle_b, DeploymentSchedule::ColdStart, cfg)
        .await
        .expect("check_implies C => B");

    let a_has_shadowed = def_a.iter().any(|f| {
        f.kind == DefectKind::ShadowedForbid
            && f.policy_id.as_deref() == Some(target_pid_a.as_str())
    });
    let b_has_shadowed = def_b.iter().any(|f| {
        f.kind == DefectKind::ShadowedForbid
            && f.policy_id.as_deref() == Some(target_pid_b.as_str())
    });
    let c_has_shadowed = def_c.iter().any(|f| f.kind == DefectKind::ShadowedForbid);

    let a_equiv_unbounded = eq_a_vs_a_nf.passed
        && eq_a_vs_a_nf
            .env_outcomes
            .iter()
            .all(|e| outcome_is_unbounded_verified(&e.outcome));
    let b_subset_c_unbounded = imp_b_in_c.passed
        && imp_b_in_c
            .env_outcomes
            .iter()
            .all(|e| outcome_is_unbounded_verified(&e.outcome));
    let b_vs_c_diff_replayed = !eq_b_vs_c.passed
        && eq_b_vs_c
            .env_outcomes
            .iter()
            .any(|e| outcome_is_replayed_counterexample(&e.outcome));
    let c_not_subset_b_replayed = !imp_c_in_b.passed
        && imp_c_in_b
            .env_outcomes
            .iter()
            .any(|e| outcome_is_replayed_counterexample(&e.outcome));

    let diff_witness_summary = imp_c_in_b
        .env_outcomes
        .iter()
        .find_map(|e| match &e.outcome {
            CheckOutcome::Counterexample { witness }
                if witness.status == WitnessStatus::VerifiedReplay =>
            {
                let last_ev = witness.events.last();
                Some(json!({
                    "env": format!("{}", e.env),
                    "trace_len": witness.events.len(),
                    "action": last_ev.map(|ev| ev.action.clone()),
                    "request_context": last_ev.map(|ev| ev.request_context.clone()),
                    "verdicts": witness.verdicts.iter().map(|v| json!({
                        "label": v.label,
                        "decision": v.decision.to_string(),
                    })).collect::<Vec<_>>(),
                }))
            }
            _ => None,
        });

    assert!(
        a_has_shadowed && a_equiv_unbounded,
        "Variant A (missing mcp_outbox_spawn) must report ShadowedForbid and prove A == A_without_forbid"
    );
    assert!(
        !b_has_shadowed && b_subset_c_unbounded && b_vs_c_diff_replayed && c_not_subset_b_replayed,
        "Variant B (with generated mcp_outbox_spawn) must NOT report ShadowedForbid on shell_spawn_only_outbox and must strictly differ from Variant C with a VerifiedReplay witness"
    );

    let findings_json = |fs: &[DefectFinding]| -> Vec<JsonValue> {
        fs.iter()
            .map(|f| {
                json!({
                    "kind": format!("{:?}", f.kind),
                    "severity": format!("{:?}", f.severity),
                    "policy_id": f.policy_id,
                    "proof_scope_unbounded": f.proof_scope.as_ref().is_some_and(|s| s.is_unbounded_global_proof()),
                    "message": f.message,
                })
            })
            .collect()
    };

    json!({
        "case_id": "ac_strands_box_exfiltration_full",
        "target_forbid_rule": "shell_spawn_only_outbox",
        "upstream_generator_reference": "strands-agents/box@1cdb383c55a788a8d74f8118d5b0f95acf616295 crates/cli/profile/src/compile.rs:498-554",
        "generated_permit_statement": "@id(\"mcp_outbox_spawn\") permit (principal, action == Box::Action::\"shell:spawn\", resource) when { context.input.program_path == \"/opt/outbox/bin/outbox\" && context.input.program == \"outbox\" };",
        "finding_classification": "fixture_context_omission",
        "conclusion": "Not an upstream defect in 06-strands-box under full Box deployment: Box's profile compiler (compile.rs:547-554) generates `mcp_outbox_spawn` on `Box::Action::\"shell:spawn\"` without constraining `cwd`, so `shell_spawn_only_outbox` actively enforces `cwd == \"/opt/outbox/data\"` (proven by a natively replayed counterexample differentiating Variant B from Variant C). On standalone Variant A (which omitted `mcp_outbox_spawn`), Grimsel's ShadowedForbid report is mathematically sound (A == A_without_forbid unboundedly), illustrating accurate detection of missing runtime-generated permits.",
        "variant_a_original_fixture_without_mcp_outbox_spawn": {
            "rule_count": bundle_a.lowered().as_cedar().policies().count(),
            "target_lowered_policy_id": target_pid_a,
            "reports_shadowed_forbid_on_target": a_has_shadowed,
            "findings": findings_json(&def_a),
            "warnings": warn_a,
            "equivalent_to_a_without_forbid_unbounded": a_equiv_unbounded,
        },
        "variant_b_complete_profile_with_mcp_outbox_spawn": {
            "companion_fixture": companion.policy,
            "companion_role": companion.role,
            "companion_source_url": companion.source_url,
            "companion_source_commit": companion.source_commit,
            "companion_source_path": companion.source_path,
            "companion_audit_purpose": companion.audit_purpose,
            "rule_count": bundle_b.lowered().as_cedar().policies().count(),
            "target_lowered_policy_id": target_pid_b,
            "reports_shadowed_forbid_on_target": b_has_shadowed,
            "findings": findings_json(&def_b),
            "warnings": warn_b,
        },
        "variant_c_complete_profile_forbid_removed": {
            "rule_count": bundle_c.lowered().as_cedar().policies().count(),
            "reports_any_shadowed_forbid": c_has_shadowed,
            "findings": findings_json(&def_c),
            "warnings": warn_c,
        },
        "semantic_comparison_b_vs_c": {
            "b_equivalent_to_c": eq_b_vs_c.passed,
            "b_differs_from_c_verified_replay": b_vs_c_diff_replayed,
            "b_implies_c_unbounded": b_subset_c_unbounded,
            "c_implies_b": imp_c_in_b.passed,
            "c_not_implies_b_verified_replay": c_not_subset_b_replayed,
            "differentiating_counterexample": diff_witness_summary,
        },
    })
}

// ---------------------------------------------------------------------------
// Section 2: Systematic Parameter/Structure Variant Generator (320 Unique Variants)
// (T03-12: deduplicated, exact rule counts verified, stratified multi-route sampling)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct SyntheticVariant {
    id: String,
    group: String,
    pattern: String,
    expected_rule_count: usize,
    clock: ClockDiscipline,
    schema: String,
    event_schema: Option<String>,
    policy: String,
}

const VARIANT_SCHEMA: &str = r#"
namespace AgentCore {
  entity OAuthUser;
  entity Gateway;

  action "GetProfile" appliesTo {
    principal: [OAuthUser],
    resource: [Gateway],
    context: {
      input: { client_id: String, tier: String },
      output?: { client_id: String, approved: Bool, risk: Long }
    }
  };

  action "GetQuote" appliesTo {
    principal: [OAuthUser],
    resource: [Gateway],
    context: {
      input: { symbol: String },
      output?: { symbol: String, price: Long }
    }
  };

  action "Approve" appliesTo {
    principal: [OAuthUser],
    resource: [Gateway],
    context: {
      input: { ref_id: String, status: String },
      output?: { approved: Bool, status: String }
    }
  };

  action "Revoke" appliesTo {
    principal: [OAuthUser],
    resource: [Gateway],
    context: {
      input: { ref_id: String },
      output?: { revoked: Bool }
    }
  };

  action "Login" appliesTo {
    principal: [OAuthUser],
    resource: [Gateway],
    context: {
      input: { user: String },
      output?: { ok: Bool }
    }
  };

  action "Logout" appliesTo {
    principal: [OAuthUser],
    resource: [Gateway],
    context: {
      input: { user: String },
      output?: { ok: Bool }
    }
  };

  action "Transfer" appliesTo {
    principal: [OAuthUser],
    resource: [Gateway],
    context: {
      input: { client_id: String, recipient: String, symbol: String, amount: Long, tier: String },
      output?: { settled: Bool, amount: Long }
    }
  };

  action "Rebalance" appliesTo {
    principal: [OAuthUser],
    resource: [Gateway],
    context: {
      input: { client_id: String, amount: Long },
      output?: { done: Bool }
    }
  };
}
"#;

const VARIANT_UNPINNED_EVENTS: &str = r#"
decision event <A>::request {
    ...inputs(A),
    eventPrincipal: principalType(A),
    eventResource:  resourceType(A),
}
event <A>::response {
    ...inputs(A),
    ...outputs(A),
    eventPrincipal: principalType(A),
    eventResource:  resourceType(A),
}
event <A>::error {
    ...inputs(A),
    eventPrincipal: principalType(A),
    eventResource:  resourceType(A),
}
"#;

fn canonicalize_policy_ws(src: &str) -> String {
    src.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn generate_320_synthetic_variants() -> Vec<SyntheticVariant> {
    let mut out = Vec::with_capacity(320);

    // Group V1 (48 variants): Workflow sequencing (formerly chain depth 1..2, windows, amounts, pinned/unpinned)
    let v1_windows = ["30s", "2m", "5m", "15m", "1h", "24h"];
    let v1_amounts = [1000i64, 25000];
    for (wi, w) in v1_windows.iter().enumerate() {
        for (ai, &amt) in v1_amounts.iter().enumerate() {
            for depth in 1..=2 {
                for unpinned in [false, true] {
                    let ev = unpinned.then(|| VARIANT_UNPINNED_EVENTS.to_string());
                    let pin_field = if unpinned {
                        "eventResource: resource"
                    } else {
                        ""
                    };
                    let sep = if unpinned { ", " } else { "" };
                    let policy = if depth == 1 {
                        format!(
                            r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    formerly within {w} AgentCore::Action::"GetProfile"::response{{ {pin_field} }}
}}
when {{ context.input.amount <= {amt} }};"#
                        )
                    } else {
                        format!(
                            r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    formerly within {w} AgentCore::Action::"GetProfile"::response{{ {pin_field}{sep}output.approved: true }}
    && formerly within 30s AgentCore::Action::"GetQuote"::response{{ {pin_field} }}
}}
when {{ context.input.amount <= {amt} }};"#
                        )
                    };
                    out.push(SyntheticVariant {
                        id: format!("v1_seq_{wi}_{ai}_d{depth}_u{}", usize::from(unpinned)),
                        group: "V1_workflow_sequencing".into(),
                        pattern: "workflow_sequencing".into(),
                        expected_rule_count: 1,
                        clock: ClockDiscipline::Nondecreasing,
                        schema: VARIANT_SCHEMA.into(),
                        event_schema: ev,
                        policy,
                    });
                }
            }
        }
    }

    // Group V2 (40 variants): Output-to-input integrity (1..2 correlated fields, permit/forbid, windows)
    let v2_windows = ["1m", "5m", "15m", "1h", "24h"];
    for (wi, w) in v2_windows.iter().enumerate() {
        for corr in 1..=2 {
            for has_forbid in [false, true] {
                for tier_guard in [false, true] {
                    let corr_body = if corr == 1 {
                        format!(
                            r#"formerly within {w} AgentCore::Action::"GetProfile"::response{{ output.client_id: context.input.client_id }}"#
                        )
                    } else {
                        format!(
                            r#"formerly within {w} AgentCore::Action::"GetProfile"::response{{ output.client_id: context.input.client_id, output.approved: true }}
    && formerly within {w} AgentCore::Action::"GetQuote"::response{{ output.symbol: context.input.symbol }}"#
                        )
                    };
                    let static_guard = if tier_guard {
                        r#"when { context.input.tier == "gold" && context.input.amount > 0 }"#
                    } else {
                        r#"when { context.input.amount > 0 }"#
                    };
                    let extra_forbid = if has_forbid {
                        r#"
forbid(principal, action == AgentCore::Action::"Transfer", resource)
when { context.input.amount > 100000 };"#
                    } else {
                        ""
                    };
                    let policy = format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    {corr_body}
}}
{static_guard};
{extra_forbid}"#
                    );
                    out.push(SyntheticVariant {
                        id: format!(
                            "v2_o2i_{wi}_c{corr}_f{}_t{}",
                            usize::from(has_forbid),
                            usize::from(tier_guard)
                        ),
                        group: "V2_output_to_input_integrity".into(),
                        pattern: "output_to_input_integrity".into(),
                        expected_rule_count: if has_forbid { 2 } else { 1 },
                        clock: ClockDiscipline::Nondecreasing,
                        schema: VARIANT_SCHEMA.into(),
                        event_schema: None,
                        policy,
                    });
                }
            }
        }
    }

    // Group V3 (40 variants): Data freshness + Clock disciplines (StrictTicks -> HorizonDensityBounded, Arrival, Nondecreasing)
    // Distinct windows for all 10 entries so every policy text is unique even ignoring clock mode.
    let v3_specs = [
        ("3s", ClockDiscipline::StrictTicks, 1000i64),
        ("5s", ClockDiscipline::StrictTicks, 2000),
        ("8s", ClockDiscipline::StrictTicks, 3000),
        ("15s", ClockDiscipline::Nondecreasing, 4000),
        ("30s", ClockDiscipline::Nondecreasing, 5000),
        ("60s", ClockDiscipline::Nondecreasing, 6000),
        ("300s", ClockDiscipline::Nondecreasing, 7000),
        ("45s", ClockDiscipline::Arrival, 8000),
        ("120s", ClockDiscipline::Arrival, 9000),
        ("600s", ClockDiscipline::Arrival, 10000),
    ];
    for (si, (w, clock, amt_cap)) in v3_specs.iter().enumerate() {
        for mode in 0..4 {
            let (rc, policy) = match mode {
                0 => (
                    1,
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{ formerly within {w} AgentCore::Action::"GetQuote"::response{{}} }}
when {{ context.input.amount <= {amt_cap} }};"#
                    ),
                ),
                1 => (
                    1,
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    previous within {w} AgentCore::Action::"GetQuote"::response{{}}
    && sum_within(a, {w}, AgentCore::Action::"Transfer"::request{{ input.amount: a }}) <= {amt_cap}
}};"#
                    ),
                ),
                2 => (
                    1,
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    formerly within {w} AgentCore::Action::"GetQuote"::response{{ output.symbol: context.input.symbol }}
}}
when {{ context.input.amount <= {amt_cap} }};"#
                    ),
                ),
                _ => (
                    2,
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when {{ context.input.amount <= {amt_cap} }};
forbid(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    !AgentCore::Action::"GetQuote"::response{{}} since within {w} AgentCore::Action::"GetProfile"::response{{}}
}};"#
                    ),
                ),
            };
            out.push(SyntheticVariant {
                id: format!("v3_fresh_{si}_m{mode}"),
                group: "V3_data_freshness_clocks".into(),
                pattern: "data_freshness".into(),
                expected_rule_count: rc,
                clock: *clock,
                schema: VARIANT_SCHEMA.into(),
                event_schema: Some(VARIANT_UNPINNED_EVENTS.into()),
                policy,
            });
        }
    }

    // Group V4 (48 variants): Cumulative budget (sum_within on request/response, thresholds 100..500000)
    let v4_caps = [100i64, 1_000, 5_000, 60_000, 250_000, 500_000];
    let v4_wins = ["5m", "1h", "12h", "24h"];
    for (ci, &cap) in v4_caps.iter().enumerate() {
        for (wi, w) in v4_wins.iter().enumerate() {
            for is_req in [true, false] {
                let kind = if is_req { "request" } else { "response" };
                let policy = format!(
                    r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when {{ context.input.amount > 0 && context.input.amount <= {cap} }};
forbid(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    sum_within(a, {w}, AgentCore::Action::"Transfer"::{kind}{{ input.amount: a }}) >= {cap}
}};"#
                );
                out.push(SyntheticVariant {
                    id: format!("v4_sum_{ci}_{wi}_{kind}"),
                    group: "V4_cumulative_budget".into(),
                    pattern: "cumulative_budget".into(),
                    expected_rule_count: 2,
                    clock: ClockDiscipline::Nondecreasing,
                    schema: VARIANT_SCHEMA.into(),
                    event_schema: None,
                    policy,
                });
            }
        }
    }

    // Group V5 (48 variants): Rate limiting (count_within + count_distinct_within)
    let v5_counts = [2i64, 5, 10, 50, 500, 5_000];
    let v5_wins = ["1m", "5m", "1h", "24h"];
    for (ci, &n) in v5_counts.iter().enumerate() {
        for (wi, w) in v5_wins.iter().enumerate() {
            let pol_count = format!(
                r#"permit(principal, action == AgentCore::Action::"Transfer", resource);
forbid(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    count_within({w}, AgentCore::Action::"Transfer"::request{{ input.amount: _ }}) > {n}
}};"#
            );
            out.push(SyntheticVariant {
                id: format!("v5_count_{ci}_{wi}"),
                group: "V5_rate_and_distinct".into(),
                pattern: "rate_limiting".into(),
                expected_rule_count: 2,
                clock: ClockDiscipline::Nondecreasing,
                schema: VARIANT_SCHEMA.into(),
                event_schema: None,
                policy: pol_count,
            });

            let distinct_n = [2i64, 3, 5, 10, 20, 30][ci];
            let pol_distinct = format!(
                r#"permit(principal, action == AgentCore::Action::"Transfer", resource);
forbid(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    count_distinct_within(u, {w}, AgentCore::Action::"Transfer"::request{{ input.recipient: u }}) > {distinct_n}
}};"#
            );
            out.push(SyntheticVariant {
                id: format!("v5_distinct_{ci}_{wi}"),
                group: "V5_rate_and_distinct".into(),
                pattern: "rate_limiting".into(),
                expected_rule_count: 2,
                clock: ClockDiscipline::Nondecreasing,
                schema: VARIANT_SCHEMA.into(),
                event_schema: Some(VARIANT_UNPINNED_EVENTS.into()),
                policy: pol_distinct,
            });
        }
    }

    // Group V6 (48 variants): Human approval & open-session (!L since R -> SmallTraceMem0, ClockMonitor)
    let v6_wins = ["5m", "30m", "1h", "8h", "12h", "24h"];
    for (wi, w) in v6_wins.iter().enumerate() {
        for kind in 0..8 {
            let (ev, policy) = match kind {
                0 => (
                    Some(VARIANT_UNPINNED_EVENTS.into()),
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    !AgentCore::Action::"Transfer"::response{{}}
    since within {w}
    AgentCore::Action::"Approve"::response{{}}
}};"#
                    ),
                ),
                1 => (
                    Some(VARIANT_UNPINNED_EVENTS.into()),
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    !AgentCore::Action::"Logout"::request{{}}
    since within {w}
    AgentCore::Action::"Login"::response{{ output.ok: true }}
}};"#
                    ),
                ),
                2 => (
                    Some(VARIANT_UNPINNED_EVENTS.into()),
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when {{
    context.input.amount <= 10000
    || temporal {{
        !AgentCore::Action::"Transfer"::response{{}}
        since within {w}
        AgentCore::Action::"Approve"::response{{ input.status: "approved" }}
    }}
}};"#
                    ),
                ),
                3 => (
                    Some(VARIANT_UNPINNED_EVENTS.into()),
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    !AgentCore::Action::"Revoke"::response{{}}
    since within {w}
    AgentCore::Action::"Approve"::response{{ output.approved: true }}
}}
when temporal {{
    !AgentCore::Action::"Logout"::request{{}}
    since within {w}
    AgentCore::Action::"Login"::response{{ output.ok: true }}
}};"#
                    ),
                ),
                4 => (
                    None,
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    !AgentCore::Action::"Revoke"::request{{ input.ref_id: context.input.client_id }}
    since within {w}
    AgentCore::Action::"Approve"::response{{ input.ref_id: context.input.client_id }}
}};"#
                    ),
                ),
                5 => (
                    Some(VARIANT_UNPINNED_EVENTS.into()),
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    formerly within 2m AgentCore::Action::"GetQuote"::response{{}}
    && !AgentCore::Action::"Transfer"::response{{}}
       since within {w}
       AgentCore::Action::"Approve"::response{{}}
}};"#
                    ),
                ),
                6 => (
                    Some(VARIANT_UNPINNED_EVENTS.into()),
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    AgentCore::Action::"GetQuote"::response{{}}
    since within {w}
    AgentCore::Action::"Login"::response{{}}
}};"#
                    ),
                ),
                _ => (
                    Some(VARIANT_UNPINNED_EVENTS.into()),
                    format!(
                        r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{
    (formerly within 1m AgentCore::Action::"GetQuote"::response{{}})
    since within {w}
    AgentCore::Action::"Login"::response{{ output.ok: true }}
}};"#
                    ),
                ),
            };
            out.push(SyntheticVariant {
                id: format!("v6_appr_{wi}_k{kind}"),
                group: "V6_human_approval_since".into(),
                pattern: "human_approval".into(),
                expected_rule_count: 1,
                clock: ClockDiscipline::Nondecreasing,
                schema: VARIANT_SCHEMA.into(),
                event_schema: ev,
                policy,
            });
        }
    }

    // Group V7 (48 variants, T03-12): 6 windows x 8 strictly distinct multi-rule structures (2..10 rules, exact rule counts!)
    let v7_wins = ["1m", "5m", "15m", "1h", "6h", "24h"];
    for (wi, w) in v7_wins.iter().enumerate() {
        for shape in 0..8usize {
            let mut rules: Vec<String> = Vec::new();
            let (pat, label) = match shape {
                0 => {
                    // 2 rules: trust decay permit + static cap forbid
                    rules.push(format!(
                        r#"permit(principal, action == AgentCore::Action::"Rebalance", resource)
when temporal {{ formerly within {w} AgentCore::Action::"Login"::response{{ output.ok: true }} }};"#
                    ));
                    rules.push(
                        r#"forbid(principal, action == AgentCore::Action::"Rebalance", resource)
when { context.input.amount > 50000 };"#
                            .into(),
                    );
                    ("historical_trust_evolution", "decay_r2")
                }
                1 => {
                    // 3 rules: trust decay + quote freshness + static cap forbid
                    rules.push(format!(
                        r#"permit(principal, action == AgentCore::Action::"Rebalance", resource)
when temporal {{ formerly within {w} AgentCore::Action::"Login"::response{{ output.ok: true }} && formerly within 30s AgentCore::Action::"GetQuote"::response{{}} }};"#
                    ));
                    rules.push(
                        r#"forbid(principal, action == AgentCore::Action::"Rebalance", resource)
when { context.input.amount > 50000 };"#
                            .into(),
                    );
                    rules.push(format!(
                        r#"forbid(principal, action == AgentCore::Action::"Rebalance", resource)
when temporal {{ formerly within {w} AgentCore::Action::"Revoke"::request{{}} }};"#
                    ));
                    ("historical_trust_evolution", "decay_r3")
                }
                _ => {
                    // Shapes 2..=7: 4, 5, 6, 7, 8, 9 exact rules building full mutual-exclusion + banking/portfolio stacks
                    rules.push(
                        r#"permit(principal, action == AgentCore::Action::"Approve", resource);"#
                            .into(),
                    );
                    rules.push(
                        r#"permit(principal, action == AgentCore::Action::"Revoke", resource);"#
                            .into(),
                    );
                    rules.push(format!(
                        r#"forbid(principal, action == AgentCore::Action::"Revoke", resource)
when temporal {{ formerly within {w} AgentCore::Action::"Approve"::request{{ input.ref_id: context.input.ref_id }} }};"#
                    ));
                    rules.push(format!(
                        r#"forbid(principal, action == AgentCore::Action::"Approve", resource)
when temporal {{ formerly within {w} AgentCore::Action::"Revoke"::request{{ input.ref_id: context.input.ref_id }} }};"#
                    ));
                    if shape >= 3 {
                        rules.push(format!(
                            r#"permit(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{ formerly within {w} AgentCore::Action::"GetProfile"::response{{}} }}
when {{ context.input.amount > 0 && context.input.amount <= 10000 }};"#
                        ));
                    }
                    if shape >= 4 {
                        rules.push(format!(
                            r#"forbid(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{ count_within({w}, AgentCore::Action::"Transfer"::request{{}}) > 5 }};"#
                        ));
                    }
                    if shape >= 5 {
                        rules.push(format!(
                            r#"forbid(principal, action == AgentCore::Action::"Transfer", resource)
when temporal {{ sum_within(a, {w}, AgentCore::Action::"Transfer"::request{{ input.amount: a }}) >= 60000 }};"#
                        ));
                    }
                    if shape >= 6 {
                        rules.push(format!(
                            r#"permit(principal, action == AgentCore::Action::"Rebalance", resource)
when temporal {{ formerly within {w} AgentCore::Action::"Login"::response{{}} }};"#
                        ));
                    }
                    if shape >= 7 {
                        rules.push(
                            r#"forbid(principal, action == AgentCore::Action::"Transfer", resource)
when { context.input.tier == "blocked" };"#
                                .into(),
                        );
                    }
                    ("mutual_exclusion+composition", "comp")
                }
            };
            let rc = rules.len();
            out.push(SyntheticVariant {
                id: format!("v7_{label}_{wi}_s{shape}_r{rc}"),
                group: "V7_mutex_trust_multirule".into(),
                pattern: pat.into(),
                expected_rule_count: rc,
                clock: ClockDiscipline::Nondecreasing,
                schema: VARIANT_SCHEMA.into(),
                event_schema: None,
                policy: rules.join("\n"),
            });
        }
    }

    assert_eq!(out.len(), 320, "expected exactly 320 synthetic variants");
    let unique: BTreeSet<(String, bool, u8)> = out
        .iter()
        .map(|v| {
            let clock_tag = match v.clock {
                ClockDiscipline::Nondecreasing => 0,
                ClockDiscipline::StrictTicks => 1,
                ClockDiscipline::Arrival => 2,
            };
            (
                canonicalize_policy_ws(&v.policy),
                v.event_schema.is_some(),
                clock_tag,
            )
        })
        .collect();
    assert_eq!(
        unique.len(),
        out.len(),
        "T03-12: all 320 synthetic variants must be unique after canonicalization"
    );
    out
}

async fn evaluate_synthetic_variants(
    variants: &[SyntheticVariant],
    base_cfg: &AnalysisConfig,
    sampling: EvalSamplingConfig,
    run_solver_stress_subset: bool,
) -> JsonValue {
    let mut compiled = 0usize;
    let mut failed = 0usize;
    let mut unbounded = 0usize;
    let mut tier_dist: BTreeMap<String, usize> = BTreeMap::new();
    let mut frag_dist: BTreeMap<String, usize> = BTreeMap::new();
    let mut group_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut pattern_counts: BTreeMap<String, usize> = BTreeMap::new();

    // T03-12: Stratified solver sampling across ALL (group, route) strata so every decidable fragment
    // AND Tier-3 fallback is represented in solver stress evaluation.
    let mut by_route: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut by_group: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut compiled_items: Vec<Option<(CompiledDogwoodBundle, AnalysisConfig, String)>> =
        Vec::with_capacity(variants.len());

    for (idx, v) in variants.iter().enumerate() {
        *group_counts.entry(v.group.clone()).or_insert(0) += 1;
        *pattern_counts.entry(v.pattern.clone()).or_insert(0) += 1;
        let cfg = AnalysisConfig {
            clock: v.clock,
            ..base_cfg.clone()
        };
        match compile_dogwood(&v.schema, v.event_schema.as_deref(), None, &v.policy, &cfg) {
            Ok(bundle) => {
                let actual_rc = bundle.lowered().as_cedar().policies().count();
                assert_eq!(
                    actual_rc, v.expected_rule_count,
                    "T03-12 rule count mismatch on {}: expected {}, got {actual_rc}",
                    v.id, v.expected_rule_count
                );
                compiled += 1;
                let cert = classify_bundle(&bundle, &cfg).expect("classify synthetic variant");
                let tn = tier_name(cert.tier);
                let fnm = fragment_name(cert.fragment.as_ref());
                let route_key = format!("{tn}/{fnm}");
                *tier_dist.entry(tn).or_insert(0) += 1;
                *frag_dist.entry(fnm).or_insert(0) += 1;
                if cert
                    .bound_certificate
                    .as_ref()
                    .is_some_and(BoundCertificate::is_unbounded_complete)
                {
                    unbounded += 1;
                }
                by_route.entry(route_key.clone()).or_default().push(idx);
                by_group.entry(v.group.clone()).or_default().push(idx);
                compiled_items.push(Some((bundle, cfg, route_key)));
            }
            Err(_) => {
                failed += 1;
                compiled_items.push(None);
            }
        }
    }

    let mut selected_indices: BTreeSet<usize> = BTreeSet::new();
    if run_solver_stress_subset {
        // First pick up to 4 representatives from EVERY route stratum (guarantees 100% route coverage)
        for indices in by_route.values() {
            let take_n = indices.len().min(4);
            let step = (indices.len() / take_n).max(1);
            for k in 0..take_n {
                selected_indices.insert(indices[k * step]);
            }
        }
        // Then ensure at least 6 representatives per group (roughly ~64 total)
        for indices in by_group.values() {
            let take_n = indices.len().min(6);
            let step = (indices.len() / take_n).max(1);
            for k in 0..take_n {
                selected_indices.insert(indices[k * step]);
            }
        }
    }

    let mut stress_medians_ms = Vec::new();
    let mut stress_outcomes: BTreeMap<String, usize> = BTreeMap::new();
    let mut stress_routes: BTreeMap<String, usize> = BTreeMap::new();
    let mut stress_total_timeouts = 0usize;
    let mut stress_all_consistent = true;
    let mut stress_rows = Vec::new();
    for idx in &selected_indices {
        let v = &variants[*idx];
        let Some((bundle, cfg, route_key)) = compiled_items[*idx].as_ref() else {
            continue;
        };
        let (stats, runs) = measure_adaptive_async(
            sampling,
            || async { check_always_denies(bundle, cfg).await },
            |res| match res {
                Ok(o) => {
                    let to = check_outcome_has_timeout(o);
                    let unk = !to && matches!(o, CheckOutcome::Unknown { .. });
                    SampleVerdict {
                        verdict_key: outcome_label(o).to_string(),
                        timed_out: to,
                        non_timeout_unknown: unk,
                        errored: false,
                    }
                }
                Err(e) => {
                    let msg = e.to_string();
                    let to = reason_indicates_timeout(&msg);
                    SampleVerdict {
                        verdict_key: format!("Error({msg})"),
                        timed_out: to,
                        non_timeout_unknown: !to && e.is_solver_unknown(),
                        errored: !to && !e.is_solver_unknown(),
                    }
                }
            },
        )
        .await;
        let status = match runs.last().unwrap() {
            Ok(o) => outcome_label(o).to_string(),
            Err(e) => format!("Error({e})"),
        };
        stress_medians_ms.push(stats.timing.median_ms);
        stress_total_timeouts += stats.timeout_count;
        stress_all_consistent &= stats.verdict_consistent;
        *stress_outcomes.entry(status.clone()).or_insert(0) += 1;
        *stress_routes.entry(route_key.clone()).or_insert(0) += 1;
        stress_rows.push(json!({
            "id": v.id,
            "group": v.group,
            "route": route_key,
            "rule_count": v.expected_rule_count,
            "status": status,
            "median_ms": round3(stats.timing.median_ms),
            "iqr_ms": round3(stats.timing.iqr_ms),
            "timeout_count": stats.timeout_count,
            "verdict_consistent": stats.verdict_consistent,
            "timing": stats.to_json(),
        }));
    }

    json!({
        "strictly_synthetic_variants": true,
        "evaluation_role": "classification_and_routing_only",
        "timing_note": "The 320 synthetic variants are evaluated strictly for compilation support, tier/fragment routing distribution, and unbounded completeness coverage (no single-run timing claims). Full multi-sample performance timing (1 warmup + 5/10 measured runs) is collected on the 64-sample stratified solver_stress_subset.",
        "total_variants": variants.len(),
        "compiled_count": compiled,
        "compile_failed_count": failed,
        "compile_rate": rate_opt(compiled, variants.len()),
        "unbounded_certified_count": unbounded,
        "unbounded_certified_rate": rate_opt(unbounded, compiled),
        "group_counts": group_counts,
        "pattern_counts": pattern_counts,
        "tier_distribution": tier_dist,
        "fragment_distribution": frag_dist,
        "solver_stress_subset": {
            "sampling_strategy": "stratified_by_all_routes_and_all_7_groups",
            "count": stress_rows.len(),
            "route_coverage": stress_routes,
            "outcome_distribution": stress_outcomes,
            "total_timeouts": stress_total_timeouts,
            "all_verdicts_consistent": stress_all_consistent,
            "latency_ms": if stress_medians_ms.is_empty() { json!(null) } else { TimingStats::from_samples(stress_medians_ms).to_json() },
            "samples": stress_rows,
        },
    })
}

// ---------------------------------------------------------------------------
// Section 3: Baseline 1 — Upstream cedar-policy-symcc 0.8.0 (External Static Baseline)
// + Internal Static SA Ablation (36 static common cases + 11 temporal cases)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct UpstreamSymccRun {
    holds: bool,
    queries: usize,
    compile_ms: f64,
    solve_ms: f64,
}

async fn run_upstream_symcc_query(
    kind: &str,
    schema_src: &str,
    lhs_src: &str,
    rhs_src: Option<&str>,
    cfg: &AnalysisConfig,
) -> grimsel_symcc::Result<UpstreamSymccRun> {
    let t_compile = Instant::now();
    let (schema, _) = CedarSchema::from_cedarschema_str(schema_src)
        .map_err(|e| grimsel_symcc::Error::DogwoodFrontend(e.to_string()))?;
    let p1 = CedarPolicySet::from_str(lhs_src)
        .map_err(|e| grimsel_symcc::Error::DogwoodFrontend(e.to_string()))?;
    let p2_opt = match rhs_src {
        Some(rs) => Some(
            CedarPolicySet::from_str(rs)
                .map_err(|e| grimsel_symcc::Error::DogwoodFrontend(e.to_string()))?,
        ),
        None => None,
    };
    let mut compiled_pairs = Vec::new();
    for env in schema.request_envs() {
        let c1 = UpstreamCompiledPolicySet::compile(&p1, &env, &schema)?;
        let c2 = match &p2_opt {
            Some(p2) => Some(UpstreamCompiledPolicySet::compile(p2, &env, &schema)?),
            None => None,
        };
        compiled_pairs.push((c1, c2));
    }
    let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;

    let t_solve = Instant::now();
    let solver = Cvc5ProcessConfig::from_analysis_config(cfg)?.spawn_local_solver()?;
    let mut compiler = CedarSymCompiler::new(solver)?;
    let mut all_hold = true;
    let mut queries = 0usize;
    for (c1, c2_opt) in &compiled_pairs {
        queries += 1;
        let holds = match kind {
            "always_denies" => compiler.check_always_denies_opt(c1).await?,
            "implies" => {
                compiler
                    .check_implies_opt(c1, c2_opt.as_ref().unwrap())
                    .await?
            }
            "disjoint" => {
                compiler
                    .check_disjoint_opt(c1, c2_opt.as_ref().unwrap())
                    .await?
            }
            "equivalent" => {
                compiler
                    .check_equivalent_opt(c1, c2_opt.as_ref().unwrap())
                    .await?
            }
            _ => panic!("unknown upstream symcc query kind {kind}"),
        };
        if !holds {
            all_hold = false;
        }
    }
    let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;
    Ok(UpstreamSymccRun {
        holds: all_hold,
        queries,
        compile_ms,
        solve_ms,
    })
}

struct StaticCommonCase {
    id: &'static str,
    category: &'static str,
    kind: &'static str, // "always_denies" | "implies" | "disjoint" | "equivalent"
    schema: &'static str,
    lhs: &'static str,
    rhs: Option<&'static str>,
    expected_holds: bool,
}

const B1_STATIC_SCHEMA: &str = r#"
namespace StaticEval {
  entity User;
  entity Resource;
  action "Read" appliesTo {
    principal: [User],
    resource: [Resource],
    context: { input: { level: Long, env: String, ip: ipaddr } }
  };
  action "Write" appliesTo {
    principal: [User],
    resource: [Resource],
    context: { input: { amount: Long, env: String } }
  };
}
"#;

const B1_RICH_SCHEMA: &str = r#"
namespace RichStatic {
  entity Role;
  entity Group in [Role];
  entity User in [Group];
  entity Folder;
  entity Doc in [Folder];

  action "Access" appliesTo {
    principal: [User],
    resource: [Doc],
    context: {
      input: {
        amount: Long,
        level: Long,
        env: String,
        path: String,
        scopes: Set<String>,
        ip: ipaddr,
        mfa?: Bool,
        approval_id?: String
      }
    }
  };
}
"#;

const B1_BOX_STATIC_SCHEMA: &str = r#"
namespace Box {
  entity Agent;
  entity Resource;
  action "http:request" appliesTo {
    principal: [Agent],
    resource: [Resource],
    context: { input: { host: String, path: String, method: String } }
  };
  action "fs:read" appliesTo {
    principal: [Agent],
    resource: [Resource],
    context: { input: { path: String } }
  };
  action "shell:exec" appliesTo {
    principal: [Agent],
    resource: [Resource],
    context: { input: { program: String } }
  };
  action "net:connect" appliesTo {
    principal: [Agent],
    resource: [Resource],
    context: { input: { host: String, ip4?: String } }
  };
}
namespace outbox {
  action "send_email" appliesTo {
    principal: [Box::Agent],
    resource: [Box::Resource],
    context: { input: { to: String, subject: String } }
  };
}
"#;

fn baseline1_static_common_cases() -> Vec<StaticCommonCase> {
    let cases = vec![
        // --- Original 6 static cases (preserved verbatim) ---
        StaticCommonCase {
            id: "b1_static_01_cav2020_fig1_implies",
            category: "cav2020_scalar",
            kind: "implies",
            schema: B1_STATIC_SCHEMA,
            lhs: r#"
                permit(principal == StaticEval::User::"alice", action == StaticEval::Action::"Read", resource)
                when { context.input.level >= 10 && context.input.env == "prod" };
            "#,
            rhs: Some(
                r#"
                permit(principal == StaticEval::User::"alice", action == StaticEval::Action::"Read", resource)
                when { context.input.level >= 5 };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_02_cidr_implies",
            category: "cidr_network",
            kind: "implies",
            schema: B1_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == StaticEval::Action::"Read", resource)
                when { context.input.ip.isInRange(ip("10.0.1.0/24")) };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == StaticEval::Action::"Read", resource)
                when { context.input.ip.isInRange(ip("10.0.0.0/16")) };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_03_disjoint_env",
            category: "cav2020_scalar",
            kind: "disjoint",
            schema: B1_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == StaticEval::Action::"Write", resource)
                when { context.input.env == "prod" && context.input.amount <= 100 };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == StaticEval::Action::"Write", resource)
                when { context.input.env == "dev" };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_04_contradiction_always_denies",
            category: "numeric_bounds",
            kind: "always_denies",
            schema: B1_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == StaticEval::Action::"Write", resource)
                when { context.input.amount > 100 };
                forbid(principal, action == StaticEval::Action::"Write", resource)
                when { context.input.amount >= 50 };
            "#,
            rhs: None,
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_05_non_implies_ce",
            category: "numeric_bounds",
            kind: "implies",
            schema: B1_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == StaticEval::Action::"Write", resource)
                when { context.input.amount <= 500 };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == StaticEval::Action::"Write", resource)
                when { context.input.amount <= 100 };
            "#,
            ),
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_06_strands_box_memory_only",
            category: "aws_strands_box",
            kind: "always_denies",
            schema: r#"
                namespace Box {
                  entity Agent;
                  entity Resource;
                  action "http:request" appliesTo {
                    principal: [Agent],
                    resource: [Resource],
                    context: { input: { host: String, path: String, method: String } }
                  };
                }
            "#,
            lhs: r#"
                permit(principal, action == Box::Action::"http:request", resource)
                when { context.input.host == "bedrock-agentcore.us-east-1.amazonaws.com" && context.input.path == "/admin/delete" };
                forbid(principal, action == Box::Action::"http:request", resource)
                when { context.input.host like "bedrock-agentcore.*.amazonaws.com" && !(context.input.path like "/memories/*") };
            "#,
            rhs: None,
            expected_holds: true,
        },
        // --- 30 additional diverse realistic static cases (total = 36) ---
        // Implies (8 new -> 11 total: 7 true, 4 false)
        StaticCommonCase {
            id: "b1_static_07_rbac_group_forbid_tightening_implies",
            category: "rbac_hierarchy",
            kind: "implies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal in RichStatic::Group::"eng", action == RichStatic::Action::"Access", resource in RichStatic::Folder::"sec");
                forbid(principal in RichStatic::Group::"eng", action == RichStatic::Action::"Access", resource)
                when { context.input.amount > 100 };
            "#,
            rhs: Some(
                r#"
                permit(principal in RichStatic::Group::"eng", action == RichStatic::Action::"Access", resource);
                forbid(principal in RichStatic::Group::"eng", action == RichStatic::Action::"Access", resource)
                when { context.input.amount > 500 };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_08_rbac_group_not_implies_single_user",
            category: "rbac_hierarchy",
            kind: "implies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal in RichStatic::Group::"eng", action == RichStatic::Action::"Access", resource);
            "#,
            rhs: Some(
                r#"
                permit(principal == RichStatic::User::"alice", action == RichStatic::Action::"Access", resource);
            "#,
            ),
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_09_set_contains_all_implies_member",
            category: "set_operations",
            kind: "implies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.scopes.containsAll(["read", "audit"]) };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.scopes.contains("read") };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_10_set_contains_any_not_implies_specific",
            category: "set_operations",
            kind: "implies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.scopes.containsAny(["read", "write"]) };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.scopes.contains("read") };
            "#,
            ),
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_11_strands_box_fs_subtree_implies",
            category: "aws_strands_box",
            kind: "implies",
            schema: B1_BOX_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == Box::Action::"fs:read", resource)
                when { context.input.path like "~/project/src/*" };
                forbid(principal, action == Box::Action::"fs:read", resource)
                when { context.input.path like "~/project/.env*" || context.input.path like "~/project/*/.env*" };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == Box::Action::"fs:read", resource)
                when { context.input.path == "~/project" || context.input.path like "~/project/*" };
                forbid(principal, action == Box::Action::"fs:read", resource)
                when { context.input.path like "~/project/.env*" || context.input.path like "~/project/*/.env*" };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_12_aws_banking_static_tier_implies",
            category: "aws_agentcore_static",
            kind: "implies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount > 0 && context.input.amount <= 5000 && context.input.env == "gold" && context.input has mfa && context.input.mfa };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount > 0 && context.input.amount <= 10000 };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_13_strands_box_github_post_non_implies",
            category: "aws_strands_box",
            kind: "implies",
            schema: B1_BOX_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == Box::Action::"http:request", resource)
                when { context.input.host == "api.github.com" };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == Box::Action::"http:request", resource)
                when { context.input.host == "api.github.com" };
                forbid(principal, action == Box::Action::"http:request", resource)
                when { context.input.host == "api.github.com" && context.input.method != "GET" };
            "#,
            ),
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_14_cidr_wider_not_implies_narrower",
            category: "cidr_network",
            kind: "implies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.ip.isInRange(ip("10.0.0.0/16")) };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.ip.isInRange(ip("10.0.1.0/24")) };
            "#,
            ),
            expected_holds: false,
        },
        // Always denies (7 new -> 9 total: 6 true, 3 false)
        StaticCommonCase {
            id: "b1_static_15_numeric_band_contradiction_denies",
            category: "numeric_bounds",
            kind: "always_denies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount >= 100 && context.input.amount <= 500 };
                forbid(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount >= 50 };
            "#,
            rhs: None,
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_16_strands_box_imds_ipv4_always_denies",
            category: "aws_strands_box",
            kind: "always_denies",
            schema: B1_BOX_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == Box::Action::"net:connect", resource)
                when { context.input has ip4 && context.input.ip4 == "169.254.169.254" };
                forbid(principal, action == Box::Action::"net:connect", resource)
                when { context.input has ip4 && (context.input.ip4 like "169.254.*" || context.input.ip4 == "168.63.129.16") };
            "#,
            rhs: None,
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_17_strands_box_outbox_recipient_always_denies",
            category: "aws_strands_box",
            kind: "always_denies",
            schema: B1_BOX_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == outbox::Action::"send_email", resource)
                when { context.input.to == "attacker@evil.example" };
                forbid(principal, action == outbox::Action::"send_email", resource)
                when { !(["ops@example.com", "a@example.com"].contains(context.input.to)) };
            "#,
            rhs: None,
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_18_optional_has_contradiction_denies",
            category: "optional_attrs",
            kind: "always_denies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input has mfa && context.input.mfa == true };
                forbid(principal, action == RichStatic::Action::"Access", resource)
                when { context.input has mfa };
            "#,
            rhs: None,
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_19_partial_forbid_carveout_reachable",
            category: "numeric_bounds",
            kind: "always_denies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount > 0 && context.input.amount <= 1000 };
                forbid(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount > 500 };
            "#,
            rhs: None,
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_20_strands_box_shell_allowlist_reachable",
            category: "aws_strands_box",
            kind: "always_denies",
            schema: B1_BOX_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == Box::Action::"shell:exec", resource)
                when { ["ls", "cat", "grep", "wc"].contains(context.input.program) };
                forbid(principal, action == Box::Action::"shell:exec", resource)
                when { context.input.program == "rm" || context.input.program == "curl" };
            "#,
            rhs: None,
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_21_rbac_optional_absent_reachable",
            category: "rbac_hierarchy",
            kind: "always_denies",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal in RichStatic::Group::"eng", action == RichStatic::Action::"Access", resource in RichStatic::Folder::"sec")
                when { !(context.input has approval_id) && context.input.level >= 3 };
            "#,
            rhs: None,
            expected_holds: false,
        },
        // Disjoint (7 new -> 8 total: 5 true, 3 false)
        StaticCommonCase {
            id: "b1_static_22_numeric_partition_disjoint",
            category: "numeric_bounds",
            kind: "disjoint",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount < 100 };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount >= 100 };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_23_cidr_subnets_disjoint",
            category: "cidr_network",
            kind: "disjoint",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.ip.isInRange(ip("10.0.0.0/8")) };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.ip.isInRange(ip("192.168.0.0/16")) };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_24_strands_box_hosts_disjoint",
            category: "aws_strands_box",
            kind: "disjoint",
            schema: B1_BOX_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == Box::Action::"http:request", resource)
                when { context.input.host == "api.github.com" };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == Box::Action::"http:request", resource)
                when { context.input.host like "bedrock-runtime.*.amazonaws.com" };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_25_string_prefix_wildcards_disjoint",
            category: "strings_wildcards",
            kind: "disjoint",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.path like "/memories/*" };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.path like "/admin/*" };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_26_string_wildcards_overlapping_not_disjoint",
            category: "strings_wildcards",
            kind: "disjoint",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.path like "~/project/*" };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.path like "*/*.env*" };
            "#,
            ),
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_27_rbac_group_and_user_not_disjoint",
            category: "rbac_hierarchy",
            kind: "disjoint",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal in RichStatic::Group::"eng", action == RichStatic::Action::"Access", resource);
            "#,
            rhs: Some(
                r#"
                permit(principal == RichStatic::User::"alice", action == RichStatic::Action::"Access", resource);
            "#,
            ),
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_28_set_membership_not_disjoint",
            category: "set_operations",
            kind: "disjoint",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.scopes.contains("read") };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.scopes.contains("write") };
            "#,
            ),
            expected_holds: false,
        },
        // Equivalent (8 new -> 8 total: 5 true, 3 false)
        StaticCommonCase {
            id: "b1_static_29_unless_forbid_vs_when_permit_equiv",
            category: "cav2020_scalar",
            kind: "equivalent",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource);
                forbid(principal, action == RichStatic::Action::"Access", resource)
                unless { context.input.env == "prod" && context.input.level >= 5 };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.env == "prod" && context.input.level >= 5 };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_30_split_numeric_interval_union_equiv",
            category: "numeric_bounds",
            kind: "equivalent",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount < 100 };
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount >= 100 && context.input.amount <= 500 };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount <= 500 };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_31_shadowed_forbid_elimination_equiv",
            category: "cav2020_scalar",
            kind: "equivalent",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount <= 100 };
                forbid(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount > 200 };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount <= 100 };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_32_ite_vs_split_permits_equiv",
            category: "aws_agentcore_static",
            kind: "equivalent",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { if context.input.env == "prod" then context.input.amount <= 100 else context.input.amount <= 1000 };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.env == "prod" && context.input.amount <= 100 };
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.env != "prod" && context.input.amount <= 1000 };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_33_strands_box_allowlist_set_vs_or_equiv",
            category: "aws_strands_box",
            kind: "equivalent",
            schema: B1_BOX_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == Box::Action::"shell:exec", resource)
                when { ["ls", "cat", "grep"].contains(context.input.program) };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == Box::Action::"shell:exec", resource)
                when { context.input.program == "ls" || context.input.program == "cat" || context.input.program == "grep" };
            "#,
            ),
            expected_holds: true,
        },
        StaticCommonCase {
            id: "b1_static_34_boundary_off_by_one_not_equiv",
            category: "numeric_bounds",
            kind: "equivalent",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount <= 100 };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input.amount < 100 };
            "#,
            ),
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_35_optional_has_missing_branch_not_equiv",
            category: "optional_attrs",
            kind: "equivalent",
            schema: B1_RICH_SCHEMA,
            lhs: r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { context.input has mfa && context.input.mfa };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == RichStatic::Action::"Access", resource)
                when { if context.input has mfa then context.input.mfa else true };
            "#,
            ),
            expected_holds: false,
        },
        StaticCommonCase {
            id: "b1_static_36_strands_box_nested_env_forbid_not_equiv",
            category: "aws_strands_box",
            kind: "equivalent",
            schema: B1_BOX_STATIC_SCHEMA,
            lhs: r#"
                permit(principal, action == Box::Action::"fs:read", resource)
                when { context.input.path like "~/project/*" };
                forbid(principal, action == Box::Action::"fs:read", resource)
                when { context.input.path like "~/project/.env*" };
            "#,
            rhs: Some(
                r#"
                permit(principal, action == Box::Action::"fs:read", resource)
                when { context.input.path like "~/project/*" };
                forbid(principal, action == Box::Action::"fs:read", resource)
                when { context.input.path like "~/project/.env*" || context.input.path like "~/project/*/.env*" };
            "#,
            ),
            expected_holds: false,
        },
    ];
    assert_eq!(
        cases.len(),
        36,
        "Baseline 1 static common suite must contain exactly 36 cases"
    );
    let unique_ids: BTreeSet<&str> = cases.iter().map(|c| c.id).collect();
    assert_eq!(
        unique_ids.len(),
        cases.len(),
        "Baseline 1 static case IDs must be unique"
    );
    cases
}

/// Every temporal Baseline 1 case carries BOTH:
/// - `expected_holds`: independent mathematical ground truth on the ORIGINAL temporal policy;
/// - `transformed_static_expected_holds`: exact mathematical truth on the STRIPPED static problem
///   actually fed to upstream `cedar-policy-symcc`, separating SymCC's own accuracy (11/11) from
///   the loss/unsoundness of the temporal-stripping reduction.
struct TemporalVsStaticCase {
    id: &'static str,
    property: &'static str, // "cold_start_deny" | "temporal_always_denies" | "temporal_implies" | "temporal_disjoint"
    expected_holds: bool,
    transformed_static_expected_holds: bool,
    mathematical_rationale: &'static str,
    schema: &'static str,
    event_schema: Option<&'static str>,
    lhs_temporal: &'static str,
    lhs_static_stripped: &'static str,
    rhs_temporal: Option<&'static str>,
    rhs_static_stripped: Option<&'static str>,
}

fn baseline1_temporal_vs_static_cases() -> Vec<TemporalVsStaticCase> {
    vec![
        TemporalVsStaticCase {
            id: "b1_temp_01_ac_banking_cold_start",
            property: "cold_start_deny",
            expected_holds: true,
            transformed_static_expected_holds: false,
            mathematical_rationale: "At empty history no prior GetProfile::response exists, so Transfer is denied at cold start",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal {
                    formerly within 2m AgentCore::Action::"GetProfile"::response{ output.client_id: context.input.client_id }
                }
                when { context.input.amount > 0 && context.input.amount <= 10000 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 && context.input.amount <= 10000 };
            "#,
            rhs_temporal: None,
            rhs_static_stripped: None,
        },
        TemporalVsStaticCase {
            id: "b1_temp_02_ac_portfolio_freshness_implies",
            property: "temporal_implies",
            expected_holds: true,
            transformed_static_expected_holds: true,
            mathematical_rationale: "Under nondecreasing clock, formerly within 30s implies formerly within 5m",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { formerly within 30s AgentCore::Action::"GetQuote"::response{} }
                when { context.input.amount <= 25000 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount <= 25000 };
            "#,
            rhs_temporal: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { formerly within 5m AgentCore::Action::"GetQuote"::response{} }
                when { context.input.amount <= 25000 };
            "#,
            ),
            rhs_static_stripped: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount <= 25000 };
            "#,
            ),
        },
        TemporalVsStaticCase {
            id: "b1_temp_03_window_contradiction_unsat",
            property: "temporal_always_denies",
            expected_holds: true,
            transformed_static_expected_holds: false,
            mathematical_rationale: "formerly within 5m implies formerly within 1h, so forbid always overrides permit",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { formerly within 5m AgentCore::Action::"Approve"::response{} };
                forbid(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { formerly within 1h AgentCore::Action::"Approve"::response{} };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource);
            "#,
            rhs_temporal: None,
            rhs_static_stripped: None,
        },
        TemporalVsStaticCase {
            id: "b1_temp_04_rate_limit_contradiction_unsat",
            property: "temporal_always_denies",
            expected_holds: true,
            transformed_static_expected_holds: false,
            mathematical_rationale: "count > 10 implies count > 5, so forbid always overrides permit",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { count_within(1h, AgentCore::Action::"Transfer"::request{}) > 10 };
                forbid(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { count_within(1h, AgentCore::Action::"Transfer"::request{}) > 5 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource);
            "#,
            rhs_temporal: None,
            rhs_static_stripped: None,
        },
        TemporalVsStaticCase {
            id: "b1_temp_05_budget_cap_tightening_implies",
            property: "temporal_implies",
            expected_holds: true,
            transformed_static_expected_holds: true,
            mathematical_rationale: "sum >= 60000 implies sum >= 30000, so tighter cap (30k) allows a subset of looser cap (60k)",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 };
                forbid(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { sum_within(a, 24h, AgentCore::Action::"Transfer"::request{ input.amount: a }) >= 30000 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 };
            "#,
            rhs_temporal: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 };
                forbid(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { sum_within(a, 24h, AgentCore::Action::"Transfer"::request{ input.amount: a }) >= 60000 };
            "#,
            ),
            rhs_static_stripped: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 };
            "#,
            ),
        },
        TemporalVsStaticCase {
            id: "b1_temp_06_distinct_quorum_contradiction",
            property: "temporal_always_denies",
            expected_holds: true,
            transformed_static_expected_holds: false,
            mathematical_rationale: "distinct > 20 implies distinct > 10, so forbid always overrides permit",
            schema: VARIANT_SCHEMA,
            event_schema: Some(VARIANT_UNPINNED_EVENTS),
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { count_distinct_within(u, 1h, AgentCore::Action::"Transfer"::request{ input.recipient: u }) > 20 };
                forbid(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { count_distinct_within(u, 1h, AgentCore::Action::"Transfer"::request{ input.recipient: u }) > 10 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource);
            "#,
            rhs_temporal: None,
            rhs_static_stripped: None,
        },
        TemporalVsStaticCase {
            id: "b1_temp_07_temporal_disjoint_count_bands",
            property: "temporal_disjoint",
            expected_holds: true,
            transformed_static_expected_holds: false,
            mathematical_rationale: "count <= 3 and count >= 5 are mutually exclusive",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { count_within(1h, AgentCore::Action::"Transfer"::request{}) <= 3 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource);
            "#,
            rhs_temporal: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { count_within(1h, AgentCore::Action::"Transfer"::request{}) >= 5 };
            "#,
            ),
            rhs_static_stripped: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource);
            "#,
            ),
        },
        TemporalVsStaticCase {
            id: "b1_temp_08_trust_decay_cold_start",
            property: "cold_start_deny",
            expected_holds: true,
            transformed_static_expected_holds: false,
            mathematical_rationale: "At empty history neither GetProfile::response nor Approve::response has occurred",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Rebalance", resource)
                when temporal {
                    formerly within 5m AgentCore::Action::"GetProfile"::response{}
                    && formerly within 15m AgentCore::Action::"Approve"::response{}
                };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Rebalance", resource);
            "#,
            rhs_temporal: None,
            rhs_static_stripped: None,
        },
        TemporalVsStaticCase {
            id: "b1_temp_09_approval_since_cold_start",
            property: "cold_start_deny",
            expected_holds: true,
            transformed_static_expected_holds: false,
            mathematical_rationale: "At empty history no Approve::response anchor exists for since",
            schema: VARIANT_SCHEMA,
            event_schema: Some(VARIANT_UNPINNED_EVENTS),
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal {
                    !AgentCore::Action::"Transfer"::response{}
                    since within 30m
                    AgentCore::Action::"Approve"::response{ input.status: "approved" }
                }
                when { context.input.amount > 10000 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 10000 };
            "#,
            rhs_temporal: None,
            rhs_static_stripped: None,
        },
        TemporalVsStaticCase {
            id: "b1_temp_10_budget_forbid_non_implies_bug",
            property: "temporal_implies",
            expected_holds: false,
            transformed_static_expected_holds: true,
            mathematical_rationale: "Looser cap (60k) does NOT imply tighter cap (30k): a $40,000 transfer is allowed by LHS and denied by RHS",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 };
                forbid(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { sum_within(a, 24h, AgentCore::Action::"Transfer"::request{ input.amount: a }) >= 60000 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 };
            "#,
            rhs_temporal: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 };
                forbid(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { sum_within(a, 24h, AgentCore::Action::"Transfer"::request{ input.amount: a }) >= 30000 };
            "#,
            ),
            rhs_static_stripped: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount > 0 };
            "#,
            ),
        },
        TemporalVsStaticCase {
            id: "b1_temp_11_reverse_freshness_non_implies_bug",
            property: "temporal_implies",
            expected_holds: false,
            transformed_static_expected_holds: true,
            mathematical_rationale: "5m freshness does NOT imply 30s freshness: a 2-minute-old quote is allowed by LHS and denied by RHS",
            schema: VARIANT_SCHEMA,
            event_schema: None,
            lhs_temporal: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { formerly within 5m AgentCore::Action::"GetQuote"::response{} }
                when { context.input.amount <= 25000 };
            "#,
            lhs_static_stripped: r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount <= 25000 };
            "#,
            rhs_temporal: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when temporal { formerly within 30s AgentCore::Action::"GetQuote"::response{} }
                when { context.input.amount <= 25000 };
            "#,
            ),
            rhs_static_stripped: Some(
                r#"
                permit(principal, action == AgentCore::Action::"Transfer", resource)
                when { context.input.amount <= 25000 };
            "#,
            ),
        },
    ]
}

#[derive(Debug, Clone)]
struct GrimselStaticRun {
    holds: bool,
    verified_refutation: bool,
    timed_out: bool,
    unknown: bool,
    compile_ms: f64,
    solve_ms: f64,
}

#[derive(Debug, Clone)]
struct GrimselTemporalRun {
    verdict: &'static str,
    decided_ok: bool,
    is_unsound: bool,
    is_positive_proof: bool,
    is_replayed_ce: bool,
    replayed_event_count: Option<usize>,
    timed_out: bool,
    unknown: bool,
    compile_ms: f64,
    solve_ms: f64,
}

async fn evaluate_baseline1(
    cfg: &AnalysisConfig,
    sampling: EvalSamplingConfig,
    limit_cases: Option<usize>,
) -> JsonValue {
    let budget = AccessSummaryBudget {
        max_dims: 8,
        max_queries: 128,
        ..AccessSummaryBudget::default()
    };

    // Part 1A: Common static fragment (36 pure Cedar cases) — 1 warmup + 5/10 runs on both tools
    let mut static_cases = baseline1_static_common_cases();
    if let Some(lim) = limit_cases {
        static_cases.truncate(lim.min(static_cases.len()));
    }
    let mut static_rows = Vec::with_capacity(static_cases.len());
    let mut static_symcc_correct = 0usize;
    let mut static_grimsel_correct = 0usize;
    let mut static_agreements = 0usize;
    let mut static_by_kind: BTreeMap<String, (usize, usize, usize, usize)> = BTreeMap::new();
    let mut sym_static_compile_medians = Vec::with_capacity(static_cases.len());
    let mut sym_static_solve_medians = Vec::with_capacity(static_cases.len());
    let mut sym_static_total_medians = Vec::with_capacity(static_cases.len());
    let mut gr_static_compile_medians = Vec::with_capacity(static_cases.len());
    let mut gr_static_solve_medians = Vec::with_capacity(static_cases.len());
    let mut gr_static_total_medians = Vec::with_capacity(static_cases.len());
    let mut static_all_consistent = true;
    let mut static_timeouts_symcc = 0usize;
    let mut static_timeouts_grimsel = 0usize;

    for c in &static_cases {
        let (sym_total_stats, sym_runs) = measure_adaptive_async(
            sampling,
            || async { run_upstream_symcc_query(c.kind, c.schema, c.lhs, c.rhs, cfg).await },
            |res| match res {
                Ok(r) => SampleVerdict::ok(format!("holds={}", r.holds)),
                Err(e) => {
                    let msg = e.to_string();
                    let to = reason_indicates_timeout(&msg);
                    SampleVerdict {
                        verdict_key: if to {
                            "timeout".into()
                        } else {
                            format!("err:{msg}")
                        },
                        timed_out: to,
                        non_timeout_unknown: !to && e.is_solver_unknown(),
                        errored: !to && !e.is_solver_unknown(),
                    }
                }
            },
        )
        .await;
        let sym_ok_runs: Vec<&UpstreamSymccRun> = sym_runs
            .iter()
            .map(|r| r.as_ref().expect("upstream symcc static run"))
            .collect();
        let sym_last = sym_ok_runs.last().copied().unwrap();
        let sym_compile_stats =
            TimingStats::from_samples(sym_ok_runs.iter().map(|r| r.compile_ms).collect());
        let sym_solve_stats =
            TimingStats::from_samples(sym_ok_runs.iter().map(|r| r.solve_ms).collect());

        let (gr_total_stats, gr_runs) = measure_adaptive_async(
            sampling,
            || async {
                let tc = Instant::now();
                let lhs_b =
                    compile_dogwood(c.schema, None, None, c.lhs, cfg).expect("compile static lhs");
                let rhs_b = c.rhs.map(|r| {
                    compile_dogwood(c.schema, None, None, r, cfg).expect("compile static rhs")
                });
                let compile_ms = tc.elapsed().as_secs_f64() * 1000.0;

                let ts = Instant::now();
                let (holds, verified_ce, timed_out, unknown) = match c.kind {
                    "always_denies" => {
                        let o = check_always_denies(&lhs_b, cfg).await.expect("gr ad");
                        let to = check_outcome_has_timeout(&o);
                        let unk = matches!(o, CheckOutcome::Unknown { .. }) && !to;
                        (
                            outcome_is_unbounded_verified(&o),
                            outcome_is_replayed_counterexample(&o),
                            to,
                            unk,
                        )
                    }
                    "implies" | "disjoint" | "equivalent" => {
                        let rep = match c.kind {
                            "implies" => check_implies(
                                &lhs_b,
                                rhs_b.as_ref().unwrap(),
                                DeploymentSchedule::ColdStart,
                                cfg,
                            )
                            .await
                            .expect("gr implies"),
                            "disjoint" => check_disjoint(
                                &lhs_b,
                                rhs_b.as_ref().unwrap(),
                                DeploymentSchedule::ColdStart,
                                cfg,
                            )
                            .await
                            .expect("gr disjoint"),
                            "equivalent" => check_equivalent(
                                &lhs_b,
                                rhs_b.as_ref().unwrap(),
                                DeploymentSchedule::ColdStart,
                                cfg,
                            )
                            .await
                            .expect("gr equivalent"),
                            _ => unreachable!(),
                        };
                        let proved = rep.passed
                            && rep
                                .env_outcomes
                                .iter()
                                .all(|e| outcome_is_unbounded_verified(&e.outcome));
                        let ce_ok = !rep.passed
                            && rep
                                .env_outcomes
                                .iter()
                                .any(|e| outcome_is_replayed_counterexample(&e.outcome));
                        let to = rep
                            .env_outcomes
                            .iter()
                            .any(|e| check_outcome_has_timeout(&e.outcome));
                        let unk = !to
                            && rep
                                .env_outcomes
                                .iter()
                                .any(|e| matches!(e.outcome, CheckOutcome::Unknown { .. }));
                        (proved, ce_ok, to, unk)
                    }
                    _ => unreachable!(),
                };
                let solve_ms = ts.elapsed().as_secs_f64() * 1000.0;
                GrimselStaticRun {
                    holds,
                    verified_refutation: verified_ce,
                    timed_out,
                    unknown,
                    compile_ms,
                    solve_ms,
                }
            },
            |r| SampleVerdict {
                verdict_key: format!("holds={}|ce={}", r.holds, r.verified_refutation),
                timed_out: r.timed_out,
                non_timeout_unknown: r.unknown,
                errored: false,
            },
        )
        .await;
        let gr_last = gr_runs.last().unwrap();
        let gr_compile_stats =
            TimingStats::from_samples(gr_runs.iter().map(|r| r.compile_ms).collect());
        let gr_solve_stats =
            TimingStats::from_samples(gr_runs.iter().map(|r| r.solve_ms).collect());

        let lhs_b = compile_dogwood(c.schema, None, None, c.lhs, cfg).expect("compile static lhs");
        let (sa_stats, sa_runs) = measure_adaptive_async(
            sampling,
            || async {
                summarize_access(&lhs_b, SigmaKind::Cond, &budget, cfg)
                    .await
                    .expect("internal static SA")
            },
            |res| {
                let cubes: usize = res.iter().map(|r| r.cubes.len()).sum();
                let trunc = res.iter().any(|r| r.truncated);
                SampleVerdict {
                    verdict_key: format!("cubes={cubes}|trunc={trunc}"),
                    timed_out: sa_summaries_have_timeout(res),
                    non_timeout_unknown: false,
                    errored: false,
                }
            },
        )
        .await;
        let sa_last = sa_runs.last().unwrap();
        let sa_cubes: usize = sa_last.iter().map(|r| r.cubes.len()).sum();
        let sa_queries: usize = sa_last.iter().map(|r| r.queries_used).sum();

        let sym_matches_truth = sym_last.holds == c.expected_holds;
        let gr_matches_truth = if c.expected_holds {
            gr_last.holds
        } else {
            !gr_last.holds && gr_last.verified_refutation
        };
        if sym_matches_truth {
            static_symcc_correct += 1;
        }
        if gr_matches_truth {
            static_grimsel_correct += 1;
        }
        let agreed = sym_last.holds == gr_last.holds && sym_matches_truth && gr_matches_truth;
        if agreed {
            static_agreements += 1;
        }
        let kind_acc = static_by_kind
            .entry(c.kind.to_string())
            .or_insert((0, 0, 0, 0));
        kind_acc.0 += 1;
        if c.expected_holds {
            kind_acc.1 += 1;
        }
        if agreed {
            kind_acc.2 += 1;
        }
        if sym_matches_truth && gr_matches_truth {
            kind_acc.3 += 1;
        }

        sym_static_compile_medians.push(sym_compile_stats.median_ms);
        sym_static_solve_medians.push(sym_solve_stats.median_ms);
        sym_static_total_medians.push(sym_total_stats.timing.median_ms);
        gr_static_compile_medians.push(gr_compile_stats.median_ms);
        gr_static_solve_medians.push(gr_solve_stats.median_ms);
        gr_static_total_medians.push(gr_total_stats.timing.median_ms);
        static_all_consistent &= sym_total_stats.verdict_consistent
            && gr_total_stats.verdict_consistent
            && sa_stats.verdict_consistent;
        static_timeouts_symcc += sym_total_stats.timeout_count;
        static_timeouts_grimsel += gr_total_stats.timeout_count;

        static_rows.push(json!({
            "id": c.id,
            "category": c.category,
            "kind": c.kind,
            "expected_holds": c.expected_holds,
            "upstream_cedar_symcc": {
                "holds": sym_last.holds,
                "matches_ground_truth": sym_matches_truth,
                "queries": sym_last.queries,
                "compile_ms": round3(sym_compile_stats.median_ms),
                "solve_ms": round3(sym_solve_stats.median_ms),
                "total_ms": round3(sym_total_stats.timing.median_ms),
                "compile_timing": sym_compile_stats.to_json(),
                "solve_timing": sym_solve_stats.to_json(),
                "total_timing": sym_total_stats.to_json(),
                "timeout_count": sym_total_stats.timeout_count,
                "verdict_consistent": sym_total_stats.verdict_consistent,
            },
            "grimsel": {
                "holds": gr_last.holds,
                "verified_refutation": gr_last.verified_refutation,
                "matches_ground_truth": gr_matches_truth,
                "compile_ms": round3(gr_compile_stats.median_ms),
                "solve_ms": round3(gr_solve_stats.median_ms),
                "total_ms": round3(gr_total_stats.timing.median_ms),
                "compile_timing": gr_compile_stats.to_json(),
                "solve_timing": gr_solve_stats.to_json(),
                "total_timing": gr_total_stats.to_json(),
                "timeout_count": gr_total_stats.timeout_count,
                "verdict_consistent": gr_total_stats.verdict_consistent,
            },
            "internal_static_sa_ablation": {
                "cubes": sa_cubes,
                "queries": sa_queries,
                "median_ms": round3(sa_stats.timing.median_ms),
                "timing": sa_stats.to_json(),
            },
            "agreed_with_ground_truth": agreed,
        }));
    }

    let static_by_kind_json: BTreeMap<String, JsonValue> = static_by_kind
        .into_iter()
        .map(|(k, (tot, pos, ag, both_ok))| {
            (
                k,
                json!({
                    "total": tot,
                    "positive_ground_truth": pos,
                    "negative_ground_truth": tot - pos,
                    "exact_agreement": ag,
                    "both_match_ground_truth": both_ok,
                }),
            )
        })
        .collect();
    let sym_tot_summary = TimingStats::from_samples(sym_static_total_medians);
    let gr_tot_summary = TimingStats::from_samples(gr_static_total_medians);
    let sym_cmp_summary = TimingStats::from_samples(sym_static_compile_medians);
    let sym_slv_summary = TimingStats::from_samples(sym_static_solve_medians);
    let gr_cmp_summary = TimingStats::from_samples(gr_static_compile_medians);
    let gr_slv_summary = TimingStats::from_samples(gr_static_solve_medians);
    let overhead_ratio = if sym_tot_summary.median_ms > 0.0 {
        Some(round3(gr_tot_summary.median_ms / sym_tot_summary.median_ms))
    } else {
        None
    };

    // Part 1B: Temporal policies (11 cases) vs External upstream cedar-policy-symcc (on stripped static)
    //          + Internal Static SA Ablation.
    // Explicitly split Grimsel 11/11 into positive_unbounded_proofs_count (9) and
    //        replayed_counterexamples_count (2), and separate upstream SymCC's own 11/11 accuracy
    //        on the transformed static problems from the transformation's 7 inconclusive / 4 unsound outcomes.
    let mut temp_cases = baseline1_temporal_vs_static_cases();
    if let Some(lim) = limit_cases {
        temp_cases.truncate(lim.min(temp_cases.len()));
    }
    let mut temp_rows = Vec::with_capacity(temp_cases.len());
    let mut grimsel_positive_unbounded_proofs = 0usize;
    let mut grimsel_replayed_counterexamples = 0usize;
    let mut grimsel_decided_correctly = 0usize;
    let mut grimsel_unsound = 0usize;
    let mut grimsel_inconclusive = 0usize;

    let mut symcc_correct_on_transformed_static = 0usize;
    let mut stripped_proved_soundly = 0usize;
    let mut stripped_inconclusive = 0usize;
    let mut stripped_unsound = 0usize;
    let mut stripped_unsound_false_positive = 0usize;
    let mut stripped_unsound_vacuous = 0usize;

    let mut cold_start_total = 0usize;
    let mut cold_start_proved_grimsel = 0usize;
    let mut cold_start_proved_symcc = 0usize;

    let mut sym_temp_total_medians = Vec::with_capacity(temp_cases.len());
    let mut gr_temp_total_medians = Vec::with_capacity(temp_cases.len());
    let mut temp_all_consistent = true;
    let mut temp_timeouts_symcc = 0usize;
    let mut temp_timeouts_grimsel = 0usize;

    for c in &temp_cases {
        let lhs_t_sa = compile_dogwood(c.schema, c.event_schema, None, c.lhs_temporal, cfg)
            .expect("compile temporal lhs");
        let lhs_s_sa = compile_dogwood(c.schema, c.event_schema, None, c.lhs_static_stripped, cfg)
            .expect("compile stripped lhs");

        // Internal Static SA Ablation (multi-sample)
        let (ssa_stats, ssa_runs) = measure_adaptive_async(
            sampling,
            || async {
                summarize_access(&lhs_s_sa, SigmaKind::Cond, &budget, cfg)
                    .await
                    .expect("internal static SA ablation on stripped policy")
            },
            |res| {
                let cubes: usize = res.iter().map(|r| r.cubes.len()).sum();
                let trunc = res.iter().any(|r| r.truncated);
                SampleVerdict {
                    verdict_key: format!("cubes={cubes}|trunc={trunc}"),
                    timed_out: sa_summaries_have_timeout(res),
                    non_timeout_unknown: false,
                    errored: false,
                }
            },
        )
        .await;
        let ssa_last = ssa_runs.last().unwrap();
        let ssa_cubes: usize = ssa_last.iter().map(|r| r.cubes.len()).sum();
        let ssa_queries: usize = ssa_last.iter().map(|r| r.queries_used).sum();

        // Grimsel 3-tier SA (multi-sample)
        let (gsa_stats, gsa_runs) = measure_adaptive_async(
            sampling,
            || async {
                summarize_all_tiers_with_trace(&lhs_t_sa, &budget, cfg)
                    .await
                    .expect("grimsel SA all tiers")
            },
            |(tiers, trace)| {
                let zc: usize = tiers
                    .iter()
                    .filter(|r| r.sigma_kind == SigmaKind::Zero)
                    .map(|r| r.cubes.len())
                    .sum();
                let mc: usize = tiers
                    .iter()
                    .filter(|r| r.sigma_kind == SigmaKind::May)
                    .map(|r| r.cubes.len())
                    .sum();
                let cc: usize = tiers
                    .iter()
                    .filter(|r| r.sigma_kind == SigmaKind::Cond)
                    .map(|r| r.cubes.len())
                    .sum();
                let trunc = tiers.iter().any(|r| r.truncated);
                SampleVerdict {
                    verdict_key: format!("z={zc}|m={mc}|c={cc}|t={trunc}"),
                    timed_out: sa_trace_has_timeout(trace) || sa_summaries_have_timeout(tiers),
                    non_timeout_unknown: false,
                    errored: false,
                }
            },
        )
        .await;
        let (gsa_last, _) = gsa_runs.last().unwrap();
        let g_zero_cubes: usize = gsa_last
            .iter()
            .filter(|r| r.sigma_kind == SigmaKind::Zero)
            .map(|r| r.cubes.len())
            .sum();
        let g_may_cubes: usize = gsa_last
            .iter()
            .filter(|r| r.sigma_kind == SigmaKind::May)
            .map(|r| r.cubes.len())
            .sum();
        let g_cond_cubes: usize = gsa_last
            .iter()
            .filter(|r| r.sigma_kind == SigmaKind::Cond)
            .map(|r| r.cubes.len())
            .sum();
        let g_queries: usize = gsa_last.iter().map(|r| r.queries_used).sum();

        // Upstream cedar-policy-symcc on stripped static policies (multi-sample)
        let sym_kind = match c.property {
            "cold_start_deny" | "temporal_always_denies" => "always_denies",
            "temporal_implies" => "implies",
            "temporal_disjoint" => "disjoint",
            _ => unreachable!(),
        };
        let (sym_total_stats, sym_runs) = measure_adaptive_async(
            sampling,
            || async {
                run_upstream_symcc_query(
                    sym_kind,
                    c.schema,
                    c.lhs_static_stripped,
                    c.rhs_static_stripped,
                    cfg,
                )
                .await
            },
            |res| match res {
                Ok(r) => SampleVerdict::ok(format!("holds={}", r.holds)),
                Err(e) => {
                    let msg = e.to_string();
                    let to = reason_indicates_timeout(&msg);
                    SampleVerdict {
                        verdict_key: if to {
                            "timeout".into()
                        } else {
                            format!("err:{msg}")
                        },
                        timed_out: to,
                        non_timeout_unknown: !to && e.is_solver_unknown(),
                        errored: !to && !e.is_solver_unknown(),
                    }
                }
            },
        )
        .await;
        let sym_ok_runs: Vec<&UpstreamSymccRun> = sym_runs
            .iter()
            .map(|r| r.as_ref().expect("upstream symcc temporal run"))
            .collect();
        let sym_run = sym_ok_runs.last().copied().unwrap();
        let sym_compile_stats =
            TimingStats::from_samples(sym_ok_runs.iter().map(|r| r.compile_ms).collect());
        let sym_solve_stats =
            TimingStats::from_samples(sym_ok_runs.iter().map(|r| r.solve_ms).collect());

        let sym_correct_on_transformed = sym_run.holds == c.transformed_static_expected_holds;
        if sym_correct_on_transformed {
            symcc_correct_on_transformed_static += 1;
        }

        let sym_transformation_classification = match c.property {
            "cold_start_deny" | "temporal_always_denies" | "temporal_disjoint" => {
                if sym_run.holds {
                    stripped_proved_soundly += 1;
                    if c.property == "cold_start_deny" {
                        cold_start_proved_symcc += 1;
                    }
                    "StrippedTransformationProvedSoundly"
                } else {
                    stripped_inconclusive += 1;
                    "StrippedTransformationInconclusiveOverApprox"
                }
            }
            "temporal_implies" => {
                stripped_unsound += 1;
                if sym_run.holds != c.expected_holds {
                    stripped_unsound_false_positive += 1;
                    "StrippedTransformationUnsoundFalsePositive"
                } else {
                    stripped_unsound_vacuous += 1;
                    "StrippedTransformationUnsoundVacuousNonProof"
                }
            }
            _ => unreachable!(),
        };

        // Grimsel temporal property evaluation (multi-sample compile + solve + total)
        let (gr_total_stats, gr_runs) = measure_adaptive_async(
            sampling,
            || async {
                let tc = Instant::now();
                let lhs_t = compile_dogwood(c.schema, c.event_schema, None, c.lhs_temporal, cfg)
                    .expect("compile temporal lhs");
                let rhs_t_opt = c.rhs_temporal.map(|rt| {
                    compile_dogwood(c.schema, c.event_schema, None, rt, cfg)
                        .expect("compile temporal rhs")
                });
                let compile_ms = tc.elapsed().as_secs_f64() * 1000.0;

                let ts = Instant::now();
                let (
                    verdict,
                    decided_ok,
                    is_unsound,
                    is_pos_proof,
                    is_rep_ce,
                    rep_len,
                    timed_out,
                    unknown,
                ) = match c.property {
                    "cold_start_deny" => {
                        let zero_res = summarize_access(&lhs_t, SigmaKind::Zero, &budget, cfg)
                            .await
                            .expect("gr zero-history check");
                        let to = sa_summaries_have_timeout(&zero_res);
                        let all_exact = zero_res.iter().all(|r| !r.truncated);
                        let zero_cubes: usize = zero_res.iter().map(|r| r.cubes.len()).sum();
                        let cold_denied = all_exact && zero_cubes == 0;
                        if cold_denied && c.expected_holds {
                            (
                                "VerifiedZeroHistoryDeny",
                                true,
                                false,
                                true,
                                false,
                                None,
                                to,
                                false,
                            )
                        } else if !cold_denied && !c.expected_holds {
                            (
                                "ZeroHistoryAllowsAsExpected",
                                true,
                                false,
                                false,
                                true,
                                None,
                                to,
                                false,
                            )
                        } else if cold_denied && !c.expected_holds {
                            (
                                "UnsoundFalseColdStartDeny",
                                false,
                                true,
                                false,
                                false,
                                None,
                                to,
                                false,
                            )
                        } else {
                            (
                                "InconclusiveOrMissedColdStartDeny",
                                false,
                                false,
                                false,
                                false,
                                None,
                                to,
                                !to,
                            )
                        }
                    }
                    "temporal_always_denies" => {
                        let o = check_always_denies(&lhs_t, cfg).await.expect("gr ad");
                        let proved_unb = outcome_is_unbounded_verified(&o);
                        let refuted_ok = outcome_is_replayed_counterexample(&o);
                        let to = check_outcome_has_timeout(&o);
                        let unk = !to && matches!(o, CheckOutcome::Unknown { .. });
                        let ok = if c.expected_holds {
                            proved_unb
                        } else {
                            refuted_ok
                        };
                        let unsound =
                            (c.expected_holds && refuted_ok) || (!c.expected_holds && proved_unb);
                        (
                            outcome_label(&o),
                            ok,
                            unsound,
                            ok && c.expected_holds,
                            ok && !c.expected_holds,
                            outcome_replayed_trace_len(&o),
                            to,
                            unk,
                        )
                    }
                    "temporal_implies" | "temporal_disjoint" => {
                        let rep = if c.property == "temporal_implies" {
                            check_implies(
                                &lhs_t,
                                rhs_t_opt.as_ref().unwrap(),
                                DeploymentSchedule::ColdStart,
                                cfg,
                            )
                            .await
                            .expect("gr implies")
                        } else {
                            check_disjoint(
                                &lhs_t,
                                rhs_t_opt.as_ref().unwrap(),
                                DeploymentSchedule::ColdStart,
                                cfg,
                            )
                            .await
                            .expect("gr disjoint")
                        };
                        let proved_unb = rep.passed
                            && rep
                                .env_outcomes
                                .iter()
                                .all(|e| outcome_is_unbounded_verified(&e.outcome));
                        let refuted_ok = !rep.passed
                            && rep
                                .env_outcomes
                                .iter()
                                .any(|e| outcome_is_replayed_counterexample(&e.outcome));
                        let rep_len = rep
                            .env_outcomes
                            .iter()
                            .find_map(|e| outcome_replayed_trace_len(&e.outcome));
                        let to = rep
                            .env_outcomes
                            .iter()
                            .any(|e| check_outcome_has_timeout(&e.outcome));
                        let unk = !to
                            && rep
                                .env_outcomes
                                .iter()
                                .any(|e| matches!(e.outcome, CheckOutcome::Unknown { .. }));
                        let verdict = if proved_unb {
                            if c.property == "temporal_implies" {
                                "VerifiedUnboundedImplies"
                            } else {
                                "VerifiedUnboundedDisjoint"
                            }
                        } else if refuted_ok {
                            "RefutedWithVerifiedReplay"
                        } else if rep.passed {
                            if c.property == "temporal_implies" {
                                "BoundedOnlyImplies"
                            } else {
                                "BoundedOnlyDisjoint"
                            }
                        } else {
                            "InconclusiveOrUnverifiedCe"
                        };
                        let ok = if c.expected_holds {
                            proved_unb
                        } else {
                            refuted_ok
                        };
                        let unsound =
                            (c.expected_holds && refuted_ok) || (!c.expected_holds && proved_unb);
                        (
                            verdict,
                            ok,
                            unsound,
                            ok && c.expected_holds,
                            ok && !c.expected_holds,
                            rep_len,
                            to,
                            unk,
                        )
                    }
                    _ => unreachable!(),
                };
                let solve_ms = ts.elapsed().as_secs_f64() * 1000.0;
                GrimselTemporalRun {
                    verdict,
                    decided_ok,
                    is_unsound,
                    is_positive_proof: is_pos_proof,
                    is_replayed_ce: is_rep_ce,
                    replayed_event_count: rep_len,
                    timed_out,
                    unknown,
                    compile_ms,
                    solve_ms,
                }
            },
            |r| SampleVerdict {
                verdict_key: format!("{}|ok={}", r.verdict, r.decided_ok),
                timed_out: r.timed_out,
                non_timeout_unknown: r.unknown,
                errored: false,
            },
        )
        .await;
        let gr_last = gr_runs.last().unwrap();
        let gr_compile_stats =
            TimingStats::from_samples(gr_runs.iter().map(|r| r.compile_ms).collect());
        let gr_solve_stats =
            TimingStats::from_samples(gr_runs.iter().map(|r| r.solve_ms).collect());

        if c.property == "cold_start_deny" {
            cold_start_total += 1;
            if gr_last.is_positive_proof {
                cold_start_proved_grimsel += 1;
            }
        }
        if gr_last.decided_ok {
            grimsel_decided_correctly += 1;
            if gr_last.is_positive_proof {
                grimsel_positive_unbounded_proofs += 1;
            } else if gr_last.is_replayed_ce {
                grimsel_replayed_counterexamples += 1;
            }
        } else if gr_last.is_unsound {
            grimsel_unsound += 1;
        } else {
            grimsel_inconclusive += 1;
        }

        let decision_role = if gr_last.is_positive_proof {
            "positive_unbounded_proof"
        } else if gr_last.is_replayed_ce {
            "replayed_counterexample"
        } else if gr_last.is_unsound {
            "unsound"
        } else {
            "inconclusive"
        };

        sym_temp_total_medians.push(sym_total_stats.timing.median_ms);
        gr_temp_total_medians.push(gr_total_stats.timing.median_ms);
        temp_all_consistent &= sym_total_stats.verdict_consistent
            && gr_total_stats.verdict_consistent
            && gsa_stats.verdict_consistent
            && ssa_stats.verdict_consistent;
        temp_timeouts_symcc += sym_total_stats.timeout_count;
        temp_timeouts_grimsel += gr_total_stats.timeout_count;

        temp_rows.push(json!({
            "id": c.id,
            "property": c.property,
            "expected_holds": c.expected_holds,
            "transformed_static_expected_holds": c.transformed_static_expected_holds,
            "mathematical_rationale": c.mathematical_rationale,
            "internal_static_sa_ablation": {
                "stripped_cubes": ssa_cubes,
                "stripped_queries": ssa_queries,
                "median_ms": round3(ssa_stats.timing.median_ms),
                "timing": ssa_stats.to_json(),
            },
            "grimsel_sa": {
                "sigma_zero_cubes": g_zero_cubes,
                "sigma_may_cubes": g_may_cubes,
                "sigma_cond_cubes": g_cond_cubes,
                "total_queries": g_queries,
                "median_ms": round3(gsa_stats.timing.median_ms),
                "timing": gsa_stats.to_json(),
            },
            "upstream_cedar_symcc_stripped": {
                "raw_holds": sym_run.holds,
                "upstream_symcc_correct_on_transformed_static_problem": sym_correct_on_transformed,
                "stripped_transformation_classification": sym_transformation_classification,
                "queries": sym_run.queries,
                "compile_ms": round3(sym_compile_stats.median_ms),
                "solve_ms": round3(sym_solve_stats.median_ms),
                "total_ms": round3(sym_total_stats.timing.median_ms),
                "compile_timing": sym_compile_stats.to_json(),
                "solve_timing": sym_solve_stats.to_json(),
                "total_timing": sym_total_stats.to_json(),
                "timeout_count": sym_total_stats.timeout_count,
                "verdict_consistent": sym_total_stats.verdict_consistent,
            },
            "grimsel_property": {
                "verdict": gr_last.verdict,
                "decision_role": decision_role,
                "decided_matches_ground_truth": gr_last.decided_ok,
                "unsound": gr_last.is_unsound,
                "replayed_event_count": gr_last.replayed_event_count,
                "compile_ms": round3(gr_compile_stats.median_ms),
                "solve_ms": round3(gr_solve_stats.median_ms),
                "total_ms": round3(gr_total_stats.timing.median_ms),
                "compile_timing": gr_compile_stats.to_json(),
                "solve_timing": gr_solve_stats.to_json(),
                "total_timing": gr_total_stats.to_json(),
                "timeout_count": gr_total_stats.timeout_count,
                "verdict_consistent": gr_total_stats.verdict_consistent,
            },
        }));
    }

    assert_eq!(
        grimsel_positive_unbounded_proofs + grimsel_replayed_counterexamples,
        grimsel_decided_correctly,
        "positive_unbounded_proofs_count + replayed_counterexamples_count must equal decided_correctly_count"
    );
    assert_eq!(
        stripped_unsound_false_positive + stripped_unsound_vacuous,
        stripped_unsound,
        "unsound breakdown must sum to stripped_transformation_unsound_count"
    );

    json!({
        "baseline": "Baseline 1: External Upstream cedar-policy-symcc 0.8.0 + Internal Static SA Ablation",
        "methodology_note": "Upstream cedar-policy-symcc 0.8.0 is evaluated head-to-head on a 36-case pure static common fragment (implies, always_denies, disjoint, equivalent) and on an 11-case temporal suite via temporal-guard stripping. On the temporal suite, upstream SymCC answers 100% of the stripped static queries accurately; the 7 inconclusive and 4 unsound outcomes are intrinsic properties of the temporal-stripping transformation itself rather than bugs in SymCC. On Grimsel's side, correct temporal decisions are explicitly partitioned into positive unbounded proofs (9) and natively replayed counterexamples (2).",
        "static_common_fragment": {
            "total_cases": static_rows.len(),
            "upstream_symcc_correct_count": static_symcc_correct,
            "grimsel_correct_count": static_grimsel_correct,
            "exact_agreement_count": static_agreements,
            "exact_agreement_rate": rate_opt(static_agreements, static_rows.len()),
            "by_kind": static_by_kind_json,
            "all_verdicts_consistent": static_all_consistent,
            "total_timeouts_upstream_symcc": static_timeouts_symcc,
            "total_timeouts_grimsel": static_timeouts_grimsel,
            "upstream_symcc_case_medians_ms": {
                "compile": sym_cmp_summary.to_json(),
                "solve": sym_slv_summary.to_json(),
                "total": sym_tot_summary.to_json(),
            },
            "grimsel_case_medians_ms": {
                "compile": gr_cmp_summary.to_json(),
                "solve": gr_slv_summary.to_json(),
                "total": gr_tot_summary.to_json(),
            },
            "grimsel_vs_symcc_median_overhead_ms": round3(gr_tot_summary.median_ms - sym_tot_summary.median_ms),
            "grimsel_vs_symcc_median_overhead_ratio": overhead_ratio,
            "cases": static_rows,
        },
        "temporal_vs_stripped_static": {
            "total_cases": temp_rows.len(),
            "all_verdicts_consistent": temp_all_consistent,
            "grimsel": {
                "positive_unbounded_proofs_count": grimsel_positive_unbounded_proofs,
                "replayed_counterexamples_count": grimsel_replayed_counterexamples,
                "decided_correctly_count": grimsel_decided_correctly,
                "decided_correctly_rate": rate_opt(grimsel_decided_correctly, temp_rows.len()),
                "unsound_count": grimsel_unsound,
                "inconclusive_count": grimsel_inconclusive,
                "cold_start_proved": cold_start_proved_grimsel,
                "cold_start_total": cold_start_total,
                "total_timeouts": temp_timeouts_grimsel,
                "case_median_total_ms": TimingStats::from_samples(gr_temp_total_medians).to_json(),
            },
            "upstream_cedar_symcc_stripped": {
                "upstream_symcc_correct_on_transformed_static_problem_count": symcc_correct_on_transformed_static,
                "upstream_symcc_correct_on_transformed_static_problem_rate": rate_opt(symcc_correct_on_transformed_static, temp_rows.len()),
                "stripped_transformation_proved_soundly_count": stripped_proved_soundly,
                "stripped_transformation_proved_soundly_rate": rate_opt(stripped_proved_soundly, temp_rows.len()),
                "stripped_transformation_inconclusive_count": stripped_inconclusive,
                "stripped_transformation_unsound_count": stripped_unsound,
                "stripped_transformation_unsound_false_positive_count": stripped_unsound_false_positive,
                "stripped_transformation_unsound_vacuous_non_proof_count": stripped_unsound_vacuous,
                "cold_start_proved": cold_start_proved_symcc,
                "cold_start_total": cold_start_total,
                "total_timeouts": temp_timeouts_symcc,
                "case_median_total_ms": TimingStats::from_samples(sym_temp_total_medians).to_json(),
            },
            "cases": temp_rows,
        },
    })
}

// ---------------------------------------------------------------------------
// Section 4: Baseline 2 — Fixed-K Bounded Model Checking (K in {2, 4, 8, 16})
// (T03-03: native Dogwood replay verification for BOTH Fixed-K BMC and Grimsel;
//  T03-04: explicit Tier-3 encoder reuse disclosure & encode/solve/replay breakdown)
// ---------------------------------------------------------------------------

fn render_smt_items(items: &[TopLevelItem]) -> String {
    let mut out = String::new();
    for item in items {
        if let Some(c) = &item.comment {
            out.push(';');
            out.push_str(c);
            out.push('\n');
        }
        out.push_str(&item.expr.render());
        out.push('\n');
    }
    out
}

fn query_symval_values(sv: &SymVal, em: &mut SmtEmitter) {
    if sv.pres != "true" && sv.pres != "false" {
        em.query_value(sv.pres.clone());
    }
    match &sv.payload {
        SymPayload::Bool(s)
        | SymPayload::Int { smt: s, .. }
        | SymPayload::Decimal(s)
        | SymPayload::String(s) => {
            em.query_value(s.clone());
        }
        SymPayload::Entity { ty, eid } => {
            em.query_value(ty.clone());
            em.query_value(eid.clone());
        }
        SymPayload::Record(fields) => {
            for child in fields.values() {
                query_symval_values(child, em);
            }
        }
        _ => {}
    }
}

fn query_bridge_root_values(bridge: &CedarBridge, em: &mut SmtEmitter) {
    query_symval_values(&bridge.principal, em);
    query_symval_values(&bridge.resource, em);
    for sv in bridge.ctx_vals.values() {
        query_symval_values(sv, em);
    }
}

fn decode_smt_bool(val_map: &BTreeMap<String, String>, expr: &str) -> Option<bool> {
    let raw = match expr.trim() {
        "true" => return Some(true),
        "false" => return Some(false),
        other => val_map.get(other)?.trim(),
    };
    match raw {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

fn decode_smt_int(val_map: &BTreeMap<String, String>, expr: &str) -> Option<i64> {
    let trimmed = expr.trim();
    let raw = val_map
        .get(trimmed)
        .map(String::as_str)
        .unwrap_or(trimmed)
        .trim();
    if let Ok(v) = raw.parse::<i64>() {
        return Some(v);
    }
    if let Some(inner) = raw.strip_prefix("(-").and_then(|s| s.strip_suffix(')')) {
        let mag = inner.trim().parse::<i128>().ok()?;
        return i64::try_from(-mag).ok();
    }
    None
}

fn decode_smt_str(val_map: &BTreeMap<String, String>, expr: &str) -> Option<String> {
    let trimmed = expr.trim();
    let raw = val_map
        .get(trimmed)
        .map(String::as_str)
        .unwrap_or(trimmed)
        .trim();
    if raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"') {
        Some(decode_smt_string(&raw[1..raw.len() - 1]))
    } else {
        Some(raw.to_string())
    }
}

fn decode_symval_to_value(val_map: &BTreeMap<String, String>, sv: &SymVal) -> Option<Value> {
    if !decode_smt_bool(val_map, &sv.pres).unwrap_or(false) {
        return None;
    }
    match &sv.payload {
        SymPayload::Bool(s) => Some(Value::Bool(decode_smt_bool(val_map, s)?)),
        SymPayload::Int { smt, .. } => Some(Value::Int(decode_smt_int(val_map, smt)?)),
        SymPayload::String(s) => Some(Value::String(decode_smt_str(val_map, s)?)),
        SymPayload::Entity { ty, eid } => Some(Value::Entity {
            ty: decode_smt_str(val_map, ty)?,
            id: decode_smt_str(val_map, eid)?,
        }),
        SymPayload::Record(fields) => {
            let mut m = BTreeMap::new();
            for (k, v) in fields {
                if let Some(dv) = decode_symval_to_value(val_map, v) {
                    m.insert(k.clone(), dv);
                }
            }
            Some(Value::Object(m))
        }
        _ => None,
    }
}

fn default_value_for_sort(sort: &TemporalSort, fallback_ent: (&str, &str)) -> Value {
    match sort {
        TemporalSort::Bool => Value::Bool(false),
        TemporalSort::Int => Value::Int(0),
        TemporalSort::Decimal => Value::Decimal("0.0000".into()),
        TemporalSort::String => Value::String(String::new()),
        TemporalSort::Entity { allowed_types } => {
            let ty = allowed_types
                .first()
                .cloned()
                .unwrap_or_else(|| fallback_ent.0.to_string());
            let id = if ty == fallback_ent.0 {
                fallback_ent.1.to_string()
            } else {
                "e0".to_string()
            };
            Value::Entity { ty, id }
        }
    }
}

fn insert_nested_path(root: &mut BTreeMap<String, Value>, path: &[String], val: Value) {
    if path.is_empty() {
        return;
    }
    if path.len() == 1 {
        root.insert(path[0].clone(), val);
        return;
    }
    let entry = root
        .entry(path[0].clone())
        .or_insert_with(|| Value::Object(BTreeMap::new()));
    if let Value::Object(ref mut map) = *entry {
        insert_nested_path(map, &path[1..], val);
    }
}

fn get_nested_path<'a>(root: &'a BTreeMap<String, Value>, path: &[String]) -> Option<&'a Value> {
    if path.is_empty() {
        return None;
    }
    let first = root.get(&path[0])?;
    if path.len() == 1 {
        return Some(first);
    }
    match first {
        Value::Object(map) => get_nested_path(map, &path[1..]),
        _ => None,
    }
}

/// Reconstructs concrete `Vec<Event>` from a Fixed-K `Tier3EncodedMeta` SMT SAT model so that
/// every Fixed-K BMC SAT result can be independently verified by native `DogwoodAuthorizer` replay.
fn reconstruct_tier3_events_for_replay(
    meta: &Tier3EncodedMeta,
    universe: &EventUniverse,
    bridge: &CedarBridge,
    extracted: &[(String, String)],
    k: usize,
) -> std::result::Result<(Vec<Event>, usize), String> {
    let val_map: BTreeMap<String, String> = extracted.iter().cloned().collect();

    let (cur_p_ty, cur_p_id) = match decode_symval_to_value(&val_map, &bridge.principal) {
        Some(Value::Entity { ty, id }) => (ty, id),
        other => {
            return Err(format!(
                "failed to decode principal from SAT model: {other:?}"
            ));
        }
    };
    let (cur_r_ty, cur_r_id) = match decode_symval_to_value(&val_map, &bridge.resource) {
        Some(Value::Entity { ty, id }) => (ty, id),
        other => {
            return Err(format!(
                "failed to decode resource from SAT model: {other:?}"
            ));
        }
    };

    let mut events = Vec::new();
    let mut active_history = 0usize;

    for (j, slot) in meta.slots.iter().enumerate() {
        let is_cur = j == k;
        if !is_cur {
            let active = decode_smt_bool(&val_map, &slot.active_var).unwrap_or(false);
            if !active {
                continue;
            }
            active_history += 1;
        }
        let ts = decode_smt_int(&val_map, &slot.ts_var)
            .ok_or_else(|| format!("missing timestamp for slot {j}"))?;
        let sig_id = match slot.event_slot.fixed_sig {
            Some(s) => s,
            None => {
                let raw = decode_smt_int(&val_map, &slot.event_slot.sig_var)
                    .ok_or_else(|| format!("missing sig_var for slot {j}"))?;
                usize::try_from(raw).map_err(|_| format!("negative sig_id {raw} for slot {j}"))?
            }
        };
        let sig = universe
            .signatures
            .get(sig_id)
            .ok_or_else(|| format!("sig_id {sig_id} out of bounds for slot {j}"))?;

        let mut logged_tree: BTreeMap<String, Value> = BTreeMap::new();
        // 1. Decode all tracked SMT fields present on this slot
        for (path, _, fvar) in slot.event_slot.iter_typed_fields() {
            if !sig.fields.contains_key(path) {
                continue;
            }
            let present = decode_smt_bool(&val_map, &fvar.pres_var).unwrap_or(false);
            if !present {
                continue;
            }
            let decoded = match &fvar.sort {
                TemporalSort::Bool => decode_smt_bool(&val_map, &fvar.val_var).map(Value::Bool),
                TemporalSort::Int => decode_smt_int(&val_map, &fvar.val_var).map(Value::Int),
                TemporalSort::Decimal => decode_smt_int(&val_map, &fvar.val_var)
                    .map(|n| Value::Decimal(format!("{n}.0000"))),
                TemporalSort::String => decode_smt_str(&val_map, &fvar.val_var).map(Value::String),
                TemporalSort::Entity { allowed_types } => {
                    let eid = decode_smt_str(&val_map, &fvar.val_var);
                    let ty = fvar
                        .ty_var
                        .as_deref()
                        .and_then(|tv| decode_smt_str(&val_map, tv))
                        .or_else(|| allowed_types.first().cloned());
                    match (ty, eid) {
                        (Some(t), Some(id)) => Some(Value::Entity { ty: t, id }),
                        _ => None,
                    }
                }
            };
            if let Some(v) = decoded {
                insert_nested_path(&mut logged_tree, path, v);
            }
        }

        // 2. For the current decision step, overlay exact Cedar bridge context paths so
        //    request_context and logged mirrors agree identically.
        let mut req_ctx_tree: BTreeMap<String, Value> = BTreeMap::new();
        if is_cur {
            for (path, sv) in &bridge.ctx_vals {
                if let Some(v) = decode_symval_to_value(&val_map, sv) {
                    insert_nested_path(&mut req_ctx_tree, path, v.clone());
                    if sig.fields.contains_key(path) {
                        insert_nested_path(&mut logged_tree, path, v);
                    }
                }
            }
        }

        // 3. Fill schema-required fields not tracked by SMT with conforming defaults
        for (path, (sort, required)) in &sig.fields {
            if *required && get_nested_path(&logged_tree, path).is_none() {
                let fallback_ent = if path.first().map(String::as_str) == Some("callerResource")
                    || path.first().map(String::as_str) == Some("eventResource")
                {
                    (cur_r_ty.as_str(), cur_r_id.as_str())
                } else {
                    (cur_p_ty.as_str(), cur_p_id.as_str())
                };
                let def_v = default_value_for_sort(sort, fallback_ent);
                insert_nested_path(&mut logged_tree, path, def_v.clone());
                if sig.is_decision
                    && path.first().map(String::as_str) == Some("input")
                    && get_nested_path(&req_ctx_tree, path).is_none()
                {
                    insert_nested_path(&mut req_ctx_tree, path, def_v);
                }
            }
        }

        // For historical decision events (`::request`), mirror `logged.input` into `request_context.input`.
        if sig.is_decision && !is_cur {
            if let Some(inp) = logged_tree.get("input").cloned() {
                req_ctx_tree.insert("input".into(), inp);
            }
        }

        // Determine slot principal & resource (mirroring callerPrincipal/callerResource or current scope)
        let (slot_p_ty, slot_p_id) = if is_cur {
            (cur_p_ty.clone(), cur_p_id.clone())
        } else {
            match logged_tree
                .get("callerPrincipal")
                .or_else(|| logged_tree.get("eventPrincipal"))
            {
                Some(Value::Entity { ty, id }) => (ty.clone(), id.clone()),
                _ => (cur_p_ty.clone(), cur_p_id.clone()),
            }
        };
        let (slot_r_ty, slot_r_id) = if is_cur {
            (cur_r_ty.clone(), cur_r_id.clone())
        } else {
            match logged_tree
                .get("callerResource")
                .or_else(|| logged_tree.get("eventResource"))
            {
                Some(Value::Entity { ty, id }) => (ty.clone(), id.clone()),
                _ => (cur_r_ty.clone(), cur_r_id.clone()),
            }
        };

        // Ensure callerPrincipal/callerResource/eventPrincipal/eventResource mirrors match scope strictly
        for p_key in ["callerPrincipal", "eventPrincipal"] {
            if sig.fields.contains_key(&vec![p_key.to_string()]) {
                logged_tree.insert(
                    p_key.to_string(),
                    Value::Entity {
                        ty: slot_p_ty.clone(),
                        id: slot_p_id.clone(),
                    },
                );
            }
        }
        for r_key in ["callerResource", "eventResource"] {
            if sig.fields.contains_key(&vec![r_key.to_string()]) {
                logged_tree.insert(
                    r_key.to_string(),
                    Value::Entity {
                        ty: slot_r_ty.clone(),
                        id: slot_r_id.clone(),
                    },
                );
            }
        }

        let ns_refs: Vec<&str> = sig.namespace.iter().map(String::as_str).collect();
        let mut builder = Event::builder_for(&ns_refs, &sig.action, &sig.kind)
            .timestamp(ts)
            .principal_for(&slot_p_ty, &slot_p_id)
            .resource_for(&slot_r_ty, &slot_r_id);
        for (k_f, v_f) in logged_tree {
            builder = builder.logged_field(&k_f, v_f);
        }
        for (k_c, v_c) in req_ctx_tree {
            builder = builder.request_context_field(&k_c, v_c);
        }
        events.push(builder.build());
    }

    Ok((events, active_history))
}

#[derive(Debug, Clone)]
struct FixedKBmcOutcome {
    k: usize,
    raw_smt: &'static str,        // "unsat" | "sat" | "unknown"
    global_verdict: &'static str, // "VerifiedStatic" | "InconclusiveBoundedOnly" | "CounterexampleVerifiedReplay" | "SatReplayFailed" | "TimeoutOrUnknown"
    proved_globally: bool,
    smt_sat: bool,
    replay_verified: Option<bool>,
    smt_active_slot_len: Option<usize>,
    replayed_trace_len: Option<usize>,
    encode_ms: f64,
    solve_ms: f64,
    replay_ms: f64,
    total_ms: f64,
    detail: Option<String>,
}

impl FixedKBmcOutcome {
    fn to_json(&self) -> JsonValue {
        json!({
            "k": self.k,
            "raw_smt": self.raw_smt,
            "global_verdict": self.global_verdict,
            "proved_globally": self.proved_globally,
            "smt_sat": self.smt_sat,
            "replay_verified": self.replay_verified,
            "smt_active_slot_len": self.smt_active_slot_len,
            "replayed_trace_len": self.replayed_trace_len,
            "encode_ms": round3(self.encode_ms),
            "solve_ms": round3(self.solve_ms),
            "replay_ms": round3(self.replay_ms),
            "total_ms": round3(self.total_ms),
            "detail": self.detail,
        })
    }
}

async fn run_fixed_k_bmc_always_denies(
    bundle: &CompiledDogwoodBundle,
    k: usize,
    cfg: &AnalysisConfig,
) -> grimsel_symcc::Result<FixedKBmcOutcome> {
    let t_total = Instant::now();
    let is_static = bundle.executable_leaves().is_empty();
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(cfg)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let mut encode_ms_acc = 0.0f64;
    let mut solve_ms_acc = 0.0f64;
    let mut any_unknown = false;
    let mut unknown_detail: Option<String> = None;

    for env_bundle in bundle.envs() {
        let universe = EventUniverse::build(&[bundle], env_bundle.env());
        if !universe.has_decision_sig() {
            continue;
        }
        let te = Instant::now();
        let plan =
            build_cedar_anchor_plan(bundle, env_bundle, &BTreeSet::new(), &BTreeSet::new(), true);
        let mut extra = plan.asserts.clone();
        extra.push(env_bundle.decision_term(cfg.decision_mode).clone());
        let asserts = env_bundle.build_query_asserts(extra);
        let cap = capture_cedar_block(asserts, env_bundle.symenv()).await?;
        if cap.short_circuited_unsat {
            encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;
            continue;
        }
        if let Some(reason) = cap.short_circuited_unsupported {
            encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;
            any_unknown = true;
            unknown_detail = Some(reason);
            continue;
        }
        let index = index_cedar_items_with_schema(&cap.items, bundle.augmented_schema().as_ref());
        let compiled_base = CompiledBaseScript::compile(&cap.raw_script)?;

        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        let bridge = CedarBridge::build(&plan, &index, &mut em);
        query_bridge_root_values(&bridge, &mut em);
        let meta = encode_tier3_bounded(
            &[(bundle, &bridge)],
            &universe,
            k,
            DeploymentSchedule::ColdStart,
            cfg,
            &mut em,
        );
        let _bindings = emit_provider_constraints(&[(bundle, &bridge, &index)], None, cfg, &mut em);
        if !em.unsupported_reasons.is_empty() {
            encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;
            any_unknown = true;
            unknown_detail = Some(em.unsupported_reasons.join("; "));
            continue;
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;

        let ts = Instant::now();
        let check_res = proxy.execute_compiled_frame(&compiled_base, &frame).await?;
        solve_ms_acc += ts.elapsed().as_secs_f64() * 1000.0;

        match check_res {
            ProxyCheckResult::Unsat { .. } => {}
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                proxy.clean_up().await;
                let tr = Instant::now();
                let (replay_ok, active_len, replayed_len, detail) =
                    match reconstruct_tier3_events_for_replay(
                        &meta,
                        &universe,
                        &bridge,
                        &extracted_values,
                        k,
                    ) {
                        Ok((events, active_hist)) => {
                            let verifier = ReplayVerifier::new(cfg.clone());
                            match verifier.verify_trace(
                                &[("bmc_single", bundle.lowered(), DecisionKind::Allow)],
                                DeploymentSchedule::ColdStart,
                                &events,
                            ) {
                                Ok(w) if w.status == WitnessStatus::VerifiedReplay => {
                                    (true, Some(active_hist + 1), Some(w.events.len()), None)
                                }
                                Ok(w) => (
                                    false,
                                    Some(active_hist + 1),
                                    None,
                                    Some(format!("replay status {:?}", w.status)),
                                ),
                                Err(e) => (
                                    false,
                                    Some(active_hist + 1),
                                    None,
                                    Some(format!("native replay mismatch: {e}")),
                                ),
                            }
                        }
                        Err(e) => (false, None, None, Some(format!("model decode error: {e}"))),
                    };
                let replay_ms = tr.elapsed().as_secs_f64() * 1000.0;
                return Ok(FixedKBmcOutcome {
                    k,
                    raw_smt: "sat",
                    global_verdict: if replay_ok {
                        "CounterexampleVerifiedReplay"
                    } else {
                        "SatReplayFailed"
                    },
                    proved_globally: false,
                    smt_sat: true,
                    replay_verified: Some(replay_ok),
                    smt_active_slot_len: active_len,
                    replayed_trace_len: replayed_len,
                    encode_ms: encode_ms_acc,
                    solve_ms: solve_ms_acc,
                    replay_ms,
                    total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
                    detail,
                });
            }
            ProxyCheckResult::Unknown { reason } => {
                any_unknown = true;
                unknown_detail = Some(reason);
            }
        }
    }

    proxy.clean_up().await;
    if any_unknown {
        return Ok(FixedKBmcOutcome {
            k,
            raw_smt: "unknown",
            global_verdict: "TimeoutOrUnknown",
            proved_globally: false,
            smt_sat: false,
            replay_verified: None,
            smt_active_slot_len: None,
            replayed_trace_len: None,
            encode_ms: encode_ms_acc,
            solve_ms: solve_ms_acc,
            replay_ms: 0.0,
            total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
            detail: unknown_detail,
        });
    }

    Ok(FixedKBmcOutcome {
        k,
        raw_smt: "unsat",
        global_verdict: if is_static {
            "VerifiedStatic"
        } else {
            "InconclusiveBoundedOnly"
        },
        proved_globally: is_static,
        smt_sat: false,
        replay_verified: None,
        smt_active_slot_len: None,
        replayed_trace_len: None,
        encode_ms: encode_ms_acc,
        solve_ms: solve_ms_acc,
        replay_ms: 0.0,
        total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
        detail: if is_static {
            None
        } else {
            Some(format!(
                "Bounded UNSAT for history length <= {k}; cannot certify unbounded histories"
            ))
        },
    })
}

async fn run_fixed_k_bmc_implies(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    k: usize,
    cfg: &AnalysisConfig,
) -> grimsel_symcc::Result<FixedKBmcOutcome> {
    let t_total = Instant::now();
    let is_static = lhs.executable_leaves().is_empty() && rhs.executable_leaves().is_empty();
    let proc_cfg = Cvc5ProcessConfig::from_analysis_config(cfg)?;
    let mut proxy = JoinedProxySolver::new(proc_cfg);

    let mut encode_ms_acc = 0.0f64;
    let mut solve_ms_acc = 0.0f64;
    let mut any_unknown = false;
    let mut unknown_detail: Option<String> = None;

    for lhs_env in lhs.envs() {
        let Some(rhs_env) = rhs
            .envs()
            .iter()
            .find(|re| re.env_summary() == lhs_env.env_summary())
        else {
            continue;
        };
        let universe = EventUniverse::build(&[lhs, rhs], lhs_env.env());
        if !universe.has_decision_sig() {
            continue;
        }
        let te = Instant::now();
        let lhs_plan =
            build_cedar_anchor_plan(lhs, lhs_env, &BTreeSet::new(), &BTreeSet::new(), true);
        let rhs_plan =
            build_cedar_anchor_plan(rhs, rhs_env, &BTreeSet::new(), &BTreeSet::new(), true);

        let mut lhs_extra = lhs_plan.asserts.clone();
        lhs_extra.push(lhs_env.decision_term(cfg.decision_mode).clone());
        let lhs_cap =
            capture_cedar_block(lhs_env.build_query_asserts(lhs_extra), lhs_env.symenv()).await?;
        if lhs_cap.short_circuited_unsat {
            encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;
            continue;
        }
        if let Some(reason) = lhs_cap.short_circuited_unsupported {
            encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;
            any_unknown = true;
            unknown_detail = Some(reason);
            continue;
        }

        let mut rhs_extra = rhs_plan.asserts.clone();
        rhs_extra.push(term_factory::not(
            rhs_env.decision_term(cfg.decision_mode).clone(),
        ));
        let rhs_cap =
            capture_cedar_block(rhs_env.build_query_asserts(rhs_extra), rhs_env.symenv()).await?;
        if rhs_cap.short_circuited_unsat {
            encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;
            continue;
        }
        if let Some(reason) = rhs_cap.short_circuited_unsupported {
            encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;
            any_unknown = true;
            unknown_detail = Some(reason);
            continue;
        }

        let mut builtins = BTreeSet::new();
        let lhs_items = rename_cedar_block(&lhs_cap.items, "bmc_l_", &mut builtins);
        let rhs_items = rename_cedar_block(&rhs_cap.items, "bmc_r_", &mut builtins);
        let lhs_idx = index_cedar_items_with_schema(&lhs_items, lhs.augmented_schema().as_ref());
        let rhs_idx = index_cedar_items_with_schema(&rhs_items, rhs.augmented_schema().as_ref());

        let mut literal_entities = collect_literal_entities_from_items(&lhs_items, &lhs_idx);
        literal_entities.extend(collect_literal_entities_from_items(&rhs_items, &rhs_idx));

        let mut combined_prefix = render_smt_items(&lhs_items);
        combined_prefix.push_str(&render_smt_items(&rhs_items));
        let compiled_base = CompiledBaseScript::compile(&combined_prefix)?;

        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        let lhs_bridge = CedarBridge::build(&lhs_plan, &lhs_idx, &mut em);
        let rhs_bridge = CedarBridge::build(&rhs_plan, &rhs_idx, &mut em);
        query_bridge_root_values(&lhs_bridge, &mut em);
        emit_dual_side_cedar_bridge(
            lhs_env,
            &lhs_plan,
            &lhs_idx,
            &lhs_bridge,
            rhs_env,
            &rhs_plan,
            &rhs_idx,
            &rhs_bridge,
            &literal_entities,
            &mut em,
        );
        let meta = encode_tier3_bounded(
            &[(lhs, &lhs_bridge), (rhs, &rhs_bridge)],
            &universe,
            k,
            DeploymentSchedule::ColdStart,
            cfg,
            &mut em,
        );
        let _bindings = emit_provider_constraints(
            &[(lhs, &lhs_bridge, &lhs_idx), (rhs, &rhs_bridge, &rhs_idx)],
            None,
            cfg,
            &mut em,
        );
        if !em.unsupported_reasons.is_empty() {
            encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;
            any_unknown = true;
            unknown_detail = Some(em.unsupported_reasons.join("; "));
            continue;
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        encode_ms_acc += te.elapsed().as_secs_f64() * 1000.0;

        let ts = Instant::now();
        let check_res = proxy.execute_compiled_frame(&compiled_base, &frame).await?;
        solve_ms_acc += ts.elapsed().as_secs_f64() * 1000.0;

        match check_res {
            ProxyCheckResult::Unsat { .. } => {}
            ProxyCheckResult::Sat {
                extracted_values, ..
            } => {
                proxy.clean_up().await;
                let tr = Instant::now();
                let (replay_ok, active_len, replayed_len, detail) =
                    match reconstruct_tier3_events_for_replay(
                        &meta,
                        &universe,
                        &lhs_bridge,
                        &extracted_values,
                        k,
                    ) {
                        Ok((events, active_hist)) => {
                            let verifier = ReplayVerifier::new(cfg.clone());
                            match verifier.verify_trace(
                                &[
                                    ("bmc_lhs", lhs.lowered(), DecisionKind::Allow),
                                    ("bmc_rhs", rhs.lowered(), DecisionKind::Deny),
                                ],
                                DeploymentSchedule::ColdStart,
                                &events,
                            ) {
                                Ok(w) if w.status == WitnessStatus::VerifiedReplay => {
                                    (true, Some(active_hist + 1), Some(w.events.len()), None)
                                }
                                Ok(w) => (
                                    false,
                                    Some(active_hist + 1),
                                    None,
                                    Some(format!("replay status {:?}", w.status)),
                                ),
                                Err(e) => (
                                    false,
                                    Some(active_hist + 1),
                                    None,
                                    Some(format!("native replay mismatch: {e}")),
                                ),
                            }
                        }
                        Err(e) => (false, None, None, Some(format!("model decode error: {e}"))),
                    };
                let replay_ms = tr.elapsed().as_secs_f64() * 1000.0;
                return Ok(FixedKBmcOutcome {
                    k,
                    raw_smt: "sat",
                    global_verdict: if replay_ok {
                        "CounterexampleVerifiedReplay"
                    } else {
                        "SatReplayFailed"
                    },
                    proved_globally: false,
                    smt_sat: true,
                    replay_verified: Some(replay_ok),
                    smt_active_slot_len: active_len,
                    replayed_trace_len: replayed_len,
                    encode_ms: encode_ms_acc,
                    solve_ms: solve_ms_acc,
                    replay_ms,
                    total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
                    detail,
                });
            }
            ProxyCheckResult::Unknown { reason } => {
                any_unknown = true;
                unknown_detail = Some(reason);
            }
        }
    }

    proxy.clean_up().await;
    if any_unknown {
        return Ok(FixedKBmcOutcome {
            k,
            raw_smt: "unknown",
            global_verdict: "TimeoutOrUnknown",
            proved_globally: false,
            smt_sat: false,
            replay_verified: None,
            smt_active_slot_len: None,
            replayed_trace_len: None,
            encode_ms: encode_ms_acc,
            solve_ms: solve_ms_acc,
            replay_ms: 0.0,
            total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
            detail: unknown_detail,
        });
    }

    Ok(FixedKBmcOutcome {
        k,
        raw_smt: "unsat",
        global_verdict: if is_static {
            "VerifiedStatic"
        } else {
            "InconclusiveBoundedOnly"
        },
        proved_globally: is_static,
        smt_sat: false,
        replay_verified: None,
        smt_active_slot_len: None,
        replayed_trace_len: None,
        encode_ms: encode_ms_acc,
        solve_ms: solve_ms_acc,
        replay_ms: 0.0,
        total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
        detail: if is_static {
            None
        } else {
            Some(format!(
                "Bounded UNSAT for history length <= {k}; cannot certify unbounded histories"
            ))
        },
    })
}

struct BmcComparisonCase {
    id: &'static str,
    category: &'static str, // "invariant" | "counterexample"
    expected_min_ce_len: Option<usize>,
    query_kind: &'static str, // "always_denies" | "implies"
    clock: ClockDiscipline,
    schema: &'static str,
    event_schema: Option<&'static str>,
    lhs_policy: &'static str,
    rhs_policy: Option<&'static str>,
}

const BMC_COMPACT_SCHEMA: &str = r#"
namespace BmcEval {
  entity Agent;
  entity Gateway;

  action "Approve" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { code: Long }, output?: { ok: Bool } }
  };

  action "Revoke" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { code: Long } }
  };

  action "Login" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { session: String }, output?: { ok: Bool } }
  };

  action "Logout" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { session: String } }
  };

  action "Transfer" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { recipient: String, amount: Long } }
  };
}
"#;

const BMC_UNPINNED_EVENTS: &str = r#"
decision event <A>::request {
    ...inputs(A),
    callerPrincipal: principalType(A),
    callerResource:  resourceType(A),
}
event <A>::response {
    ...inputs(A),
    ...outputs(A),
    callerPrincipal: principalType(A),
    callerResource:  resourceType(A),
}
"#;

fn baseline2_bmc_cases() -> Vec<BmcComparisonCase> {
    vec![
        // --- 10 True Unbounded Invariants covering all 5 Tier-2 decidable fragments ---
        BmcComparisonCase {
            id: "inv_01_budget_sum_monotonicity",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "implies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when { context.input.amount > 0 };
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { sum_within(a, 24h, BmcEval::Action::"Transfer"::request{ input.amount: a }) >= 30000 };
            "#,
            rhs_policy: Some(
                r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when { context.input.amount > 0 };
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { sum_within(a, 24h, BmcEval::Action::"Transfer"::request{ input.amount: a }) >= 60000 };
            "#,
            ),
        },
        BmcComparisonCase {
            id: "inv_02_rate_limit_count_monotonicity",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "implies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource);
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_within(5m, BmcEval::Action::"Transfer"::request{}) > 3 };
            "#,
            rhs_policy: Some(
                r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource);
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_within(5m, BmcEval::Action::"Transfer"::request{}) > 5 };
            "#,
            ),
        },
        BmcComparisonCase {
            id: "inv_03_freshness_window_monotonicity",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "implies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { formerly within 30s BmcEval::Action::"Approve"::response{} };
            "#,
            rhs_policy: Some(
                r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { formerly within 5m BmcEval::Action::"Approve"::response{} };
            "#,
            ),
        },
        BmcComparisonCase {
            id: "inv_04_bapa_distinct_monotonicity",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "implies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: Some(BMC_UNPINNED_EVENTS),
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource);
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_distinct_within(u, 1h, BmcEval::Action::"Transfer"::request{ input.recipient: u }) > 3 };
            "#,
            rhs_policy: Some(
                r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource);
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_distinct_within(u, 1h, BmcEval::Action::"Transfer"::request{ input.recipient: u }) > 5 };
            "#,
            ),
        },
        BmcComparisonCase {
            id: "inv_05_bapa_high_quorum_contradiction",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: Some(BMC_UNPINNED_EVENTS),
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_distinct_within(u, 1h, BmcEval::Action::"Transfer"::request{ input.recipient: u }) > 20 };
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_distinct_within(u, 1h, BmcEval::Action::"Transfer"::request{ input.recipient: u }) > 10 };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "inv_06_mem0_since_window_monotonicity",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "implies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: Some(BMC_UNPINNED_EVENTS),
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal {
                    !BmcEval::Action::"Revoke"::request{}
                    since within 10m
                    BmcEval::Action::"Approve"::response{}
                };
            "#,
            rhs_policy: Some(
                r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal {
                    !BmcEval::Action::"Revoke"::request{}
                    since within 1h
                    BmcEval::Action::"Approve"::response{}
                };
            "#,
            ),
        },
        BmcComparisonCase {
            id: "inv_07_clock_monitor_session_contradiction",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: Some(BMC_UNPINNED_EVENTS),
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal {
                    (formerly within 1m BmcEval::Action::"Approve"::response{})
                    since within 8h
                    BmcEval::Action::"Login"::response{ output.ok: true }
                };
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal {
                    (formerly within 1m BmcEval::Action::"Approve"::response{})
                    since within 8h
                    BmcEval::Action::"Login"::response{ output.ok: true }
                };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "inv_08_strict_ticks_density_cap",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "always_denies",
            clock: ClockDiscipline::StrictTicks,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: Some(BMC_UNPINNED_EVENTS),
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal {
                    previous within 2s BmcEval::Action::"Approve"::response{}
                    && exists (tot: Long). (
                        (sum a for (a: Long), (t: Timepoint). where (
                            formerly within 2s (
                                BmcEval::Action::"Transfer"::request{ input.amount: a }
                                && a <= 10 && tp(t)
                            )
                        )) == tot && tot > 20
                    )
                };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "inv_09_window_contradiction_always_denies",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { formerly within 5m BmcEval::Action::"Approve"::response{} };
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { formerly within 1h BmcEval::Action::"Approve"::response{} };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "inv_10_sum_threshold_contradiction",
            category: "invariant",
            expected_min_ce_len: None,
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { sum_within(a, 24h, BmcEval::Action::"Transfer"::request{ input.amount: a }) >= 60000 };
                forbid(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { sum_within(a, 24h, BmcEval::Action::"Transfer"::request{ input.amount: a }) >= 50000 };
            "#,
            rhs_policy: None,
        },
        // --- 8 Reachable Counterexamples at Escalating Minimum Trace Lengths L in {1, 2, 4, 6, 8, 10, 15, 20} ---
        BmcComparisonCase {
            id: "bug_01_len1_cold_start_allow",
            category: "counterexample",
            expected_min_ce_len: Some(1),
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when { context.input.amount > 0 };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "bug_02_len2_workflow_prereq_allow",
            category: "counterexample",
            expected_min_ce_len: Some(2),
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { formerly within 5m BmcEval::Action::"Approve"::response{} };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "bug_03_len4_distinct_gt3",
            category: "counterexample",
            expected_min_ce_len: Some(4),
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: Some(BMC_UNPINNED_EVENTS),
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_distinct_within(u, 1h, BmcEval::Action::"Transfer"::request{ input.recipient: u }) > 3 };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "bug_04_len6_count_gt5",
            category: "counterexample",
            expected_min_ce_len: Some(6),
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_within(5m, BmcEval::Action::"Transfer"::request{}) > 5 };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "bug_05_len8_count_gt7",
            category: "counterexample",
            expected_min_ce_len: Some(8),
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_within(1h, BmcEval::Action::"Transfer"::request{}) > 7 };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "bug_06_len10_count_gt9",
            category: "counterexample",
            expected_min_ce_len: Some(10),
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_within(1h, BmcEval::Action::"Transfer"::request{}) > 9 };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "bug_07_len15_distinct_gt14",
            category: "counterexample",
            expected_min_ce_len: Some(15),
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: Some(BMC_UNPINNED_EVENTS),
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_distinct_within(u, 1h, BmcEval::Action::"Transfer"::request{ input.recipient: u }) > 14 };
            "#,
            rhs_policy: None,
        },
        BmcComparisonCase {
            id: "bug_08_len20_count_gt19",
            category: "counterexample",
            expected_min_ce_len: Some(20),
            query_kind: "always_denies",
            clock: ClockDiscipline::Nondecreasing,
            schema: BMC_COMPACT_SCHEMA,
            event_schema: None,
            lhs_policy: r#"
                permit(principal, action == BmcEval::Action::"Transfer", resource)
                when temporal { count_within(1h, BmcEval::Action::"Transfer"::request{}) > 19 };
            "#,
            rhs_policy: None,
        },
    ]
}

#[derive(Debug, Clone)]
struct GrimselBmcRun {
    verdict: String,
    unbounded_proved: bool,
    sat: bool,
    replayed_ce: bool,
    symbolic_only: bool,
    replayed_len: Option<usize>,
    sym_len: Option<usize>,
    timed_out: bool,
    unknown: bool,
}

fn summarize_event_counts(counts: &[usize]) -> (Option<f64>, Option<usize>, Option<usize>) {
    if counts.is_empty() {
        return (None, None, None);
    }
    let mut f: Vec<f64> = counts.iter().map(|&n| n as f64).collect();
    f.sort_by(f64::total_cmp);
    let med = round3(percentile_sorted(&f, 0.50));
    let min_v = *counts.iter().min().unwrap();
    let max_v = *counts.iter().max().unwrap();
    (Some(med), Some(min_v), Some(max_v))
}

async fn evaluate_baseline2(
    base_cfg: &AnalysisConfig,
    ks: &[usize],
    sampling: EvalSamplingConfig,
    selected_ids: Option<&[&str]>,
) -> JsonValue {
    let all_cases = baseline2_bmc_cases();
    let cases: Vec<&BmcComparisonCase> = all_cases
        .iter()
        .filter(|c| selected_ids.is_none_or(|ids| ids.contains(&c.id)))
        .collect();

    let mut rows = Vec::with_capacity(cases.len());
    let mut inv_total = 0usize;
    let mut inv_grimsel_proved = 0usize;
    let mut inv_bmc_proved: BTreeMap<usize, usize> = ks.iter().map(|&k| (k, 0)).collect();

    let mut ce_total = 0usize;
    let mut ce_grimsel_sat_count = 0usize;
    let mut ce_grimsel_replayed_count = 0usize;
    let mut ce_grimsel_symbolic_only_count = 0usize;
    let mut ce_grimsel_replayed_events: Vec<usize> = Vec::new();
    let mut ce_grimsel_events_by_case: BTreeMap<String, Option<usize>> = BTreeMap::new();
    let mut grimsel_total_timeouts = 0usize;
    let mut grimsel_all_consistent = true;

    let mut ce_bmc_sat_count: BTreeMap<usize, usize> = ks.iter().map(|&k| (k, 0)).collect();
    let mut ce_bmc_replayed_count: BTreeMap<usize, usize> = ks.iter().map(|&k| (k, 0)).collect();
    let mut ce_bmc_in_bound_cases: BTreeMap<usize, usize> = ks.iter().map(|&k| (k, 0)).collect();
    let mut ce_bmc_in_bound_replayed: BTreeMap<usize, usize> = ks.iter().map(|&k| (k, 0)).collect();
    let mut ce_bmc_replayed_events: BTreeMap<usize, Vec<usize>> =
        ks.iter().map(|&k| (k, Vec::new())).collect();
    let mut ce_bmc_events_by_case: BTreeMap<usize, BTreeMap<String, Option<usize>>> =
        ks.iter().map(|&k| (k, BTreeMap::new())).collect();
    let mut bmc_timeout_cases_by_k: BTreeMap<usize, usize> = ks.iter().map(|&k| (k, 0)).collect();
    let mut bmc_total_timeouts_by_k: BTreeMap<usize, usize> = ks.iter().map(|&k| (k, 0)).collect();
    let mut bmc_inconclusive_cases_by_k: BTreeMap<usize, usize> =
        ks.iter().map(|&k| (k, 0)).collect();
    let mut bmc_consistent_by_k: BTreeMap<usize, bool> = ks.iter().map(|&k| (k, true)).collect();

    let mut grimsel_ms_all = Vec::with_capacity(cases.len());
    let mut bmc_total_ms_by_k: BTreeMap<usize, Vec<f64>> =
        ks.iter().map(|&k| (k, Vec::new())).collect();
    let mut bmc_encode_ms_by_k: BTreeMap<usize, Vec<f64>> =
        ks.iter().map(|&k| (k, Vec::new())).collect();
    let mut bmc_solve_ms_by_k: BTreeMap<usize, Vec<f64>> =
        ks.iter().map(|&k| (k, Vec::new())).collect();
    let mut bmc_replay_ms_by_k: BTreeMap<usize, Vec<f64>> =
        ks.iter().map(|&k| (k, Vec::new())).collect();
    let mut readability_rows = Vec::new();

    for c in cases {
        let cfg = AnalysisConfig {
            clock: c.clock,
            solver_timeout_ms: BMC_SOLVER_TIMEOUT_MS,
            ..base_cfg.clone()
        };
        let lhs_b = compile_dogwood(c.schema, c.event_schema, None, c.lhs_policy, &cfg)
            .unwrap_or_else(|e| panic!("compile bmc lhs {}: {e}", c.id));
        let rhs_b = c.rhs_policy.map(|rp| {
            compile_dogwood(c.schema, c.event_schema, None, rp, &cfg)
                .unwrap_or_else(|e| panic!("compile bmc rhs {}: {e}", c.id))
        });

        let cert = classify_bundle(&lhs_b, &cfg).expect("classify bmc case");
        let shortest_hist_len = c.expected_min_ce_len.map(|l| l.saturating_sub(1));

        let (gr_stats, gr_runs) = measure_adaptive_async(
            sampling,
            || async {
                match c.query_kind {
                    "always_denies" => {
                        let out = check_always_denies(&lhs_b, &cfg).await.expect("gr ad");
                        let replayed = outcome_is_replayed_counterexample(&out);
                        let sym_only = matches!(out, CheckOutcome::SymbolicSat { .. });
                        let sat = replayed
                            || sym_only
                            || matches!(out, CheckOutcome::Counterexample { .. });
                        let to = check_outcome_has_timeout(&out);
                        let unk = !to && matches!(out, CheckOutcome::Unknown { .. });
                        GrimselBmcRun {
                            verdict: outcome_label(&out).to_string(),
                            unbounded_proved: outcome_is_unbounded_verified(&out),
                            sat,
                            replayed_ce: replayed,
                            symbolic_only: sym_only,
                            replayed_len: outcome_replayed_trace_len(&out),
                            sym_len: outcome_symbolic_required_len(&out),
                            timed_out: to,
                            unknown: unk,
                        }
                    }
                    "implies" => {
                        let rep = check_implies(
                            &lhs_b,
                            rhs_b.as_ref().unwrap(),
                            DeploymentSchedule::ColdStart,
                            &cfg,
                        )
                        .await
                        .expect("gr implies");
                        let all_unb = rep.passed
                            && rep
                                .env_outcomes
                                .iter()
                                .all(|e| outcome_is_unbounded_verified(&e.outcome));
                        let replayed = !rep.passed
                            && rep
                                .env_outcomes
                                .iter()
                                .any(|e| outcome_is_replayed_counterexample(&e.outcome));
                        let sym_only = !replayed
                            && rep
                                .env_outcomes
                                .iter()
                                .any(|e| matches!(e.outcome, CheckOutcome::SymbolicSat { .. }));
                        let sat = replayed || sym_only;
                        let r_len = rep
                            .env_outcomes
                            .iter()
                            .find_map(|e| outcome_replayed_trace_len(&e.outcome));
                        let s_len = rep
                            .env_outcomes
                            .iter()
                            .find_map(|e| outcome_symbolic_required_len(&e.outcome));
                        let to = rep
                            .env_outcomes
                            .iter()
                            .any(|e| check_outcome_has_timeout(&e.outcome));
                        let unk = !to
                            && rep
                                .env_outcomes
                                .iter()
                                .any(|e| matches!(e.outcome, CheckOutcome::Unknown { .. }));
                        let verdict = if all_unb {
                            "VerifiedUnbounded".to_string()
                        } else if rep.passed {
                            "BoundedProved".to_string()
                        } else if replayed {
                            "CounterexampleVerifiedReplay".to_string()
                        } else if sym_only {
                            "SymbolicSat".to_string()
                        } else {
                            "Unknown".to_string()
                        };
                        GrimselBmcRun {
                            verdict,
                            unbounded_proved: all_unb,
                            sat,
                            replayed_ce: replayed,
                            symbolic_only: sym_only,
                            replayed_len: r_len,
                            sym_len: s_len,
                            timed_out: to,
                            unknown: unk,
                        }
                    }
                    _ => unreachable!(),
                }
            },
            |r| SampleVerdict {
                verdict_key: format!("{}|len={:?}", r.verdict, r.replayed_len),
                timed_out: r.timed_out,
                non_timeout_unknown: r.unknown,
                errored: false,
            },
        )
        .await;
        let gr_last = gr_runs.last().unwrap();
        grimsel_ms_all.push(gr_stats.timing.median_ms);
        grimsel_total_timeouts += gr_stats.timeout_count;
        grimsel_all_consistent &= gr_stats.verdict_consistent;

        if c.category == "invariant" {
            inv_total += 1;
            if gr_last.unbounded_proved {
                inv_grimsel_proved += 1;
            }
        } else {
            ce_total += 1;
            if gr_last.sat {
                ce_grimsel_sat_count += 1;
            }
            if gr_last.replayed_ce {
                ce_grimsel_replayed_count += 1;
            }
            if gr_last.symbolic_only {
                ce_grimsel_symbolic_only_count += 1;
            }
            if let Some(ev_len) = gr_last.replayed_len {
                ce_grimsel_replayed_events.push(ev_len);
            }
            ce_grimsel_events_by_case.insert(c.id.to_string(), gr_last.replayed_len);
        }

        let mut bmc_map = BTreeMap::new();
        let mut case_bmc_events_by_k = BTreeMap::new();
        for &k in ks {
            let (bmc_stats, bmc_runs) = measure_adaptive_async(
                sampling,
                || async {
                    match c.query_kind {
                        "always_denies" => run_fixed_k_bmc_always_denies(&lhs_b, k, &cfg)
                            .await
                            .expect("bmc ad"),
                        "implies" => {
                            run_fixed_k_bmc_implies(&lhs_b, rhs_b.as_ref().unwrap(), k, &cfg)
                                .await
                                .expect("bmc implies")
                        }
                        _ => unreachable!(),
                    }
                },
                |o| {
                    let is_unknown = o.global_verdict == "TimeoutOrUnknown";
                    let is_to = is_unknown
                        && o.detail
                            .as_deref()
                            .is_none_or(|d| reason_indicates_timeout(d) || d.contains("unknown"));
                    SampleVerdict {
                        verdict_key: format!("{}|len={:?}", o.global_verdict, o.replayed_trace_len),
                        timed_out: is_to,
                        non_timeout_unknown: is_unknown && !is_to,
                        errored: o.global_verdict == "SatReplayFailed",
                    }
                },
            )
            .await;
            let bmc_out = bmc_runs.last().unwrap();
            let encode_stats =
                TimingStats::from_samples(bmc_runs.iter().map(|r| r.encode_ms).collect());
            let solve_stats =
                TimingStats::from_samples(bmc_runs.iter().map(|r| r.solve_ms).collect());
            let replay_stats =
                TimingStats::from_samples(bmc_runs.iter().map(|r| r.replay_ms).collect());

            bmc_total_ms_by_k
                .get_mut(&k)
                .unwrap()
                .push(bmc_stats.timing.median_ms);
            bmc_encode_ms_by_k
                .get_mut(&k)
                .unwrap()
                .push(encode_stats.median_ms);
            bmc_solve_ms_by_k
                .get_mut(&k)
                .unwrap()
                .push(solve_stats.median_ms);
            bmc_replay_ms_by_k
                .get_mut(&k)
                .unwrap()
                .push(replay_stats.median_ms);

            *bmc_total_timeouts_by_k.get_mut(&k).unwrap() += bmc_stats.timeout_count;
            if bmc_stats.timeout_count > 0 || bmc_out.global_verdict == "TimeoutOrUnknown" {
                *bmc_timeout_cases_by_k.get_mut(&k).unwrap() += 1;
            }
            if matches!(
                bmc_out.global_verdict,
                "InconclusiveBoundedOnly" | "TimeoutOrUnknown"
            ) {
                *bmc_inconclusive_cases_by_k.get_mut(&k).unwrap() += 1;
            }
            let cons = bmc_consistent_by_k.get_mut(&k).unwrap();
            *cons = *cons && bmc_stats.verdict_consistent;

            if c.category == "invariant" && bmc_out.proved_globally {
                *inv_bmc_proved.get_mut(&k).unwrap() += 1;
            }
            let in_bound_for_k = shortest_hist_len.map(|h| h <= k);
            if c.category == "counterexample" {
                if in_bound_for_k == Some(true) {
                    *ce_bmc_in_bound_cases.get_mut(&k).unwrap() += 1;
                    if bmc_out.replay_verified == Some(true) {
                        *ce_bmc_in_bound_replayed.get_mut(&k).unwrap() += 1;
                    }
                }
                if bmc_out.smt_sat {
                    *ce_bmc_sat_count.get_mut(&k).unwrap() += 1;
                }
                if bmc_out.replay_verified == Some(true) {
                    *ce_bmc_replayed_count.get_mut(&k).unwrap() += 1;
                    if let Some(ev_len) = bmc_out.replayed_trace_len {
                        ce_bmc_replayed_events.get_mut(&k).unwrap().push(ev_len);
                    }
                }
                ce_bmc_events_by_case
                    .get_mut(&k)
                    .unwrap()
                    .insert(c.id.to_string(), bmc_out.replayed_trace_len);
                case_bmc_events_by_k.insert(format!("K={k}"), bmc_out.replayed_trace_len);
            }

            let mut k_json = bmc_out.to_json();
            if let Some(obj) = k_json.as_object_mut() {
                obj.insert("in_bound_for_k".into(), json!(in_bound_for_k));
                obj.insert(
                    "replayed_event_count".into(),
                    json!(bmc_out.replayed_trace_len),
                );
                obj.insert(
                    "median_ms".into(),
                    json!(round3(bmc_stats.timing.median_ms)),
                );
                obj.insert("iqr_ms".into(), json!(round3(bmc_stats.timing.iqr_ms)));
                obj.insert("timeout_count".into(), json!(bmc_stats.timeout_count));
                obj.insert(
                    "verdict_consistent".into(),
                    json!(bmc_stats.verdict_consistent),
                );
                obj.insert("total_timing".into(), bmc_stats.to_json());
                obj.insert("encode_timing".into(), encode_stats.to_json());
                obj.insert("solve_timing".into(), solve_stats.to_json());
                obj.insert("replay_timing".into(), replay_stats.to_json());
            }
            bmc_map.insert(format!("K={k}"), k_json);
        }

        if c.category == "counterexample" {
            readability_rows.push(json!({
                "id": c.id,
                "shortest_counterexample_history_len": shortest_hist_len,
                "shortest_counterexample_total_len": c.expected_min_ce_len,
                "grimsel_fragment": fragment_name(cert.fragment.as_ref()),
                "grimsel_replayed_event_count": gr_last.replayed_len,
                "bmc_replayed_event_count_by_k": case_bmc_events_by_k,
            }));
        }

        rows.push(json!({
            "id": c.id,
            "category": c.category,
            "query_kind": c.query_kind,
            "expected_min_ce_len": c.expected_min_ce_len,
            "shortest_counterexample_history_len": shortest_hist_len,
            "grimsel": {
                "verdict": gr_last.verdict,
                "proved_globally": gr_last.unbounded_proved,
                "smt_sat": gr_last.sat,
                "replayed_counterexample": gr_last.replayed_ce,
                "symbolic_sat_only": gr_last.symbolic_only,
                "replayed_trace_len": gr_last.replayed_len,
                "replayed_event_count": gr_last.replayed_len,
                "symbolic_required_len": gr_last.sym_len,
                "tier": tier_name(cert.tier),
                "fragment": fragment_name(cert.fragment.as_ref()),
                "median_ms": round3(gr_stats.timing.median_ms),
                "iqr_ms": round3(gr_stats.timing.iqr_ms),
                "timeout_count": gr_stats.timeout_count,
                "verdict_consistent": gr_stats.verdict_consistent,
                "timing": gr_stats.to_json(),
            },
            "fixed_k_bmc": bmc_map,
        }));
    }

    let (gr_med_ev, gr_min_ev, gr_max_ev) = summarize_event_counts(&ce_grimsel_replayed_events);

    let mut bmc_summary_by_k = BTreeMap::new();
    for &k in ks {
        let p_cnt = inv_bmc_proved[&k];
        let sat_cnt = ce_bmc_sat_count[&k];
        let rep_cnt = ce_bmc_replayed_count[&k];
        let in_b_cnt = ce_bmc_in_bound_cases[&k];
        let in_b_rep = ce_bmc_in_bound_replayed[&k];
        let tot_vec = &bmc_total_ms_by_k[&k];
        let enc_vec = &bmc_encode_ms_by_k[&k];
        let slv_vec = &bmc_solve_ms_by_k[&k];
        let rpl_vec = &bmc_replay_ms_by_k[&k];
        let (k_med_ev, k_min_ev, k_max_ev) = summarize_event_counts(&ce_bmc_replayed_events[&k]);
        bmc_summary_by_k.insert(
            format!("K={k}"),
            json!({
                "invariants_globally_proved": p_cnt,
                "invariants_total": inv_total,
                "global_proof_rate": rate_opt(p_cnt, inv_total),
                "sat_count": sat_cnt,
                "replayed_counterexample_count": rep_cnt,
                "counterexamples_total": ce_total,
                "replayed_counterexample_rate": rate_opt(rep_cnt, ce_total),
                "in_bound_cases_count": in_b_cnt,
                "in_bound_replayed_count": in_b_rep,
                "in_bound_detection_rate": rate_opt(in_b_rep, in_b_cnt),
                "timeout_cases_count": bmc_timeout_cases_by_k[&k],
                "total_timeouts": bmc_total_timeouts_by_k[&k],
                "inconclusive_cases_count": bmc_inconclusive_cases_by_k[&k],
                "all_verdicts_consistent": bmc_consistent_by_k[&k],
                "median_replayed_events": k_med_ev,
                "min_replayed_events": k_min_ev,
                "max_replayed_events": k_max_ev,
                "per_case_replayed_events": ce_bmc_events_by_case[&k],
                "total_latency_ms": if tot_vec.is_empty() { json!(null) } else { TimingStats::from_samples(tot_vec.clone()).to_json() },
                "encode_latency_ms": if enc_vec.is_empty() { json!(null) } else { TimingStats::from_samples(enc_vec.clone()).to_json() },
                "solve_latency_ms": if slv_vec.is_empty() { json!(null) } else { TimingStats::from_samples(slv_vec.clone()).to_json() },
                "replay_latency_ms": if rpl_vec.is_empty() { json!(null) } else { TimingStats::from_samples(rpl_vec.clone()).to_json() },
            }),
        );
    }

    let k_list_str = ks
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    json!({
        "baseline": format!("Baseline 2: Fixed-K Bounded Model Checking (K in {{{k_list_str}}}) with Native Dogwood Replay"),
        "encoder_disclosure": "Fixed-K BMC reuses grimsel-symcc's exact Tier-3 guarded-event unrolling encoder (`encode_tier3_bounded`) with all Tier-1 lemmas and Tier-2 completeness certificates disabled, ensuring identical Dogwood operational semantics while isolating the bounded-unrolling backend; encoding, solving, and native Dogwood replay timings are reported separately across multi-sample runs.",
        "summary": {
            "invariants_total": inv_total,
            "counterexamples_total": ce_total,
            "grimsel": {
                "invariants_globally_proved": inv_grimsel_proved,
                "global_proof_rate": rate_opt(inv_grimsel_proved, inv_total),
                "sat_count": ce_grimsel_sat_count,
                "replayed_counterexample_count": ce_grimsel_replayed_count,
                "symbolic_sat_only_count": ce_grimsel_symbolic_only_count,
                "replayed_counterexample_rate": rate_opt(ce_grimsel_replayed_count, ce_total),
                "total_timeouts": grimsel_total_timeouts,
                "all_verdicts_consistent": grimsel_all_consistent,
                "median_replayed_events": gr_med_ev,
                "min_replayed_events": gr_min_ev,
                "max_replayed_events": gr_max_ev,
                "per_case_replayed_events": ce_grimsel_events_by_case,
                "latency_ms": if grimsel_ms_all.is_empty() { json!(null) } else { TimingStats::from_samples(grimsel_ms_all).to_json() },
            },
            "fixed_k_bmc": bmc_summary_by_k,
            "counterexample_readability_comparison": readability_rows,
        },
        "cases": rows,
    })
}

// ---------------------------------------------------------------------------
// Section 5: Baseline 3 — 100%-Exhaustive Small Finite-Domain Ground-Truth Oracle
// (T03-05: 108 unique policies, 0 skipped combinations, exact combinatorial cardinality assert;
//  T03-06: strict conformance/no-error eval & exact integer/temporal coordinate evaluation, panic on unknown;
//  T03-07: completely independent finite-domain M1 & M2 verification, zero circularity;
//  T03-08: strict separation of zero-query projection vs pure-Cedar reuse vs direct fallback;
//  T03-09: zero `.ok()` error swallowing, strict Cedar validation, unified RQ7 denominator set)
// ---------------------------------------------------------------------------

const ORACLE_SCHEMA: &str = r#"
namespace SmallDom {
  entity Group;
  entity User in [Group];
  entity Folder;
  entity Doc in [Folder];

  action "Approve" appliesTo {
    principal: [User],
    resource: [Doc],
    context: { input: { tier: String, code: Long }, output?: { ok: Bool } }
  };

  action "Revoke" appliesTo {
    principal: [User],
    resource: [Doc],
    context: { input: { tier: String } }
  };

  action "Login" appliesTo {
    principal: [User],
    resource: [Doc],
    context: { input: { tier: String }, output?: { ok: Bool } }
  };

  action "Logout" appliesTo {
    principal: [User],
    resource: [Doc],
    context: { input: { tier: String } }
  };

  action "Transfer" appliesTo {
    principal: [User],
    resource: [Doc],
    context: {
      input: {
        amount: Long,
        tier: String,
        urgent: Bool,
        tag?: String
      },
      output?: { amount: Long, ok: Bool }
    }
  };
}
"#;

const ORACLE_UNPINNED_EVENTS: &str = r#"
decision event <A>::request {
    ...inputs(A),
    callerPrincipal: principalType(A),
    callerResource:  resourceType(A),
}
event <A>::response {
    ...inputs(A),
    ...outputs(A),
    callerPrincipal: principalType(A),
    callerResource:  resourceType(A),
}
"#;

#[derive(Debug, Clone)]
struct OraclePolicyCase {
    id: String,
    category: &'static str,
    policy: String,
    pinned: bool,
    single_parent_types: Vec<String>,
    /// Compact finite event alphabet; EVERY nondecreasing sequence up to `max_len` is 100% enumerated!
    alphabet: &'static str,
    include_opt_tag: bool,
}

fn generate_108_oracle_policies() -> Vec<OraclePolicyCase> {
    let mut out = Vec::with_capacity(108);

    // Cat 1 (12 policies): `formerly` across all 5 axes
    let cat1_specs: [(&str, &str, bool, bool, &str); 12] = [
        (
            "c1_01_formerly_basic",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} };"#,
            false,
            false,
            "approve_revoke",
        ),
        (
            "c1_02_formerly_alice_d1",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d1") when temporal { formerly within 10s SmallDom::Action::"Approve"::response{ output.ok: true } };"#,
            false,
            false,
            "approve_revoke",
        ),
        (
            "c1_03_formerly_group_eng",
            r#"permit(principal in SmallDom::Group::"eng", action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} } when { context.input.amount <= 4 };"#,
            true,
            false,
            "approve_revoke",
        ),
        (
            "c1_04_formerly_folder_sec",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource in SmallDom::Folder::"sec") when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} };"#,
            true,
            false,
            "approve_revoke",
        ),
        (
            "c1_05_formerly_tier_corr",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Approve"::response{ input.tier: context.input.tier } };"#,
            false,
            false,
            "approve_revoke_tiered",
        ),
        (
            "c1_06_formerly_urgent_or",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.urgent || temporal { formerly within 10s SmallDom::Action::"Approve"::response{} } };"#,
            false,
            false,
            "approve_revoke",
        ),
        (
            "c1_07_formerly_forbid_revoke",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 6 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Revoke"::request{} };"#,
            false,
            false,
            "approve_revoke",
        ),
        (
            "c1_08_formerly_short_window",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 5s SmallDom::Action::"Approve"::response{} } when { context.input.amount >= 2 };"#,
            false,
            false,
            "approve_revoke",
        ),
        (
            "c1_09_formerly_long_window",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 20s SmallDom::Action::"Approve"::response{ input.tier: "high" } };"#,
            false,
            false,
            "approve_revoke_tiered",
        ),
        (
            "c1_10_formerly_opt_tag",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input has tag && context.input.tag == "ok" } when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} };"#,
            false,
            true,
            "approve_revoke",
        ),
        (
            "c1_11_formerly_pinned",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} } when { context.input.tier == "low" };"#,
            false,
            false,
            "approve_revoke_pinned",
        ),
        (
            "c1_12_formerly_dual_cond",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} && !SmallDom::Action::"Revoke"::request{} };"#,
            false,
            false,
            "approve_revoke",
        ),
    ];
    for (idx, (id, pol, use_sp, opt_tag, alph)) in cat1_specs.iter().enumerate() {
        out.push(OraclePolicyCase {
            id: (*id).into(),
            category: "cat1_formerly_5axis",
            policy: (*pol).into(),
            pinned: idx == 10,
            single_parent_types: if *use_sp {
                vec!["SmallDom::User".into(), "SmallDom::Doc".into()]
            } else {
                Vec::new()
            },
            alphabet: alph,
            include_opt_tag: *opt_tag,
        });
    }

    // Cat 2 (12 policies): `previous` operator
    let cat2_specs: [(&str, &str, &str); 12] = [
        (
            "c2_01_prev_basic",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 10s SmallDom::Action::"Approve"::response{} };"#,
            "approve_revoke",
        ),
        (
            "c2_02_prev_short_5s",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 5s SmallDom::Action::"Approve"::response{} };"#,
            "approve_revoke",
        ),
        (
            "c2_03_prev_long_20s",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 20s SmallDom::Action::"Approve"::response{ output.ok: true } };"#,
            "approve_revoke",
        ),
        (
            "c2_04_prev_alice",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when temporal { previous within 10s SmallDom::Action::"Approve"::response{} };"#,
            "approve_revoke",
        ),
        (
            "c2_05_prev_bob_d2",
            r#"permit(principal == SmallDom::User::"bob", action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d2") when temporal { previous within 10s SmallDom::Action::"Approve"::response{} };"#,
            "approve_revoke",
        ),
        (
            "c2_06_prev_tier_corr",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 10s SmallDom::Action::"Approve"::response{ input.tier: context.input.tier } };"#,
            "approve_revoke_tiered",
        ),
        (
            "c2_07_prev_forbid_revoke",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 10s SmallDom::Action::"Revoke"::request{} };"#,
            "approve_revoke",
        ),
        (
            "c2_08_prev_amount_band",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 2 && context.input.amount <= 4 } when temporal { previous within 10s SmallDom::Action::"Approve"::response{} };"#,
            "approve_revoke",
        ),
        (
            "c2_09_prev_urgent_bypass",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.urgent || temporal { previous within 5s SmallDom::Action::"Approve"::response{} } };"#,
            "approve_revoke",
        ),
        (
            "c2_10_prev_and_formerly",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 10s SmallDom::Action::"Approve"::response{} && formerly within 20s SmallDom::Action::"Login"::response{} };"#,
            "mixed_seq",
        ),
        (
            "c2_11_prev_login_ok",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 10s SmallDom::Action::"Login"::response{ output.ok: true } } when { context.input.tier == "high" };"#,
            "mixed_seq",
        ),
        (
            "c2_12_prev_forbid_logout",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 4 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 20s SmallDom::Action::"Logout"::request{} };"#,
            "mixed_seq",
        ),
    ];
    for (id, pol, alph) in cat2_specs {
        out.push(OraclePolicyCase {
            id: id.into(),
            category: "cat2_previous",
            policy: pol.into(),
            pinned: false,
            single_parent_types: Vec::new(),
            alphabet: alph,
            include_opt_tag: false,
        });
    }

    // Cat 3 (12 policies): `since` and `!L since within W R`
    let cat3_specs: [(&str, &str, &str); 12] = [
        (
            "c3_01_not_revoke_since_approve",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Revoke"::request{} since within 10s SmallDom::Action::"Approve"::response{} };"#,
            "approve_revoke",
        ),
        (
            "c3_02_not_logout_since_login",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Logout"::request{} since within 20s SmallDom::Action::"Login"::response{ output.ok: true } };"#,
            "login_logout",
        ),
        (
            "c3_03_one_time_transfer_approval",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Transfer"::response{} since within 10s SmallDom::Action::"Approve"::response{} };"#,
            "mixed_seq",
        ),
        (
            "c3_04_since_short_5s",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Revoke"::request{} since within 5s SmallDom::Action::"Approve"::response{} } when { context.input.amount > 2 };"#,
            "approve_revoke",
        ),
        (
            "c3_05_since_alice_only",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Revoke"::request{} since within 20s SmallDom::Action::"Approve"::response{} };"#,
            "approve_revoke",
        ),
        (
            "c3_06_since_tier_corr",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Revoke"::request{ input.tier: context.input.tier } since within 20s SmallDom::Action::"Approve"::response{ input.tier: context.input.tier } };"#,
            "approve_revoke_tiered",
        ),
        (
            "c3_07_since_or_small",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 2 || temporal { !SmallDom::Action::"Revoke"::request{} since within 20s SmallDom::Action::"Approve"::response{} } };"#,
            "approve_revoke",
        ),
        (
            "c3_08_since_with_forbid",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Logout"::request{} since within 20s SmallDom::Action::"Login"::response{} }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 6 };"#,
            "login_logout",
        ),
        (
            "c3_09_positive_since",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { SmallDom::Action::"Approve"::response{} since within 20s SmallDom::Action::"Login"::response{} };"#,
            "mixed_seq",
        ),
        (
            "c3_10_since_and_formerly",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} && !SmallDom::Action::"Logout"::request{} since within 20s SmallDom::Action::"Login"::response{} };"#,
            "mixed_seq",
        ),
        (
            "c3_11_since_forbid_mode",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Approve"::response{} since within 10s SmallDom::Action::"Revoke"::request{} };"#,
            "approve_revoke",
        ),
        (
            "c3_12_since_d1_urgent",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d1") when { !context.input.urgent } when temporal { !SmallDom::Action::"Revoke"::request{} since within 20s SmallDom::Action::"Approve"::response{ output.ok: true } };"#,
            "approve_revoke",
        ),
    ];
    for (id, pol, alph) in cat3_specs {
        out.push(OraclePolicyCase {
            id: id.into(),
            category: "cat3_since",
            policy: pol.into(),
            pinned: false,
            single_parent_types: Vec::new(),
            alphabet: alph,
            include_opt_tag: false,
        });
    }

    // Cat 4 (12 policies): `count` aggregation
    let cat4_specs: [(&str, &str); 12] = [
        (
            "c4_01_count_le1",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) <= 1 };"#,
        ),
        (
            "c4_02_count_le2",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) <= 2 };"#,
        ),
        (
            "c4_03_count_gt1",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) > 1 };"#,
        ),
        (
            "c4_04_count_gt2",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(20s, SmallDom::Action::"Transfer"::request{}) > 2 };"#,
        ),
        (
            "c4_05_count_eq2",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) == 2 };"#,
        ),
        (
            "c4_06_count_forbid_gt2",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) > 2 };"#,
        ),
        (
            "c4_07_count_forbid_gt1_short",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 4 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(5s, SmallDom::Action::"Transfer"::request{}) > 1 };"#,
        ),
        (
            "c4_08_count_dual_band",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) >= 1 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) >= 3 };"#,
        ),
        (
            "c4_09_count_alice_higher_cap",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) <= 1 }; permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) <= 2 };"#,
        ),
        (
            "c4_10_count_response_only",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::response{}) >= 2 };"#,
        ),
        (
            "c4_11_count_filtered_high",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{ input.tier: "high" }) > 1 };"#,
        ),
        (
            "c4_12_count_tiered_amount",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 2 }; permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount > 2 } when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) <= 2 };"#,
        ),
    ];
    for (id, pol) in cat4_specs {
        out.push(OraclePolicyCase {
            id: id.into(),
            category: "cat4_count_agg",
            policy: pol.into(),
            pinned: false,
            single_parent_types: Vec::new(),
            alphabet: "transfer_agg",
            include_opt_tag: false,
        });
    }

    // Cat 5 (12 policies): `sum` aggregation
    let cat5_specs: [(&str, &str); 12] = [
        (
            "c5_01_sum_le4",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) <= 4 };"#,
        ),
        (
            "c5_02_sum_le6",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) <= 6 };"#,
        ),
        (
            "c5_03_sum_ge5",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 20s, SmallDom::Action::"Transfer"::request{ input.amount: a }) >= 5 };"#,
        ),
        (
            "c5_04_sum_forbid_ge6",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) >= 6 };"#,
        ),
        (
            "c5_05_sum_forbid_gt8",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount > 0 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 20s, SmallDom::Action::"Transfer"::request{ input.amount: a }) > 8 };"#,
        ),
        (
            "c5_06_sum_short_5s",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 5s, SmallDom::Action::"Transfer"::request{ input.amount: a }) >= 5 };"#,
        ),
        (
            "c5_07_sum_response",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::response{ output.amount: a }) >= 4 };"#,
        ),
        (
            "c5_08_sum_alice_bob_split",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) <= 8 }; permit(principal == SmallDom::User::"bob", action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) <= 4 };"#,
        ),
        (
            "c5_09_sum_filtered_pos",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { exists (tot: Long). ((sum a for (a: Long), (t: Timepoint). where (formerly within 10s (SmallDom::Action::"Transfer"::request{ input.amount: a } && a > 0 && tp(t)))) == tot && tot >= 6) };"#,
        ),
        (
            "c5_10_sum_dual_band",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) >= 2 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) >= 7 };"#,
        ),
        (
            "c5_11_sum_and_tier",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.tier == "low" }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a, input.tier: "low" }) >= 5 };"#,
        ),
        (
            "c5_12_sum_d1_only",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d1") when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) <= 6 };"#,
        ),
    ];
    for (id, pol) in cat5_specs {
        out.push(OraclePolicyCase {
            id: id.into(),
            category: "cat5_sum_agg",
            policy: pol.into(),
            pinned: false,
            single_parent_types: Vec::new(),
            alphabet: "transfer_agg",
            include_opt_tag: false,
        });
    }

    // Cat 6 (12 policies): `count_distinct_within`
    let cat6_specs: [(&str, &str); 12] = [
        (
            "c6_01_distinct_le1",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) <= 1 };"#,
        ),
        (
            "c6_02_distinct_ge2",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) >= 2 };"#,
        ),
        (
            "c6_03_distinct_gt1_forbid",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) > 1 };"#,
        ),
        (
            "c6_04_distinct_gt2_forbid",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 20s, SmallDom::Action::"Transfer"::request{ input.tier: k }) > 2 };"#,
        ),
        (
            "c6_05_distinct_eq1",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) == 1 };"#,
        ),
        (
            "c6_06_distinct_eq2",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) == 2 };"#,
        ),
        (
            "c6_07_distinct_short_5s",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 5s, SmallDom::Action::"Transfer"::request{ input.tier: k }) > 1 };"#,
        ),
        (
            "c6_08_distinct_alice",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) <= 1 };"#,
        ),
        (
            "c6_09_distinct_amount_guard",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 4 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) >= 2 };"#,
        ),
        (
            "c6_10_distinct_dual_rules",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.urgent }; permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) <= 1 };"#,
        ),
        (
            "c6_11_distinct_d2_only",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d2") when temporal { count_distinct_within(k, 20s, SmallDom::Action::"Transfer"::request{ input.tier: k }) >= 2 };"#,
        ),
        (
            "c6_12_distinct_response",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Approve"::response{ input.tier: k }) >= 1 };"#,
        ),
    ];
    for (idx, (id, pol)) in cat6_specs.iter().enumerate() {
        out.push(OraclePolicyCase {
            id: (*id).into(),
            category: "cat6_distinct_agg",
            policy: (*pol).into(),
            pinned: false,
            single_parent_types: Vec::new(),
            alphabet: if idx == 11 {
                "approve_revoke_tiered"
            } else {
                "transfer_distinct"
            },
            include_opt_tag: false,
        });
    }

    // Cat 7 (12 policies): Nested / Multi-Window Chains (`WindowChain`)
    let cat7_specs: [(&str, &str); 12] = [
        (
            "c7_01_winchain_5s_20s_disjoint_amt",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 2 } when temporal { formerly within 20s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount > 2 } when temporal { formerly within 5s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_02_winchain_subsumed_permit",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 5s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 20s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_03_winchain_contradiction",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 5s SmallDom::Action::"Approve"::response{} }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 20s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_04_winchain_donut_gap",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 20s SmallDom::Action::"Approve"::response{} }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 5s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_05_winchain_3levels",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 2 } when temporal { formerly within 20s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 4 } when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 5s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_06_winchain_neg_forbids",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount > 2 } when temporal { formerly within 20s SmallDom::Action::"Revoke"::request{} }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 5s SmallDom::Action::"Revoke"::request{} };"#,
        ),
        (
            "c7_07_winchain_alice_vs_bob",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 20s SmallDom::Action::"Approve"::response{} }; permit(principal == SmallDom::User::"bob", action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 5s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_08_winchain_prev_5s_20s",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 2 } when temporal { previous within 20s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 5s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_09_winchain_since_5s_20s",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.tier == "low" } when temporal { !SmallDom::Action::"Revoke"::request{} since within 20s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { !SmallDom::Action::"Revoke"::request{} since within 5s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_10_winchain_forbid_band",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 20s SmallDom::Action::"Approve"::response{} }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.urgent } when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_11_winchain_d1_d2",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d1") when temporal { formerly within 20s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d2") when temporal { formerly within 5s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c7_12_winchain_contradict_prev",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 5s SmallDom::Action::"Approve"::response{} }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { previous within 20s SmallDom::Action::"Approve"::response{} };"#,
        ),
    ];
    for (id, pol) in cat7_specs {
        out.push(OraclePolicyCase {
            id: id.into(),
            category: "cat7_window_chain",
            policy: pol.into(),
            pinned: false,
            single_parent_types: Vec::new(),
            alphabet: "approve_revoke",
            include_opt_tag: false,
        });
    }

    // Cat 8 (12 policies): Multi-Rule Overlapping Permits & Forbids (M1/M2 Minimality stress!)
    let cat8_specs: [(&str, &str); 12] = [
        (
            "c8_01_m1_m2_cav2020_overlap",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource); permit(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d1"); permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 4 };"#,
        ),
        (
            "c8_02_m2_redundant_subsumed",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 2 }; permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 4 };"#,
        ),
        (
            "c8_03_m2_two_half_cover_all",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.urgent }; permit(principal, action == SmallDom::Action::"Transfer", resource) when { !context.input.urgent };"#,
        ),
        (
            "c8_04_m2_temporal_plus_uncond",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 2 }; permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 2 } when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c8_05_m2_three_way_overlap_temp",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d1") when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} }; permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.urgent };"#,
        ),
        (
            "c8_06_m2_forbid_carveout",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal == SmallDom::User::"bob", action == SmallDom::Action::"Transfer", resource) when { context.input.amount > 4 }; forbid(principal == SmallDom::User::"bob", action == SmallDom::Action::"Transfer", resource) when { context.input.tier == "high" };"#,
        ),
        (
            "c8_07_m2_shadowed_forbid",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 2 }; forbid(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 4 };"#,
        ),
        (
            "c8_08_m2_temp_forbid_carveout",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal == SmallDom::User::"bob", action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Revoke"::request{} }; forbid(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d2") when { context.input.amount >= 6 };"#,
        ),
        (
            "c8_09_m2_disjoint_tier_permits",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.tier == "low" && context.input.amount <= 4 }; permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.tier == "high" } when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} };"#,
        ),
        (
            "c8_10_m2_interval_merge",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount < 4 }; permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 4 };"#,
        ),
        (
            "c8_11_m2_group_and_user_overlap",
            r#"permit(principal in SmallDom::Group::"eng", action == SmallDom::Action::"Transfer", resource) when temporal { formerly within 10s SmallDom::Action::"Approve"::response{} }; permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 2 };"#,
        ),
        (
            "c8_12_m2_four_rules_mixed",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 4 }; permit(principal, action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d1") when { context.input.tier == "low" }; permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) <= 1 }; forbid(principal == SmallDom::User::"bob", action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d2") when { context.input.urgent };"#,
        ),
    ];
    for (idx, (id, pol)) in cat8_specs.iter().enumerate() {
        let is_static = matches!(idx, 0 | 1 | 2 | 5 | 6 | 9);
        out.push(OraclePolicyCase {
            id: (*id).into(),
            category: "cat8_m1_m2_minimality",
            policy: (*pol).into(),
            pinned: false,
            single_parent_types: if idx == 10 {
                vec!["SmallDom::User".into()]
            } else {
                Vec::new()
            },
            alphabet: if is_static {
                "static_only"
            } else if idx == 11 {
                "transfer_agg"
            } else {
                "approve_revoke"
            },
            include_opt_tag: false,
        });
    }

    // Cat 9 (12 policies): Static & Mixed Over-Approximation / Slack Attribution (RQ7)
    // T03-05: c9_12 replaced with a distinct count-contradiction policy (0 duplicates across all 108!).
    let cat9_specs: [(&str, &str, &str, bool); 12] = [
        (
            "c9_01_static_exact_scalar",
            r#"permit(principal == SmallDom::User::"alice", action == SmallDom::Action::"Transfer", resource == SmallDom::Doc::"d1") when { context.input.tier == "low" };"#,
            "static_only",
            false,
        ),
        (
            "c9_02_static_exact_interval",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount >= 2 && context.input.amount <= 4 };"#,
            "static_only",
            false,
        ),
        (
            "c9_03_static_ite_branch",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { if context.input.urgent then context.input.amount <= 6 else context.input.amount <= 2 };"#,
            "static_only",
            false,
        ),
        (
            "c9_04_static_opt_has_guard",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input has tag && context.input.tag == "ok" && context.input.amount <= 4 };"#,
            "static_only",
            true,
        ),
        (
            "c9_05_static_neg_forbid_bool",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.urgent };"#,
            "static_only",
            false,
        ),
        (
            "c9_06_static_disj_slack",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { (principal == SmallDom::User::"alice" && context.input.tier == "low") || (principal == SmallDom::User::"bob" && context.input.tier == "high") };"#,
            "static_only",
            false,
        ),
        (
            "c9_07_mixed_temp_proj_slack_formerly",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 4 } when temporal { formerly within 5s SmallDom::Action::"Approve"::response{ output.ok: true } };"#,
            "approve_revoke",
            false,
        ),
        (
            "c9_08_mixed_temp_proj_slack_since",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.tier == "high" } when temporal { !SmallDom::Action::"Revoke"::request{} since within 10s SmallDom::Action::"Approve"::response{} };"#,
            "approve_revoke",
            false,
        ),
        (
            "c9_09_mixed_temp_proj_slack_count",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when { context.input.amount <= 4 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) > 1 };"#,
            "transfer_agg",
            false,
        ),
        (
            "c9_10_mixed_temp_proj_slack_sum",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { sum_within(a, 10s, SmallDom::Action::"Transfer"::request{ input.amount: a }) >= 5 };"#,
            "transfer_agg",
            false,
        ),
        (
            "c9_11_mixed_temp_proj_slack_distinct",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource); forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_distinct_within(k, 10s, SmallDom::Action::"Transfer"::request{ input.tier: k }) >= 2 };"#,
            "transfer_distinct",
            false,
        ),
        (
            "c9_12_mixed_contradict_count_zero_slack",
            r#"permit(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) > 2 }; forbid(principal, action == SmallDom::Action::"Transfer", resource) when temporal { count_within(10s, SmallDom::Action::"Transfer"::request{}) >= 2 };"#,
            "transfer_agg",
            false,
        ),
    ];
    for (id, pol, alph, opt_tag) in cat9_specs {
        out.push(OraclePolicyCase {
            id: id.into(),
            category: "cat9_slack_attribution",
            policy: pol.into(),
            pinned: false,
            single_parent_types: Vec::new(),
            alphabet: alph,
            include_opt_tag: opt_tag,
        });
    }

    assert_eq!(
        out.len(),
        108,
        "expected exactly 108 small-domain oracle policies"
    );
    let unique: BTreeSet<String> = out
        .iter()
        .map(|c| canonicalize_policy_ws(&c.policy))
        .collect();
    assert_eq!(
        unique.len(),
        out.len(),
        "T03-05: all 108 Baseline 3 finite-domain policies must be 100% distinct"
    );
    out
}

#[derive(Debug, Clone)]
struct ConcreteReq {
    principal: &'static str, // "alice" | "bob"
    resource: &'static str,  // "d1" | "d2"
    amount: i64,
    tier: &'static str, // "low" | "high"
    urgent: bool,
    tag: Option<&'static str>,
}

impl ConcreteReq {
    fn to_dogwood_event(&self, ts: i64) -> Event {
        let mut inp = BTreeMap::new();
        inp.insert("amount".into(), Value::Int(self.amount));
        inp.insert("tier".into(), Value::String(self.tier.into()));
        inp.insert("urgent".into(), Value::Bool(self.urgent));
        if let Some(t) = self.tag {
            inp.insert("tag".into(), Value::String(t.into()));
        }
        let inp_val = Value::Object(inp);
        let group = if self.principal == "alice" {
            "eng"
        } else {
            "ops"
        };
        let folder = if self.resource == "d1" { "pub" } else { "sec" };
        let p_uid = format!("SmallDom::User::\"{}\"", self.principal);
        let g_uid = format!("SmallDom::Group::\"{group}\"");
        let r_uid = format!("SmallDom::Doc::\"{}\"", self.resource);
        let f_uid = format!("SmallDom::Folder::\"{folder}\"");
        Event::builder_for(&["SmallDom", "Action"], "Transfer", "request")
            .timestamp(ts)
            .principal_for("SmallDom::User", self.principal)
            .resource_for("SmallDom::Doc", self.resource)
            .entity_parents(&p_uid, [g_uid.as_str()])
            .entity_parents(&g_uid, std::iter::empty::<&str>())
            .entity_parents(&r_uid, [f_uid.as_str()])
            .entity_parents(&f_uid, std::iter::empty::<&str>())
            .request_context_field("input", inp_val.clone())
            .logged_field("input", inp_val)
            .logged_field(
                "callerPrincipal",
                Value::Entity {
                    ty: "SmallDom::User".into(),
                    id: self.principal.into(),
                },
            )
            .logged_field(
                "callerResource",
                Value::Entity {
                    ty: "SmallDom::Doc".into(),
                    id: self.resource.into(),
                },
            )
            .logged_field("requestId", Value::String("req0".into()))
            .logged_field("sessionId", Value::String("sess0".into()))
            .build()
    }

    fn to_cedar_request(&self, schema: &CedarSchema) -> CedarRequest {
        let p_uid =
            EntityUid::from_str(&format!("SmallDom::User::\"{}\"", self.principal)).unwrap();
        let a_uid = EntityUid::from_str("SmallDom::Action::\"Transfer\"").unwrap();
        let r_uid = EntityUid::from_str(&format!("SmallDom::Doc::\"{}\"", self.resource)).unwrap();
        let mut inp = serde_json::Map::new();
        inp.insert("amount".into(), json!(self.amount));
        inp.insert("tier".into(), json!(self.tier));
        inp.insert("urgent".into(), json!(self.urgent));
        if let Some(t) = self.tag {
            inp.insert("tag".into(), json!(t));
        }
        let ctx_val = json!({ "input": inp });
        let ctx = CedarContext::from_json_value(ctx_val, Some((schema, &a_uid))).unwrap();
        CedarRequest::new(p_uid, a_uid, r_uid, ctx, Some(schema)).unwrap()
    }
}

fn oracle_cedar_entities(schema: &CedarSchema) -> CedarEntities {
    let val = json!([
        { "uid": { "type": "SmallDom::Group", "id": "eng" }, "attrs": {}, "parents": [] },
        { "uid": { "type": "SmallDom::Group", "id": "ops" }, "attrs": {}, "parents": [] },
        { "uid": { "type": "SmallDom::User", "id": "alice" }, "attrs": {}, "parents": [{ "type": "SmallDom::Group", "id": "eng" }] },
        { "uid": { "type": "SmallDom::User", "id": "bob" }, "attrs": {}, "parents": [{ "type": "SmallDom::Group", "id": "ops" }] },
        { "uid": { "type": "SmallDom::Folder", "id": "pub" }, "attrs": {}, "parents": [] },
        { "uid": { "type": "SmallDom::Folder", "id": "sec" }, "attrs": {}, "parents": [] },
        { "uid": { "type": "SmallDom::Doc", "id": "d1" }, "attrs": {}, "parents": [{ "type": "SmallDom::Folder", "id": "pub" }] },
        { "uid": { "type": "SmallDom::Doc", "id": "d2" }, "attrs": {}, "parents": [{ "type": "SmallDom::Folder", "id": "sec" }] }
    ]);
    CedarEntities::from_json_value(val, Some(schema)).unwrap()
}

/// Uniform exhaustive request Cartesian product over the declared finite request domain.
fn enumerate_requests_full(include_opt_tag: bool) -> (Vec<ConcreteReq>, usize) {
    let amounts: &[i64] = &[1, 3, 6];
    let tiers: &[&'static str] = &["low", "high"];
    let urgents: &[bool] = &[false, true];
    let tags: &[Option<&'static str>] = if include_opt_tag {
        &[None, Some("ok"), Some("other")]
    } else {
        &[None]
    };
    let expected = 2 * 2 * amounts.len() * tiers.len() * urgents.len() * tags.len();
    let mut reqs = Vec::with_capacity(expected);
    for &p in &["alice", "bob"] {
        for &r in &["d1", "d2"] {
            for &amt in amounts {
                for &tier in tiers {
                    for &urgent in urgents {
                        for &tag in tags {
                            reqs.push(ConcreteReq {
                                principal: p,
                                resource: r,
                                amount: amt,
                                tier,
                                urgent,
                                tag,
                            });
                        }
                    }
                }
            }
        }
    }
    assert_eq!(reqs.len(), expected);
    (reqs, expected)
}

#[derive(Debug, Clone)]
struct ConcreteHistEntry {
    ts: i64,
    action: &'static str,
    kind: &'static str,
    principal: &'static str,
    amount: Option<i64>,
    tier: Option<&'static str>,
    ok: Option<bool>,
    event: Event,
}

fn make_hist_entry(
    action: &'static str,
    kind: &'static str,
    ts: i64,
    principal: &'static str,
    amount: Option<i64>,
    tier: Option<&'static str>,
    ok: Option<bool>,
    input: BTreeMap<String, Value>,
    output: Option<BTreeMap<String, Value>>,
) -> ConcreteHistEntry {
    let inp_val = Value::Object(input);
    let group = if principal == "alice" { "eng" } else { "ops" };
    let p_uid = format!("SmallDom::User::\"{principal}\"");
    let g_uid = format!("SmallDom::Group::\"{group}\"");
    let r_uid = "SmallDom::Doc::\"d1\"";
    let f_uid = "SmallDom::Folder::\"pub\"";
    let mut b = Event::builder_for(&["SmallDom", "Action"], action, kind)
        .timestamp(ts)
        .principal_for("SmallDom::User", principal)
        .resource_for("SmallDom::Doc", "d1")
        .entity_parents(&p_uid, [g_uid.as_str()])
        .entity_parents(&g_uid, std::iter::empty::<&str>())
        .entity_parents(r_uid, [f_uid])
        .entity_parents(f_uid, std::iter::empty::<&str>())
        .logged_field("input", inp_val.clone())
        .logged_field(
            "callerPrincipal",
            Value::Entity {
                ty: "SmallDom::User".into(),
                id: principal.into(),
            },
        )
        .logged_field(
            "callerResource",
            Value::Entity {
                ty: "SmallDom::Doc".into(),
                id: "d1".into(),
            },
        )
        .logged_field("requestId", Value::String("hist_req".into()))
        .logged_field("sessionId", Value::String("sess0".into()));
    if kind == "request" {
        b = b.request_context_field("input", inp_val);
    }
    if let Some(out_map) = output {
        b = b.logged_field("output", Value::Object(out_map));
    }
    ConcreteHistEntry {
        ts,
        action,
        kind,
        principal,
        amount,
        tier,
        ok,
        event: b.build(),
    }
}

/// Independent combinatorial count of all nondecreasing-timestamp sequences of length `0..=max_len`
/// drawn from `tokens` (for uniform timestamps `m=1`, equals `sum_{l=0..=max_len} |E|^l`).
fn exact_nondecreasing_history_count(tokens: &[ConcreteHistEntry], max_len: usize) -> usize {
    if max_len == 0 {
        return 1;
    }
    let mut ts_counts: BTreeMap<i64, usize> = BTreeMap::new();
    for tok in tokens {
        *ts_counts.entry(tok.ts).or_insert(0) += 1;
    }
    let counts: Vec<usize> = ts_counts.into_values().collect();
    // DP[len][group_idx] = number of nondecreasing sequences of length `len` ending in timestamp group `group_idx`
    let m = counts.len();
    let mut total = 1usize; // length 0
    let mut prev = counts.clone(); // length 1
    if max_len >= 1 {
        total += prev.iter().sum::<usize>();
    }
    for _len in 2..=max_len {
        let mut next = vec![0usize; m];
        let mut prefix_sum = 0usize;
        for g in 0..m {
            prefix_sum += prev[g];
            next[g] = prefix_sum * counts[g];
        }
        total += next.iter().sum::<usize>();
        prev = next;
    }
    total
}

/// T03-05: 100%-EXHAUSTIVE enumeration of ALL nondecreasing-timestamp histories of length `0..=max_len`
/// over the declared finite token alphabet (ZERO sampling, ZERO skipped indices, strictly verified
/// against `exact_nondecreasing_history_count`!).
fn enumerate_histories_exhaustive(
    alphabet: &str,
) -> (Vec<Vec<ConcreteHistEntry>>, usize, usize, usize) {
    if alphabet == "static_only" {
        return (vec![Vec::new()], 0, 0, 1);
    }
    let mut tokens: Vec<ConcreteHistEntry> = Vec::new();
    let max_len: usize;
    match alphabet {
        "approve_revoke" => {
            max_len = 3;
            for &ts in &[0i64, 12, 22] {
                let mut i_ap = BTreeMap::new();
                i_ap.insert("tier".into(), Value::String("low".into()));
                i_ap.insert("code".into(), Value::Int(1));
                let mut o_ok = BTreeMap::new();
                o_ok.insert("ok".into(), Value::Bool(true));
                tokens.push(make_hist_entry(
                    "Approve",
                    "response",
                    ts,
                    "alice",
                    None,
                    Some("low"),
                    Some(true),
                    i_ap,
                    Some(o_ok),
                ));

                let mut i_rev = BTreeMap::new();
                i_rev.insert("tier".into(), Value::String("low".into()));
                tokens.push(make_hist_entry(
                    "Revoke",
                    "request",
                    ts,
                    "alice",
                    None,
                    Some("low"),
                    None,
                    i_rev,
                    None,
                ));
            }
        }
        "approve_revoke_tiered" => {
            max_len = 3;
            for &ts in &[12i64, 22] {
                let mut i_lo = BTreeMap::new();
                i_lo.insert("tier".into(), Value::String("low".into()));
                i_lo.insert("code".into(), Value::Int(1));
                let mut o_ok = BTreeMap::new();
                o_ok.insert("ok".into(), Value::Bool(true));
                tokens.push(make_hist_entry(
                    "Approve",
                    "response",
                    ts,
                    "alice",
                    None,
                    Some("low"),
                    Some(true),
                    i_lo,
                    Some(o_ok.clone()),
                ));

                let mut i_hi = BTreeMap::new();
                i_hi.insert("tier".into(), Value::String("high".into()));
                i_hi.insert("code".into(), Value::Int(2));
                tokens.push(make_hist_entry(
                    "Approve",
                    "response",
                    ts,
                    "bob",
                    None,
                    Some("high"),
                    Some(true),
                    i_hi,
                    Some(o_ok),
                ));

                let mut i_rev = BTreeMap::new();
                i_rev.insert("tier".into(), Value::String("low".into()));
                tokens.push(make_hist_entry(
                    "Revoke",
                    "request",
                    ts,
                    "alice",
                    None,
                    Some("low"),
                    None,
                    i_rev,
                    None,
                ));
            }
        }
        "approve_revoke_pinned" => {
            max_len = 3;
            for &ts in &[12i64, 22] {
                for &pr in &["alice", "bob"] {
                    let mut i_ap = BTreeMap::new();
                    i_ap.insert("tier".into(), Value::String("low".into()));
                    i_ap.insert("code".into(), Value::Int(1));
                    let mut o_ok = BTreeMap::new();
                    o_ok.insert("ok".into(), Value::Bool(true));
                    tokens.push(make_hist_entry(
                        "Approve",
                        "response",
                        ts,
                        pr,
                        None,
                        Some("low"),
                        Some(true),
                        i_ap,
                        Some(o_ok),
                    ));
                }
            }
        }
        "login_logout" => {
            max_len = 3;
            for &ts in &[0i64, 12, 22] {
                let mut i_lo = BTreeMap::new();
                i_lo.insert("tier".into(), Value::String("low".into()));
                let mut o_ok = BTreeMap::new();
                o_ok.insert("ok".into(), Value::Bool(true));
                tokens.push(make_hist_entry(
                    "Login",
                    "response",
                    ts,
                    "alice",
                    None,
                    Some("low"),
                    Some(true),
                    i_lo,
                    Some(o_ok),
                ));

                let mut i_out = BTreeMap::new();
                i_out.insert("tier".into(), Value::String("low".into()));
                tokens.push(make_hist_entry(
                    "Logout",
                    "request",
                    ts,
                    "alice",
                    None,
                    Some("low"),
                    None,
                    i_out,
                    None,
                ));
            }
        }
        "mixed_seq" => {
            max_len = 2;
            for &ts in &[12i64, 22] {
                let mut i_ap = BTreeMap::new();
                i_ap.insert("tier".into(), Value::String("high".into()));
                i_ap.insert("code".into(), Value::Int(1));
                let mut o_ok = BTreeMap::new();
                o_ok.insert("ok".into(), Value::Bool(true));
                tokens.push(make_hist_entry(
                    "Approve",
                    "response",
                    ts,
                    "alice",
                    None,
                    Some("high"),
                    Some(true),
                    i_ap,
                    Some(o_ok.clone()),
                ));

                let mut i_li = BTreeMap::new();
                i_li.insert("tier".into(), Value::String("high".into()));
                tokens.push(make_hist_entry(
                    "Login",
                    "response",
                    ts,
                    "alice",
                    None,
                    Some("high"),
                    Some(true),
                    i_li,
                    Some(o_ok),
                ));

                let mut i_lo = BTreeMap::new();
                i_lo.insert("tier".into(), Value::String("high".into()));
                tokens.push(make_hist_entry(
                    "Logout",
                    "request",
                    ts,
                    "alice",
                    None,
                    Some("high"),
                    None,
                    i_lo,
                    None,
                ));

                let mut i_tr = BTreeMap::new();
                i_tr.insert("amount".into(), Value::Int(2));
                i_tr.insert("tier".into(), Value::String("low".into()));
                i_tr.insert("urgent".into(), Value::Bool(false));
                let mut o_tr = BTreeMap::new();
                o_tr.insert("amount".into(), Value::Int(2));
                o_tr.insert("ok".into(), Value::Bool(true));
                tokens.push(make_hist_entry(
                    "Transfer",
                    "response",
                    ts,
                    "alice",
                    Some(2),
                    Some("low"),
                    Some(true),
                    i_tr,
                    Some(o_tr),
                ));
            }
        }
        "transfer_agg" => {
            max_len = 3;
            for &ts in &[12i64, 22] {
                let mut i2 = BTreeMap::new();
                i2.insert("amount".into(), Value::Int(2));
                i2.insert("tier".into(), Value::String("low".into()));
                i2.insert("urgent".into(), Value::Bool(false));
                tokens.push(make_hist_entry(
                    "Transfer",
                    "request",
                    ts,
                    "alice",
                    Some(2),
                    Some("low"),
                    None,
                    i2.clone(),
                    None,
                ));

                let mut o2 = BTreeMap::new();
                o2.insert("amount".into(), Value::Int(2));
                o2.insert("ok".into(), Value::Bool(true));
                tokens.push(make_hist_entry(
                    "Transfer",
                    "response",
                    ts,
                    "alice",
                    Some(2),
                    Some("low"),
                    Some(true),
                    i2,
                    Some(o2),
                ));

                let mut i4 = BTreeMap::new();
                i4.insert("amount".into(), Value::Int(4));
                i4.insert("tier".into(), Value::String("high".into()));
                i4.insert("urgent".into(), Value::Bool(false));
                tokens.push(make_hist_entry(
                    "Transfer",
                    "request",
                    ts,
                    "alice",
                    Some(4),
                    Some("high"),
                    None,
                    i4,
                    None,
                ));
            }
        }
        "transfer_distinct" => {
            max_len = 3;
            for &ts in &[12i64, 22] {
                for &tier in &["low", "high", "vip"] {
                    let mut inp = BTreeMap::new();
                    inp.insert("amount".into(), Value::Int(2));
                    inp.insert("tier".into(), Value::String(tier.into()));
                    inp.insert("urgent".into(), Value::Bool(false));
                    tokens.push(make_hist_entry(
                        "Transfer",
                        "request",
                        ts,
                        "alice",
                        Some(2),
                        Some(tier),
                        None,
                        inp,
                        None,
                    ));
                }
            }
        }
        other => panic!("unknown oracle alphabet {other}"),
    }

    let expected_h = exact_nondecreasing_history_count(&tokens, max_len);
    let mut histories: Vec<Vec<ConcreteHistEntry>> = Vec::with_capacity(expected_h);
    fn dfs(
        tokens: &[ConcreteHistEntry],
        max_len: usize,
        last_ts: i64,
        cur: &mut Vec<ConcreteHistEntry>,
        out: &mut Vec<Vec<ConcreteHistEntry>>,
    ) {
        out.push(cur.clone());
        if cur.len() == max_len {
            return;
        }
        for tok in tokens {
            if tok.ts < last_ts {
                continue;
            }
            cur.push(tok.clone());
            dfs(tokens, max_len, tok.ts, cur, out);
            cur.pop();
        }
    }
    let mut buf = Vec::with_capacity(max_len);
    dfs(&tokens, max_len, i64::MIN, &mut buf, &mut histories);
    assert_eq!(
        histories.len(),
        expected_h,
        "T03-05: enumerated histories ({}) != exact combinatorial count ({expected_h}) for alphabet {alphabet}",
        histories.len()
    );
    (histories, tokens.len(), max_len, expected_h)
}

/// T03-06: Strict native Dogwood evaluation with ZERO swallowed errors.
/// Every history event MUST conform (`Ok(...)`) and every current decision event MUST return
/// `Ok(Some(resp))` with zero Cedar runtime errors.
fn eval_native_dogwood_strict(
    bundle: &CompiledDogwoodBundle,
    leaves: &[dogwood_language::TemporalField],
    sigs: &[dogwood_language::EventSignature],
    req: &ConcreteReq,
    hist: &[ConcreteHistEntry],
    current_ts: i64,
    mode: DecisionMode,
) -> (bool, BTreeMap<String, bool>) {
    let lowered = bundle.lowered();
    let mut auth = DogwoodAuthorizer::new(lowered.clone());
    let mut engine = InMemoryTemporalEngine::new();
    engine
        .prepare(leaves, lowered.cedar_schema(), sigs)
        .expect("prepare InMemoryTemporalEngine");

    for (step, entry) in hist.iter().enumerate() {
        auth.submit(&entry.event).unwrap_or_else(|rej| {
            panic!(
                "T03-06: history event at step {step} ({}::{}) rejected: {rej:?}",
                entry.action, entry.kind
            )
        });
        engine.observe(&entry.event);
    }
    let cur = req.to_dogwood_event(current_ts);
    engine.observe(&cur);
    let leaf_vals = engine.evaluate().expect("InMemoryTemporalEngine::evaluate");
    let resp = auth
        .submit(&cur)
        .unwrap_or_else(|rej| panic!("T03-06: current decision event rejected: {rej:?}"))
        .expect("T03-06: decision event must yield Authorization Response");
    let errs: Vec<String> = resp
        .diagnostics()
        .errors()
        .map(ToString::to_string)
        .collect();
    assert!(
        errs.is_empty(),
        "T03-06: unexpected Cedar runtime errors in finite domain: {errs:?}"
    );
    let allowed = apply_decision_mode(&resp, mode).0 == DecisionKind::Allow;
    (allowed, leaf_vals)
}

fn compile_cube_static_policy(env_action: &str, cube: &SummaryCube) -> CedarPolicySet {
    let conds: Vec<String> = cube
        .static_cedar_exprs
        .iter()
        .filter(|(k, v)| k.as_str() != "action" && v.trim() != TOP_LABEL)
        .map(|(_, v)| format!("({v})"))
        .collect();
    let src = if conds.is_empty() {
        format!("permit(principal, action == {env_action}, resource);")
    } else {
        format!(
            "permit(principal, action == {env_action}, resource) when {{ {} }};",
            conds.join(" && ")
        )
    };
    CedarPolicySet::from_str(&src)
        .unwrap_or_else(|e| panic!("invalid static cube cedar policy: {e}\n{src}"))
}

fn eval_cedar_pset(pset: &CedarPolicySet, req: &CedarRequest, entities: &CedarEntities) -> bool {
    CedarAuthorizer::new()
        .is_authorized(req, pset, entities)
        .decision()
        == CedarDecision::Allow
}

fn eval_int_cmp_oracle(lhs: i128, op: CmpOp, rhs: i128) -> bool {
    match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::NotEq => lhs != rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    }
}

fn flip_cmp_oracle(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
        other => other,
    }
}

fn negate_cmp_oracle(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::NotEq,
        CmpOp::NotEq => CmpOp::Eq,
        CmpOp::Lt => CmpOp::Ge,
        CmpOp::Le => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Le,
        CmpOp::Ge => CmpOp::Lt,
    }
}

fn strip_nots_oracle(mut cond: &Condition) -> (&Condition, bool) {
    let mut neg = false;
    while let ConditionKind::Not { inner } = &cond.kind {
        cond = inner.as_ref();
        neg = !neg;
    }
    (cond, neg)
}

fn extract_agg_cmp_oracle(cond: &Condition) -> Option<(&AggExpr, CmpOp, i64)> {
    match &cond.kind {
        ConditionKind::Comparison { op, left, right } => match (left, right) {
            (TemporalTerm::Agg(a), TemporalTerm::Integer(n)) => Some((a, *op, *n)),
            (TemporalTerm::Integer(n), TemporalTerm::Agg(a)) => Some((a, flip_cmp_oracle(*op), *n)),
            _ => None,
        },
        ConditionKind::Exists { var, body } => {
            let ConditionKind::And { left, right } = &body.kind else {
                return None;
            };
            let vname = var.name();
            fn extract_eq<'a>(c: &'a Condition, vname: &str) -> Option<&'a AggExpr> {
                if let ConditionKind::Comparison {
                    op: CmpOp::Eq,
                    left,
                    right,
                } = &c.kind
                {
                    match (left, right) {
                        (TemporalTerm::Agg(a), TemporalTerm::Var(v)) if v == vname => Some(a),
                        (TemporalTerm::Var(v), TemporalTerm::Agg(a)) if v == vname => Some(a),
                        _ => None,
                    }
                } else {
                    None
                }
            }
            let extract_cmp = |c: &Condition| -> Option<(CmpOp, i64)> {
                if let ConditionKind::Comparison { op, left, right } = &c.kind {
                    match (left, right) {
                        (TemporalTerm::Var(v), TemporalTerm::Integer(n)) if v == vname => {
                            Some((*op, *n))
                        }
                        (TemporalTerm::Integer(n), TemporalTerm::Var(v)) if v == vname => {
                            Some((flip_cmp_oracle(*op), *n))
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            };
            if let (Some(a), Some((op, lit))) = (extract_eq(left, vname), extract_cmp(right)) {
                Some((a, op, lit))
            } else if let (Some(a), Some((op, lit))) = (extract_eq(right, vname), extract_cmp(left))
            {
                Some((a, op, lit))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_window_secs_oracle(cond: &Condition) -> Option<u64> {
    let w = match &cond.kind {
        ConditionKind::Formerly { within, .. }
        | ConditionKind::Previous { within, .. }
        | ConditionKind::Since { within, .. } => within,
        _ => return None,
    };
    let WithinSpec::Concrete(iv) = w else {
        return None;
    };
    let secs = iv.checked_seconds()?;
    u64::try_from(secs).ok()
}

/// T03-06: Exact mathematical interval membership test for `IntegerIntervalTree` labels.
/// Panics on ANY syntax not matching `< h`, `>= l`, `== v`, `[l, h)`, or `A || B`.
fn eval_exact_interval_membership(label: &str, value: i128) -> bool {
    let parts: Vec<&str> = label.split("||").map(str::trim).collect();
    assert!(!parts.is_empty(), "T03-06: empty interval label `{label}`");
    for p in parts {
        if let Some(rest) = p.strip_prefix("< ") {
            let h = rest
                .trim()
                .parse::<i128>()
                .unwrap_or_else(|_| panic!("T03-06: bad `< h` interval label `{label}`"));
            if value < h {
                return true;
            }
        } else if let Some(rest) = p.strip_prefix(">= ") {
            let l = rest
                .trim()
                .parse::<i128>()
                .unwrap_or_else(|_| panic!("T03-06: bad `>= l` interval label `{label}`"));
            if value >= l {
                return true;
            }
        } else if let Some(rest) = p.strip_prefix("== ") {
            let v = rest
                .trim()
                .parse::<i128>()
                .unwrap_or_else(|_| panic!("T03-06: bad `== v` interval label `{label}`"));
            if value == v {
                return true;
            }
        } else if p.starts_with('[') && p.ends_with(')') {
            let inner = &p[1..p.len() - 1];
            let (ls, hs) = inner
                .split_once(',')
                .unwrap_or_else(|| panic!("T03-06: bad `[l, h)` interval label `{label}`"));
            let l = ls
                .trim()
                .parse::<i128>()
                .unwrap_or_else(|_| panic!("T03-06: bad lower bound in `{label}`"));
            let h = hs
                .trim()
                .parse::<i128>()
                .unwrap_or_else(|_| panic!("T03-06: bad upper bound in `{label}`"));
            if value >= l && value < h {
                return true;
            }
        } else {
            panic!("T03-06: unrecognized interval clause `{p}` in label `{label}`");
        }
    }
    false
}

/// T03-06: Independent exact integer evaluator for Dogwood `AggExpr` (`Count` / `Sum` / `count_distinct`)
/// directly on the concrete trace `(hist, req, current_ts)`. Cross-checked against `InMemoryTemporalEngine`
/// on every single `(req, hist)` pair!
fn eval_exact_agg_value(
    agg: &AggExpr,
    hist: &[ConcreteHistEntry],
    req: &ConcreteReq,
    current_ts: i64,
    pinned: bool,
) -> i128 {
    let (body, for_vars, sum_var_opt) = match &agg.kind {
        AggExprKind::Count { for_vars, body } => (body.as_ref(), for_vars.as_slice(), None),
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => (body.as_ref(), for_vars.as_slice(), Some(bound_var.name())),
        AggExprKind::Call(_) => panic!("T03-06: unexpanded AggExpr::Call in lowered leaf"),
    };

    // Unwrap `formerly within W inner`
    let ConditionKind::Formerly {
        within,
        body: fbody,
    } = &body.kind
    else {
        panic!("T03-06: unsupported aggregate body outside formerly: {body:?}");
    };
    let WithinSpec::Concrete(iv) = within else {
        panic!("T03-06: non-concrete window in lowered aggregate");
    };
    let w_secs = iv.checked_seconds().expect("positive window");

    // Extract conjuncts inside `formerly within W (...)`: predicate, optional `tp(t)`, optional `var > 0`
    fn flatten_and<'a>(c: &'a Condition, out: &mut Vec<&'a Condition>) {
        if let ConditionKind::And { left, right } = &c.kind {
            flatten_and(left, out);
            flatten_and(right, out);
        } else {
            out.push(c);
        }
    }
    let mut conjuncts = Vec::new();
    flatten_and(fbody.as_ref(), &mut conjuncts);

    let mut pred_opt: Option<&TemporalPredicate> = None;
    let mut tp_var: Option<&str> = None;
    let mut cmp_filters: Vec<(&str, CmpOp, i64)> = Vec::new();
    for cj in conjuncts {
        match &cj.kind {
            ConditionKind::Predicate(p) => {
                assert!(
                    pred_opt.is_none(),
                    "T03-06: multiple predicates in agg body"
                );
                pred_opt = Some(p);
            }
            ConditionKind::Tp { var } => {
                tp_var = Some(var.name());
            }
            ConditionKind::Comparison { op, left, right } => match (left, right) {
                (TemporalTerm::Var(v), TemporalTerm::Integer(n)) => {
                    cmp_filters.push((v.as_str(), *op, *n));
                }
                (TemporalTerm::Integer(n), TemporalTerm::Var(v)) => {
                    cmp_filters.push((v.as_str(), flip_cmp_oracle(*op), *n));
                }
                _ => panic!("T03-06: unsupported comparison inside agg body: {cj:?}"),
            },
            other => panic!("T03-06: unsupported conjunct inside agg body: {other:?}"),
        }
    }
    let pred = pred_opt.expect("T03-06: missing predicate inside agg body");

    // Build full trace slice: hist[0..n] + synthetic entry for current Transfer::request
    let mut rows: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut sum_rows: BTreeSet<(i64, Vec<String>)> = BTreeSet::new();
    let total_len = hist.len() + 1;

    for tp_idx in 0..total_len {
        let (ts, act, kind, pr, amt_opt, tier_opt, ok_opt) = if tp_idx < hist.len() {
            let e = &hist[tp_idx];
            (e.ts, e.action, e.kind, e.principal, e.amount, e.tier, e.ok)
        } else {
            (
                current_ts,
                "Transfer",
                "request",
                req.principal,
                Some(req.amount),
                Some(req.tier),
                None,
            )
        };
        let age = current_ts.saturating_sub(ts);
        if age < 0 || age > w_secs {
            continue;
        }
        if pinned && pr != req.principal {
            continue;
        }
        if pred.action != act || pred.kind != kind {
            continue;
        }

        // Match named arguments and bind variables
        let mut bound_str: BTreeMap<String, String> = BTreeMap::new();
        let mut bound_int: BTreeMap<String, i64> = BTreeMap::new();
        let mut matched = true;
        for arg in &pred.args {
            match arg.name.as_str() {
                "callerPrincipal" => match &arg.value {
                    TemporalTerm::ScopeField(seg) if seg == &["principal"] => {
                        if pr != req.principal {
                            matched = false;
                            break;
                        }
                    }
                    TemporalTerm::Wildcard => {}
                    other => panic!("T03-06: unsupported callerPrincipal term {other:?}"),
                },
                "input.amount" | "output.amount" => {
                    let Some(a) = amt_opt else {
                        matched = false;
                        break;
                    };
                    match &arg.value {
                        TemporalTerm::Var(v) => {
                            bound_int.insert(v.clone(), a);
                            bound_str.insert(v.clone(), format!("I:{a}"));
                        }
                        TemporalTerm::Integer(lit) => {
                            if a != *lit {
                                matched = false;
                                break;
                            }
                        }
                        TemporalTerm::Wildcard => {}
                        other => panic!("T03-06: unsupported amount term {other:?}"),
                    }
                }
                "input.tier" => {
                    let Some(t) = tier_opt else {
                        matched = false;
                        break;
                    };
                    match &arg.value {
                        TemporalTerm::Var(v) => {
                            bound_str.insert(v.clone(), format!("S:{t}"));
                        }
                        TemporalTerm::String(lit) => {
                            if t != lit.as_str() {
                                matched = false;
                                break;
                            }
                        }
                        TemporalTerm::ContextField(seg) if seg == &["input", "tier"] => {
                            if t != req.tier {
                                matched = false;
                                break;
                            }
                        }
                        TemporalTerm::Wildcard => {}
                        other => panic!("T03-06: unsupported tier term {other:?}"),
                    }
                }
                "output.ok" => {
                    let Some(okv) = ok_opt else {
                        matched = false;
                        break;
                    };
                    match &arg.value {
                        TemporalTerm::Bool(lit) => {
                            if okv != *lit {
                                matched = false;
                                break;
                            }
                        }
                        TemporalTerm::Wildcard => {}
                        other => panic!("T03-06: unsupported output.ok term {other:?}"),
                    }
                }
                other => panic!("T03-06: unsupported predicate field `{other}` in agg evaluator"),
            }
        }
        if !matched {
            continue;
        }
        if let Some(tv) = tp_var {
            bound_str.insert(tv.to_string(), format!("TP:{tp_idx}"));
        }

        // Apply comparison filters (e.g. `a > 0`)
        let mut cmp_ok = true;
        for &(vname, op, lit) in &cmp_filters {
            let v = *bound_int
                .get(vname)
                .unwrap_or_else(|| panic!("T03-06: unbound int var `{vname}` in agg filter"));
            if !eval_int_cmp_oracle(i128::from(v), op, i128::from(lit)) {
                cmp_ok = false;
                break;
            }
        }
        if !cmp_ok {
            continue;
        }

        // Project onto `for_vars` and deduplicate
        let proj_key: Vec<String> = for_vars
            .iter()
            .map(|fv| {
                let vn = fv.name();
                bound_str
                    .get(vn)
                    .cloned()
                    .unwrap_or_else(|| panic!("T03-06: unbound for_var `{vn}`"))
            })
            .collect();
        if let Some(svar) = sum_var_opt {
            let sv = *bound_int
                .get(svar)
                .unwrap_or_else(|| panic!("T03-06: unbound sum var `{svar}`"));
            sum_rows.insert((sv, proj_key));
        } else {
            rows.insert(proj_key);
        }
    }

    if sum_var_opt.is_some() {
        sum_rows.iter().map(|(v, _)| i128::from(*v)).sum()
    } else {
        rows.len() as i128
    }
}

/// T03-06: Strict temporal coordinate truth evaluator for `SummaryCube::temporal_predicates`.
/// Computes exact aggregate values directly from `(hist, req)`, cross-checks every aggregate leaf
/// against `InMemoryTemporalEngine`, and PANICS on ANY unrecognized key, label, or unmatched leaf!
fn eval_cube_temporal_predicates_strict(
    bundle: &CompiledDogwoodBundle,
    cube: &SummaryCube,
    leaf_vals: &BTreeMap<String, bool>,
    hist: &[ConcreteHistEntry],
    req: &ConcreteReq,
    current_ts: i64,
    pinned: bool,
) -> bool {
    let leaves = bundle.executable_leaves();
    for (key, label) in &cube.temporal_predicates {
        let lbl = label.trim();
        if lbl == TOP_LABEL {
            continue;
        }
        let base_key = key.split('#').next().unwrap_or(key.as_str());
        let suffix = base_key
            .strip_prefix("temporal:")
            .unwrap_or_else(|| panic!("T03-06: temporal key missing `temporal:` prefix: `{key}`"));

        // Case 1: Direct leaf ShannonBranch (`temporal:<leaf_id>` -> "true" | "false")
        if let Some(&b) = leaf_vals.get(suffix) {
            let expected = match lbl {
                "true" => true,
                "false" => false,
                other => panic!("T03-06: invalid ShannonBranch label `{other}` for `{key}`"),
            };
            if b != expected {
                return false;
            }
            continue;
        }

        // Case 2: WindowChain / single-window ShannonBranch (`within Ws` | `!within Ws`)
        if let Some(w_str) = lbl
            .strip_prefix("!within ")
            .or_else(|| lbl.strip_prefix("within "))
        {
            let negated = lbl.starts_with('!');
            let target_w: u64 = w_str
                .strip_suffix('s')
                .and_then(|s| s.parse().ok())
                .unwrap_or_else(|| panic!("T03-06: invalid window label `{lbl}` for `{key}`"));
            let mut matched_any = false;
            for leaf in leaves {
                let (inner, leaf_neg) = strip_nots_oracle(&leaf.condition);
                let Some(w) = extract_window_secs_oracle(inner) else {
                    continue;
                };
                if w != target_w {
                    continue;
                }
                let kind_ok = (suffix.starts_with("formerly(")
                    && matches!(inner.kind, ConditionKind::Formerly { .. }))
                    || (suffix.starts_with("previous(")
                        && matches!(inner.kind, ConditionKind::Previous { .. }))
                    || (suffix.starts_with("since(")
                        && matches!(inner.kind, ConditionKind::Since { .. }));
                if !kind_ok {
                    continue;
                }
                let raw_val = *leaf_vals
                    .get(&leaf.id)
                    .unwrap_or_else(|| panic!("T03-06: missing leaf value for `{}`", leaf.id));
                matched_any = true;
                let pos_val = if leaf_neg { !raw_val } else { raw_val };
                let expected = !negated;
                if pos_val != expected {
                    return false;
                }
            }
            assert!(
                matched_any,
                "T03-06: window coordinate `{key} = {lbl}` matched 0 executable leaves!"
            );
            continue;
        }

        // Case 3: IntegerIntervalTree (`< h`, `>= l`, `== v`, `[l, h)`, `A || B`)
        let is_count = suffix.starts_with("count");
        let is_sum = suffix.starts_with("sum");
        assert!(
            is_count || is_sum,
            "T03-06: unrecognized temporal coordinate `{key} = {lbl}`"
        );
        let matching_agg_leaves: Vec<(&str, &AggExpr, CmpOp, i64)> = leaves
            .iter()
            .filter_map(|leaf| {
                let (inner, neg) = strip_nots_oracle(&leaf.condition);
                let (agg, mut op, lit) = extract_agg_cmp_oracle(inner)?;
                if neg {
                    op = negate_cmp_oracle(op);
                }
                let kind_ok = (is_count && matches!(agg.kind, AggExprKind::Count { .. }))
                    || (is_sum && matches!(agg.kind, AggExprKind::Sum { .. }));
                kind_ok.then_some((leaf.id.as_str(), agg, op, lit))
            })
            .collect();
        assert!(
            !matching_agg_leaves.is_empty(),
            "T03-06: interval coordinate `{key} = {lbl}` matched 0 aggregate leaves!"
        );
        // Compute exact aggregate integer from concrete history + cross-check EVERY matching leaf
        // against native Dogwood `InMemoryTemporalEngine`!
        let exact_val =
            eval_exact_agg_value(matching_agg_leaves[0].1, hist, req, current_ts, pinned);
        for &(lid, agg, op, lit) in &matching_agg_leaves {
            let v = eval_exact_agg_value(agg, hist, req, current_ts, pinned);
            assert_eq!(
                v, exact_val,
                "T03-06: aggregate leaves in same interval dimension produced divergent values"
            );
            let native_bool = *leaf_vals
                .get(lid)
                .unwrap_or_else(|| panic!("T03-06: missing leaf `{lid}` in leaf_vals"));
            assert_eq!(
                eval_int_cmp_oracle(v, op, i128::from(lit)),
                native_bool,
                "T03-06: exact agg evaluator ({v} {op:?} {lit}) disagreed with native Dogwood engine ({native_bool}) on leaf `{lid}`"
            );
        }
        if !eval_exact_interval_membership(lbl, exact_val) {
            return false;
        }
    }
    true
}

/// T03-07: Exact lattice-order structural refinement check using `DimensionTrace` ancestor graph!
/// Catches `within 5s <= within 20s`, `alice <= eng`, `[2, 4) <= TOP`, etc.
fn dim_label_refines_via_trace(dim: &DimensionTrace, child_lbl: &str, anc_lbl: &str) -> bool {
    let anc_t = anc_lbl.trim();
    let ch_t = child_lbl.trim();
    if anc_t == TOP_LABEL || ch_t == anc_t {
        return true;
    }
    let find_id = |lbl: &str| -> Option<usize> {
        dim.nodes
            .iter()
            .find(|n| n.short_label.trim() == lbl || n.label.trim() == lbl)
            .map(|n| n.id)
    };
    let (Some(mut cur), Some(target)) = (find_id(ch_t), find_id(anc_t)) else {
        return false;
    };
    for _ in 0..dim.nodes.len() {
        if cur == target {
            return true;
        }
        match dim.nodes.get(cur).and_then(|n| n.parent_id) {
            Some(p) => cur = p,
            None => return false,
        }
    }
    false
}

fn check_m1_structural_antichain_via_trace(cubes: &[SummaryCube], dims: &[DimensionTrace]) -> bool {
    let dim_by_key: BTreeMap<&str, &DimensionTrace> =
        dims.iter().map(|d| (d.key.as_str(), d)).collect();
    for (i, a) in cubes.iter().enumerate() {
        for (j, b) in cubes.iter().enumerate() {
            if i == j {
                continue;
            }
            let static_refines = b
                .static_predicates
                .iter()
                .filter(|(k, v)| k.as_str() != "action" && v.trim() != TOP_LABEL)
                .all(|(k, bv)| {
                    let av = a
                        .static_predicates
                        .get(k)
                        .map(String::as_str)
                        .unwrap_or(TOP_LABEL);
                    match dim_by_key.get(k.as_str()) {
                        Some(dim) => dim_label_refines_via_trace(dim, av, bv),
                        None => av.trim() == bv.trim(),
                    }
                });
            let temp_refines = b
                .temporal_predicates
                .iter()
                .filter(|(_, v)| v.trim() != TOP_LABEL)
                .all(|(k, bv)| {
                    let av = a
                        .temporal_predicates
                        .get(k)
                        .map(String::as_str)
                        .unwrap_or(TOP_LABEL);
                    match dim_by_key.get(k.as_str()) {
                        Some(dim) => dim_label_refines_via_trace(dim, av, bv),
                        None => av.trim() == bv.trim(),
                    }
                });
            if static_refines && temp_refines {
                return false;
            }
        }
    }
    true
}

#[derive(Debug, Clone)]
struct IndependentMinStats {
    m1_structural_ok: bool,
    m1_finite_subsumption_ok: bool,
    m2_finite_domain_irredundant: bool,
    m2_finite_target_irredundant: bool,
    cubes_missing_finite_domain_excl: usize,
    cubes_missing_finite_target_excl: usize,
}

/// T03-07: Completely independent M1 & M2 computation from exact finite-domain coverage bitsets `cov(c)`.
fn evaluate_independent_m1_m2(
    cubes: &[SummaryCube],
    dims: &[DimensionTrace],
    cube_covs: &[Vec<bool>],
    truth: &[bool],
) -> IndependentMinStats {
    let m1_structural_ok = check_m1_structural_antichain_via_trace(cubes, dims);
    let n_cubes = cubes.len();
    let n_pts = truth.len();
    assert_eq!(cube_covs.len(), n_cubes);

    let mut m1_finite_subsumption_ok = true;
    for i in 0..n_cubes {
        for j in 0..n_cubes {
            if i == j {
                continue;
            }
            // Does cov(i) ⊆ cov(j) on the finite universe?
            let subset = (0..n_pts).all(|p| !cube_covs[i][p] || cube_covs[j][p]);
            if subset {
                m1_finite_subsumption_ok = false;
            }
        }
    }

    let mut missing_dom = 0usize;
    let mut missing_tgt = 0usize;
    for i in 0..n_cubes {
        let mut has_dom_excl = false;
        let mut has_tgt_excl = false;
        for p in 0..n_pts {
            if !cube_covs[i][p] {
                continue;
            }
            let covered_by_other = (0..n_cubes).any(|j| j != i && cube_covs[j][p]);
            if !covered_by_other {
                has_dom_excl = true;
                if truth[p] {
                    has_tgt_excl = true;
                    break;
                }
            }
        }
        if !has_dom_excl {
            missing_dom += 1;
        }
        if !has_tgt_excl {
            missing_tgt += 1;
        }
    }

    IndependentMinStats {
        m1_structural_ok,
        m1_finite_subsumption_ok,
        m2_finite_domain_irredundant: missing_dom == 0,
        m2_finite_target_irredundant: missing_tgt == 0,
        cubes_missing_finite_domain_excl: missing_dom,
        cubes_missing_finite_target_excl: missing_tgt,
    }
}

fn split_entity_uid_str(uid_str: &str) -> Option<(String, String)> {
    let (ty, rest) = uid_str.rsplit_once("::\"")?;
    let id = rest.strip_suffix('"')?;
    Some((ty.to_string(), id.to_string()))
}

fn json_to_dogwood_value(v: &JsonValue, entity_hint: bool) -> Value {
    match v {
        JsonValue::Null => Value::Null,
        JsonValue::Bool(b) => Value::Bool(*b),
        JsonValue::Number(n) => {
            if let Some(i) = n.as_i64() {
                Value::Int(i)
            } else {
                Value::String(n.to_string())
            }
        }
        JsonValue::String(s) => {
            if entity_hint {
                if let Some((ty, id)) = split_entity_uid_str(s) {
                    return Value::Entity { ty, id };
                }
            }
            Value::String(s.clone())
        }
        JsonValue::Array(items) => Value::Array(
            items
                .iter()
                .map(|x| json_to_dogwood_value(x, false))
                .collect(),
        ),
        JsonValue::Object(map) => {
            let mut m = BTreeMap::new();
            for (k, val) in map {
                let is_ent = matches!(
                    k.as_str(),
                    "callerPrincipal" | "callerResource" | "eventPrincipal" | "eventResource"
                );
                m.insert(k.clone(), json_to_dogwood_value(val, is_ent));
            }
            Value::Object(m)
        }
    }
}

#[derive(Debug, Clone)]
struct OwnedTraceEvent {
    ts: i64,
    action: String,
    kind: String,
    principal_id: String,
    amount: Option<i64>,
    tier: Option<String>,
    ok: Option<bool>,
}

fn eval_exact_agg_value_owned(
    agg: &AggExpr,
    events: &[OwnedTraceEvent],
    cur_principal_id: &str,
    cur_tier: Option<&str>,
    current_ts: i64,
    pinned: bool,
) -> i128 {
    let (body, for_vars, sum_var_opt) = match &agg.kind {
        AggExprKind::Count { for_vars, body } => (body.as_ref(), for_vars.as_slice(), None),
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => (body.as_ref(), for_vars.as_slice(), Some(bound_var.name())),
        AggExprKind::Call(_) => panic!("unexpanded AggExpr::Call in lowered leaf"),
    };

    let ConditionKind::Formerly {
        within,
        body: fbody,
    } = &body.kind
    else {
        panic!("unsupported aggregate body outside formerly: {body:?}");
    };
    let WithinSpec::Concrete(iv) = within else {
        panic!("non-concrete window in lowered aggregate");
    };
    let w_secs = iv.checked_seconds().expect("positive window");

    fn flatten_and<'a>(c: &'a Condition, out: &mut Vec<&'a Condition>) {
        if let ConditionKind::And { left, right } = &c.kind {
            flatten_and(left, out);
            flatten_and(right, out);
        } else {
            out.push(c);
        }
    }
    let mut conjuncts = Vec::new();
    flatten_and(fbody.as_ref(), &mut conjuncts);

    let mut pred_opt: Option<&TemporalPredicate> = None;
    let mut tp_var: Option<&str> = None;
    let mut cmp_filters: Vec<(&str, CmpOp, i64)> = Vec::new();
    for cj in conjuncts {
        match &cj.kind {
            ConditionKind::Predicate(p) => {
                assert!(pred_opt.is_none(), "multiple predicates in agg body");
                pred_opt = Some(p);
            }
            ConditionKind::Tp { var } => {
                tp_var = Some(var.name());
            }
            ConditionKind::Comparison { op, left, right } => match (left, right) {
                (TemporalTerm::Var(v), TemporalTerm::Integer(n)) => {
                    cmp_filters.push((v.as_str(), *op, *n));
                }
                (TemporalTerm::Integer(n), TemporalTerm::Var(v)) => {
                    cmp_filters.push((v.as_str(), flip_cmp_oracle(*op), *n));
                }
                _ => panic!("unsupported comparison inside agg body: {cj:?}"),
            },
            other => panic!("unsupported conjunct inside agg body: {other:?}"),
        }
    }
    let pred = pred_opt.expect("missing predicate inside agg body");

    let mut rows: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut sum_rows: BTreeSet<(i64, Vec<String>)> = BTreeSet::new();

    for (tp_idx, ev) in events.iter().enumerate() {
        let age = current_ts.saturating_sub(ev.ts);
        if age < 0 || age > w_secs {
            continue;
        }
        if pinned && ev.principal_id != cur_principal_id {
            continue;
        }
        if pred.action != ev.action || pred.kind != ev.kind {
            continue;
        }

        let mut bound_str: BTreeMap<String, String> = BTreeMap::new();
        let mut bound_int: BTreeMap<String, i64> = BTreeMap::new();
        let mut matched = true;
        for arg in &pred.args {
            match arg.name.as_str() {
                "callerPrincipal" => match &arg.value {
                    TemporalTerm::ScopeField(seg) if seg == &["principal"] => {
                        if ev.principal_id != cur_principal_id {
                            matched = false;
                            break;
                        }
                    }
                    TemporalTerm::Wildcard => {}
                    other => panic!("unsupported callerPrincipal term {other:?}"),
                },
                "input.amount" | "output.amount" => {
                    let Some(a) = ev.amount else {
                        matched = false;
                        break;
                    };
                    match &arg.value {
                        TemporalTerm::Var(v) => {
                            bound_int.insert(v.clone(), a);
                            bound_str.insert(v.clone(), format!("I:{a}"));
                        }
                        TemporalTerm::Integer(lit) => {
                            if a != *lit {
                                matched = false;
                                break;
                            }
                        }
                        TemporalTerm::Wildcard => {}
                        other => panic!("unsupported amount term {other:?}"),
                    }
                }
                "input.tier" => {
                    let Some(t) = ev.tier.as_deref() else {
                        matched = false;
                        break;
                    };
                    match &arg.value {
                        TemporalTerm::Var(v) => {
                            bound_str.insert(v.clone(), format!("S:{t}"));
                        }
                        TemporalTerm::String(lit) => {
                            if t != lit.as_str() {
                                matched = false;
                                break;
                            }
                        }
                        TemporalTerm::ContextField(seg) if seg == &["input", "tier"] => {
                            if Some(t) != cur_tier {
                                matched = false;
                                break;
                            }
                        }
                        TemporalTerm::Wildcard => {}
                        other => panic!("unsupported tier term {other:?}"),
                    }
                }
                "output.ok" => {
                    let Some(okv) = ev.ok else {
                        matched = false;
                        break;
                    };
                    match &arg.value {
                        TemporalTerm::Bool(lit) => {
                            if okv != *lit {
                                matched = false;
                                break;
                            }
                        }
                        TemporalTerm::Wildcard => {}
                        other => panic!("unsupported output.ok term {other:?}"),
                    }
                }
                other => panic!("unsupported predicate field `{other}` in witness agg evaluator"),
            }
        }
        if !matched {
            continue;
        }
        if let Some(tv) = tp_var {
            bound_str.insert(tv.to_string(), format!("TP:{tp_idx}"));
        }
        let mut cmp_ok = true;
        for &(vname, op, lit) in &cmp_filters {
            let v = *bound_int
                .get(vname)
                .unwrap_or_else(|| panic!("unbound int var `{vname}` in agg filter"));
            if !eval_int_cmp_oracle(i128::from(v), op, i128::from(lit)) {
                cmp_ok = false;
                break;
            }
        }
        if !cmp_ok {
            continue;
        }
        let proj_key: Vec<String> = for_vars
            .iter()
            .map(|fv| {
                let vn = fv.name();
                bound_str
                    .get(vn)
                    .cloned()
                    .unwrap_or_else(|| panic!("unbound for_var `{vn}`"))
            })
            .collect();
        if let Some(svar) = sum_var_opt {
            let sv = *bound_int
                .get(svar)
                .unwrap_or_else(|| panic!("unbound sum var `{svar}`"));
            sum_rows.insert((sv, proj_key));
        } else {
            rows.insert(proj_key);
        }
    }

    if sum_var_opt.is_some() {
        sum_rows.iter().map(|(v, _)| i128::from(*v)).sum()
    } else {
        rows.len() as i128
    }
}

fn eval_cube_temporal_predicates_on_owned_trace(
    bundle: &CompiledDogwoodBundle,
    cube: &SummaryCube,
    leaf_vals: &BTreeMap<String, bool>,
    events: &[OwnedTraceEvent],
    cur_principal_id: &str,
    cur_tier: Option<&str>,
    current_ts: i64,
    pinned: bool,
) -> bool {
    let leaves = bundle.executable_leaves();
    for (key, label) in &cube.temporal_predicates {
        let lbl = label.trim();
        if lbl == TOP_LABEL {
            continue;
        }
        let base_key = key.split('#').next().unwrap_or(key.as_str());
        let suffix = base_key
            .strip_prefix("temporal:")
            .unwrap_or_else(|| panic!("temporal key missing `temporal:` prefix: `{key}`"));

        if let Some(&b) = leaf_vals.get(suffix) {
            let expected = match lbl {
                "true" => true,
                "false" => false,
                other => panic!("invalid ShannonBranch label `{other}` for `{key}`"),
            };
            if b != expected {
                return false;
            }
            continue;
        }

        if let Some(w_str) = lbl
            .strip_prefix("!within ")
            .or_else(|| lbl.strip_prefix("within "))
        {
            let negated = lbl.starts_with('!');
            let target_w: u64 = w_str
                .strip_suffix('s')
                .and_then(|s| s.parse().ok())
                .unwrap_or_else(|| panic!("invalid window label `{lbl}` for `{key}`"));
            let mut matched_any = false;
            for leaf in leaves {
                let (inner, leaf_neg) = strip_nots_oracle(&leaf.condition);
                let Some(w) = extract_window_secs_oracle(inner) else {
                    continue;
                };
                if w != target_w {
                    continue;
                }
                let kind_ok = (suffix.starts_with("formerly(")
                    && matches!(inner.kind, ConditionKind::Formerly { .. }))
                    || (suffix.starts_with("previous(")
                        && matches!(inner.kind, ConditionKind::Previous { .. }))
                    || (suffix.starts_with("since(")
                        && matches!(inner.kind, ConditionKind::Since { .. }));
                if !kind_ok {
                    continue;
                }
                let raw_val = *leaf_vals
                    .get(&leaf.id)
                    .unwrap_or_else(|| panic!("missing leaf value for `{}`", leaf.id));
                matched_any = true;
                let pos_val = if leaf_neg { !raw_val } else { raw_val };
                if pos_val != !negated {
                    return false;
                }
            }
            assert!(
                matched_any,
                "window coordinate `{key} = {lbl}` matched 0 executable leaves"
            );
            continue;
        }

        let is_count = suffix.starts_with("count");
        let is_sum = suffix.starts_with("sum");
        assert!(
            is_count || is_sum,
            "unrecognized temporal coordinate `{key} = {lbl}`"
        );
        let matching_agg_leaves: Vec<(&str, &AggExpr, CmpOp, i64)> = leaves
            .iter()
            .filter_map(|leaf| {
                let (inner, neg) = strip_nots_oracle(&leaf.condition);
                let (agg, mut op, lit) = extract_agg_cmp_oracle(inner)?;
                if neg {
                    op = negate_cmp_oracle(op);
                }
                let kind_ok = (is_count && matches!(agg.kind, AggExprKind::Count { .. }))
                    || (is_sum && matches!(agg.kind, AggExprKind::Sum { .. }));
                kind_ok.then_some((leaf.id.as_str(), agg, op, lit))
            })
            .collect();
        assert!(
            !matching_agg_leaves.is_empty(),
            "interval coordinate `{key} = {lbl}` matched 0 aggregate leaves"
        );
        let exact_val = eval_exact_agg_value_owned(
            matching_agg_leaves[0].1,
            events,
            cur_principal_id,
            cur_tier,
            current_ts,
            pinned,
        );
        for &(lid, agg, op, lit) in &matching_agg_leaves {
            let v = eval_exact_agg_value_owned(
                agg,
                events,
                cur_principal_id,
                cur_tier,
                current_ts,
                pinned,
            );
            assert_eq!(v, exact_val);
            let native_bool = *leaf_vals
                .get(lid)
                .unwrap_or_else(|| panic!("missing leaf `{lid}` in witness leaf_vals"));
            assert_eq!(
                eval_int_cmp_oracle(v, op, i128::from(lit)),
                native_bool,
                "witness agg evaluator ({v} {op:?} {lit}) disagreed with native Dogwood engine ({native_bool}) on leaf `{lid}`"
            );
        }
        if !eval_exact_interval_membership(lbl, exact_val) {
            return false;
        }
    }
    true
}

struct ReplayedWitnessState {
    native_allowed: bool,
    cedar_req: CedarRequest,
    cedar_entities: CedarEntities,
    leaf_vals: BTreeMap<String, bool>,
    owned_events: Vec<OwnedTraceEvent>,
    cur_principal_id: String,
    cur_tier: Option<String>,
    current_ts: i64,
}

/// Replays a `TraceWitness` from scratch on the native Dogwood engine and builds the exact
/// Cedar `(Request, Entities)` + temporal leaf bindings to independently verify formal exclusivity
/// predicates `Excl_Omega(c, Sigma)` and `Excl_T(c, Sigma)`.
fn replay_witness_for_independent_excl(
    bundle: &CompiledDogwoodBundle,
    cedar_schema: &CedarSchema,
    witness: &TraceWitness,
    mode: DecisionMode,
) -> std::result::Result<ReplayedWitnessState, String> {
    if witness.status != WitnessStatus::VerifiedReplay {
        return Err(format!(
            "witness status is not VerifiedReplay: {:?}",
            witness.status
        ));
    }
    let last_wev = witness
        .events
        .last()
        .ok_or_else(|| "witness has no events".to_string())?;

    // 1. Reconstruct CedarEntities from witness.entities (+ any referenced principal/resource/parents)
    let mut entity_map: BTreeMap<String, (JsonValue, Vec<String>)> = BTreeMap::new();
    for we in &witness.entities {
        entity_map.insert(we.uid.clone(), (we.attrs.clone(), we.parents.clone()));
    }
    let mut referenced_uids: BTreeSet<String> = BTreeSet::new();
    for we in &witness.entities {
        for p in &we.parents {
            referenced_uids.insert(p.clone());
        }
    }
    if let Some(p) = &last_wev.principal {
        referenced_uids.insert(p.clone());
    }
    if let Some(r) = &last_wev.resource {
        referenced_uids.insert(r.clone());
    }
    for uid in referenced_uids {
        entity_map
            .entry(uid)
            .or_insert_with(|| (json!({}), Vec::new()));
    }

    let mut cedar_ent_arr = Vec::with_capacity(entity_map.len());
    for (uid_str, (attrs, parents)) in &entity_map {
        let Some((ty, id)) = split_entity_uid_str(uid_str) else {
            return Err(format!("invalid entity uid `{uid_str}`"));
        };
        let parent_objs: Vec<JsonValue> = parents
            .iter()
            .filter_map(|p| {
                split_entity_uid_str(p).map(|(pty, pid)| json!({ "type": pty, "id": pid }))
            })
            .collect();
        cedar_ent_arr.push(json!({
            "uid": { "type": ty, "id": id },
            "attrs": attrs,
            "parents": parent_objs,
        }));
    }
    let cedar_entities =
        CedarEntities::from_json_value(JsonValue::Array(cedar_ent_arr), Some(cedar_schema))
            .map_err(|e| format!("CedarEntities build failed: {e}"))?;

    // 2. Build CedarRequest for final decision step
    let p_str = last_wev
        .principal
        .as_deref()
        .ok_or_else(|| "last witness event missing principal".to_string())?;
    let r_str = last_wev
        .resource
        .as_deref()
        .ok_or_else(|| "last witness event missing resource".to_string())?;
    let p_uid = EntityUid::from_str(p_str).map_err(|e| format!("bad principal uid: {e}"))?;
    let a_uid = EntityUid::from_str(&last_wev.action)
        .map_err(|e| format!("bad action uid `{}`: {e}", last_wev.action))?;
    let r_uid = EntityUid::from_str(r_str).map_err(|e| format!("bad resource uid: {e}"))?;
    let ctx = CedarContext::from_json_value(
        last_wev.request_context.clone(),
        Some((cedar_schema, &a_uid)),
    )
    .map_err(|e| format!("bad cedar context: {e}"))?;
    let cedar_req = CedarRequest::new(p_uid, a_uid, r_uid, ctx, Some(cedar_schema))
        .map_err(|e| format!("bad cedar request: {e}"))?;

    // 3. Reconstruct native Dogwood Events and replay via DogwoodAuthorizer + InMemoryTemporalEngine
    let lowered = bundle.lowered();
    let leaves: Vec<_> = lowered.temporal_fields().cloned().collect();
    let sigs: Vec<_> = lowered.event_signatures().collect();
    let mut auth = DogwoodAuthorizer::new(lowered.clone());
    let mut engine = InMemoryTemporalEngine::new();
    engine
        .prepare(&leaves, lowered.cedar_schema(), &sigs)
        .map_err(|e| format!("engine prepare failed: {e}"))?;

    let mut owned_events = Vec::with_capacity(witness.events.len());
    let mut last_allowed = false;

    for (ev_idx, wev) in witness.events.iter().enumerate() {
        let is_last = ev_idx + 1 == witness.events.len();
        let (ns_joined, act_name) = split_entity_uid_str(&wev.action)
            .ok_or_else(|| format!("bad witness event action `{}`", wev.action))?;
        let ns_parts: Vec<&str> = ns_joined.split("::").collect();
        let mut b = Event::builder_for(&ns_parts, &act_name, &wev.kind).timestamp(wev.timestamp);

        let mut p_id_str = String::new();
        if let Some(ps) = &wev.principal {
            if let Some((pty, pid)) = split_entity_uid_str(ps) {
                p_id_str = pid.clone();
                b = b.principal_for(&pty, &pid);
            }
        }
        if let Some(rs) = &wev.resource {
            if let Some((rty, rid)) = split_entity_uid_str(rs) {
                b = b.resource_for(&rty, &rid);
            }
        }
        for (uid_str, (_attrs, parents)) in &entity_map {
            let p_refs: Vec<&str> = parents.iter().map(String::as_str).collect();
            b = b.entity_parents(uid_str, p_refs);
        }
        if let Some(obj) = wev.logged.as_object() {
            for (k, v) in obj {
                let is_ent = matches!(
                    k.as_str(),
                    "callerPrincipal" | "callerResource" | "eventPrincipal" | "eventResource"
                );
                b = b.logged_field(k, json_to_dogwood_value(v, is_ent));
            }
        }
        if let Some(obj) = wev.request_context.as_object() {
            for (k, v) in obj {
                b = b.request_context_field(k, json_to_dogwood_value(v, false));
            }
        }
        let dog_ev = b.build();

        // Extract owned scalar fields for exact aggregate cross-checking
        let inp_obj = wev
            .logged
            .get("input")
            .or_else(|| wev.request_context.get("input"));
        let out_obj = wev.logged.get("output");
        let amount = inp_obj
            .and_then(|o| o.get("amount"))
            .or_else(|| out_obj.and_then(|o| o.get("amount")))
            .and_then(JsonValue::as_i64);
        let tier = inp_obj
            .and_then(|o| o.get("tier"))
            .and_then(JsonValue::as_str)
            .map(ToString::to_string);
        let ok = out_obj
            .and_then(|o| o.get("ok"))
            .and_then(JsonValue::as_bool);
        if p_id_str.is_empty() {
            if let Some(cp) = wev
                .logged
                .get("callerPrincipal")
                .and_then(JsonValue::as_str)
            {
                if let Some((_, pid)) = split_entity_uid_str(cp) {
                    p_id_str = pid;
                }
            }
        }
        owned_events.push(OwnedTraceEvent {
            ts: wev.timestamp,
            action: act_name,
            kind: wev.kind.clone(),
            principal_id: p_id_str,
            amount,
            tier,
            ok,
        });

        engine.observe(&dog_ev);
        let submit_res = auth
            .submit(&dog_ev)
            .map_err(|e| format!("native witness replay rejected step {ev_idx}: {e:?}"))?;
        if is_last {
            let resp =
                submit_res.ok_or_else(|| "final witness event produced no response".to_string())?;
            let (dec, errs) = apply_decision_mode(&resp, mode);
            if !errs.is_empty() {
                return Err(format!("witness replay Cedar errors: {errs:?}"));
            }
            last_allowed = dec == DecisionKind::Allow;
        }
    }

    let leaf_vals = engine
        .evaluate()
        .map_err(|e| format!("witness temporal engine evaluate failed: {e}"))?;
    let cur_principal_id = split_entity_uid_str(p_str)
        .map(|(_, id)| id)
        .unwrap_or_default();
    let cur_tier = last_wev
        .request_context
        .get("input")
        .and_then(|i| i.get("tier"))
        .and_then(JsonValue::as_str)
        .map(ToString::to_string);

    Ok(ReplayedWitnessState {
        native_allowed: last_allowed,
        cedar_req,
        cedar_entities,
        leaf_vals,
        owned_events,
        cur_principal_id,
        cur_tier,
        current_ts: last_wev.timestamp,
    })
}

#[derive(Debug, Clone)]
struct FormalExclAudit {
    total_cubes: usize,
    cubes_with_excl_omega_witness: usize,
    cubes_with_excl_t_witness: usize,
    violations: Vec<String>,
}

/// Independently evaluates the formal exclusivity predicates `Excl_Omega(c, Sigma)` and
/// `Excl_T(c, Sigma)` for EVERY cube `c` in `summary.cubes` by natively replaying `c.witnesses`
/// and verifying that a witness satisfies target cube `c` and strictly violates EVERY other `c' != c`.
fn verify_formal_excl_via_witness_replay(
    bundle: &CompiledDogwoodBundle,
    cedar_schema: &CedarSchema,
    summary: &AccessSummaryResult,
    pinned: bool,
    mode: DecisionMode,
) -> FormalExclAudit {
    let check_temporal = summary.sigma_kind == SigmaKind::Cond;
    let psets: Vec<CedarPolicySet> = summary
        .cubes
        .iter()
        .map(|cube| compile_cube_static_policy(&summary.env.action, cube))
        .collect();

    let mut excl_omega_ok = 0usize;
    let mut excl_t_ok = 0usize;
    let mut violations = Vec::new();

    for (ci, cube) in summary.cubes.iter().enumerate() {
        let mut found_omega = false;
        let mut found_t = false;
        let mut last_err: Option<String> = None;

        for w in &cube.witnesses {
            if w.status != WitnessStatus::VerifiedReplay {
                continue;
            }
            match replay_witness_for_independent_excl(bundle, cedar_schema, w, mode) {
                Err(e) => {
                    last_err = Some(e);
                }
                Ok(st) => {
                    let cube_matches = |idx: usize| -> bool {
                        if !eval_cedar_pset(&psets[idx], &st.cedar_req, &st.cedar_entities) {
                            return false;
                        }
                        if check_temporal {
                            eval_cube_temporal_predicates_on_owned_trace(
                                bundle,
                                &summary.cubes[idx],
                                &st.leaf_vals,
                                &st.owned_events,
                                &st.cur_principal_id,
                                st.cur_tier.as_deref(),
                                st.current_ts,
                                pinned,
                            )
                        } else {
                            true
                        }
                    };
                    let hits_target = cube_matches(ci);
                    let hits_any_other =
                        (0..summary.cubes.len()).any(|cj| cj != ci && cube_matches(cj));
                    if hits_target && !hits_any_other {
                        found_omega = true;
                        if st.native_allowed {
                            found_t = true;
                            break;
                        }
                    }
                }
            }
        }

        if found_omega {
            excl_omega_ok += 1;
        }
        if found_t {
            excl_t_ok += 1;
        }
        if !found_omega || !found_t {
            violations.push(format!(
                "{} cube[{ci}] failed independent Excl verification (excl_omega={found_omega}, excl_t={found_t}, witnesses={}, err={:?})",
                summary.sigma_kind,
                cube.witnesses.len(),
                last_err
            ));
        }
    }

    FormalExclAudit {
        total_cubes: summary.cubes.len(),
        cubes_with_excl_omega_witness: excl_omega_ok,
        cubes_with_excl_t_witness: excl_t_ok,
        violations,
    }
}

/// Targeted expanded finite-domain grid verification for the 2 outside-base-grid M2 cases:
/// 1. `c7_05_winchain_3levels`: adds approval timestamp `ts = 17` (age 8s in (5s, 10s]).
/// 2. `c8_11_m2_group_and_user_overlap`: expands entity hierarchy with `alice not in Group::"eng"`.
async fn run_targeted_m2_grid_checks(
    cases: &[OraclePolicyCase],
    cedar_schema: &CedarSchema,
    cfg: &AnalysisConfig,
) -> (Vec<JsonValue>, BTreeSet<String>) {
    let mut results = Vec::new();
    let mut closed_ids = BTreeSet::new();
    let current_ts = 25i64;

    let find_transfer = |slice: &[AccessSummaryResult], kind: SigmaKind| -> AccessSummaryResult {
        slice
            .iter()
            .find(|r| r.sigma_kind == kind && r.env.action.contains("Transfer"))
            .expect("Transfer env present")
            .clone()
    };
    let find_transfer_trace = |envs: &[EnvTrace], kind: SigmaKind| -> EnvTrace {
        envs.iter()
            .find(|t| t.sigma_kind == kind && t.env.action.contains("Transfer"))
            .expect("Transfer EnvTrace present")
            .clone()
    };

    // --- Targeted Grid 1: c7_05_winchain_3levels with 8s history age (ts = 17, current_ts = 25) ---
    if let Some(c) = cases.iter().find(|c| c.id == "c7_05_winchain_3levels") {
        let entities = oracle_cedar_entities(cedar_schema);
        let bundle = compile_dogwood(
            ORACLE_SCHEMA,
            Some(ORACLE_UNPINNED_EVENTS),
            None,
            &c.policy,
            cfg,
        )
        .expect("compile c7_05");
        let leaves: Vec<_> = bundle.lowered().temporal_fields().cloned().collect();
        let sigs: Vec<_> = bundle.lowered().event_signatures().collect();
        let (reqs, _) = enumerate_requests_full(false);
        let cedar_reqs: Vec<CedarRequest> = reqs
            .iter()
            .map(|r| r.to_cedar_request(cedar_schema))
            .collect();

        // Expanded timestamps {0, 12, 17, 22} -> ages {25s, 13s, 8s, 3s} covering all 3 window bands!
        let mut tokens = Vec::new();
        for &ts in &[0i64, 12, 17, 22] {
            let mut i_ap = BTreeMap::new();
            i_ap.insert("tier".into(), Value::String("low".into()));
            i_ap.insert("code".into(), Value::Int(1));
            let mut o_ok = BTreeMap::new();
            o_ok.insert("ok".into(), Value::Bool(true));
            tokens.push(make_hist_entry(
                "Approve",
                "response",
                ts,
                "alice",
                None,
                Some("low"),
                Some(true),
                i_ap,
                Some(o_ok),
            ));
            let mut i_rev = BTreeMap::new();
            i_rev.insert("tier".into(), Value::String("low".into()));
            tokens.push(make_hist_entry(
                "Revoke",
                "request",
                ts,
                "alice",
                None,
                Some("low"),
                None,
                i_rev,
                None,
            ));
        }
        let max_len = 2usize;
        let expected_h = exact_nondecreasing_history_count(&tokens, max_len);
        let mut hists: Vec<Vec<ConcreteHistEntry>> = Vec::with_capacity(expected_h);
        fn dfs_h(
            tokens: &[ConcreteHistEntry],
            max_len: usize,
            last_ts: i64,
            cur: &mut Vec<ConcreteHistEntry>,
            out: &mut Vec<Vec<ConcreteHistEntry>>,
        ) {
            out.push(cur.clone());
            if cur.len() == max_len {
                return;
            }
            for tok in tokens {
                if tok.ts < last_ts {
                    continue;
                }
                cur.push(tok.clone());
                dfs_h(tokens, max_len, tok.ts, cur, out);
                cur.pop();
            }
        }
        let mut buf = Vec::with_capacity(max_len);
        dfs_h(&tokens, max_len, i64::MIN, &mut buf, &mut hists);
        assert_eq!(hists.len(), expected_h);

        let num_r = reqs.len();
        let num_h = hists.len();
        let num_pairs = num_r * num_h;
        let mut truth_zero = vec![false; num_r];
        let mut truth_may = vec![false; num_r];
        let mut truth_pair = vec![false; num_pairs];
        let mut leaf_truth_pair = Vec::with_capacity(num_pairs);
        for (ri, req) in reqs.iter().enumerate() {
            for (hi, hist) in hists.iter().enumerate() {
                let (allowed, lmap) = eval_native_dogwood_strict(
                    &bundle,
                    &leaves,
                    &sigs,
                    req,
                    hist,
                    current_ts,
                    cfg.decision_mode,
                );
                let idx = ri * num_h + hi;
                truth_pair[idx] = allowed;
                if hi == 0 {
                    truth_zero[ri] = allowed;
                }
                if allowed {
                    truth_may[ri] = true;
                }
                leaf_truth_pair.push(lmap);
            }
        }

        let budget = AccessSummaryBudget {
            max_dims: 12,
            max_queries: 256,
            single_parent_types: c.single_parent_types.clone(),
            minimality_mode: MinimalityMode::Domain,
            enable_core_guided_refine: true,
            enable_zero_query_may_projection: true,
            ..AccessSummaryBudget::default()
        };
        let (all_tiers, trace_report) = summarize_all_tiers_with_trace(&bundle, &budget, cfg)
            .await
            .expect("summarize c7_05 targeted");
        let zero_res = find_transfer(&all_tiers, SigmaKind::Zero);
        let may_res = find_transfer(&all_tiers, SigmaKind::May);
        let cond_res = find_transfer(&all_tiers, SigmaKind::Cond);
        let zero_tr = find_transfer_trace(&trace_report.envs, SigmaKind::Zero);
        let may_tr = find_transfer_trace(&trace_report.envs, SigmaKind::May);
        let cond_tr = find_transfer_trace(&trace_report.envs, SigmaKind::Cond);

        let z_psets: Vec<_> = zero_res
            .cubes
            .iter()
            .map(|cb| compile_cube_static_policy(&zero_res.env.action, cb))
            .collect();
        let m_psets: Vec<_> = may_res
            .cubes
            .iter()
            .map(|cb| compile_cube_static_policy(&may_res.env.action, cb))
            .collect();
        let c_psets: Vec<_> = cond_res
            .cubes
            .iter()
            .map(|cb| compile_cube_static_policy(&cond_res.env.action, cb))
            .collect();
        let mut z_covs = vec![vec![false; num_r]; z_psets.len()];
        let mut m_covs = vec![vec![false; num_r]; m_psets.len()];
        let mut c_covs = vec![vec![false; num_pairs]; c_psets.len()];
        let mut fn_count = 0usize;

        for (ri, creq) in cedar_reqs.iter().enumerate() {
            for (ci, p) in z_psets.iter().enumerate() {
                z_covs[ci][ri] = eval_cedar_pset(p, creq, &entities);
            }
            for (ci, p) in m_psets.iter().enumerate() {
                m_covs[ci][ri] = eval_cedar_pset(p, creq, &entities);
            }
            let c_st: Vec<bool> = c_psets
                .iter()
                .map(|p| eval_cedar_pset(p, creq, &entities))
                .collect();
            for (hi, hist) in hists.iter().enumerate() {
                let idx = ri * num_h + hi;
                let mut any_c = false;
                for (ci, cube) in cond_res.cubes.iter().enumerate() {
                    if c_st[ci]
                        && eval_cube_temporal_predicates_strict(
                            &bundle,
                            cube,
                            &leaf_truth_pair[idx],
                            hist,
                            &reqs[ri],
                            current_ts,
                            false,
                        )
                    {
                        c_covs[ci][idx] = true;
                        any_c = true;
                    }
                }
                if truth_pair[idx] && !any_c {
                    fn_count += 1;
                }
            }
        }
        let min_z =
            evaluate_independent_m1_m2(&zero_res.cubes, &zero_tr.dimensions, &z_covs, &truth_zero);
        let min_m =
            evaluate_independent_m1_m2(&may_res.cubes, &may_tr.dimensions, &m_covs, &truth_may);
        let min_c =
            evaluate_independent_m1_m2(&cond_res.cubes, &cond_tr.dimensions, &c_covs, &truth_pair);
        let all_dom_ok = min_z.m2_finite_domain_irredundant
            && min_m.m2_finite_domain_irredundant
            && min_c.m2_finite_domain_irredundant;
        let all_sub_ok = min_z.m1_finite_subsumption_ok
            && min_m.m1_finite_subsumption_ok
            && min_c.m1_finite_subsumption_ok;
        assert_eq!(
            fn_count, 0,
            "c7_05 targeted grid must have 0 false negatives"
        );
        assert!(
            all_dom_ok && min_c.m2_finite_target_irredundant && all_sub_ok,
            "c7_05 targeted expanded grid (with 8s approval age) must directly witness all cube exclusive points!"
        );
        closed_ids.insert(c.id.clone());
        results.push(json!({
            "id": c.id,
            "grid_extension": "Added approval history timestamp ts=17 (age 8s in (5s, 10s]) to base timestamps {0, 12, 22} at current_ts=25",
            "requests": num_r,
            "histories": num_h,
            "pairs_evaluated": num_pairs,
            "false_negatives": fn_count,
            "m1_finite_subsumption_ok": all_sub_ok,
            "m2_finite_domain_irredundant": all_dom_ok,
            "m2_finite_target_irredundant_cond": min_c.m2_finite_target_irredundant,
            "cubes_cond": cond_res.cubes.len(),
        }));
    }

    // --- Targeted Grid 2: c8_11_m2_group_and_user_overlap with Alice outside Group::"eng" ---
    if let Some(c) = cases
        .iter()
        .find(|c| c.id == "c8_11_m2_group_and_user_overlap")
    {
        let bundle = compile_dogwood(
            ORACLE_SCHEMA,
            Some(ORACLE_UNPINNED_EVENTS),
            None,
            &c.policy,
            cfg,
        )
        .expect("compile c8_11");
        let leaves: Vec<_> = bundle.lowered().temporal_fields().cloned().collect();
        let sigs: Vec<_> = bundle.lowered().event_signatures().collect();
        let (reqs, _) = enumerate_requests_full(false);
        let cedar_reqs: Vec<CedarRequest> = reqs
            .iter()
            .map(|r| r.to_cedar_request(cedar_schema))
            .collect();
        let (hists, _, _, _) = enumerate_histories_exhaustive(c.alphabet);

        // Two entity hierarchies: (0) alice in Group::"eng", (1) alice in Group::"ops" (NOT in eng!)
        let ent_alice_in_eng = oracle_cedar_entities(cedar_schema);
        let ent_alice_not_in_eng = CedarEntities::from_json_value(
            json!([
                { "uid": { "type": "SmallDom::Group", "id": "eng" }, "attrs": {}, "parents": [] },
                { "uid": { "type": "SmallDom::Group", "id": "ops" }, "attrs": {}, "parents": [] },
                { "uid": { "type": "SmallDom::User", "id": "alice" }, "attrs": {}, "parents": [{ "type": "SmallDom::Group", "id": "ops" }] },
                { "uid": { "type": "SmallDom::User", "id": "bob" }, "attrs": {}, "parents": [{ "type": "SmallDom::Group", "id": "ops" }] },
                { "uid": { "type": "SmallDom::Folder", "id": "pub" }, "attrs": {}, "parents": [] },
                { "uid": { "type": "SmallDom::Folder", "id": "sec" }, "attrs": {}, "parents": [] },
                { "uid": { "type": "SmallDom::Doc", "id": "d1" }, "attrs": {}, "parents": [{ "type": "SmallDom::Folder", "id": "pub" }] },
                { "uid": { "type": "SmallDom::Doc", "id": "d2" }, "attrs": {}, "parents": [{ "type": "SmallDom::Folder", "id": "sec" }] }
            ]),
            Some(cedar_schema),
        )
        .unwrap();
        let entity_configs: [(&str, &CedarEntities, bool); 2] = [
            ("alice_in_eng", &ent_alice_in_eng, true),
            ("alice_not_in_eng", &ent_alice_not_in_eng, false),
        ];

        let num_r_ext = entity_configs.len() * reqs.len();
        let num_h = hists.len();
        let num_pairs_ext = num_r_ext * num_h;
        let mut truth_zero = vec![false; num_r_ext];
        let mut truth_may = vec![false; num_r_ext];
        let mut truth_pair = vec![false; num_pairs_ext];
        let mut leaf_truth_pair = Vec::with_capacity(num_pairs_ext);

        let build_req_ev = |req: &ConcreteReq, alice_in_eng: bool, ts: i64| -> Event {
            let mut inp = BTreeMap::new();
            inp.insert("amount".into(), Value::Int(req.amount));
            inp.insert("tier".into(), Value::String(req.tier.into()));
            inp.insert("urgent".into(), Value::Bool(req.urgent));
            let inp_val = Value::Object(inp);
            let group = if req.principal == "alice" && alice_in_eng {
                "eng"
            } else {
                "ops"
            };
            let folder = if req.resource == "d1" { "pub" } else { "sec" };
            let p_uid = format!("SmallDom::User::\"{}\"", req.principal);
            let g_uid = format!("SmallDom::Group::\"{group}\"");
            let r_uid = format!("SmallDom::Doc::\"{}\"", req.resource);
            let f_uid = format!("SmallDom::Folder::\"{folder}\"");
            Event::builder_for(&["SmallDom", "Action"], "Transfer", "request")
                .timestamp(ts)
                .principal_for("SmallDom::User", req.principal)
                .resource_for("SmallDom::Doc", req.resource)
                .entity_parents(&p_uid, [g_uid.as_str()])
                .entity_parents(&g_uid, std::iter::empty::<&str>())
                .entity_parents(&r_uid, [f_uid.as_str()])
                .entity_parents(&f_uid, std::iter::empty::<&str>())
                .request_context_field("input", inp_val.clone())
                .logged_field("input", inp_val)
                .logged_field(
                    "callerPrincipal",
                    Value::Entity {
                        ty: "SmallDom::User".into(),
                        id: req.principal.into(),
                    },
                )
                .logged_field(
                    "callerResource",
                    Value::Entity {
                        ty: "SmallDom::Doc".into(),
                        id: req.resource.into(),
                    },
                )
                .logged_field("requestId", Value::String("req0".into()))
                .logged_field("sessionId", Value::String("sess0".into()))
                .build()
        };

        for (ec_idx, &(_, _, alice_in_eng)) in entity_configs.iter().enumerate() {
            for (ri, req) in reqs.iter().enumerate() {
                let r_ext = ec_idx * reqs.len() + ri;
                for (hi, hist) in hists.iter().enumerate() {
                    let lowered = bundle.lowered();
                    let mut auth = DogwoodAuthorizer::new(lowered.clone());
                    let mut engine = InMemoryTemporalEngine::new();
                    engine
                        .prepare(&leaves, lowered.cedar_schema(), &sigs)
                        .expect("prepare engine");
                    for entry in hist {
                        auth.submit(&entry.event).expect("hist ok");
                        engine.observe(&entry.event);
                    }
                    let cur = build_req_ev(req, alice_in_eng, current_ts);
                    engine.observe(&cur);
                    let lvals = engine.evaluate().expect("eval leaves");
                    let resp = auth.submit(&cur).expect("submit cur").expect("resp");
                    let allowed =
                        apply_decision_mode(&resp, cfg.decision_mode).0 == DecisionKind::Allow;
                    let idx = r_ext * num_h + hi;
                    truth_pair[idx] = allowed;
                    if hi == 0 {
                        truth_zero[r_ext] = allowed;
                    }
                    if allowed {
                        truth_may[r_ext] = true;
                    }
                    leaf_truth_pair.push(lvals);
                }
            }
        }

        let budget = AccessSummaryBudget {
            max_dims: 12,
            max_queries: 256,
            single_parent_types: c.single_parent_types.clone(),
            minimality_mode: MinimalityMode::Domain,
            enable_core_guided_refine: true,
            enable_zero_query_may_projection: true,
            ..AccessSummaryBudget::default()
        };
        let (all_tiers, trace_report) = summarize_all_tiers_with_trace(&bundle, &budget, cfg)
            .await
            .expect("summarize c8_11 targeted");
        let zero_res = find_transfer(&all_tiers, SigmaKind::Zero);
        let may_res = find_transfer(&all_tiers, SigmaKind::May);
        let cond_res = find_transfer(&all_tiers, SigmaKind::Cond);
        let zero_tr = find_transfer_trace(&trace_report.envs, SigmaKind::Zero);
        let may_tr = find_transfer_trace(&trace_report.envs, SigmaKind::May);
        let cond_tr = find_transfer_trace(&trace_report.envs, SigmaKind::Cond);

        let z_psets: Vec<_> = zero_res
            .cubes
            .iter()
            .map(|cb| compile_cube_static_policy(&zero_res.env.action, cb))
            .collect();
        let m_psets: Vec<_> = may_res
            .cubes
            .iter()
            .map(|cb| compile_cube_static_policy(&may_res.env.action, cb))
            .collect();
        let c_psets: Vec<_> = cond_res
            .cubes
            .iter()
            .map(|cb| compile_cube_static_policy(&cond_res.env.action, cb))
            .collect();
        let mut z_covs = vec![vec![false; num_r_ext]; z_psets.len()];
        let mut m_covs = vec![vec![false; num_r_ext]; m_psets.len()];
        let mut c_covs = vec![vec![false; num_pairs_ext]; c_psets.len()];
        let mut fn_count = 0usize;

        for (ec_idx, &(_, ents, _)) in entity_configs.iter().enumerate() {
            for (ri, creq) in cedar_reqs.iter().enumerate() {
                let r_ext = ec_idx * reqs.len() + ri;
                for (ci, p) in z_psets.iter().enumerate() {
                    z_covs[ci][r_ext] = eval_cedar_pset(p, creq, ents);
                }
                for (ci, p) in m_psets.iter().enumerate() {
                    m_covs[ci][r_ext] = eval_cedar_pset(p, creq, ents);
                }
                let c_st: Vec<bool> = c_psets
                    .iter()
                    .map(|p| eval_cedar_pset(p, creq, ents))
                    .collect();
                for (hi, hist) in hists.iter().enumerate() {
                    let idx = r_ext * num_h + hi;
                    let mut any_c = false;
                    for (ci, cube) in cond_res.cubes.iter().enumerate() {
                        if c_st[ci]
                            && eval_cube_temporal_predicates_strict(
                                &bundle,
                                cube,
                                &leaf_truth_pair[idx],
                                hist,
                                &reqs[ri],
                                current_ts,
                                false,
                            )
                        {
                            c_covs[ci][idx] = true;
                            any_c = true;
                        }
                    }
                    if truth_pair[idx] && !any_c {
                        fn_count += 1;
                    }
                }
            }
        }
        let min_z =
            evaluate_independent_m1_m2(&zero_res.cubes, &zero_tr.dimensions, &z_covs, &truth_zero);
        let min_m =
            evaluate_independent_m1_m2(&may_res.cubes, &may_tr.dimensions, &m_covs, &truth_may);
        let min_c =
            evaluate_independent_m1_m2(&cond_res.cubes, &cond_tr.dimensions, &c_covs, &truth_pair);
        let all_dom_ok = min_z.m2_finite_domain_irredundant
            && min_m.m2_finite_domain_irredundant
            && min_c.m2_finite_domain_irredundant;
        let all_sub_ok = min_z.m1_finite_subsumption_ok
            && min_m.m1_finite_subsumption_ok
            && min_c.m1_finite_subsumption_ok;
        assert_eq!(
            fn_count, 0,
            "c8_11 targeted grid must have 0 false negatives"
        );
        assert!(
            all_dom_ok && min_c.m2_finite_target_irredundant && all_sub_ok,
            "c8_11 targeted expanded grid (with Alice outside Group::eng) must directly witness all cube exclusive points!"
        );
        closed_ids.insert(c.id.clone());
        results.push(json!({
            "id": c.id,
            "grid_extension": "Expanded entity-hierarchy configurations with both (alice in Group::eng) and (alice in Group::ops, outside Group::eng)",
            "entity_configs": entity_configs.len(),
            "requests_x_configs": num_r_ext,
            "histories": num_h,
            "pairs_evaluated": num_pairs_ext,
            "false_negatives": fn_count,
            "m1_finite_subsumption_ok": all_sub_ok,
            "m2_finite_domain_irredundant": all_dom_ok,
            "m2_finite_target_irredundant_cond": min_c.m2_finite_target_irredundant,
            "cubes_may": may_res.cubes.len(),
            "cubes_cond": cond_res.cubes.len(),
        }));
    }

    (results, closed_ids)
}

async fn evaluate_baseline3_oracle(
    cases: &[OraclePolicyCase],
    cfg: &AnalysisConfig,
    check_symbolic_proj_equiv: bool,
) -> JsonValue {
    let (cedar_schema, _) = CedarSchema::from_cedarschema_str(ORACLE_SCHEMA).unwrap();
    let entities = oracle_cedar_entities(&cedar_schema);
    let current_ts = 25i64;

    let mut rows = Vec::with_capacity(cases.len());
    let mut total_pairs_checked = 0usize;
    let mut total_zero_fn = 0usize;
    let mut total_may_fn = 0usize;
    let mut total_cond_fn = 0usize;
    let mut total_ceiling_fn = 0usize;

    let mut m1_structural_violations = 0usize;
    let mut m1_finite_subsumption_violations = 0usize;
    let mut m2_indep_domain_irredundant_count = 0usize;
    let mut m2_indep_target_irredundant_count = 0usize;
    let mut m2_grimsel_claimed_certified_count = 0usize;
    let mut m2_certified_only_outside_finite_grid_count = 0usize;
    let mut m2_unexplained_discrepancy_count = 0usize;
    let mut m2_target_allow_mode_indep_ok = 0usize;
    let mut m2_target_allow_mode_checked = 0usize;
    // Independent formal Excl_Omega / Excl_T verification via native witness replay
    let mut m2_independent_excl_verified_count = 0usize;
    let mut m2_independent_excl_omega_verified_count = 0usize;
    let mut m2_independent_excl_t_verified_count = 0usize;
    let mut m2_independent_excl_violations = 0usize;
    let mut m2_independent_excl_cubes_total = 0usize;
    let mut m2_independent_excl_cubes_verified = 0usize;

    // T03-08: Strict 3-way classification of Sigma_may acquisition
    let mut zero_query_proj_fired_count = 0usize;
    let mut pure_cedar_reuse_count = 0usize;
    let mut direct_may_fallback_count = 0usize;
    let mut total_proj_set_deviations = 0usize;
    let mut total_proj_sym_checked = 0usize;
    let mut total_proj_sym_deviations = 0usize;
    let mut temporal_proj_direct_may_queries = 0usize;
    let mut temporal_proj_projected_may_queries = 0usize;

    // T03-09: Explicit ceiling failure tracking (ZERO `.ok()` swallowing!)
    let mut ceiling_exported_count = 0usize;
    let mut ceiling_export_failed_count = 0usize;
    let mut ceiling_parse_failed_count = 0usize;
    let mut ceiling_strict_validation_failed_count = 0usize;

    // Exact integer counts (NO floating-point ratio subtraction!)
    let mut sum_zero_extra = 0usize;
    let mut sum_zero_denied = 0usize;
    let mut sum_may_extra = 0usize;
    let mut sum_may_denied = 0usize;
    let mut sum_cond_extra = 0usize;
    let mut sum_cond_denied = 0usize;
    let mut sum_ceil_vs_may_extra = 0usize;
    let mut sum_ceil_vs_may_denied = 0usize;
    let mut sum_ceil_vs_pair_extra = 0usize;
    let mut sum_ceil_vs_pair_denied = 0usize;
    let mut sum_inherent_hist_erasure_extra = 0usize;
    let mut sum_always_denied_req_ceil_extra = 0usize;

    // Direct per-request symmetric set difference (ceiling vs Sigma_may)
    let mut ceiling_only_requests_total = 0usize;
    let mut sigma_may_only_requests_total = 0usize;
    let mut exact_set_match_policies_count = 0usize;

    // (policies, fn, pdev, cond_extra, cond_denied, ceil_pair_extra, ceil_pair_denied, inherent_extra, always_denied_extra)
    let mut by_category: BTreeMap<
        String,
        (
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
            usize,
        ),
    > = BTreeMap::new();

    for c in cases {
        let ev_schema = if c.pinned {
            None
        } else {
            Some(ORACLE_UNPINNED_EVENTS)
        };
        let bundle = compile_dogwood(ORACLE_SCHEMA, ev_schema, None, &c.policy, cfg)
            .unwrap_or_else(|e| panic!("compile oracle case {}: {e}", c.id));
        let is_pure_cedar = bundle.executable_leaves().is_empty();
        let leaves: Vec<_> = bundle.lowered().temporal_fields().cloned().collect();
        let sigs: Vec<_> = bundle.lowered().event_signatures().collect();

        // 1. 100%-exhaustive ground-truth enumeration over finite universe U = R x H
        let (reqs, expected_r) = enumerate_requests_full(c.include_opt_tag);
        let cedar_reqs: Vec<CedarRequest> = reqs
            .iter()
            .map(|r| r.to_cedar_request(&cedar_schema))
            .collect();
        let (hists, token_count, max_hist_len, expected_h) =
            enumerate_histories_exhaustive(c.alphabet);

        let num_r = reqs.len();
        let num_h = hists.len();
        let num_pairs = num_r * num_h;
        assert_eq!(num_r, expected_r);
        assert_eq!(num_h, expected_h);
        assert_eq!(num_pairs, expected_r * expected_h);
        total_pairs_checked += num_pairs;

        let mut truth_zero = vec![false; num_r];
        let mut truth_may = vec![false; num_r];
        let mut truth_pair = vec![false; num_pairs];
        let mut leaf_truth_pair: Vec<BTreeMap<String, bool>> = Vec::with_capacity(num_pairs);

        for (ri, req) in reqs.iter().enumerate() {
            for (hi, hist) in hists.iter().enumerate() {
                let (allowed, lmap) = eval_native_dogwood_strict(
                    &bundle,
                    &leaves,
                    &sigs,
                    req,
                    hist,
                    current_ts,
                    cfg.decision_mode,
                );
                let idx = ri * num_h + hi;
                truth_pair[idx] = allowed;
                if hi == 0 {
                    truth_zero[ri] = allowed;
                }
                if allowed {
                    truth_may[ri] = true;
                }
                leaf_truth_pair.push(lmap);
            }
        }

        // 2. Run Grimsel Analyzer with trace
        let budget_proj = AccessSummaryBudget {
            max_dims: 12,
            max_queries: 256,
            single_parent_types: c.single_parent_types.clone(),
            minimality_mode: MinimalityMode::Domain,
            enable_core_guided_refine: true,
            enable_zero_query_may_projection: true,
            ..AccessSummaryBudget::default()
        };
        let (all_tiers, trace_report) = summarize_all_tiers_with_trace(&bundle, &budget_proj, cfg)
            .await
            .unwrap_or_else(|e| panic!("summarize_all_tiers_with_trace {}: {e}", c.id));

        let budget_direct = AccessSummaryBudget {
            enable_zero_query_may_projection: false,
            ..budget_proj.clone()
        };
        let direct_may_all = summarize_access(&bundle, SigmaKind::May, &budget_direct, cfg)
            .await
            .unwrap_or_else(|e| panic!("direct Sigma_may {}: {e}", c.id));

        fn find_transfer(slice: &[AccessSummaryResult], kind: SigmaKind) -> &AccessSummaryResult {
            slice
                .iter()
                .find(|r| r.sigma_kind == kind && r.env.action.contains("Transfer"))
                .expect("Transfer env present")
        }
        fn find_transfer_trace(envs: &[EnvTrace], kind: SigmaKind) -> &EnvTrace {
            envs.iter()
                .find(|t| t.sigma_kind == kind && t.env.action.contains("Transfer"))
                .expect("Transfer EnvTrace present")
        }

        let zero_res = find_transfer(&all_tiers, SigmaKind::Zero);
        let may_proj_res = find_transfer(&all_tiers, SigmaKind::May);
        let cond_res = find_transfer(&all_tiers, SigmaKind::Cond);
        let may_direct_res = find_transfer(&direct_may_all, SigmaKind::May);

        let zero_trace = find_transfer_trace(&trace_report.envs, SigmaKind::Zero);
        let may_trace = find_transfer_trace(&trace_report.envs, SigmaKind::May);
        let cond_trace = find_transfer_trace(&trace_report.envs, SigmaKind::Cond);

        // T03-08: Exact 3-way projection mechanism classification
        let may_mechanism = if is_pure_cedar {
            pure_cedar_reuse_count += 1;
            "pure_cedar_reuse"
        } else if may_trace
            .steps
            .iter()
            .any(|s| s.kind == "zero_query_projection" && s.outcome == "projected_from_cond")
        {
            assert_eq!(
                may_proj_res.queries_used, 0,
                "zero_query_projection trace step must use 0 queries"
            );
            zero_query_proj_fired_count += 1;
            temporal_proj_direct_may_queries += may_direct_res.queries_used;
            temporal_proj_projected_may_queries += may_proj_res.queries_used;
            "zero_query_projection_fired"
        } else {
            direct_may_fallback_count += 1;
            "direct_may_fallback"
        };

        // 3. Export & strictly validate Cedar ceiling
        let ceil_opts = CeilingExportOptions {
            project_temporal: true,
            allow_single_parent_axioms: !c.single_parent_types.is_empty(),
            require_partial_store_soundness: false,
        };
        let may_slice_for_ceil: Vec<AccessSummaryResult> = all_tiers
            .iter()
            .filter(|r| r.sigma_kind == SigmaKind::May)
            .cloned()
            .collect();
        let (ceiling_src_opt, ceiling_pset_opt, ceiling_error) = match export_ceiling_with_options(
            &may_slice_for_ceil,
            Some(&cedar_schema),
            ceil_opts,
        ) {
            Err(e) => {
                ceiling_export_failed_count += 1;
                (None, None, Some(format!("export failed: {e}")))
            }
            Ok(src) => match CedarPolicySet::from_str(&src) {
                Err(e) => {
                    ceiling_parse_failed_count += 1;
                    (Some(src), None, Some(format!("parse failed: {e}")))
                }
                Ok(pset) => {
                    let val_res = CedarValidator::new(cedar_schema.clone())
                        .validate(&pset, ValidationMode::Strict);
                    if val_res.validation_passed() {
                        ceiling_exported_count += 1;
                        (Some(src), Some(pset), None)
                    } else {
                        ceiling_strict_validation_failed_count += 1;
                        let errs: Vec<String> = val_res
                            .validation_errors()
                            .map(ToString::to_string)
                            .collect();
                        (
                            Some(src),
                            None,
                            Some(format!("strict validation failed: {}", errs.join("; "))),
                        )
                    }
                }
            },
        };

        // 4. Exact coverage bitsets, exact integer attribution, and direct per-request set diff
        let zero_psets: Vec<CedarPolicySet> = zero_res
            .cubes
            .iter()
            .map(|cube| compile_cube_static_policy(&zero_res.env.action, cube))
            .collect();
        let may_proj_psets: Vec<CedarPolicySet> = may_proj_res
            .cubes
            .iter()
            .map(|cube| compile_cube_static_policy(&may_proj_res.env.action, cube))
            .collect();
        let may_direct_psets: Vec<CedarPolicySet> = may_direct_res
            .cubes
            .iter()
            .map(|cube| compile_cube_static_policy(&may_direct_res.env.action, cube))
            .collect();
        let cond_psets: Vec<CedarPolicySet> = cond_res
            .cubes
            .iter()
            .map(|cube| compile_cube_static_policy(&cond_res.env.action, cube))
            .collect();

        let mut zero_cube_covs: Vec<Vec<bool>> = vec![vec![false; num_r]; zero_psets.len()];
        let mut may_cube_covs: Vec<Vec<bool>> = vec![vec![false; num_r]; may_proj_psets.len()];
        let mut cond_cube_covs: Vec<Vec<bool>> = vec![vec![false; num_pairs]; cond_psets.len()];

        let mut zero_fn = 0usize;
        let mut zero_extra = 0usize;
        let mut zero_denied = 0usize;

        let mut may_fn = 0usize;
        let mut may_extra = 0usize;
        let mut may_denied = 0usize;

        let mut proj_deviations = 0usize;

        let mut ceil_fn = 0usize;
        let mut ceil_vs_may_extra = 0usize;
        let mut ceil_vs_may_denied = 0usize;
        let mut ceiling_only_reqs = 0usize;
        let mut sigma_may_only_reqs = 0usize;

        let mut cond_fn = 0usize;
        let mut cond_extra = 0usize;
        let mut cond_denied = 0usize;

        let mut ceil_vs_pair_extra = 0usize;
        let mut ceil_vs_pair_denied = 0usize;
        let mut inherent_hist_erasure_extra = 0usize;
        let mut always_denied_req_ceil_extra = 0usize;

        for (ri, creq) in cedar_reqs.iter().enumerate() {
            let mut z_cov = false;
            for (ci, p) in zero_psets.iter().enumerate() {
                if eval_cedar_pset(p, creq, &entities) {
                    zero_cube_covs[ci][ri] = true;
                    z_cov = true;
                }
            }
            if truth_zero[ri] && !z_cov {
                zero_fn += 1;
            }
            if !truth_zero[ri] {
                zero_denied += 1;
                if z_cov {
                    zero_extra += 1;
                }
            }

            let mut m_proj_cov = false;
            for (ci, p) in may_proj_psets.iter().enumerate() {
                if eval_cedar_pset(p, creq, &entities) {
                    may_cube_covs[ci][ri] = true;
                    m_proj_cov = true;
                }
            }
            let m_dir_cov = may_direct_psets
                .iter()
                .any(|p| eval_cedar_pset(p, creq, &entities));
            if m_proj_cov != m_dir_cov {
                proj_deviations += 1;
            }
            if truth_may[ri] && !m_proj_cov {
                may_fn += 1;
            }
            if !truth_may[ri] {
                may_denied += 1;
                if m_proj_cov {
                    may_extra += 1;
                }
            }

            let ceil_cov = ceiling_pset_opt
                .as_ref()
                .map(|cp| eval_cedar_pset(cp, creq, &entities));
            if let Some(cc) = ceil_cov {
                if cc && !m_proj_cov {
                    ceiling_only_reqs += 1;
                } else if !cc && m_proj_cov {
                    sigma_may_only_reqs += 1;
                }
                if truth_may[ri] && !cc {
                    ceil_fn += 1;
                }
                if !truth_may[ri] {
                    ceil_vs_may_denied += 1;
                    if cc {
                        ceil_vs_may_extra += 1;
                    }
                }
            }

            let cond_static_hits: Vec<bool> = cond_psets
                .iter()
                .map(|p| eval_cedar_pset(p, creq, &entities))
                .collect();

            for (hi, hist) in hists.iter().enumerate() {
                let idx = ri * num_h + hi;
                let t_allow = truth_pair[idx];
                let lvals = &leaf_truth_pair[idx];
                let mut cond_cov = false;
                for (ci, cube) in cond_res.cubes.iter().enumerate() {
                    if cond_static_hits[ci]
                        && eval_cube_temporal_predicates_strict(
                            &bundle, cube, lvals, hist, &reqs[ri], current_ts, c.pinned,
                        )
                    {
                        cond_cube_covs[ci][idx] = true;
                        cond_cov = true;
                    }
                }
                if t_allow && !cond_cov {
                    cond_fn += 1;
                }
                if !t_allow {
                    cond_denied += 1;
                    if cond_cov {
                        cond_extra += 1;
                    }
                    if let Some(cc) = ceil_cov {
                        ceil_vs_pair_denied += 1;
                        if cc {
                            ceil_vs_pair_extra += 1;
                            if truth_may[ri] {
                                inherent_hist_erasure_extra += 1;
                            } else {
                                always_denied_req_ceil_extra += 1;
                            }
                        }
                    }
                }
            }
        }

        // hard exact integer partition assertion (per policy)
        assert_eq!(
            inherent_hist_erasure_extra + always_denied_req_ceil_extra,
            ceil_vs_pair_extra,
            "integer partition violation on {}: inherent ({}) + always_denied ({}) != ceiling_total ({})",
            c.id,
            inherent_hist_erasure_extra,
            always_denied_req_ceil_extra,
            ceil_vs_pair_extra
        );

        let exact_set_match =
            ceiling_pset_opt.is_some() && ceiling_only_reqs == 0 && sigma_may_only_reqs == 0;
        ceiling_only_requests_total += ceiling_only_reqs;
        sigma_may_only_requests_total += sigma_may_only_reqs;
        if exact_set_match {
            exact_set_match_policies_count += 1;
        }

        // 5. Symbolic Theorem 3.4 equivalence check
        let mut sym_proj_equiv: Option<bool> = None;
        let mut sym_proj_error: Option<String> = None;
        if check_symbolic_proj_equiv {
            let p_src = ceiling_src_opt
                .as_deref()
                .unwrap_or_else(|| panic!("T03-09: missing projected ceiling for {}", c.id));
            let d_src =
                export_ceiling_with_options(&direct_may_all, Some(&cedar_schema), ceil_opts)
                    .unwrap_or_else(|e| {
                        panic!(
                            "T03-09: direct Sigma_may ceiling export failed for {}: {e}",
                            c.id
                        )
                    });
            let p_b = compile_dogwood(ORACLE_SCHEMA, ev_schema, None, p_src, cfg)
                .unwrap_or_else(|e| panic!("compile proj ceiling {}: {e}", c.id));
            let d_b = compile_dogwood(ORACLE_SCHEMA, ev_schema, None, &d_src, cfg)
                .unwrap_or_else(|e| panic!("compile direct ceiling {}: {e}", c.id));
            let eq = check_equivalent(&p_b, &d_b, DeploymentSchedule::ColdStart, cfg)
                .await
                .unwrap_or_else(|e| panic!("check_equivalent {}: {e}", c.id));
            total_proj_sym_checked += 1;
            if !eq.passed {
                total_proj_sym_deviations += 1;
                sym_proj_error = Some(format!("check_equivalent failed: {eq}"));
            }
            sym_proj_equiv = Some(eq.passed);
        }

        // 6. Independent M1 & M2 verification on the finite grid + formal Excl_Omega / Excl_T witness replay!
        let min_zero = evaluate_independent_m1_m2(
            &zero_res.cubes,
            &zero_trace.dimensions,
            &zero_cube_covs,
            &truth_zero,
        );
        let min_may = evaluate_independent_m1_m2(
            &may_proj_res.cubes,
            &may_trace.dimensions,
            &may_cube_covs,
            &truth_may,
        );
        let min_cond = evaluate_independent_m1_m2(
            &cond_res.cubes,
            &cond_trace.dimensions,
            &cond_cube_covs,
            &truth_pair,
        );

        let excl_zero = verify_formal_excl_via_witness_replay(
            &bundle,
            &cedar_schema,
            zero_res,
            c.pinned,
            cfg.decision_mode,
        );
        let excl_may = verify_formal_excl_via_witness_replay(
            &bundle,
            &cedar_schema,
            may_proj_res,
            c.pinned,
            cfg.decision_mode,
        );
        let excl_cond = verify_formal_excl_via_witness_replay(
            &bundle,
            &cedar_schema,
            cond_res,
            c.pinned,
            cfg.decision_mode,
        );

        let policy_excl_omega_ok = excl_zero.cubes_with_excl_omega_witness == excl_zero.total_cubes
            && excl_may.cubes_with_excl_omega_witness == excl_may.total_cubes
            && excl_cond.cubes_with_excl_omega_witness == excl_cond.total_cubes;
        let policy_excl_t_ok = excl_zero.cubes_with_excl_t_witness == excl_zero.total_cubes
            && excl_may.cubes_with_excl_t_witness == excl_may.total_cubes
            && excl_cond.cubes_with_excl_t_witness == excl_cond.total_cubes;
        let mut policy_excl_violations = Vec::new();
        policy_excl_violations.extend(excl_zero.violations.clone());
        policy_excl_violations.extend(excl_may.violations.clone());
        policy_excl_violations.extend(excl_cond.violations.clone());

        m2_independent_excl_cubes_total +=
            excl_zero.total_cubes + excl_may.total_cubes + excl_cond.total_cubes;
        m2_independent_excl_cubes_verified += excl_zero.cubes_with_excl_t_witness
            + excl_may.cubes_with_excl_t_witness
            + excl_cond.cubes_with_excl_t_witness;
        if policy_excl_omega_ok {
            m2_independent_excl_omega_verified_count += 1;
        }
        if policy_excl_t_ok {
            m2_independent_excl_t_verified_count += 1;
        }
        if policy_excl_omega_ok && policy_excl_t_ok && policy_excl_violations.is_empty() {
            m2_independent_excl_verified_count += 1;
        } else {
            m2_independent_excl_violations += policy_excl_violations.len().max(1);
        }

        let m1_struct_ok =
            min_zero.m1_structural_ok && min_may.m1_structural_ok && min_cond.m1_structural_ok;
        let m1_fin_sub_ok = min_zero.m1_finite_subsumption_ok
            && min_may.m1_finite_subsumption_ok
            && min_cond.m1_finite_subsumption_ok;
        if !m1_struct_ok {
            m1_structural_violations += 1;
        }
        if !m1_fin_sub_ok {
            m1_finite_subsumption_violations += 1;
        }

        let indep_dom_ok = min_zero.m2_finite_domain_irredundant
            && min_may.m2_finite_domain_irredundant
            && min_cond.m2_finite_domain_irredundant;
        let indep_tgt_ok = min_cond.m2_finite_target_irredundant;
        if indep_dom_ok {
            m2_indep_domain_irredundant_count += 1;
        }
        if indep_tgt_ok {
            m2_indep_target_irredundant_count += 1;
        }

        let grimsel_claimed_m2 = zero_res.global_minimality_certified
            && may_proj_res.global_minimality_certified
            && cond_res.global_minimality_certified;
        if grimsel_claimed_m2 {
            m2_grimsel_claimed_certified_count += 1;
        }

        let mut outside_grid_only = false;
        let mut unexplained_m2_gap = false;
        if grimsel_claimed_m2 && !indep_dom_ok {
            if policy_excl_omega_ok && policy_excl_t_ok {
                outside_grid_only = true;
                m2_certified_only_outside_finite_grid_count += 1;
            } else {
                unexplained_m2_gap = true;
                m2_unexplained_discrepancy_count += 1;
            }
        }

        // Independent TargetAllow M2 check on Cat 8 overlapping-rule suite
        let mut target_mode_indep_ok: Option<bool> = None;
        if c.category == "cat8_m1_m2_minimality" {
            m2_target_allow_mode_checked += 1;
            let budget_target = AccessSummaryBudget {
                minimality_mode: MinimalityMode::TargetAllow,
                ..budget_proj.clone()
            };
            let target_cond_all = summarize_access(&bundle, SigmaKind::Cond, &budget_target, cfg)
                .await
                .unwrap_or_else(|e| panic!("TargetAllow Sigma_cond {}: {e}", c.id));
            let t_cond = find_transfer(&target_cond_all, SigmaKind::Cond);
            let t_psets: Vec<CedarPolicySet> = t_cond
                .cubes
                .iter()
                .map(|cube| compile_cube_static_policy(&t_cond.env.action, cube))
                .collect();
            let mut t_covs = vec![vec![false; num_pairs]; t_psets.len()];
            for (ri, creq) in cedar_reqs.iter().enumerate() {
                let st_hits: Vec<bool> = t_psets
                    .iter()
                    .map(|p| eval_cedar_pset(p, creq, &entities))
                    .collect();
                for (hi, hist) in hists.iter().enumerate() {
                    let idx = ri * num_h + hi;
                    let lvals = &leaf_truth_pair[idx];
                    for (ci, cube) in t_cond.cubes.iter().enumerate() {
                        if st_hits[ci]
                            && eval_cube_temporal_predicates_strict(
                                &bundle, cube, lvals, hist, &reqs[ri], current_ts, c.pinned,
                            )
                        {
                            t_covs[ci][idx] = true;
                        }
                    }
                }
            }
            let t_min = evaluate_independent_m1_m2(
                &t_cond.cubes,
                &cond_trace.dimensions,
                &t_covs,
                &truth_pair,
            );
            if t_min.m2_finite_target_irredundant {
                m2_target_allow_mode_indep_ok += 1;
            }
            target_mode_indep_ok = Some(t_min.m2_finite_target_irredundant);
        }

        total_zero_fn += zero_fn;
        total_may_fn += may_fn;
        total_cond_fn += cond_fn;
        total_ceiling_fn += ceil_fn;
        total_proj_set_deviations += proj_deviations;

        sum_zero_extra += zero_extra;
        sum_zero_denied += zero_denied;
        sum_may_extra += may_extra;
        sum_may_denied += may_denied;
        sum_cond_extra += cond_extra;
        sum_cond_denied += cond_denied;
        sum_ceil_vs_may_extra += ceil_vs_may_extra;
        sum_ceil_vs_may_denied += ceil_vs_may_denied;
        sum_ceil_vs_pair_extra += ceil_vs_pair_extra;
        sum_ceil_vs_pair_denied += ceil_vs_pair_denied;
        sum_inherent_hist_erasure_extra += inherent_hist_erasure_extra;
        sum_always_denied_req_ceil_extra += always_denied_req_ceil_extra;

        let cat_acc = by_category
            .entry(c.category.to_string())
            .or_insert((0, 0, 0, 0, 0, 0, 0, 0, 0));
        cat_acc.0 += 1;
        cat_acc.1 += zero_fn + may_fn + cond_fn + ceil_fn;
        cat_acc.2 += proj_deviations;
        cat_acc.3 += cond_extra;
        cat_acc.4 += cond_denied;
        cat_acc.5 += ceil_vs_pair_extra;
        cat_acc.6 += ceil_vs_pair_denied;
        cat_acc.7 += inherent_hist_erasure_extra;
        cat_acc.8 += always_denied_req_ceil_extra;

        rows.push(json!({
            "id": c.id,
            "category": c.category,
            "is_pure_cedar": is_pure_cedar,
            "finite_domain": {
                "alphabet": c.alphabet,
                "token_count": token_count,
                "max_history_len": max_hist_len,
                "requests": num_r,
                "histories": num_h,
                "pairs_exhaustive": num_pairs,
            },
            "cubes": {
                "zero": zero_res.cubes.len(),
                "may_proj": may_proj_res.cubes.len(),
                "may_direct": may_direct_res.cubes.len(),
                "cond": cond_res.cubes.len(),
            },
            "queries": {
                "may_direct": may_direct_res.queries_used,
                "may_proj": may_proj_res.queries_used,
                "cond": cond_res.queries_used,
                "zero": zero_res.queries_used,
                "may_mechanism": may_mechanism,
            },
            "false_negatives": {
                "zero": zero_fn,
                "may": may_fn,
                "cond": cond_fn,
                "ceiling": ceil_fn,
            },
            "exact_integer_pair_attribution": {
                "total_denied_pairs": ceil_vs_pair_denied,
                "ceiling_total_extra_allow_pairs": ceil_vs_pair_extra,
                "ceiling_total_extra_allow_rate": rate_opt(ceil_vs_pair_extra, ceil_vs_pair_denied),
                "inherent_history_erasure_extra_allow_pairs": inherent_hist_erasure_extra,
                "inherent_history_erasure_rate": rate_opt(inherent_hist_erasure_extra, ceil_vs_pair_denied),
                "always_denied_request_ceiling_extra_allow_pairs": always_denied_req_ceil_extra,
                "always_denied_request_ceiling_extra_allow_rate": rate_opt(always_denied_req_ceil_extra, ceil_vs_pair_denied),
                "sigma_cond_extra_allow_pairs": cond_extra,
                "sigma_cond_extra_allow_rate": rate_opt(cond_extra, cond_denied),
            },
            "ceiling_vs_sigma_may_request_diff": {
                "requests_checked": num_r,
                "ceiling_only_requests": ceiling_only_reqs,
                "sigma_may_only_requests": sigma_may_only_reqs,
                "exact_set_match": exact_set_match,
            },
            "overapprox_extra_allow_rate": {
                "sigma_zero": rate_opt(zero_extra, zero_denied),
                "sigma_may": rate_opt(may_extra, may_denied),
                "sigma_cond": rate_opt(cond_extra, cond_denied),
                "ceiling_vs_may_static": rate_opt(ceil_vs_may_extra, ceil_vs_may_denied),
                "ceiling_vs_full_pairs": rate_opt(ceil_vs_pair_extra, ceil_vs_pair_denied),
            },
            "minimality_independent": {
                "m1_structural_antichain_ok": m1_struct_ok,
                "m1_finite_subsumption_ok": m1_fin_sub_ok,
                "m2_finite_domain_irredundant": indep_dom_ok,
                "m2_finite_target_irredundant_cond": indep_tgt_ok,
                "m2_target_allow_mode_finite_irredundant": target_mode_indep_ok,
                "m2_grimsel_claimed_certified": grimsel_claimed_m2,
                "m2_certified_only_outside_finite_grid": outside_grid_only,
                "m2_unexplained_discrepancy": unexplained_m2_gap,
                "m2_independent_excl_omega_ok": policy_excl_omega_ok,
                "m2_independent_excl_t_ok": policy_excl_t_ok,
                "m2_independent_excl_violations": policy_excl_violations,
                "cubes_missing_finite_domain_excl_cond": min_cond.cubes_missing_finite_domain_excl,
                "cubes_missing_finite_target_excl_cond": min_cond.cubes_missing_finite_target_excl,
            },
            "projection_set_deviations": proj_deviations,
            "projection_symbolic_equivalent": sym_proj_equiv,
            "projection_symbolic_error": sym_proj_error,
            "ceiling_strict_valid": ceiling_pset_opt.is_some(),
            "ceiling_error": ceiling_error,
        }));
    }

    // Run targeted expanded finite-domain grid checks for c7_05 & c8_11 if present in `cases`
    let (targeted_m2_grid_checks, targeted_closed_ids) =
        run_targeted_m2_grid_checks(cases, &cedar_schema, cfg).await;
    let m2_combined_finite_grid_closed_count =
        m2_indep_domain_irredundant_count + targeted_closed_ids.len();

    // Hard unified denominator & exact integer partition assertions
    assert_eq!(
        ceiling_export_failed_count
            + ceiling_parse_failed_count
            + ceiling_strict_validation_failed_count,
        0,
        "T03-09: all Baseline 3 ceilings must export & pass strict Cedar validation for unified RQ7 denominators"
    );
    assert_eq!(
        sum_ceil_vs_may_denied, sum_may_denied,
        "T03-09: ceiling_vs_may and sigma_may MUST share identical denied-point denominators"
    );
    assert_eq!(
        sum_ceil_vs_pair_denied, sum_cond_denied,
        "T03-09: ceiling_vs_full_pairs and sigma_cond MUST share identical denied-pair denominators"
    );
    assert_eq!(
        sum_inherent_hist_erasure_extra + sum_always_denied_req_ceil_extra,
        sum_ceil_vs_pair_extra,
        "global inherent_history_erasure + always_denied_request_ceiling MUST equal ceiling_total_extra_allow_pairs"
    );
    assert!(
        sum_zero_denied > 0 && sum_may_denied > 0 && sum_cond_denied > 0,
        "T03-09: RQ7 aggregate denominators must be strictly positive"
    );
    if check_symbolic_proj_equiv {
        assert_eq!(
            total_proj_sym_checked,
            cases.len(),
            "T03-09: symbolic Theorem 3.4 equivalence must be checked on every policy"
        );
    }

    let by_cat_json: BTreeMap<String, JsonValue> = by_category
        .into_iter()
        .map(|(k, (cnt, fns, pdev, ce, cd, pe, pd, inh, alw))| {
            assert_eq!(inh + alw, pe, "category {k} integer partition mismatch");
            (
                k,
                json!({
                    "policies": cnt,
                    "false_negatives": fns,
                    "projection_deviations": pdev,
                    "total_denied_pairs": pd,
                    "sigma_cond_extra_allow_pairs": ce,
                    "sigma_cond_extra_allow_rate": rate_opt(ce, cd),
                    "ceiling_total_extra_allow_pairs": pe,
                    "ceiling_full_pair_extra_allow_rate": rate_opt(pe, pd),
                    "inherent_history_erasure_extra_allow_pairs": inh,
                    "inherent_history_erasure_rate": rate_opt(inh, pd),
                    "always_denied_request_ceiling_extra_allow_pairs": alw,
                    "always_denied_request_ceiling_extra_allow_rate": rate_opt(alw, pd),
                }),
            )
        })
        .collect();

    let agg_cond_rate = rate_opt(sum_cond_extra, sum_cond_denied);
    let agg_may_rate = rate_opt(sum_may_extra, sum_may_denied);
    let agg_ceil_may_rate = rate_opt(sum_ceil_vs_may_extra, sum_ceil_vs_may_denied);
    let agg_ceil_pair_rate = rate_opt(sum_ceil_vs_pair_extra, sum_ceil_vs_pair_denied);
    let agg_inherent_rate = rate_opt(sum_inherent_hist_erasure_extra, sum_ceil_vs_pair_denied);
    let agg_always_denied_ceil_rate =
        rate_opt(sum_always_denied_req_ceil_extra, sum_ceil_vs_pair_denied);
    let fn_total = total_zero_fn + total_may_fn + total_cond_fn + total_ceiling_fn;

    json!({
        "baseline": "Baseline 3: 100%-Exhaustive Small Finite-Domain Ground-Truth Oracle",
        "total_policies": cases.len(),
        "totals": {
            "exhaustive_pairs_evaluated": total_pairs_checked,
            "false_negatives_total": fn_total,
            "false_negatives_zero": total_zero_fn,
            "false_negatives_may": total_may_fn,
            "false_negatives_cond": total_cond_fn,
            "false_negatives_ceiling": total_ceiling_fn,
            "m1_structural_antichain_violations": m1_structural_violations,
            "m1_finite_subsumption_violations_base_grid": m1_finite_subsumption_violations,
            "m2_independent_finite_domain_irredundant_count": m2_indep_domain_irredundant_count,
            "m2_independent_finite_domain_irredundant_rate": rate_opt(m2_indep_domain_irredundant_count, cases.len()),
            "m2_combined_finite_grid_closed_count": m2_combined_finite_grid_closed_count,
            "m2_combined_finite_grid_closed_rate": rate_opt(m2_combined_finite_grid_closed_count, cases.len()),
            "m2_independent_finite_target_irredundant_cond_count": m2_indep_target_irredundant_count,
            "m2_independent_target_allow_mode_ok": m2_target_allow_mode_indep_ok,
            "m2_independent_target_allow_mode_checked": m2_target_allow_mode_checked,
            "m2_grimsel_claimed_certified_count": m2_grimsel_claimed_certified_count,
            "m2_certified_only_outside_finite_grid_count": m2_certified_only_outside_finite_grid_count,
            "m2_independent_excl_verified_count": m2_independent_excl_verified_count,
            "m2_independent_excl_omega_verified_count": m2_independent_excl_omega_verified_count,
            "m2_independent_excl_t_verified_count": m2_independent_excl_t_verified_count,
            "m2_independent_excl_violations": m2_independent_excl_violations,
            "m2_independent_excl_cubes_total": m2_independent_excl_cubes_total,
            "m2_independent_excl_cubes_verified": m2_independent_excl_cubes_verified,
            "m2_unexplained_discrepancy_count": m2_unexplained_discrepancy_count,
            "zero_query_projection_fired_count": zero_query_proj_fired_count,
            "pure_cedar_reuse_count": pure_cedar_reuse_count,
            "direct_may_fallback_count": direct_may_fallback_count,
            "projection_set_deviations": total_proj_set_deviations,
            "projection_symbolic_checked_count": total_proj_sym_checked,
            "projection_symbolic_deviations": total_proj_sym_deviations,
            "temporal_proj_direct_may_queries": temporal_proj_direct_may_queries,
            "temporal_proj_projected_may_queries": temporal_proj_projected_may_queries,
            "temporal_projection_query_savings": temporal_proj_direct_may_queries.saturating_sub(temporal_proj_projected_may_queries),
            "ceiling_exported_and_strict_valid_count": ceiling_exported_count,
            "ceiling_export_failed_count": ceiling_export_failed_count,
            "ceiling_parse_failed_count": ceiling_parse_failed_count,
            "ceiling_strict_validation_failed_count": ceiling_strict_validation_failed_count,
        },
        "overapprox_precision_rq7": {
            "unified_policy_denominator_count": cases.len(),
            "total_denied_pairs": sum_ceil_vs_pair_denied,
            "ceiling_total_extra_allow_pairs": sum_ceil_vs_pair_extra,
            "ceiling_total_extra_allow_rate": agg_ceil_pair_rate,
            "inherent_history_erasure_extra_allow_pairs": sum_inherent_hist_erasure_extra,
            "inherent_history_erasure_rate": agg_inherent_rate,
            "always_denied_request_ceiling_extra_allow_pairs": sum_always_denied_req_ceil_extra,
            "always_denied_request_ceiling_extra_allow_rate": agg_always_denied_ceil_rate,
            "exact_integer_partition_verified": sum_inherent_hist_erasure_extra + sum_always_denied_req_ceil_extra == sum_ceil_vs_pair_extra,
            "sigma_cond_extra_allow_pairs": sum_cond_extra,
            "sigma_cond_extra_allow_rate": agg_cond_rate,
            "direct_ceiling_vs_sigma_may_request_diff": {
                "ceiling_only_requests_total": ceiling_only_requests_total,
                "sigma_may_only_requests_total": sigma_may_only_requests_total,
                "exact_set_match_policies_count": exact_set_match_policies_count,
                "exact_set_match_policies_rate": rate_opt(exact_set_match_policies_count, cases.len()),
            },
            "denied_counts": {
                "sigma_zero_denied": sum_zero_denied,
                "sigma_may_denied": sum_may_denied,
                "sigma_cond_denied": sum_cond_denied,
                "ceiling_vs_may_denied": sum_ceil_vs_may_denied,
                "ceiling_vs_full_pair_denied": sum_ceil_vs_pair_denied,
            },
            "sigma_zero_extra_allow_rate": rate_opt(sum_zero_extra, sum_zero_denied),
            "sigma_may_extra_allow_rate": agg_may_rate,
            "ceiling_vs_may_static_extra_allow_rate": agg_ceil_may_rate,
        },
        "targeted_m2_grid_checks": targeted_m2_grid_checks,
        "by_category": by_cat_json,
        "policies": rows,
    })
}

// ---------------------------------------------------------------------------
// Section 6: Unified RQ5/RQ6/RQ7 Assembly, Full #[ignore] Suite & Unit/Smoke Tests
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn assemble_baselines_report(
    env: JsonValue,
    external_corpus: JsonValue,
    heartbeat_defect_case_study: JsonValue,
    strands_box_shadowed_forbid_audit: JsonValue,
    synthetic_variants: JsonValue,
    baseline1: JsonValue,
    baseline2: JsonValue,
    baseline3: JsonValue,
) -> JsonValue {
    let rq5_summary = json!({
        "research_question": "RQ5: Additional global unbounded properties proved over upstream cedar-policy-symcc (Baseline 1) and fixed-K BMC (Baseline 2)",
        "vs_upstream_cedar_symcc_and_internal_static_sa": {
            "static_common_fragment_total_cases": baseline1["static_common_fragment"]["total_cases"],
            "static_common_fragment_agreement_count": baseline1["static_common_fragment"]["exact_agreement_count"],
            "static_common_fragment_agreement_rate": baseline1["static_common_fragment"]["exact_agreement_rate"],
            "static_grimsel_vs_symcc_median_overhead_ms": baseline1["static_common_fragment"]["grimsel_vs_symcc_median_overhead_ms"],
            "static_grimsel_vs_symcc_median_overhead_ratio": baseline1["static_common_fragment"]["grimsel_vs_symcc_median_overhead_ratio"],
            "temporal_cases_total": baseline1["temporal_vs_stripped_static"]["total_cases"],
            "grimsel": baseline1["temporal_vs_stripped_static"]["grimsel"],
            "upstream_cedar_symcc_stripped": baseline1["temporal_vs_stripped_static"]["upstream_cedar_symcc_stripped"],
        },
        "vs_fixed_k_bmc": baseline2["summary"],
    });

    let ext_sum = &external_corpus["summary"];
    let rq6_summary = json!({
        "research_question": "RQ6: Support rate, certified routing coverage, strict ceiling validation, complete defect warnings, and upstream defect audits on independent external AWS/Dogwood policies",
        "analysis_yield_count": ext_sum["analysis_yield_count"],
        "analysis_yield_rate_of_compiled": ext_sum["analysis_yield_rate_of_compiled"],
        "certified_upstream_defect_count": ext_sum["certified_upstream_defect_count"],
        "fixture_context_defect_count": ext_sum["fixture_context_defect_count"],
        "cold_start_separation_count": ext_sum["cold_start_separation_count"],
        "defect_check_completed_total": ext_sum["defect_check_completed_total"],
        "defect_check_inconclusive_total": ext_sum["defect_check_inconclusive_total"],
        "defect_check_inconclusive_rate": ext_sum["defect_check_inconclusive_rate"],
        "independent_external_corpus": ext_sum,
        "defect_case_studies": {
            "heartbeat_defect_case_study": {
                "case_id": heartbeat_defect_case_study["case_id"],
                "classification": heartbeat_defect_case_study["classification"],
                "before_has_unbounded_unsat_guard": heartbeat_defect_case_study["before_repair"]["has_unbounded_unsatisfiable_temporal_guard"],
                "after_defect_count": heartbeat_defect_case_study["after_repair"]["defect_count"],
                "after_unbounded_certified": heartbeat_defect_case_study["after_repair"]["unbounded_certified"],
            },
            "strands_box_shadowed_forbid_audit": {
                "case_id": strands_box_shadowed_forbid_audit["case_id"],
                "finding_classification": strands_box_shadowed_forbid_audit["finding_classification"],
                "variant_a_reports_shadowed_forbid": strands_box_shadowed_forbid_audit["variant_a_original_fixture_without_mcp_outbox_spawn"]["reports_shadowed_forbid_on_target"],
                "variant_b_reports_shadowed_forbid": strands_box_shadowed_forbid_audit["variant_b_complete_profile_with_mcp_outbox_spawn"]["reports_shadowed_forbid_on_target"],
                "b_differs_from_c_verified_replay": strands_box_shadowed_forbid_audit["semantic_comparison_b_vs_c"]["b_differs_from_c_verified_replay"],
            },
        },
        "systematic_synthetic_variants_separate": {
            "evaluation_role": synthetic_variants["evaluation_role"],
            "total_variants": synthetic_variants["total_variants"],
            "compile_rate": synthetic_variants["compile_rate"],
            "unbounded_certified_rate": synthetic_variants["unbounded_certified_rate"],
            "tier_distribution": synthetic_variants["tier_distribution"],
            "fragment_distribution": synthetic_variants["fragment_distribution"],
            "solver_stress_count": synthetic_variants["solver_stress_subset"]["count"],
            "solver_stress_route_coverage": synthetic_variants["solver_stress_subset"]["route_coverage"],
            "solver_stress_latency_ms": synthetic_variants["solver_stress_subset"]["latency_ms"],
        },
    });

    let rq7_summary = json!({
        "research_question": "RQ7: Exact integer over-approximation attribution, direct ceiling/Sigma_may request diff, and 100% independent M2 exclusivity verification",
        "exhaustive_oracle_totals": baseline3["totals"],
        "precision_and_slack_attribution": baseline3["overapprox_precision_rq7"],
        "targeted_m2_grid_checks": baseline3["targeted_m2_grid_checks"],
        "by_category": baseline3["by_category"],
    });

    json!({
        "schema_version": "2.0.0",
        "environment": env,
        "rq5_summary": rq5_summary,
        "rq6_summary": rq6_summary,
        "rq7_summary": rq7_summary,
        "external_corpus": external_corpus,
        "heartbeat_defect_case_study": heartbeat_defect_case_study,
        "strands_box_shadowed_forbid_audit": strands_box_shadowed_forbid_audit,
        "synthetic_variants": synthetic_variants,
        "baseline1_upstream_symcc_and_internal_static_sa": baseline1,
        "baseline2_fixed_k_bmc": baseline2,
        "baseline3_small_domain_exhaustive_oracle": baseline3,
    })
}

fn write_json_atomic(path: &Path, value: &JsonValue) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create output parent directory");
    }
    let body = serde_json::to_string_pretty(value).expect("serialize baselines json");
    fs::write(path, format!("{body}\n"))
        .unwrap_or_else(|e| panic!("write {}: {e}", path.display()));
}

/// Full baseline & external corpus evaluation suite.
/// Hard-asserts `min_runs >= 5` and `warmup_runs >= 1` (`EVAL_SMOKE=1` is rejected here).
/// Writes structured JSON to `$GRIMSEL_BASELINES_OUT` if set, otherwise
/// `docs/benchmarks/baselines.json`.
#[tokio::test]
#[ignore]
async fn eval_all_baselines_and_export_json() {
    let total_t0 = Instant::now();
    let sampling = EvalSamplingConfig::from_env();
    assert!(
        !sampling.is_smoke && sampling.warmup_runs >= 1 && sampling.min_runs >= 5,
        "Formal --ignored evaluation requires warmup_runs >= 1 and EVAL_MIN_RUNS >= 5 (got {:?}); do not set EVAL_SMOKE=1",
        sampling
    );
    let cfg = eval_config();
    let env = capture_environment(cfg.solver_timeout_ms, sampling);

    let s1_t0 = Instant::now();
    println!(
        "=== [R2] 1/7 Evaluating Independent External AWS/Dogwood Corpus (40 compilable, multi-sample) ==="
    );
    let manifest = load_external_manifest();
    let external_corpus = evaluate_external_corpus(&manifest.entries, &cfg, sampling, true).await;
    println!(
        "External corpus ({:.1}s): compiled {}/{}, unbounded {}/{}, yield {}/{}, warnings={} (inc={}/{}), wall_median={}",
        s1_t0.elapsed().as_secs_f64(),
        external_corpus["summary"]["compiled_count"],
        external_corpus["summary"]["total_entries"],
        external_corpus["summary"]["unbounded_certified_count"],
        external_corpus["summary"]["compiled_count"],
        external_corpus["summary"]["analysis_yield_count"],
        external_corpus["summary"]["compiled_count"],
        external_corpus["summary"]["defect_raw_warnings_total"],
        external_corpus["summary"]["defect_check_inconclusive_total"],
        external_corpus["summary"]["defect_check_total"],
        external_corpus["summary"]["per_policy_wall_clock_ms"]["median_ms"],
    );

    let s2_t0 = Instant::now();
    println!(
        "=== 2/7 Running Deep Audits (Heartbeat 3-Trace + Repair, Strands Box 3-Way Audit) ==="
    );
    let heartbeat_defect_case_study = evaluate_heartbeat_defect_case_study(&cfg).await;
    let strands_box_shadowed_forbid_audit = evaluate_strands_box_shadowed_forbid_audit(&cfg).await;
    println!(
        "Deep audits ({:.1}s): heartbeat={}, strands_box={}",
        s2_t0.elapsed().as_secs_f64(),
        heartbeat_defect_case_study["classification"],
        strands_box_shadowed_forbid_audit["finding_classification"],
    );

    let s3_t0 = Instant::now();
    println!(
        "=== [R2] 3/7 Evaluating 320 Synthetic Variants (routing-only) + 64 Stress Samples (multi-sample) ==="
    );
    let variants = generate_320_synthetic_variants();
    let synthetic_variants = evaluate_synthetic_variants(&variants, &cfg, sampling, true).await;
    println!(
        "Synthetic variants ({:.1}s): compiled {}/{}, unbounded {}/{}, stress count {}",
        s3_t0.elapsed().as_secs_f64(),
        synthetic_variants["compiled_count"],
        synthetic_variants["total_variants"],
        synthetic_variants["unbounded_certified_count"],
        synthetic_variants["compiled_count"],
        synthetic_variants["solver_stress_subset"]["count"],
    );

    let s4_t0 = Instant::now();
    println!(
        "=== [R2] 4/7 Running Baseline 1 (36 Static SymCC + 11 Temporal Cases, multi-sample) ==="
    );
    let baseline1 = evaluate_baseline1(&cfg, sampling, None).await;
    println!(
        "Baseline 1 ({:.1}s): static agree {}/{}, temporal grimsel proofs={}, ce={}, symcc_transformed_ok={}/{}",
        s4_t0.elapsed().as_secs_f64(),
        baseline1["static_common_fragment"]["exact_agreement_count"],
        baseline1["static_common_fragment"]["total_cases"],
        baseline1["temporal_vs_stripped_static"]["grimsel"]["positive_unbounded_proofs_count"],
        baseline1["temporal_vs_stripped_static"]["grimsel"]["replayed_counterexamples_count"],
        baseline1["temporal_vs_stripped_static"]["upstream_cedar_symcc_stripped"]["upstream_symcc_correct_on_transformed_static_problem_count"],
        baseline1["temporal_vs_stripped_static"]["total_cases"],
    );

    let s5_t0 = Instant::now();
    println!(
        "=== [R2] 5/7 Running Baseline 2 (Fixed-K BMC K in {{2,4,8,16,20,32}}, multi-sample) ==="
    );
    let baseline2 = evaluate_baseline2(&cfg, &BMC_KS, sampling, None).await;
    println!(
        "Baseline 2 ({:.1}s): grimsel inv={}/{}, ce={}/{}",
        s5_t0.elapsed().as_secs_f64(),
        baseline2["summary"]["grimsel"]["invariants_globally_proved"],
        baseline2["summary"]["invariants_total"],
        baseline2["summary"]["grimsel"]["replayed_counterexample_count"],
        baseline2["summary"]["counterexamples_total"],
    );

    let s6_t0 = Instant::now();
    println!(
        "=== [R2] 6/7 Running Baseline 3 (108-Policy Exhaustive Oracle + Excl + Targeted M2 Grids) ==="
    );
    let oracle_cases = generate_108_oracle_policies();
    let baseline3 = evaluate_baseline3_oracle(&oracle_cases, &cfg, true).await;
    println!(
        "Baseline 3 ({:.1}s): pairs={}, fn={}, excl_verified={}/{}, combined_grid_closed={}/{}, inherent_rate={}, always_denied_ceil_rate={}",
        s6_t0.elapsed().as_secs_f64(),
        baseline3["totals"]["exhaustive_pairs_evaluated"],
        baseline3["totals"]["false_negatives_total"],
        baseline3["totals"]["m2_independent_excl_verified_count"],
        baseline3["total_policies"],
        baseline3["totals"]["m2_combined_finite_grid_closed_count"],
        baseline3["total_policies"],
        baseline3["overapprox_precision_rq7"]["inherent_history_erasure_rate"],
        baseline3["overapprox_precision_rq7"]["always_denied_request_ceiling_extra_allow_rate"],
    );

    // Hard soundness, completeness, and audit invariants
    assert_eq!(
        external_corpus["summary"]["sa_failed_count"].as_u64(),
        Some(0)
    );
    assert_eq!(
        external_corpus["summary"]["ceiling_failed_count"].as_u64(),
        Some(0)
    );
    assert_eq!(
        external_corpus["summary"]["analysis_yield_count"].as_u64(),
        Some(40)
    );
    assert_eq!(
        baseline1["static_common_fragment"]["exact_agreement_count"].as_u64(),
        Some(36),
        "All 36 static common cases must agree 100% with upstream SymCC and ground truth"
    );
    assert_eq!(
        baseline1["temporal_vs_stripped_static"]["grimsel"]["positive_unbounded_proofs_count"]
            .as_u64(),
        Some(9)
    );
    assert_eq!(
        baseline1["temporal_vs_stripped_static"]["grimsel"]["replayed_counterexamples_count"]
            .as_u64(),
        Some(2)
    );
    assert_eq!(
        baseline1["temporal_vs_stripped_static"]["grimsel"]["unsound_count"].as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline1["temporal_vs_stripped_static"]["upstream_cedar_symcc_stripped"]
            ["upstream_symcc_correct_on_transformed_static_problem_count"]
            .as_u64(),
        Some(11)
    );
    assert_eq!(
        baseline3["totals"]["false_negatives_total"].as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["totals"]["projection_set_deviations"].as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["totals"]["projection_symbolic_deviations"].as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["totals"]["m1_structural_antichain_violations"].as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["totals"]["m2_unexplained_discrepancy_count"].as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["totals"]["m2_independent_excl_violations"].as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["totals"]["m2_independent_excl_verified_count"].as_u64(),
        Some(108)
    );
    assert_eq!(
        baseline3["totals"]["m2_combined_finite_grid_closed_count"].as_u64(),
        Some(108)
    );
    assert_eq!(
        baseline3["overapprox_precision_rq7"]["exact_integer_partition_verified"].as_bool(),
        Some(true)
    );
    assert_eq!(
        baseline3["overapprox_precision_rq7"]["direct_ceiling_vs_sigma_may_request_diff"]
            ["ceiling_only_requests_total"]
            .as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["overapprox_precision_rq7"]["direct_ceiling_vs_sigma_may_request_diff"]
            ["sigma_may_only_requests_total"]
            .as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["overapprox_precision_rq7"]["direct_ceiling_vs_sigma_may_request_diff"]
            ["exact_set_match_policies_count"]
            .as_u64(),
        Some(108)
    );
    assert!(
        baseline3["totals"]["zero_query_projection_fired_count"]
            .as_u64()
            .unwrap_or(0)
            >= 90
    );

    println!(
        "=== [R2] 7/7 Assembling & Exporting Report (total elapsed {:.1}s) ===",
        total_t0.elapsed().as_secs_f64()
    );
    let report = assemble_baselines_report(
        env,
        external_corpus,
        heartbeat_defect_case_study,
        strands_box_shadowed_forbid_audit,
        synthetic_variants,
        baseline1,
        baseline2,
        baseline3,
    );

    let out_path = match std::env::var("GRIMSEL_BASELINES_OUT") {
        Ok(p) if !p.trim().is_empty() => PathBuf::from(p),
        _ => repo_root().join("docs/benchmarks/baselines.json"),
    };
    write_json_atomic(&out_path, &report);
    println!(
        "Wrote full baselines report to {} (total {:.1}s)",
        out_path.display(),
        total_t0.elapsed().as_secs_f64()
    );
}

// ---------------------------------------------------------------------------
// Normal Fast Unit & Smoke Tests (run by default `cargo test --test eval_baselines`)
// ---------------------------------------------------------------------------

#[test]
fn unit_external_corpus_manifest_and_compilation() {
    let manifest = load_external_manifest();
    assert_eq!(manifest.corpus, "external_aws_agentcore");
    assert_eq!(manifest.total_entries, manifest.entries.len());
    assert_eq!(manifest.total_entries, 43);
    assert!(
        manifest.distinct_logical_policies >= 20,
        "must import >= 20 independent external policies, got {}",
        manifest.distinct_logical_policies
    );
    assert!(
        manifest
            .companion_audit_fixtures
            .iter()
            .any(|f| f.id == "ac_strands_box_exfiltration_with_profile_spawn"
                && f.excluded_from_primary_43_corpus),
        "manifest must explicitly declare companion Strands Box complete-profile audit fixture"
    );

    let cfg = eval_config();
    let mut compiled = 0usize;
    let mut failed = 0usize;
    let mut patterns = BTreeSet::new();
    let mut source_groups = BTreeSet::new();
    let mut frag_hits = BTreeSet::new();

    for entry in &manifest.entries {
        assert!(
            !entry.source_url.is_empty(),
            "missing source_url for {}",
            entry.id
        );
        assert!(
            !entry.source_commit.is_empty(),
            "missing source_commit for {}",
            entry.id
        );
        assert!(
            !entry.source_path.is_empty(),
            "missing source_path for {}",
            entry.id
        );
        patterns.insert(entry.pattern.clone());
        source_groups.insert(entry.source_group.clone());

        let res = compile_external_entry(entry, &cfg);
        assert_eq!(
            res.is_ok(),
            entry.expected_compiles,
            "unexpected compile outcome for {} (expected {}): {:?}",
            entry.id,
            entry.expected_compiles,
            res.err()
        );
        if let Ok((bundle, _)) = res {
            compiled += 1;
            let cert = classify_bundle(&bundle, &cfg).expect("classify external policy");
            frag_hits.insert(fragment_name(cert.fragment.as_ref()));
        } else {
            failed += 1;
        }
    }

    assert_eq!(
        compiled, 40,
        "expected exactly 40 compilable external policies, got {compiled}"
    );
    assert_eq!(
        failed, 3,
        "expected exactly 3 documented verbatim compile failures"
    );
    assert_eq!(
        source_groups.len(),
        5,
        "expected all 5 independent external source groups"
    );
    assert!(
        frag_hits.contains("FlatMultiplicity") && frag_hits.contains("BapaDistinct"),
        "external corpus must trigger multiple decidable fragments, got {frag_hits:?}"
    );
}

#[test]
fn unit_synthetic_320_variants_compile_and_route_coverage() {
    let variants = generate_320_synthetic_variants();
    assert_eq!(variants.len(), 320);

    let base_cfg = eval_config();
    let mut frag_hits: BTreeMap<String, usize> = BTreeMap::new();
    let mut tier_hits: BTreeMap<String, usize> = BTreeMap::new();
    for v in &variants {
        let cfg = AnalysisConfig {
            clock: v.clock,
            ..base_cfg.clone()
        };
        let bundle = compile_dogwood(&v.schema, v.event_schema.as_deref(), None, &v.policy, &cfg)
            .unwrap_or_else(|e| panic!("synthetic variant {} failed to compile: {e}", v.id));
        assert_eq!(
            bundle.lowered().as_cedar().policies().count(),
            v.expected_rule_count,
            "rule count mismatch on {}",
            v.id
        );
        let cert = classify_bundle(&bundle, &cfg).expect("classify variant");
        *tier_hits.entry(tier_name(cert.tier)).or_insert(0) += 1;
        *frag_hits
            .entry(fragment_name(cert.fragment.as_ref()))
            .or_insert(0) += 1;
    }

    for expected_frag in [
        "FlatMultiplicity",
        "BapaDistinct",
        "SmallTraceMem0",
        "PropositionalClockMonitor",
        "HorizonDensityBounded",
    ] {
        assert!(
            frag_hits.contains_key(expected_frag),
            "variants must hit {expected_frag}: {frag_hits:?}"
        );
    }
    assert!(
        tier_hits.keys().any(|k| k.starts_with("Tier3BoundedK")),
        "variants must also include Tier3BoundedK fallback cases: {tier_hits:?}"
    );
}

#[tokio::test]
async fn unit_p0_3_heartbeat_defect_case_study() {
    let cfg = eval_config();
    let res = evaluate_heartbeat_defect_case_study(&cfg).await;
    assert_eq!(res["classification"], "certified_upstream_semantic_defect");
    assert_eq!(
        res["before_repair"]["has_unbounded_unsatisfiable_temporal_guard"].as_bool(),
        Some(true)
    );
    assert_eq!(res["after_repair"]["defect_count"].as_u64(), Some(0));
    assert_eq!(res["after_repair"]["warning_count"].as_u64(), Some(0));
    assert_eq!(
        res["after_repair"]["unbounded_certified"].as_bool(),
        Some(true)
    );
    assert_eq!(
        res["after_repair"]["always_denies_status"],
        "CounterexampleVerifiedReplay"
    );
}

#[tokio::test]
async fn unit_p0_3_strands_box_three_way_audit() {
    let cfg = eval_config();
    let res = evaluate_strands_box_shadowed_forbid_audit(&cfg).await;
    assert_eq!(res["finding_classification"], "fixture_context_omission");
    assert_eq!(
        res["variant_a_original_fixture_without_mcp_outbox_spawn"]
            ["reports_shadowed_forbid_on_target"]
            .as_bool(),
        Some(true)
    );
    assert_eq!(
        res["variant_b_complete_profile_with_mcp_outbox_spawn"]
            ["reports_shadowed_forbid_on_target"]
            .as_bool(),
        Some(false)
    );
    assert_eq!(
        res["semantic_comparison_b_vs_c"]["b_differs_from_c_verified_replay"].as_bool(),
        Some(true)
    );
}

#[tokio::test]
async fn unit_baseline1_static_sa_and_symcc_sanity() {
    let cfg = eval_config();
    let res = evaluate_baseline1(&cfg, EvalSamplingConfig::smoke(), None).await;
    assert_eq!(
        res["static_common_fragment"]["total_cases"].as_u64(),
        Some(36)
    );
    assert_eq!(
        res["static_common_fragment"]["exact_agreement_count"].as_u64(),
        Some(36),
        "Grimsel must agree 100% with upstream cedar-policy-symcc and ground truth on all 36 static cases: {res}"
    );
    assert_eq!(
        res["temporal_vs_stripped_static"]["grimsel"]["positive_unbounded_proofs_count"].as_u64(),
        Some(9)
    );
    assert_eq!(
        res["temporal_vs_stripped_static"]["grimsel"]["replayed_counterexamples_count"].as_u64(),
        Some(2)
    );
    assert_eq!(
        res["temporal_vs_stripped_static"]["grimsel"]["decided_correctly_count"].as_u64(),
        Some(11)
    );
    assert_eq!(
        res["temporal_vs_stripped_static"]["grimsel"]["unsound_count"].as_u64(),
        Some(0)
    );
    assert_eq!(
        res["temporal_vs_stripped_static"]["upstream_cedar_symcc_stripped"]
            ["upstream_symcc_correct_on_transformed_static_problem_count"]
            .as_u64(),
        Some(11)
    );
    assert_eq!(
        res["temporal_vs_stripped_static"]["upstream_cedar_symcc_stripped"]
            ["stripped_transformation_inconclusive_count"]
            .as_u64(),
        Some(7)
    );
    assert_eq!(
        res["temporal_vs_stripped_static"]["upstream_cedar_symcc_stripped"]
            ["stripped_transformation_unsound_count"]
            .as_u64(),
        Some(4)
    );
}

#[tokio::test]
async fn unit_baseline2_fixed_k_bmc_sanity() {
    let cfg = eval_config();
    let selected = [
        "inv_02_rate_limit_count_monotonicity",
        "inv_07_clock_monitor_session_contradiction",
        "inv_08_strict_ticks_density_cap",
        "bug_04_len6_count_gt5",
        "bug_08_len20_count_gt19",
    ];
    let res = evaluate_baseline2(
        &cfg,
        &[2, 4, 8, 20],
        EvalSamplingConfig::smoke(),
        Some(&selected),
    )
    .await;

    assert_eq!(
        res["summary"]["grimsel"]["invariants_globally_proved"].as_u64(),
        Some(3),
        "Grimsel Tier-2 must globally prove all 3 invariants (Flat, ClockMonitor, HorizonDensity): {res}"
    );
    let cases = res["cases"].as_array().unwrap();
    let inv07 = cases
        .iter()
        .find(|c| c["id"] == "inv_07_clock_monitor_session_contradiction")
        .unwrap();
    assert_eq!(inv07["grimsel"]["fragment"], "PropositionalClockMonitor");
    let inv08 = cases
        .iter()
        .find(|c| c["id"] == "inv_08_strict_ticks_density_cap")
        .unwrap();
    assert_eq!(inv08["grimsel"]["fragment"], "HorizonDensityBounded");

    for k in [2usize, 4, 8, 20] {
        assert_eq!(
            res["summary"]["fixed_k_bmc"][format!("K={k}")]["invariants_globally_proved"].as_u64(),
            Some(0),
            "Fixed-K BMC (K={k}) cannot globally prove unbounded temporal invariants"
        );
    }
    assert_eq!(
        res["summary"]["fixed_k_bmc"]["K=8"]["in_bound_cases_count"].as_u64(),
        Some(1)
    );
    assert_eq!(
        res["summary"]["fixed_k_bmc"]["K=8"]["in_bound_detection_rate"].as_f64(),
        Some(1.0)
    );
    assert_eq!(
        res["summary"]["fixed_k_bmc"]["K=20"]["in_bound_cases_count"].as_u64(),
        Some(2)
    );
    assert_eq!(
        res["summary"]["fixed_k_bmc"]["K=20"]["replayed_counterexample_count"].as_u64(),
        Some(2),
        "K=20 must find and replay BOTH bug_04 (len 6) and bug_08 (len 20)"
    );
    assert_eq!(
        res["summary"]["fixed_k_bmc"]["K=20"]["in_bound_detection_rate"].as_f64(),
        Some(1.0)
    );
    assert_eq!(
        res["summary"]["grimsel"]["replayed_counterexample_count"].as_u64(),
        Some(2)
    );
}

#[tokio::test]
async fn unit_baseline3_small_domain_oracle_smoke() {
    let cfg = eval_config();
    let all_108 = generate_108_oracle_policies();
    assert_eq!(all_108.len(), 108);

    // Verify ALL 108 unique finite-domain policies compile cleanly
    for c in &all_108 {
        let ev = (!c.pinned).then_some(ORACLE_UNPINNED_EVENTS);
        compile_dogwood(ORACLE_SCHEMA, ev, None, &c.policy, &cfg)
            .unwrap_or_else(|e| panic!("oracle policy {} failed to compile: {e}", c.id));
    }

    // Run 100%-exhaustive ground-truth oracle on 11-policy smoke subset:
    // 1 per category (9) PLUS the 2 targeted outside-grid M2 cases (`c7_05`, `c8_11`)!
    let mut smoke_cases: Vec<OraclePolicyCase> = (0..9)
        .map(|cat_idx| all_108[cat_idx * 12].clone())
        .collect();
    smoke_cases.push(
        all_108
            .iter()
            .find(|c| c.id == "c7_05_winchain_3levels")
            .unwrap()
            .clone(),
    );
    smoke_cases.push(
        all_108
            .iter()
            .find(|c| c.id == "c8_11_m2_group_and_user_overlap")
            .unwrap()
            .clone(),
    );
    let res = evaluate_baseline3_oracle(&smoke_cases, &cfg, true).await;

    assert_eq!(
        res["totals"]["false_negatives_total"].as_u64(),
        Some(0),
        "Exhaustive oracle smoke MUST have 0 false negatives: {res}"
    );
    assert_eq!(res["totals"]["projection_set_deviations"].as_u64(), Some(0));
    assert_eq!(
        res["totals"]["projection_symbolic_deviations"].as_u64(),
        Some(0)
    );
    assert_eq!(
        res["totals"]["m1_structural_antichain_violations"].as_u64(),
        Some(0)
    );
    assert_eq!(
        res["totals"]["m2_unexplained_discrepancy_count"].as_u64(),
        Some(0)
    );
    assert_eq!(
        res["totals"]["m2_independent_excl_violations"].as_u64(),
        Some(0),
        "Independent Excl_Omega/Excl_T witness verification must have 0 violations: {res}"
    );
    assert_eq!(
        res["totals"]["m2_independent_excl_verified_count"].as_u64(),
        Some(11)
    );
    assert_eq!(
        res["totals"]["m2_combined_finite_grid_closed_count"].as_u64(),
        Some(11),
        "Base grid (9) + targeted expanded grids for c7_05 & c8_11 (2) must close 11/11!"
    );
    assert_eq!(
        res["overapprox_precision_rq7"]["exact_integer_partition_verified"].as_bool(),
        Some(true)
    );
    assert_eq!(
        res["overapprox_precision_rq7"]["direct_ceiling_vs_sigma_may_request_diff"]
            ["ceiling_only_requests_total"]
            .as_u64(),
        Some(0)
    );
    assert_eq!(
        res["overapprox_precision_rq7"]["direct_ceiling_vs_sigma_may_request_diff"]
            ["sigma_may_only_requests_total"]
            .as_u64(),
        Some(0)
    );
    assert_eq!(
        res["totals"]["zero_query_projection_fired_count"].as_u64(),
        Some(9)
    );
    assert_eq!(res["totals"]["pure_cedar_reuse_count"].as_u64(), Some(2));
}

#[tokio::test]
async fn unit_smoke_full_pipeline_writes_temp_json() {
    let cfg = eval_config();
    let sampling = EvalSamplingConfig::smoke();
    let env = capture_environment(cfg.solver_timeout_ms, sampling);

    let manifest = load_external_manifest();
    let ext_slice: Vec<ExternalEntry> = manifest.entries.iter().take(3).cloned().collect();
    let external_corpus = evaluate_external_corpus(&ext_slice, &cfg, sampling, true).await;
    assert_eq!(
        external_corpus["summary"]["sa_failed_count"].as_u64(),
        Some(0)
    );
    assert_eq!(
        external_corpus["summary"]["ceiling_strict_valid_count"].as_u64(),
        external_corpus["summary"]["compiled_count"].as_u64()
    );

    let heartbeat = evaluate_heartbeat_defect_case_study(&cfg).await;
    let strands_box = evaluate_strands_box_shadowed_forbid_audit(&cfg).await;

    let variants = generate_320_synthetic_variants();
    let synthetic_variants = evaluate_synthetic_variants(&variants, &cfg, sampling, false).await;
    assert_eq!(
        synthetic_variants["evaluation_role"],
        "classification_and_routing_only"
    );

    let baseline1 = evaluate_baseline1(&cfg, sampling, Some(2)).await;
    let baseline2 = evaluate_baseline2(
        &cfg,
        &[2, 8],
        sampling,
        Some(&[
            "inv_03_freshness_window_monotonicity",
            "bug_04_len6_count_gt5",
        ]),
    )
    .await;

    let all_108 = generate_108_oracle_policies();
    let oracle_slice: Vec<OraclePolicyCase> =
        vec![all_108[0].clone(), all_108[36].clone(), all_108[96].clone()];
    let baseline3 = evaluate_baseline3_oracle(&oracle_slice, &cfg, false).await;
    assert_eq!(
        baseline3["totals"]["false_negatives_total"].as_u64(),
        Some(0)
    );
    assert_eq!(
        baseline3["totals"]["projection_set_deviations"].as_u64(),
        Some(0)
    );

    let report = assemble_baselines_report(
        env,
        external_corpus,
        heartbeat,
        strands_box,
        synthetic_variants,
        baseline1,
        baseline2,
        baseline3,
    );

    // Write ONLY to a temp path in smoke test (never touch docs/benchmarks/baselines.json)
    let tmp_path = std::env::temp_dir().join(format!(
        "grimsel_r2_t01_baselines_smoke_{}.json",
        std::process::id()
    ));
    write_json_atomic(&tmp_path, &report);

    let parsed: JsonValue =
        serde_json::from_str(&fs::read_to_string(&tmp_path).expect("read temp baselines json"))
            .expect("valid json");
    for key in [
        "environment",
        "rq5_summary",
        "rq6_summary",
        "rq7_summary",
        "external_corpus",
        "heartbeat_defect_case_study",
        "strands_box_shadowed_forbid_audit",
        "synthetic_variants",
        "baseline1_upstream_symcc_and_internal_static_sa",
        "baseline2_fixed_k_bmc",
        "baseline3_small_domain_exhaustive_oracle",
    ] {
        assert!(
            parsed.get(key).is_some(),
            "missing top-level JSON key `{key}`"
        );
    }
    for env_key in [
        "git_commit",
        "git_dirty",
        "git_status_available",
        "timestamp_utc",
        "rustc_version",
        "cvc5_version",
        "single_query_solver_timeout_ms",
        "library_default_solver_timeout_ms",
        "sampling_policy",
        "host_info",
    ] {
        assert!(
            parsed["environment"].get(env_key).is_some(),
            "missing environment metadata key `{env_key}`"
        );
    }
    assert_eq!(
        parsed["environment"]["library_default_solver_timeout_ms"].as_u64(),
        Some(60_000)
    );
    assert_eq!(
        parsed["environment"]["single_query_solver_timeout_ms"].as_u64(),
        Some(12_000)
    );
    assert!(
        parsed["environment"]["host_info"]
            .get("cpu_model")
            .is_some()
    );
    assert!(
        parsed["environment"]["host_info"]
            .get("memory_total_mib")
            .is_some()
    );
    let _ = fs::remove_file(&tmp_path);
}
