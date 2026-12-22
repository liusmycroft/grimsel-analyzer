//! 全分级性能基准评测、规模扩展曲线（Curve 1–7）、Strict-tick density、退化根因剖面（B1d）与 A1–A9 九维消融实验。
//! 默认冒烟单测校验基准构造与策略编译（无求解器调用，极速通过）；
//! 专项 smoke 单测校验 A5、Strict-tick density、B1 逐环境状态、Curve 6/7 与 B1d 端到端真实求解；
//! `#[ignore]` 全量基准热身后实测，全部耗时来自 `Instant` 真实测量，
//! 结果自动导出 `docs/benchmarks/benchmarks.json` 与 `docs/benchmarks/benchmarks.md`。
//! 运行方式：`cargo test --release -p grimsel-analyzer --test benchmarks -- --ignored --nocapture`。

#![allow(
    clippy::enum_variant_names,
    clippy::reversed_empty_ranges,
    clippy::type_complexity
)]

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::future::Future;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use cedar_policy_symcc::term_type::TermType;
use clap::Parser;
use dogwood_language::{PolicySchema, ProviderDeclarations, ServiceSchema};
use grimsel_analyzer::cli::{Cli, execute};
use grimsel_analyzer::perimeter::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, ResourcePerimeter,
    check_data_perimeter, run_static_defect_checks_with_warnings,
};
use grimsel_analyzer::report::{AnalyzeReport, DefectFinding, PerimeterReport, ValidateReport};
use grimsel_analyzer::sa::{
    AccessSummaryBudget, AccessSummaryResult, CubeStatus, SaTraceReport, SigmaKind, TOP_LABEL,
    export_ceiling, export_static_projection_ceiling, summarize_access_with_trace,
    summarize_all_tiers_with_trace,
};
use grimsel_symcc::classifier::scan_bundle_leaf_polarities;
use grimsel_symcc::encoder::EventUniverse;
use grimsel_symcc::encoder::clock_monitor::{
    ClockMonitorBuilder, ClockMonitorProgram, ClockMonitorReject, MonitorSearchConfig,
    MonitorSearchResult, TargetEvalMode, check_monitor_target,
};
use grimsel_symcc::sexpr::{SExpr, parse_smt_items};
use grimsel_symcc::{
    AnalysisConfig, BoundCertificate, CheckOutcome, ClockDiscipline, ComparisonReport,
    CompiledDogwoodBundle, DecidableFragment, DeploymentSchedule, EngineMode, ProofScope,
    ProviderModelTier, Tier2Config, TierCertificate, TierLevel, capture_cedar_block,
    check_always_denies, check_disjoint, check_implies, check_never_errors, classify_bundle,
    classify_bundle_for_query, detect_policy_spelling_sensitivity, map_to_greenlight_verdict,
    resolve_cvc5_path,
};
use serde_json::{Value, json};

const WARMUP_RUNS: usize = 1;
const DEFAULT_MIN_MEASURED_RUNS: usize = 5;
const DEFAULT_FAST_MEASURED_RUNS: usize = 10;
const FAST_CASE_THRESHOLD_MS: f64 = 250.0;
const BENCH_SOLVER_TIMEOUT_MS: u64 = 12_000;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn next_temp_id() -> u64 {
    TEMP_SEQ.fetch_add(1, Ordering::Relaxed)
}

/// 正式全量基准默认每项至少 5 次独立测量；仅在非正式导出路径支持通过 `BENCH_MIN_RUNS` 覆盖。
/// 正式入口 `run_full_benchmarks_and_export` 会额外强制断言 `min_measured_runs() >= 5`。
fn min_measured_runs() -> usize {
    std::env::var("BENCH_MIN_RUNS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .map(|n| n.max(1))
        .unwrap_or(DEFAULT_MIN_MEASURED_RUNS)
}

/// 快速用例（热身 < `FAST_CASE_THRESHOLD_MS`）默认采样 10 次；若显式设了小 `BENCH_MIN_RUNS`
/// 且未单独设 `BENCH_FAST_RUNS`，则同步收缩便于非正式调试。
fn fast_measured_runs() -> usize {
    let min_runs = min_measured_runs();
    if let Some(explicit) = std::env::var("BENCH_FAST_RUNS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
    {
        return explicit.max(min_runs);
    }
    if std::env::var_os("BENCH_MIN_RUNS").is_some() && min_runs < DEFAULT_MIN_MEASURED_RUNS {
        return min_runs;
    }
    DEFAULT_FAST_MEASURED_RUNS.max(min_runs)
}

fn resolve_export_paths_with(
    out_env: Option<&OsStr>,
    md_env: Option<&OsStr>,
    root: &Path,
) -> (PathBuf, PathBuf) {
    let default_dir = root.join("docs/benchmarks");
    let json_path = out_env
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| default_dir.join("benchmarks.json"));
    let md_path = md_env
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| default_dir.join("benchmarks.md"));
    (json_path, md_path)
}

fn resolve_export_paths() -> (PathBuf, PathBuf) {
    resolve_export_paths_with(
        std::env::var_os("BENCHMARKS_OUT").as_deref(),
        std::env::var_os("BENCHMARKS_MD_OUT").as_deref(),
        &repo_root(),
    )
}

fn allow_dirty_export() -> bool {
    std::env::var("BENCH_ALLOW_DIRTY").ok().as_deref() == Some("1")
}

fn bench_config() -> AnalysisConfig {
    AnalysisConfig {
        solver_timeout_ms: BENCH_SOLVER_TIMEOUT_MS,
        ..AnalysisConfig::default()
    }
}

fn cli_effective_timeout_ms(argv: &[String]) -> u64 {
    let cli = Cli::try_parse_from(argv.iter().cloned()).expect("CLI 参数解析成功");
    cli.build_analysis_config()
        .expect("CLI 分析配置构建成功")
        .solver_timeout_ms
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn fixtures_dir() -> PathBuf {
    repo_root().join("fixtures")
}

fn scratch_dir() -> PathBuf {
    std::env::temp_dir().join(format!("grimsel_analyzer_bench_{}", std::process::id()))
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    assert!(!sorted.is_empty(), "samples 不能为空");
    if sorted.len() == 1 {
        return sorted[0];
    }
    let idx = p.clamp(0.0, 1.0) * (sorted.len() - 1) as f64;
    let lo = idx.floor() as usize;
    let hi = idx.ceil() as usize;
    let frac = idx - lo as f64;
    sorted[lo] + frac * (sorted[hi] - sorted[lo])
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct SampleOutcomeCounts {
    timeout_count: usize,
    unknown_count: usize,
    error_count: usize,
    ok_count: usize,
}

impl SampleOutcomeCounts {
    fn record(&mut self, c: SampleClassification) {
        if c.timed_out {
            self.timeout_count += 1;
        } else if c.errored {
            self.error_count += 1;
        } else if c.non_timeout_unknown {
            self.unknown_count += 1;
        } else {
            self.ok_count += 1;
        }
    }

    fn total(self) -> usize {
        self.timeout_count + self.unknown_count + self.error_count + self.ok_count
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct SampleClassification {
    timed_out: bool,
    non_timeout_unknown: bool,
    errored: bool,
}

impl SampleClassification {
    fn ok() -> Self {
        Self::default()
    }

    fn merge(&mut self, other: Self) {
        self.timed_out |= other.timed_out;
        self.non_timeout_unknown |= other.non_timeout_unknown;
        self.errored |= other.errored;
    }
}

#[derive(Debug, Clone)]
struct BenchStats {
    median_ms: f64,
    mean_ms: f64,
    iqr_ms: f64,
    min_ms: f64,
    max_ms: f64,
    counts: SampleOutcomeCounts,
    samples_ms: Vec<f64>,
}

impl BenchStats {
    fn from_samples_with_counts(samples: Vec<f64>, counts: SampleOutcomeCounts) -> Self {
        assert!(!samples.is_empty(), "BenchStats 至少包含 1 个样本");
        assert_eq!(
            counts.total(),
            samples.len(),
            "逐样本状态计数之和必须严格等于 samples_ms.len()"
        );
        let mut sorted = samples.clone();
        sorted.sort_by(f64::total_cmp);
        let median_ms = percentile_sorted(&sorted, 0.5);
        let q1_ms = percentile_sorted(&sorted, 0.25);
        let q3_ms = percentile_sorted(&sorted, 0.75);
        let iqr_ms = (q3_ms - q1_ms).max(0.0);
        let min_ms = sorted[0];
        let max_ms = sorted[sorted.len() - 1];
        let mean_ms = samples.iter().sum::<f64>() / samples.len() as f64;
        Self {
            median_ms,
            mean_ms,
            iqr_ms,
            min_ms,
            max_ms,
            counts,
            samples_ms: samples,
        }
    }

    fn to_json(&self) -> Value {
        json!({
            "median_ms": round3(self.median_ms),
            "mean_ms": round3(self.mean_ms),
            "iqr_ms": round3(self.iqr_ms),
            "min_ms": round3(self.min_ms),
            "max_ms": round3(self.max_ms),
            "timeout_count": self.counts.timeout_count,
            "unknown_count": self.counts.unknown_count,
            "error_count": self.counts.error_count,
            "ok_count": self.counts.ok_count,
            "samples_ms": self.samples_ms.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
        })
    }
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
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

fn warning_indicates_non_timeout_unknown(text: &str) -> bool {
    if reason_indicates_timeout(text) {
        return false;
    }
    let low = text.to_ascii_lowercase();
    is_non_timeout_conservative_reason(text)
        || text.contains("Inconclusive defect check")
        || low.contains("returned unknown")
        || low.contains("replay mismatch")
}

fn classify_sa_trace(trace: &SaTraceReport) -> SampleClassification {
    let mut c = SampleClassification::ok();
    for env in &trace.envs {
        for step in &env.steps {
            match step.outcome.as_str() {
                "timeout_handoff_bfs" | "timeout_approximate" => c.timed_out = true,
                "unknown" => c.non_timeout_unknown = true,
                _ => {}
            }
        }
    }
    c
}

fn classify_sa_summaries(summaries: &[AccessSummaryResult]) -> SampleClassification {
    let mut c = SampleClassification::ok();
    for s in summaries {
        for cube in &s.cubes {
            if let Some(note) = cube.note.as_deref() {
                if reason_indicates_timeout(note) {
                    c.timed_out = true;
                } else if warning_indicates_non_timeout_unknown(note) {
                    c.non_timeout_unknown = true;
                }
            }
        }
    }
    c
}

trait SampleOutcomeClassifier {
    fn classify_sample(&self) -> SampleClassification;
}

impl SampleOutcomeClassifier for CheckOutcome {
    fn classify_sample(&self) -> SampleClassification {
        match self {
            CheckOutcome::Unknown { reason } => {
                if !self.is_conservative_unknown() && reason_indicates_timeout(reason) {
                    SampleClassification {
                        timed_out: true,
                        ..Default::default()
                    }
                } else {
                    SampleClassification {
                        non_timeout_unknown: true,
                        ..Default::default()
                    }
                }
            }
            CheckOutcome::Proved { .. }
            | CheckOutcome::Counterexample { .. }
            | CheckOutcome::SymbolicSat { .. } => SampleClassification::ok(),
        }
    }
}

impl SampleOutcomeClassifier for ComparisonReport {
    fn classify_sample(&self) -> SampleClassification {
        let mut c = SampleClassification::ok();
        for e in &self.env_outcomes {
            c.merge(e.outcome.classify_sample());
        }
        c
    }
}

impl SampleOutcomeClassifier for Vec<AccessSummaryResult> {
    fn classify_sample(&self) -> SampleClassification {
        classify_sa_summaries(self)
    }
}

impl SampleOutcomeClassifier for (Vec<AccessSummaryResult>, SaTraceReport) {
    fn classify_sample(&self) -> SampleClassification {
        let mut c = classify_sa_summaries(&self.0);
        c.merge(classify_sa_trace(&self.1));
        c
    }
}

impl SampleOutcomeClassifier for PerimeterReport {
    fn classify_sample(&self) -> SampleClassification {
        let mut c = SampleClassification::ok();
        for w in &self.warnings {
            if reason_indicates_timeout(w) {
                c.timed_out = true;
            } else if warning_indicates_non_timeout_unknown(w) {
                c.non_timeout_unknown = true;
            }
        }
        for v in &self.violations {
            c.merge(v.outcome.classify_sample());
            if reason_indicates_timeout(&v.message) {
                c.timed_out = true;
            } else if warning_indicates_non_timeout_unknown(&v.message) {
                c.non_timeout_unknown = true;
            }
        }
        c
    }
}

impl SampleOutcomeClassifier for (Vec<DefectFinding>, Vec<String>) {
    fn classify_sample(&self) -> SampleClassification {
        let mut c = SampleClassification::ok();
        for f in &self.0 {
            if reason_indicates_timeout(&f.message) {
                c.timed_out = true;
            } else if warning_indicates_non_timeout_unknown(&f.message) {
                c.non_timeout_unknown = true;
            }
        }
        for w in &self.1 {
            if reason_indicates_timeout(w) {
                c.timed_out = true;
            } else if warning_indicates_non_timeout_unknown(w) {
                c.non_timeout_unknown = true;
            }
        }
        c
    }
}

struct CliAnalyzeRun {
    code: i32,
    stdout: String,
    trace: Option<SaTraceReport>,
}

impl SampleOutcomeClassifier for CliAnalyzeRun {
    fn classify_sample(&self) -> SampleClassification {
        let mut c = SampleClassification::ok();
        if let Some(trace) = self.trace.as_ref() {
            c.merge(classify_sa_trace(trace));
        }
        if let Ok(report) = serde_json::from_str::<AnalyzeReport>(&self.stdout) {
            c.merge(classify_sa_summaries(&report.summaries));
            for w in &report.warnings {
                if reason_indicates_timeout(w) {
                    c.timed_out = true;
                } else if warning_indicates_non_timeout_unknown(w) {
                    c.non_timeout_unknown = true;
                }
            }
        } else if self.code == 2 {
            c.errored = true;
        }
        c
    }
}

impl SampleOutcomeClassifier for (i32, String) {
    fn classify_sample(&self) -> SampleClassification {
        let mut c = SampleClassification::ok();
        if let Ok(report) = serde_json::from_str::<AnalyzeReport>(&self.1) {
            c.merge(classify_sa_summaries(&report.summaries));
            for w in &report.warnings {
                if reason_indicates_timeout(w) {
                    c.timed_out = true;
                } else if warning_indicates_non_timeout_unknown(w) {
                    c.non_timeout_unknown = true;
                }
            }
            return c;
        }
        if let Ok(vreport) = serde_json::from_str::<ValidateReport>(&self.1) {
            for w in &vreport.warnings {
                if reason_indicates_timeout(w) {
                    c.timed_out = true;
                } else if warning_indicates_non_timeout_unknown(w) {
                    c.non_timeout_unknown = true;
                }
            }
            for f in &vreport.findings {
                if reason_indicates_timeout(&f.message) {
                    c.timed_out = true;
                } else if warning_indicates_non_timeout_unknown(&f.message) {
                    c.non_timeout_unknown = true;
                }
            }
            return c;
        }
        if let Ok(creport) = serde_json::from_str::<ComparisonReport>(&self.1) {
            return creport.classify_sample();
        }
        if self.0 == 2 {
            c.errored = true;
        }
        c
    }
}

impl SampleOutcomeClassifier for Value {
    fn classify_sample(&self) -> SampleClassification {
        let mut c = SampleClassification::ok();
        if self.get("timeout_detected").and_then(Value::as_bool) == Some(true) {
            c.timed_out = true;
        }
        if self.get("unknown_detected").and_then(Value::as_bool) == Some(true) {
            c.non_timeout_unknown = true;
        }
        if matches!(
            self.get("status").and_then(Value::as_str),
            Some("error" | "compile-rejected")
        ) {
            c.errored = true;
        }
        c
    }
}

impl SampleOutcomeClassifier for MonitorSearchResult {
    fn classify_sample(&self) -> SampleClassification {
        match self {
            MonitorSearchResult::ResourceCapped { .. } => SampleClassification {
                non_timeout_unknown: true,
                ..Default::default()
            },
            MonitorSearchResult::Reachable { .. } | MonitorSearchResult::Unreachable { .. } => {
                SampleClassification::ok()
            }
        }
    }
}

impl SampleOutcomeClassifier for (Option<String>, Option<String>) {
    fn classify_sample(&self) -> SampleClassification {
        SampleClassification::ok()
    }
}

impl SampleOutcomeClassifier for usize {
    fn classify_sample(&self) -> SampleClassification {
        SampleClassification::ok()
    }
}

impl SampleOutcomeClassifier for u32 {
    fn classify_sample(&self) -> SampleClassification {
        SampleClassification::ok()
    }
}

impl<T: SampleOutcomeClassifier> SampleOutcomeClassifier for grimsel_symcc::Result<T> {
    fn classify_sample(&self) -> SampleClassification {
        match self {
            Ok(v) => v.classify_sample(),
            Err(err) => {
                let msg = err.to_string();
                if reason_indicates_timeout(&msg) {
                    SampleClassification {
                        timed_out: true,
                        ..Default::default()
                    }
                } else if err.is_solver_unknown() {
                    SampleClassification {
                        non_timeout_unknown: true,
                        ..Default::default()
                    }
                } else {
                    SampleClassification {
                        errored: true,
                        ..Default::default()
                    }
                }
            }
        }
    }
}

/// 统一无退化采样（保留全部独立测量样本）：先执行 `WARMUP_RUNS` 次热身（不计入样本），
/// 再根据热身耗时决定执行 `fast_measured_runs()`（默认 10 次）或 `min_measured_runs()`（默认 5 次）
/// 次独立测量，严禁任何长耗时用例退化为单样本；逐次精确区分统计
/// `timeout_count` / `unknown_count` / `error_count` / `ok_count`。
async fn bench_runs_all<T, F, Fut>(mut f: F, fixed_runs: Option<usize>) -> (BenchStats, Vec<T>)
where
    T: SampleOutcomeClassifier,
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    let w_start = Instant::now();
    let _warmup = f().await;
    for _ in 1..WARMUP_RUNS {
        let _ = f().await;
    }
    let warmup_ms = w_start.elapsed().as_secs_f64() * 1000.0;
    let runs = fixed_runs.unwrap_or_else(|| {
        if warmup_ms < FAST_CASE_THRESHOLD_MS {
            fast_measured_runs()
        } else {
            min_measured_runs()
        }
    });
    let mut samples = Vec::with_capacity(runs);
    let mut results = Vec::with_capacity(runs);
    let mut counts = SampleOutcomeCounts::default();
    for _ in 0..runs {
        let start = Instant::now();
        let res = f().await;
        samples.push(start.elapsed().as_secs_f64() * 1000.0);
        counts.record(res.classify_sample());
        results.push(res);
    }
    (
        BenchStats::from_samples_with_counts(samples, counts),
        results,
    )
}

/// 统一无退化采样（返回最后一次样本结果，供单次确定性结果调用点使用）。
async fn bench_runs<T, F, Fut>(f: F, fixed_runs: Option<usize>) -> (BenchStats, T)
where
    T: SampleOutcomeClassifier,
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    let (stats, mut results) = bench_runs_all(f, fixed_runs).await;
    (stats, results.pop().expect("至少包含 1 次独立测量样本"))
}

/// 标准基准采样（1 次热身 + 至少 5 次 / 快速项 10 次独立测量）。
async fn bench<T, F, Fut>(f: F) -> (BenchStats, T)
where
    T: SampleOutcomeClassifier,
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    bench_runs(f, None).await
}

/// 标准基准采样并保留全部独立测量样本结果（用于多样本状态聚合）。
async fn bench_all<T, F, Fut>(f: F) -> (BenchStats, Vec<T>)
where
    T: SampleOutcomeClassifier,
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    bench_runs_all(f, None).await
}

/// 保留旧调用点名称的自适应多样本采样（快速项 10 次，慢用例至少 5 次，彻底移除 4s 单样本退化）。
async fn bench_adaptive<T, F, Fut>(f: F) -> (BenchStats, T)
where
    T: SampleOutcomeClassifier,
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    bench_runs(f, None).await
}

/// 自适应多样本采样并保留全部独立测量样本结果。
async fn bench_adaptive_all<T, F, Fut>(f: F) -> (BenchStats, Vec<T>)
where
    T: SampleOutcomeClassifier,
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    bench_runs_all(f, None).await
}

// ---------------------------------------------------------------------------
// 资源遥测（Linux getrusage + /proc/self/status）：求解器累计 CPU 时间与峰值 RSS
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, Default)]
struct ProcessResourceSnapshot {
    self_cpu_ms: Option<f64>,
    children_cpu_ms: Option<f64>,
    self_maxrss_kib: Option<u64>,
    children_maxrss_kib: Option<u64>,
    proc_vm_hwm_kib: Option<u64>,
    proc_vm_rss_kib: Option<u64>,
}

fn read_proc_status_kib(key: &str) -> Option<u64> {
    let text = fs::read_to_string("/proc/self/status").ok()?;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix(key) {
            let num = rest.split_whitespace().next()?;
            return num.parse::<u64>().ok();
        }
    }
    None
}

#[cfg(target_os = "linux")]
mod linux_rusage {
    use std::ffi::{c_int, c_long};

    const RUSAGE_SELF: c_int = 0;
    const RUSAGE_CHILDREN: c_int = -1;

    #[repr(C)]
    #[derive(Clone, Copy, Default)]
    struct TimeVal {
        tv_sec: c_long,
        tv_usec: c_long,
    }

    #[repr(C)]
    #[derive(Clone, Copy, Default)]
    struct Rusage {
        ru_utime: TimeVal,
        ru_stime: TimeVal,
        ru_maxrss: c_long,
        ru_ixrss: c_long,
        ru_idrss: c_long,
        ru_isrss: c_long,
        ru_minflt: c_long,
        ru_majflt: c_long,
        ru_nswap: c_long,
        ru_inblock: c_long,
        ru_oublock: c_long,
        ru_msgsnd: c_long,
        ru_msgrcv: c_long,
        ru_nsignals: c_long,
        ru_nvcsw: c_long,
        ru_nivcsw: c_long,
    }

    unsafe extern "C" {
        fn getrusage(who: c_int, usage: *mut Rusage) -> c_int;
    }

    fn timeval_ms(tv: TimeVal) -> f64 {
        (tv.tv_sec as f64) * 1000.0 + (tv.tv_usec as f64) / 1000.0
    }

    fn query(who: c_int) -> Option<(f64, u64)> {
        let mut ru = Rusage::default();
        // SAFETY: `ru` is a valid writable `struct rusage` matching Linux glibc ABI.
        let rc = unsafe { getrusage(who, &mut ru) };
        if rc == 0 {
            let cpu_ms = timeval_ms(ru.ru_utime) + timeval_ms(ru.ru_stime);
            let maxrss = u64::try_from(ru.ru_maxrss).unwrap_or(0);
            Some((cpu_ms, maxrss))
        } else {
            None
        }
    }

    pub(super) fn snapshot_rusage() -> (Option<(f64, u64)>, Option<(f64, u64)>) {
        (query(RUSAGE_SELF), query(RUSAGE_CHILDREN))
    }
}

fn capture_resource_snapshot() -> ProcessResourceSnapshot {
    #[cfg(target_os = "linux")]
    let (self_ru, child_ru) = linux_rusage::snapshot_rusage();
    #[cfg(not(target_os = "linux"))]
    let (self_ru, child_ru): (Option<(f64, u64)>, Option<(f64, u64)>) = (None, None);

    ProcessResourceSnapshot {
        self_cpu_ms: self_ru.map(|(ms, _)| ms),
        children_cpu_ms: child_ru.map(|(ms, _)| ms),
        self_maxrss_kib: self_ru.map(|(_, rss)| rss),
        children_maxrss_kib: child_ru.map(|(_, rss)| rss),
        proc_vm_hwm_kib: read_proc_status_kib("VmHWM:"),
        proc_vm_rss_kib: read_proc_status_kib("VmRSS:"),
    }
}

struct ResourceBenchStats {
    wall: BenchStats,
    solver_cpu: Option<BenchStats>,
    self_cpu: Option<BenchStats>,
    analyzer_peak_rss_kb: Option<u64>,
    solver_child_peak_rss_kb: Option<u64>,
    analyzer_rss_after_kb: Option<u64>,
}

impl ResourceBenchStats {
    fn to_resource_json(&self) -> Value {
        json!({
            "solver_time_median_ms": self.solver_cpu.as_ref().map(|s| round3(s.median_ms)),
            "solver_time_iqr_ms": self.solver_cpu.as_ref().map(|s| round3(s.iqr_ms)),
            "solver_time_min_ms": self.solver_cpu.as_ref().map(|s| round3(s.min_ms)),
            "solver_time_max_ms": self.solver_cpu.as_ref().map(|s| round3(s.max_ms)),
            "solver_time_samples_ms": self.solver_cpu.as_ref().map(|s| s.samples_ms.iter().map(|v| round3(*v)).collect::<Vec<_>>()),
            "solver_time_source": "rusage_children_cpu_ms",
            "self_cpu_median_ms": self.self_cpu.as_ref().map(|s| round3(s.median_ms)),
            "analyzer_peak_rss_kb": self.analyzer_peak_rss_kb,
            "solver_child_peak_rss_kb": self.solver_child_peak_rss_kb,
            "analyzer_rss_after_kb": self.analyzer_rss_after_kb,
            "rss_isolation": "isolated-subprocess-per-rule-mode",
            "rss_source": "/proc/self/status(VmHWM,VmRSS)+getrusage(RUSAGE_CHILDREN.ru_maxrss)",
        })
    }
}

/// 在独立子进程内执行的无退化资源采样器：逐样本收集墙钟、求解器累计 CPU 时间、
/// 精确超时/未知/错误分类，并在整个隔离进程结束后记录不继承历史高水位的
/// `analyzer_peak_rss_kb` 与 `solver_child_peak_rss_kb`（严禁虚假相加）。
async fn bench_with_resources_and_samples<T, F, Fut>(
    mut f: F,
    fixed_runs: Option<usize>,
) -> (ResourceBenchStats, Vec<T>)
where
    T: SampleOutcomeClassifier,
    F: FnMut() -> Fut,
    Fut: Future<Output = T>,
{
    let w_start = Instant::now();
    let _warmup = f().await;
    for _ in 1..WARMUP_RUNS {
        let _ = f().await;
    }
    let warmup_ms = w_start.elapsed().as_secs_f64() * 1000.0;
    let runs = fixed_runs.unwrap_or_else(|| {
        if warmup_ms < FAST_CASE_THRESHOLD_MS {
            fast_measured_runs()
        } else {
            min_measured_runs()
        }
    });

    let mut wall_samples = Vec::with_capacity(runs);
    let mut solver_samples = Vec::with_capacity(runs);
    let mut self_samples = Vec::with_capacity(runs);
    let mut results = Vec::with_capacity(runs);
    let mut counts = SampleOutcomeCounts::default();
    let mut last_snap = capture_resource_snapshot();

    for _ in 0..runs {
        let before = capture_resource_snapshot();
        let start = Instant::now();
        let res = f().await;
        wall_samples.push(start.elapsed().as_secs_f64() * 1000.0);
        let after = capture_resource_snapshot();
        counts.record(res.classify_sample());
        if let (Some(b), Some(a)) = (before.children_cpu_ms, after.children_cpu_ms) {
            solver_samples.push((a - b).max(0.0));
        }
        if let (Some(b), Some(a)) = (before.self_cpu_ms, after.self_cpu_ms) {
            self_samples.push((a - b).max(0.0));
        }
        results.push(res);
        last_snap = after;
    }

    let ok_counts = SampleOutcomeCounts {
        ok_count: runs,
        ..Default::default()
    };
    let wall = BenchStats::from_samples_with_counts(wall_samples, counts);
    let solver_cpu = if solver_samples.len() == runs {
        Some(BenchStats::from_samples_with_counts(
            solver_samples,
            ok_counts,
        ))
    } else {
        None
    };
    let self_cpu = if self_samples.len() == runs {
        Some(BenchStats::from_samples_with_counts(
            self_samples,
            ok_counts,
        ))
    } else {
        None
    };
    let analyzer_peak_rss_kb = last_snap.proc_vm_hwm_kib.or(last_snap.self_maxrss_kib);
    let solver_child_peak_rss_kb = last_snap.children_maxrss_kib;

    (
        ResourceBenchStats {
            wall,
            solver_cpu,
            self_cpu,
            analyzer_peak_rss_kb,
            solver_child_peak_rss_kb,
            analyzer_rss_after_kb: last_snap.proc_vm_rss_kib,
        },
        results,
    )
}

async fn run_cli(argv: &[String]) -> grimsel_symcc::Result<(i32, String)> {
    let cli = Cli::try_parse_from(argv.iter().cloned()).expect("CLI 参数解析成功");
    execute(cli).await
}

/// 运行 CLI `analyze` 并附加临时 `--trace` 文件以捕获 `timeout_handoff_bfs` / `timeout_approximate`
/// 等内部超时与未知事件（随后自动删除临时 trace 文件）。
async fn run_cli_analyze_with_trace(argv: &[String]) -> grimsel_symcc::Result<CliAnalyzeRun> {
    let trace_dir = scratch_dir().join("cli_traces");
    fs::create_dir_all(&trace_dir).expect("创建 cli_traces 目录");
    let trace_path = trace_dir.join(format!("trace_{}.json", next_temp_id()));
    let mut traced_argv = argv.to_vec();
    traced_argv.push("--trace".into());
    traced_argv.push(trace_path.to_string_lossy().into_owned());
    let res = run_cli(&traced_argv).await;
    let trace = fs::read_to_string(&trace_path)
        .ok()
        .and_then(|raw| serde_json::from_str::<SaTraceReport>(&raw).ok());
    let _ = fs::remove_file(&trace_path);
    let (code, stdout) = res?;
    Ok(CliAnalyzeRun {
        code,
        stdout,
        trace,
    })
}

fn base_argv(dir: &Path, providers: Option<&Path>) -> Vec<String> {
    let mut argv = vec![
        "grimsel-analyzer".into(),
        "--schema".into(),
        dir.join("actions.cedarschema")
            .to_string_lossy()
            .into_owned(),
        "--event-schema".into(),
        dir.join("events.dwschema").to_string_lossy().into_owned(),
        "--format".into(),
        "json".into(),
    ];
    if let Some(p) = providers {
        argv.push("--providers".into());
        argv.push(p.to_string_lossy().into_owned());
    }
    argv
}

struct ManifestEntry {
    id: String,
    dir: PathBuf,
    policies: Vec<String>,
    providers: Option<PathBuf>,
    perimeter: Option<PathBuf>,
}

fn load_manifest() -> Vec<ManifestEntry> {
    let raw = fs::read_to_string(fixtures_dir().join("manifest.json")).expect("读 manifest.json");
    let root: Value = serde_json::from_str(&raw).expect("manifest.json 合法 JSON");
    root["fixtures"]
        .as_array()
        .expect("fixtures 数组")
        .iter()
        .map(|f| {
            let dir = fixtures_dir().join(f["dir"].as_str().expect("dir 字段"));
            ManifestEntry {
                id: f["id"].as_str().expect("id 字段").to_string(),
                policies: f["policies"]
                    .as_array()
                    .expect("policies 数组")
                    .iter()
                    .map(|p| p.as_str().expect("policy 文件名").to_string())
                    .collect(),
                providers: f["providers"].as_str().map(|p| dir.join(p)),
                perimeter: f["perimeter"].as_str().map(|p| dir.join(p)),
                dir,
            }
        })
        .collect()
}

fn command_stdout(cmd: &mut Command) -> String {
    cmd.output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|| "unavailable".into())
}

fn detect_git_dirty(root: &Path) -> bool {
    Command::new("git")
        .current_dir(root)
        .args(["status", "--porcelain"])
        .output()
        .map(|o| !o.status.success() || !String::from_utf8_lossy(&o.stdout).trim().is_empty())
        .unwrap_or(true)
}

fn resolve_cvc5_for_version() -> PathBuf {
    if let Ok(p) = resolve_cvc5_path(None) {
        return p;
    }
    if let Some(home) = std::env::var_os("HOME") {
        let local_bin = PathBuf::from(home).join(".local/bin/cvc5");
        if local_bin.is_file() {
            return local_bin;
        }
    }
    PathBuf::from("cvc5")
}

fn read_cpu_model() -> String {
    if let Ok(cpuinfo) = fs::read_to_string("/proc/cpuinfo") {
        for line in cpuinfo.lines() {
            if let Some(rest) = line.strip_prefix("model name")
                && let Some((_, val)) = rest.split_once(':')
            {
                let trimmed = val.trim();
                if !trimmed.is_empty() {
                    return trimmed.to_string();
                }
            }
        }
    }
    "unavailable".into()
}

fn read_memory_total_mib() -> Option<u64> {
    let meminfo = fs::read_to_string("/proc/meminfo").ok()?;
    for line in meminfo.lines() {
        if let Some(rest) = line.strip_prefix("MemTotal:") {
            let kib = rest.split_whitespace().next()?.parse::<u64>().ok()?;
            return Some(kib / 1024);
        }
    }
    None
}

/// 实测采集运行环境：OS/架构/CPU/内存 `host_info`、`git_commit`、`git_dirty`、
/// `rustc_version`、`cvc5_version`、`timestamp_utc` 及真实 API/CLI 超时配置。
fn capture_environment() -> Value {
    let rustc_path = Path::new(env!("CARGO")).with_file_name("rustc");
    let cvc5_bin = resolve_cvc5_for_version();
    let cvc5_full = command_stdout(Command::new(&cvc5_bin).arg("--version"));
    let root = repo_root();
    let git_commit = command_stdout(
        Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"]),
    );
    let git_short = command_stdout(Command::new("git").current_dir(&root).args([
        "rev-parse",
        "--short",
        "HEAD",
    ]));
    let git_dirty = detect_git_dirty(&root);
    let kernel = command_stdout(Command::new("uname").arg("-sr"));
    let cpu_cores = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(0);
    let cpu_model = read_cpu_model();
    let memory_total_mib = read_memory_total_mib();
    let host_info = json!({
        "os": std::env::consts::OS,
        "arch": std::env::consts::ARCH,
        "kernel": kernel,
        "cpu_model": cpu_model,
        "cpu_cores": cpu_cores,
        "memory_total_mib": memory_total_mib,
    });
    let rustc_version = command_stdout(Command::new(rustc_path).arg("--version"));
    let cargo_version = command_stdout(Command::new(env!("CARGO")).arg("--version"));
    let cvc5_version = cvc5_full
        .lines()
        .next()
        .unwrap_or("unavailable")
        .to_string();
    let timestamp_utc = command_stdout(Command::new("date").arg("-u").arg("+%Y-%m-%dT%H:%M:%SZ"));
    let library_default_timeout_ms = AnalysisConfig::default().solver_timeout_ms;

    json!({
        "os": std::env::consts::OS,
        "arch": std::env::consts::ARCH,
        "kernel": host_info["kernel"],
        "cpu_cores": cpu_cores,
        "host_info": host_info,
        "git_commit": git_commit,
        "git_short_commit": git_short,
        "git_dirty": git_dirty,
        "rustc_version": rustc_version,
        "cargo_version": cargo_version,
        "cvc5_version": cvc5_version,
        "profile": if cfg!(debug_assertions) { "debug" } else { "release" },
        "timestamp_unix_secs": SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("系统时钟晚于 UNIX_EPOCH")
            .as_secs(),
        "timestamp_utc": timestamp_utc,
        "warmup_runs": WARMUP_RUNS,
        "min_measured_runs": min_measured_runs(),
        "fast_measured_runs": fast_measured_runs(),
        "fast_case_threshold_ms": FAST_CASE_THRESHOLD_MS,
        "library_default_solver_timeout_ms": library_default_timeout_ms,
        "eval_api_solver_timeout_ms": BENCH_SOLVER_TIMEOUT_MS,
        "eval_cli_solver_timeout_ms": library_default_timeout_ms,
        "solver_timeout_policy_note": "Library and CLI default solver_timeout_ms is 60000 ms (grimsel-symcc/src/config.rs AnalysisConfig::default()); benchmarks.rs explicitly overrides API workloads to eval_api_solver_timeout_ms = 12000 ms as an evaluation budget.",
        "api_solver_timeout_ms": BENCH_SOLVER_TIMEOUT_MS,
        "cli_default_solver_timeout_ms": library_default_timeout_ms,
        "solver_timeout_ms_default": library_default_timeout_ms,
        "bench_solver_timeout_ms": BENCH_SOLVER_TIMEOUT_MS,
        "max_history_k_default": AnalysisConfig::default().max_history_k,
        "max_replay_events_default": AnalysisConfig::default().replay_budget.max_replay_events,
    })
}

fn outcome_json(outcome: &CheckOutcome) -> Value {
    serde_json::to_value(outcome).expect("CheckOutcome 可序列化")
}

fn outcome_label(outcome: &CheckOutcome) -> &'static str {
    match outcome {
        CheckOutcome::Proved { .. } => "Proved",
        CheckOutcome::Counterexample { .. } => "Counterexample",
        CheckOutcome::SymbolicSat { .. } => "SymbolicSat",
        CheckOutcome::Unknown { .. } => "Unknown",
    }
}

fn scope_has_assumptions(scope: &ProofScope) -> bool {
    scope.is_domain_narrowed()
        || scope.platform_contract.is_any_enabled()
        || scope.provider_tier == ProviderModelTier::ContractOverApprox
}

fn outcome_verdict_str(outcome: &CheckOutcome, spelling_sensitive: bool) -> String {
    let has_assumptions = match outcome {
        CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => {
            scope_has_assumptions(scope)
        }
        CheckOutcome::Counterexample { .. } | CheckOutcome::Unknown { .. } => false,
    };
    map_to_greenlight_verdict(outcome, false, has_assumptions, spelling_sensitive).to_string()
}

fn outcome_summary(outcome: &CheckOutcome) -> Value {
    let v = outcome_json(outcome);
    let (tier_used, provider_tier, unbounded_global, domain_narrowed, history_bound, bound_cert) =
        match outcome {
            CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => (
                serde_json::to_value(scope.tier_used).unwrap_or(Value::Null),
                serde_json::to_value(scope.provider_tier).unwrap_or(Value::Null),
                Value::Bool(scope.is_unbounded_global_proof()),
                Value::Bool(scope.is_domain_narrowed()),
                scope
                    .history_bound
                    .map(|k| Value::from(k as u64))
                    .unwrap_or(Value::Null),
                scope
                    .bound_certificate
                    .as_ref()
                    .map(|c| serde_json::to_value(c).unwrap_or(Value::Null))
                    .unwrap_or(Value::Null),
            ),
            CheckOutcome::Counterexample { .. } | CheckOutcome::Unknown { .. } => (
                Value::Null,
                Value::Null,
                Value::Null,
                Value::Null,
                Value::Null,
                Value::Null,
            ),
        };
    json!({
        "status": v["status"],
        "label": outcome_label(outcome),
        "verdict": outcome_verdict_str(outcome, false),
        "tier_used": tier_used,
        "provider_tier": provider_tier,
        "unbounded_global_proof": unbounded_global,
        "domain_narrowed": domain_narrowed,
        "history_bound": history_bound,
        "bound_certificate": bound_cert,
        "required_len": v.get("required_len").cloned().unwrap_or(Value::Null),
    })
}

fn result_outcome_summary(res: &grimsel_symcc::Result<CheckOutcome>) -> Value {
    match res {
        Ok(outcome) => outcome_summary(outcome),
        Err(err) if err.is_solver_unknown() => json!({
            "status": "solver-unknown",
            "label": "SolverUnknown",
            "error": err.to_string(),
        }),
        Err(err) => panic!("基准调用返回非求解器未知错误（严禁静默导出 error 对象）: {err}"),
    }
}

fn fragment_name(frag: Option<&DecidableFragment>) -> &'static str {
    match frag {
        Some(DecidableFragment::FlatMultiplicity) => "FlatMultiplicity",
        Some(DecidableFragment::BapaDistinct { .. }) => "BapaDistinct",
        Some(DecidableFragment::SmallTraceMem0 { .. }) => "SmallTraceMem0",
        Some(DecidableFragment::PropositionalClockMonitor { .. }) => "PropositionalClockMonitor",
        Some(DecidableFragment::ParikhTerminal { .. }) => "ParikhTerminal",
        Some(DecidableFragment::PropositionalAutomaton) => "PropositionalAutomaton",
        Some(DecidableFragment::HorizonDensityBounded { .. }) => "HorizonDensityBounded",
        None => "None",
    }
}

fn bound_cert_name(cert: Option<&BoundCertificate>) -> &'static str {
    match cert {
        Some(BoundCertificate::ZeroHistory) => "ZeroHistory",
        Some(BoundCertificate::ExistsCountFinite { .. }) => "ExistsCountFinite",
        Some(BoundCertificate::ConvexBox { .. }) => "ConvexBox",
        Some(BoundCertificate::IntegerCone { .. }) => "IntegerCone",
        Some(BoundCertificate::SmallTraceMem0 { .. }) => "SmallTraceMem0",
        Some(BoundCertificate::ClockMonitorDta { .. }) => "ClockMonitorDta",
        Some(BoundCertificate::BapaDistinct { .. }) => "BapaDistinct",
        Some(BoundCertificate::ParikhTerminal { .. }) => "ParikhTerminal",
        Some(BoundCertificate::HorizonDensity { .. }) => "HorizonDensity",
        Some(BoundCertificate::BoundedFallback { .. }) => "BoundedFallback",
        None => "None",
    }
}

fn cert_to_json(cert: &TierCertificate) -> Value {
    json!({
        "tier": cert.tier,
        "fragment": fragment_name(cert.fragment.as_ref()),
        "fragment_detail": cert.fragment,
        "horizon_secs": cert.horizon_secs.map(|h| h.to_string()),
        "density_cap": cert.density_cap,
        "bound_certificate_kind": bound_cert_name(cert.bound_certificate.as_ref()),
        "bound_certificate": cert.bound_certificate,
        "notes": cert.notes,
    })
}

/// 针对 `check_always_denies` 实际执行路径，使用目标环境的真实 `EventUniverse` 与查询极性分类。
fn query_level_classify_always_denies(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
    target_action_substr: &str,
) -> TierCertificate {
    let polarities = scan_bundle_leaf_polarities(bundle, false);
    let target_env = bundle
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains(target_action_substr))
        .expect("目标 RequestEnv 存在");
    let universe = EventUniverse::build(&[bundle], target_env.env());
    classify_bundle_for_query(bundle, Some(&universe), &polarities, config).expect("查询级分类成功")
}

/// 编译夹具策略为符号束（含事件 schema 与可选 Provider 声明）。
fn compile_bundle(
    dir: &Path,
    policy_path: &Path,
    providers: Option<&Path>,
    config: &AnalysisConfig,
) -> grimsel_symcc::Result<CompiledDogwoodBundle> {
    let action_src = fs::read_to_string(dir.join("actions.cedarschema")).expect("读 action schema");
    let event_src = fs::read_to_string(dir.join("events.dwschema")).expect("读 event schema");
    let policy_src = fs::read_to_string(policy_path).expect("读策略文件");
    let policy_schema = PolicySchema::from_cedarschema_str(&action_src)?;
    let mut builder = ServiceSchema::builder().event_schema_str(&event_src);
    if let Some(p) = providers {
        let decls = ProviderDeclarations::from_json_file(p).expect("Provider 声明加载成功");
        builder = builder.providers(decls);
    }
    let service_schema = builder.build()?;
    CompiledDogwoodBundle::from_source(&policy_src, &service_schema, &policy_schema, config)
}

/// 编译内联基准策略为符号束。
fn compile_inline(
    action_src: &str,
    event_src: &str,
    policy_src: &str,
    providers_json: Option<&str>,
    config: &AnalysisConfig,
) -> grimsel_symcc::Result<CompiledDogwoodBundle> {
    let policy_schema = PolicySchema::from_cedarschema_str(action_src)?;
    let mut builder = ServiceSchema::builder().event_schema_str(event_src);
    if let Some(raw) = providers_json {
        let decls = ProviderDeclarations::from_json(raw).expect("内联 Provider JSON 合法");
        builder = builder.providers(decls);
    }
    let service_schema = builder.build()?;
    CompiledDogwoodBundle::from_source(policy_src, &service_schema, &policy_schema, config)
}

fn load_perimeter(path: Option<&Path>) -> Option<PerimeterConfig> {
    path.map(|p| {
        let raw = fs::read_to_string(p).expect("读 perimeter.json");
        serde_json::from_str(&raw).expect("PerimeterConfig 严格反序列化成功")
    })
}

/// validate 工作负载：编译 + 全部 6 类静态缺陷检查（保留告警）+（若配置存在）四维数据周界检查。
async fn validate_workload(
    dir: &Path,
    policy_path: &Path,
    providers: Option<&Path>,
    perimeter_path: Option<&Path>,
) -> Value {
    let config = bench_config();
    let bundle = match compile_bundle(dir, policy_path, providers, &config) {
        Ok(b) => b,
        Err(err) => {
            return json!({
                "status": "compile-rejected",
                "compile_error": err.to_string(),
                "clean": false,
                "defect_count": null,
                "defect_warning_count": 0,
                "perimeter_violations": null,
                "timeout_detected": false,
                "unknown_detected": false,
            });
        }
    };
    let perimeter = load_perimeter(perimeter_path);
    let (findings, defect_warnings) =
        run_static_defect_checks_with_warnings(&bundle, perimeter.as_ref(), &config)
            .await
            .expect("静态缺陷检查执行成功");
    let mut cls = (findings.clone(), defect_warnings.clone()).classify_sample();
    let mut all_warnings = bundle.validation_warnings().to_vec();
    all_warnings.extend(defect_warnings.iter().cloned());
    let report = ValidateReport::from_findings(findings, all_warnings);
    let (perimeter_violations, perimeter_warnings_count) = match perimeter.as_ref() {
        Some(p) => {
            let pr = check_data_perimeter(&bundle, p, &config)
                .await
                .expect("四维数据周界检查执行成功");
            cls.merge(pr.classify_sample());
            (Some(pr.violations.len()), pr.warnings.len())
        }
        None => (None, 0),
    };
    json!({
        "status": "ok",
        "clean": report.clean,
        "defect_count": report.findings.len(),
        "defect_warning_count": defect_warnings.len(),
        "defect_warnings": defect_warnings,
        "perimeter_violations": perimeter_violations,
        "perimeter_warning_count": perimeter_warnings_count,
        "defect_kinds": report.findings.iter().map(|f| f.kind.to_string()).collect::<Vec<_>>(),
        "timeout_detected": cls.timed_out,
        "unknown_detected": cls.non_timeout_unknown,
    })
}

fn sigma_cube_count_from_slice(summaries: &[AccessSummaryResult], kind: SigmaKind) -> usize {
    summaries
        .iter()
        .filter(|s| s.sigma_kind == kind)
        .map(|s| s.cubes.len())
        .sum()
}

fn count_cube_status(summary: &AccessSummaryResult, status: CubeStatus) -> usize {
    summary.cubes.iter().filter(|c| c.status == status).count()
}

/// 对齐 `src/sa/types.rs` 导出单条 `(RequestEnv, SigmaKind)` 摘要的完整证明与立方体状态。
fn env_summary_status_json(summary: &AccessSummaryResult) -> Value {
    let verified_irreducible = count_cube_status(summary, CubeStatus::VerifiedIrreducible);
    let status_may = count_cube_status(summary, CubeStatus::May);
    let budget_capped = count_cube_status(summary, CubeStatus::BudgetCappedOverApprox);
    let witness_covered = summary
        .cubes
        .iter()
        .filter(|c| !c.witnesses.is_empty())
        .count();
    let is_unbounded = summary
        .proof_scope
        .as_ref()
        .is_some_and(ProofScope::is_unbounded_global_proof);
    json!({
        "env": summary.env.to_string(),
        "principal": summary.env.principal,
        "action": summary.env.action,
        "resource": summary.env.resource,
        "sigma_kind": summary.sigma_kind,
        "dimensions_count": summary.dimensions.len(),
        "total_cubes": summary.cubes.len(),
        "queries_used": summary.queries_used,
        "truncated": summary.truncated,
        "is_unbounded_global_proof": is_unbounded,
        "global_minimality_certified": summary.global_minimality_certified,
        "verified_irreducible_cubes": verified_irreducible,
        "may_cubes": status_may,
        "budget_capped_cubes": budget_capped,
        "witness_covered_cubes": witness_covered,
        "tier_used": summary.proof_scope.as_ref().map(|p| p.tier_used),
        "history_bound": summary.proof_scope.as_ref().and_then(|p| p.history_bound),
        "bound_certificate": summary.proof_scope.as_ref().and_then(|p| p.bound_certificate.clone()),
        "proof_scope": summary.proof_scope,
        "minimality_cert": summary.minimality_cert,
    })
}

/// 对齐 `src/sa/types.rs` 汇总一组 `AccessSummaryResult` 的总览与逐环境状态。
///
/// 全域无界证明统计面向全历史视图（`Sigma_may` 与 `Sigma_cond`），避免把仅求值于空历史快照（`K=0`）的
/// `Sigma_zero` 混入全历史证明判定；同时逐环境数组 `env_summaries` 完整保留三层各自原始 `proof_scope`。
fn summarize_results_metrics(summaries: &[AccessSummaryResult]) -> Value {
    let env_summaries: Vec<Value> = summaries.iter().map(env_summary_status_json).collect();
    let total_env_summaries = summaries.len();
    let truncated_envs = summaries.iter().filter(|s| s.truncated).count();

    let is_scope_unbounded = |s: &AccessSummaryResult| {
        s.proof_scope
            .as_ref()
            .is_some_and(ProofScope::is_unbounded_global_proof)
    };
    let zero_summaries: Vec<&AccessSummaryResult> = summaries
        .iter()
        .filter(|s| s.sigma_kind == SigmaKind::Zero)
        .collect();
    let may_summaries: Vec<&AccessSummaryResult> = summaries
        .iter()
        .filter(|s| s.sigma_kind == SigmaKind::May)
        .collect();
    let cond_summaries: Vec<&AccessSummaryResult> = summaries
        .iter()
        .filter(|s| s.sigma_kind == SigmaKind::Cond)
        .collect();
    let all_history: Vec<&AccessSummaryResult> = summaries
        .iter()
        .filter(|s| s.sigma_kind != SigmaKind::Zero)
        .collect();

    let all_history_env_count = all_history.len();
    let unbounded_envs = all_history.iter().filter(|s| is_scope_unbounded(s)).count();
    let unbounded_complete_envs = all_history
        .iter()
        .filter(|s| !s.truncated && is_scope_unbounded(s))
        .count();
    let zero_unbounded_global_proof =
        !zero_summaries.is_empty() && zero_summaries.iter().all(|s| is_scope_unbounded(s));
    let may_unbounded_global_proof =
        !may_summaries.is_empty() && may_summaries.iter().all(|s| is_scope_unbounded(s));
    let cond_unbounded_global_proof =
        !cond_summaries.is_empty() && cond_summaries.iter().all(|s| is_scope_unbounded(s));

    let minimal_envs = summaries
        .iter()
        .filter(|s| s.global_minimality_certified)
        .count();
    let verified_irreducible_total: usize = summaries
        .iter()
        .map(|s| count_cube_status(s, CubeStatus::VerifiedIrreducible))
        .sum();
    let status_may_total: usize = summaries
        .iter()
        .map(|s| count_cube_status(s, CubeStatus::May))
        .sum();
    let budget_capped_total: usize = summaries
        .iter()
        .map(|s| count_cube_status(s, CubeStatus::BudgetCappedOverApprox))
        .sum();
    let total_cubes = verified_irreducible_total + status_may_total + budget_capped_total;
    let witness_covered_total: usize = summaries
        .iter()
        .flat_map(|s| &s.cubes)
        .filter(|c| !c.witnesses.is_empty())
        .count();
    let residual_witness_coverage_ratio = if total_cubes > 0 {
        Some(round3(
            verified_irreducible_total as f64 / total_cubes as f64,
        ))
    } else {
        None
    };
    let sigma_zero_cubes = sigma_cube_count_from_slice(summaries, SigmaKind::Zero);
    let sigma_may_cubes = sigma_cube_count_from_slice(summaries, SigmaKind::May);
    let sigma_cond_cubes = sigma_cube_count_from_slice(summaries, SigmaKind::Cond);
    let truncated = truncated_envs > 0;
    let is_unbounded_global_proof = if all_history_env_count > 0 {
        unbounded_envs == all_history_env_count
    } else {
        zero_unbounded_global_proof
    };
    let global_minimality_certified =
        total_env_summaries > 0 && minimal_envs == total_env_summaries;
    let undecided_envs = all_history
        .iter()
        .filter(|s| {
            s.truncated
                || !is_scope_unbounded(s)
                || s.cubes
                    .iter()
                    .any(|c| c.status != CubeStatus::VerifiedIrreducible)
        })
        .count();
    let undecided_cubes = status_may_total + budget_capped_total;
    let truncation_ratio = if total_env_summaries > 0 {
        round3(truncated_envs as f64 / total_env_summaries as f64)
    } else {
        0.0
    };
    let undecided_env_ratio = if all_history_env_count > 0 {
        round3(undecided_envs as f64 / all_history_env_count as f64)
    } else {
        0.0
    };
    let undecided_cube_ratio = if total_cubes > 0 {
        round3(undecided_cubes as f64 / total_cubes as f64)
    } else {
        0.0
    };
    let unbounded_global_proof_ratio = if all_history_env_count > 0 {
        round3(unbounded_complete_envs as f64 / all_history_env_count as f64)
    } else {
        0.0
    };
    let zero_queries_used: usize = summaries
        .iter()
        .filter(|s| s.sigma_kind == SigmaKind::Zero)
        .map(|s| s.queries_used)
        .sum();
    let may_queries_used: usize = summaries
        .iter()
        .filter(|s| s.sigma_kind == SigmaKind::May)
        .map(|s| s.queries_used)
        .sum();
    let cond_queries_used: usize = summaries
        .iter()
        .filter(|s| s.sigma_kind == SigmaKind::Cond)
        .map(|s| s.queries_used)
        .sum();

    json!({
        "zero_cubes": sigma_zero_cubes,
        "may_cubes": sigma_may_cubes,
        "cond_cubes": sigma_cond_cubes,
        "sigma_zero_cubes": sigma_zero_cubes,
        "sigma_may_cubes": sigma_may_cubes,
        "sigma_cond_cubes": sigma_cond_cubes,
        "verified_irreducible_cubes": verified_irreducible_total,
        "status_may_cubes": status_may_total,
        "budget_capped_cubes": budget_capped_total,
        "witness_covered_cubes": witness_covered_total,
        "residual_witness_coverage_ratio": residual_witness_coverage_ratio,
        "queries_used_total": zero_queries_used + may_queries_used + cond_queries_used,
        "zero_queries_used": zero_queries_used,
        "may_queries_used": may_queries_used,
        "cond_queries_used": cond_queries_used,
        "truncated": truncated,
        "is_unbounded_global_proof": is_unbounded_global_proof,
        "zero_unbounded_global_proof": zero_unbounded_global_proof,
        "may_unbounded_global_proof": may_unbounded_global_proof,
        "cond_unbounded_global_proof": cond_unbounded_global_proof,
        "global_minimality_certified": global_minimality_certified,
        "total_env_summaries": total_env_summaries,
        "all_history_env_summaries": all_history_env_count,
        "truncated_envs": truncated_envs,
        "unbounded_global_proof_envs": unbounded_envs,
        "unbounded_complete_envs": unbounded_complete_envs,
        "global_minimality_certified_envs": minimal_envs,
        "undecided_envs": undecided_envs,
        "truncation_ratio": truncation_ratio,
        "undecided_env_ratio": undecided_env_ratio,
        "undecided_cube_ratio": undecided_cube_ratio,
        "unbounded_global_proof_ratio": unbounded_global_proof_ratio,
        "ratio_denominators": {
            "truncation_denominator_envs": total_env_summaries,
            "undecided_env_denominator_envs": all_history_env_count,
            "undecided_cube_denominator_cubes": total_cubes,
            "unbounded_global_proof_denominator_envs": all_history_env_count,
        },
        "env_summaries": env_summaries,
    })
}

fn count_trace_events(trace: Option<&SaTraceReport>) -> (usize, usize) {
    let mut timeout_steps = 0usize;
    let mut unknown_steps = 0usize;
    if let Some(t) = trace {
        for env in &t.envs {
            for step in &env.steps {
                match step.outcome.as_str() {
                    "timeout_handoff_bfs" | "timeout_approximate" => timeout_steps += 1,
                    "unknown" => unknown_steps += 1,
                    _ => {}
                }
            }
        }
    }
    (timeout_steps, unknown_steps)
}

fn ratio_median_min_max(values: &[f64]) -> (f64, f64, f64) {
    let mut sorted = values.to_vec();
    sorted.sort_by(f64::total_cmp);
    (
        round3(percentile_sorted(&sorted, 0.5)),
        round3(sorted[0]),
        round3(sorted[sorted.len() - 1]),
    )
}

/// 对一组独立测量样本聚合 SA 截断、未决、全域无界证明比例及逐样本明细（严禁仅取最后一次样本）。
fn aggregate_sa_sample_statuses(
    samples: &[(&[AccessSummaryResult], Option<&SaTraceReport>)],
) -> Value {
    assert!(!samples.is_empty(), "SA 聚合至少需要 1 个独立样本");
    let measured_samples_count = samples.len();
    let per_metrics: Vec<Value> = samples
        .iter()
        .map(|(summaries, _)| summarize_results_metrics(summaries))
        .collect();

    let mut trunc_ratios = Vec::with_capacity(measured_samples_count);
    let mut und_env_ratios = Vec::with_capacity(measured_samples_count);
    let mut und_cube_ratios = Vec::with_capacity(measured_samples_count);
    let mut unb_ratios = Vec::with_capacity(measured_samples_count);
    let mut truncated_samples_count = 0usize;
    let mut unbounded_global_proof_samples_count = 0usize;
    let mut global_minimality_certified_samples_count = 0usize;
    let mut per_sample_status = Vec::with_capacity(measured_samples_count);

    for (idx, (m, (_, trace))) in per_metrics.iter().zip(samples.iter()).enumerate() {
        let tr = m["truncation_ratio"].as_f64().unwrap_or(0.0);
        let uer = m["undecided_env_ratio"].as_f64().unwrap_or(0.0);
        let ucr = m["undecided_cube_ratio"].as_f64().unwrap_or(0.0);
        let ubr = m["unbounded_global_proof_ratio"].as_f64().unwrap_or(0.0);
        let truncated = m["truncated"].as_bool().unwrap_or(false);
        let unbounded = m["is_unbounded_global_proof"].as_bool().unwrap_or(false);
        let minimal = m["global_minimality_certified"].as_bool().unwrap_or(false);
        if truncated {
            truncated_samples_count += 1;
        }
        if unbounded {
            unbounded_global_proof_samples_count += 1;
        }
        if minimal {
            global_minimality_certified_samples_count += 1;
        }
        trunc_ratios.push(tr);
        und_env_ratios.push(uer);
        und_cube_ratios.push(ucr);
        unb_ratios.push(ubr);
        let (trace_timeout_steps, trace_unknown_steps) = count_trace_events(*trace);
        per_sample_status.push(json!({
            "sample_index": idx,
            "queries_used_total": m["queries_used_total"],
            "truncated": truncated,
            "truncated_envs": m["truncated_envs"],
            "total_env_summaries": m["total_env_summaries"],
            "truncation_ratio": tr,
            "undecided_envs": m["undecided_envs"],
            "all_history_env_summaries": m["all_history_env_summaries"],
            "undecided_env_ratio": uer,
            "undecided_cube_ratio": ucr,
            "unbounded_complete_envs": m["unbounded_complete_envs"],
            "unbounded_global_proof_envs": m["unbounded_global_proof_envs"],
            "unbounded_global_proof_ratio": ubr,
            "is_unbounded_global_proof": unbounded,
            "global_minimality_certified": minimal,
            "trace_timeout_steps": trace_timeout_steps,
            "trace_unknown_steps": trace_unknown_steps,
        }));
    }

    let (trunc_med, trunc_min, trunc_max) = ratio_median_min_max(&trunc_ratios);
    let (und_env_med, und_env_min, und_env_max) = ratio_median_min_max(&und_env_ratios);
    let (und_cube_med, und_cube_min, und_cube_max) = ratio_median_min_max(&und_cube_ratios);
    let (unb_med, unb_min, unb_max) = ratio_median_min_max(&unb_ratios);
    let all_consistent = (trunc_max - trunc_min).abs() < f64::EPSILON
        && (und_env_max - und_env_min).abs() < f64::EPSILON
        && (und_cube_max - und_cube_min).abs() < f64::EPSILON
        && (unb_max - unb_min).abs() < f64::EPSILON
        && (truncated_samples_count == 0 || truncated_samples_count == measured_samples_count)
        && (unbounded_global_proof_samples_count == 0
            || unbounded_global_proof_samples_count == measured_samples_count);

    let mut base = per_metrics
        .into_iter()
        .next()
        .expect("至少 1 个样本 metrics");
    let map = base.as_object_mut().expect("metrics 对象");
    map.insert(
        "measured_samples_count".into(),
        Value::from(measured_samples_count),
    );
    map.insert(
        "truncated_samples_count".into(),
        Value::from(truncated_samples_count),
    );
    map.insert(
        "unbounded_global_proof_samples_count".into(),
        Value::from(unbounded_global_proof_samples_count),
    );
    map.insert(
        "global_minimality_certified_samples_count".into(),
        Value::from(global_minimality_certified_samples_count),
    );
    map.insert("truncated".into(), Value::Bool(truncated_samples_count > 0));
    map.insert(
        "is_unbounded_global_proof".into(),
        Value::Bool(unbounded_global_proof_samples_count == measured_samples_count),
    );
    map.insert(
        "global_minimality_certified".into(),
        Value::Bool(global_minimality_certified_samples_count == measured_samples_count),
    );
    map.insert("truncation_ratio".into(), Value::from(trunc_med));
    map.insert("truncation_ratio_min".into(), Value::from(trunc_min));
    map.insert("truncation_ratio_max".into(), Value::from(trunc_max));
    map.insert("undecided_env_ratio".into(), Value::from(und_env_med));
    map.insert("undecided_env_ratio_min".into(), Value::from(und_env_min));
    map.insert("undecided_env_ratio_max".into(), Value::from(und_env_max));
    map.insert("undecided_cube_ratio".into(), Value::from(und_cube_med));
    map.insert("undecided_cube_ratio_min".into(), Value::from(und_cube_min));
    map.insert("undecided_cube_ratio_max".into(), Value::from(und_cube_max));
    map.insert("unbounded_global_proof_ratio".into(), Value::from(unb_med));
    map.insert(
        "unbounded_global_proof_ratio_min".into(),
        Value::from(unb_min),
    );
    map.insert(
        "unbounded_global_proof_ratio_max".into(),
        Value::from(unb_max),
    );
    map.insert(
        "all_samples_status_consistent".into(),
        Value::Bool(all_consistent),
    );
    map.insert("per_sample_status".into(), Value::Array(per_sample_status));
    base
}

fn summarize_cli_analyze_samples(runs: &[CliAnalyzeRun]) -> Value {
    assert!(!runs.is_empty(), "CLI analyze 样本不能为空");
    let reports: Vec<AnalyzeReport> = runs
        .iter()
        .map(|run| {
            serde_json::from_str::<AnalyzeReport>(&run.stdout)
                .expect("AnalyzeReport JSON 反序列化成功")
        })
        .collect();
    let sample_refs: Vec<(&[AccessSummaryResult], Option<&SaTraceReport>)> = reports
        .iter()
        .zip(runs.iter())
        .map(|(rep, run)| (rep.summaries.as_slice(), run.trace.as_ref()))
        .collect();
    let mut obj = aggregate_sa_sample_statuses(&sample_refs);
    let map = obj.as_object_mut().expect("metrics 对象");
    map.insert("status".into(), Value::String("ok".into()));
    map.insert("exit_code".into(), Value::from(runs[0].code));
    obj
}

fn canonical_static_cube_set(
    res: &AccessSummaryResult,
) -> BTreeSet<(BTreeMap<String, String>, CubeStatus)> {
    res.cubes
        .iter()
        .map(|cube| {
            let source = if !cube.static_cedar_exprs.is_empty() {
                &cube.static_cedar_exprs
            } else {
                &cube.static_predicates
            };
            let preds = source
                .iter()
                .filter(|(k, v)| k.as_str() != "action" && v.trim() != TOP_LABEL)
                .map(|(k, v)| {
                    let normalized: String = v.chars().filter(|c| !c.is_whitespace()).collect();
                    (k.clone(), normalized)
                })
                .collect();
            (preds, cube.status)
        })
        .collect()
}

/// 模块 B1：manifest 全部 17 组黄金夹具（01..10）逐策略 analyze(All) 与 validate 端到端实测。
async fn bench_golden_fixtures() -> Vec<Value> {
    let mut rows = Vec::new();
    let cfg = bench_config();
    for entry in load_manifest() {
        for policy in &entry.policies {
            let policy_path = entry.dir.join(policy);
            let cert_info =
                compile_bundle(&entry.dir, &policy_path, entry.providers.as_deref(), &cfg)
                    .ok()
                    .and_then(|b| classify_bundle(&b, &cfg).ok())
                    .map(|c| {
                        let certified_unbounded = !matches!(c.tier, TierLevel::Tier3BoundedK(_))
                            && c.bound_certificate
                                .as_ref()
                                .is_none_or(BoundCertificate::is_unbounded_complete);
                        json!({
                            "tier": c.tier,
                            "fragment": fragment_name(c.fragment.as_ref()),
                            "bound_certificate": bound_cert_name(c.bound_certificate.as_ref()),
                            "is_certified_unbounded_route": certified_unbounded,
                        })
                    })
                    .unwrap_or(Value::Null);

            let mut argv = base_argv(&entry.dir, entry.providers.as_deref());
            argv.push("analyze".into());
            argv.push("--policy".into());
            argv.push(policy_path.to_string_lossy().into_owned());
            let cli_timeout_ms = cli_effective_timeout_ms(&argv);
            let expect_compile_reject = entry.id.contains("invalid_negative_window");
            let (a_stats, a_results) = bench_all(|| run_cli_analyze_with_trace(&argv)).await;
            let analyze = if expect_compile_reject {
                let mut first_err: Option<String> = None;
                for res in a_results {
                    match res {
                        Ok(_) => panic!(
                            "预期编译拒绝的夹具 {} / {} 不应 analyze 成功",
                            entry.id, policy
                        ),
                        Err(err) => {
                            if first_err.is_none() {
                                first_err = Some(err.to_string());
                            }
                        }
                    }
                }
                with_stats_and_timeout(
                    json!({
                        "status": "compile-rejected",
                        "compile_error": first_err.unwrap_or_default(),
                    }),
                    &a_stats,
                    "cli",
                    Some(cli_timeout_ms),
                )
            } else {
                let runs: Vec<CliAnalyzeRun> = a_results
                    .into_iter()
                    .enumerate()
                    .map(|(idx, res)| {
                        res.unwrap_or_else(|err| {
                            panic!(
                                "B1 夹具 {} / {} 第 {idx} 次 analyze 意外失败（严禁静默吞错）: {err}",
                                entry.id, policy
                            )
                        })
                    })
                    .collect();
                with_stats_and_timeout(
                    summarize_cli_analyze_samples(&runs),
                    &a_stats,
                    "cli",
                    Some(cli_timeout_ms),
                )
            };
            let (v_stats, validate) = bench(|| {
                validate_workload(
                    &entry.dir,
                    &policy_path,
                    entry.providers.as_deref(),
                    entry.perimeter.as_deref(),
                )
            })
            .await;
            let validate =
                with_stats_and_timeout(validate, &v_stats, "api", Some(cfg.solver_timeout_ms));
            rows.push(json!({
                "id": entry.id,
                "policy": policy,
                "has_perimeter": entry.perimeter.is_some(),
                "classification": cert_info,
                "analyze": analyze,
                "validate": validate,
            }));
            println!(
                "[B1] {} / {}: analyze median {:.3} ms (IQR {:.3}, unbounded={}), validate median {:.3} ms",
                entry.id,
                policy,
                a_stats.median_ms,
                a_stats.iqr_ms,
                rows.last()
                    .map(|r| &r["analyze"]["is_unbounded_global_proof"])
                    .unwrap_or(&Value::Null),
                v_stats.median_ms
            );
        }
    }
    rows
}

fn with_stats_and_timeout(
    mut metrics: Value,
    stats: &BenchStats,
    invocation: &str,
    solver_timeout_ms: Option<u64>,
) -> Value {
    let map = metrics.as_object_mut().expect("metrics 对象");
    map.extend(stats.to_json().as_object().expect("stats 对象").clone());
    map.insert("invocation".into(), Value::String(invocation.into()));
    map.insert(
        "solver_timeout_ms".into(),
        solver_timeout_ms.map(Value::from).unwrap_or(Value::Null),
    );
    metrics
}

// ---------------------------------------------------------------------------
// 新增内联基准包 11..18（覆盖 BapaDistinct / ClockMonitor / K-LRU / ConvexBox /
// PureCompiledSmt Rhai / LiveUpdate / Enterprise Perimeter / Signed Ledger）
// ---------------------------------------------------------------------------

const UNPINNED_NOTICE_EVENTS: &str = r#"max_window = 24h

decision event <A>::request {
    ...inputs(A),
}

event <A>::notice {
    ...inputs(A),
}
"#;

const ENTERPRISE_EVENTS: &str = r#"max_window = 24h

decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}

event <A>::response {
    ...inputs(A),
    ...outputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}

event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}
"#;

const B11_SCHEMA: &str = r#"
namespace App {
    entity Gateway;
    entity Agent;
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { approver: String } },
    };
    action "Release" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: {} },
    };
}
"#;

fn b11_quorum_sat_policy(n: u64) -> String {
    format!(
        r#"
permit(principal is App::Agent, action == App::Action::"Release", resource is App::Gateway)
when temporal {{
    exists (d: Long). (
        (count_distinct_within(u, 24h, App::Action::"Approve"::notice{{ input.approver: u }})) == d
        && d >= {n}
    )
}};
"#
    )
}

fn b11_quorum_unsat_policy(n: u64) -> String {
    let cap = n.saturating_sub(1);
    format!(
        r#"
permit(principal is App::Agent, action == App::Action::"Release", resource is App::Gateway)
when temporal {{
    (exists (d: Long). (
        (count_distinct_within(u, 24h, App::Action::"Approve"::notice{{ input.approver: u }})) == d
        && d >= {n}
    ))
    && (exists (c: Long). (
        (count_within(24h, App::Action::"Approve"::notice{{}})) == c
        && c <= {cap}
    ))
}};
"#
    )
}

const B12_SCHEMA: &str = r#"
namespace App {
    entity Gateway;
    entity Agent;
    action "MfaVerify" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Heartbeat" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "SuspiciousIp" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Trade" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
}
"#;

fn b12_session_mfa_policy(window_secs: u64, unsat_tail: bool) -> String {
    let hb = window_secs.clamp(1, 60);
    let extra = if unsat_tail {
        format!("    && !(formerly within {window_secs}s App::Action::\"MfaVerify\"::notice{{}})\n")
    } else {
        String::new()
    };
    format!(
        r#"
permit(principal is App::Agent, action == App::Action::"Trade", resource is App::Gateway)
when temporal {{
    (
        (previous within {hb}s (!(!(App::Action::"Heartbeat"::notice{{}}) && !(App::Action::"MfaVerify"::notice{{}}))))
        since within {window_secs}s
        App::Action::"MfaVerify"::notice{{}}
    )
    && (!(App::Action::"SuspiciousIp"::notice{{}}) since within {window_secs}s App::Action::"MfaVerify"::notice{{}})
{extra}}};
"#
    )
}

const B13_SCHEMA: &str = r#"
namespace App {
    entity Gateway;
    entity Agent;
    action "ChangeFreezeLift" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Freeze" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "SignOff" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { reviewer: String } },
    };
    action "Deploy" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
}
"#;

const B13_KLRU_POLICY: &str = r#"
permit(principal is App::Agent, action == App::Action::"Deploy", resource is App::Gateway)
when temporal {
    (!(App::Action::"Freeze"::notice{}) since within 4h App::Action::"ChangeFreezeLift"::notice{})
    && (exists (d: Long). (
        (count_distinct_within(r, 1h, App::Action::"SignOff"::notice{ input.reviewer: r })) == d
        && d >= 3
    ))
};
"#;

fn b14_convex_box_schema(categories: usize) -> String {
    let mut s = String::from(
        "namespace App {\n  entity Gateway;\n  entity Agent;\n  \
         action \"Checkout\" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { amount: Long } } };\n",
    );
    for k in 0..categories {
        let _ = writeln!(
            s,
            "  action \"Spend{k}\" appliesTo {{ principal: [Agent], resource: [Gateway], context: {{ input: {{ amount: Long }} }} }};"
        );
    }
    s.push_str("}\n");
    s
}

fn b14_convex_box_policy(categories: usize, step_cap: u64, limit: u64) -> String {
    let mut s = String::from(
        "permit(principal is App::Agent, action == App::Action::\"Checkout\", resource is App::Gateway);\n",
    );
    for k in 0..categories {
        let cat_limit = limit + (k as u64) * 250_000;
        let _ = writeln!(
            s,
            "forbid(principal is App::Agent, action == App::Action::\"Checkout\", resource is App::Gateway)\n\
             when temporal {{\n\
               exists (total: Long). (\n\
                 (sum a for (a: Long), (t: Timepoint). where (\n\
                   formerly within 1h (App::Action::\"Spend{k}\"::notice{{ input.amount: a }} && a >= 0 && a <= {step_cap} && tp(t))\n\
                 )) == total && total > {cat_limit}\n\
               )\n\
             }};"
        );
    }
    s
}

const B15_SCHEMA: &str = r#"
namespace App {
    entity Gateway;
    entity Agent;
    action "Evaluate" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: {
            input: {
                payload: String,
                amount: Long,
                meta: { tier: String, weight: Long },
            },
        },
    };
}
"#;

const B15_PROVIDERS_JSON: &str = r#"{
  "availableProviders": {
    "Risk::Score": {
      "argumentTypes": [
        { "paramType": "string" },
        { "paramType": "integer" },
        {
          "paramType": "record",
          "fields": {
            "tier": { "paramType": "string" },
            "weight": { "paramType": "integer" }
          },
          "required": ["tier", "weight"]
        }
      ],
      "outputType": { "paramType": "integer" },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(payload, amount, meta) { let base = if payload.starts_with(\"ADMIN:\") { 40 } else if payload.len() > 128 { 25 } else { 10 }; let w = if meta.tier == \"high\" && meta.weight > 5 { 30 } else { 10 }; if amount > 1000 { base + w + 15 } else { base + w } }"
      }
    }
  }
}"#;

const B15_POLICY_UNSAT: &str = r#"
permit(principal is App::Agent, action == App::Action::"Evaluate", resource is App::Gateway)
when { Risk::Score(context.input.payload, context.input.amount, context.input.meta) >= 100 };
"#;

const B15_POLICY_SAT: &str = r#"
permit(principal is App::Agent, action == App::Action::"Evaluate", resource is App::Gateway)
when { Risk::Score(context.input.payload, context.input.amount, context.input.meta) >= 80 };
"#;

const B15_SCALAR_SCHEMA: &str = r#"
namespace App {
    entity Gateway;
    entity Agent;
    action "Score" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { amount: Long } },
    };
}
"#;

const B15_SCALAR_PROVIDERS_JSON: &str = r#"{
  "availableProviders": {
    "Risk::Tier": {
      "argumentTypes": [{ "paramType": "integer" }],
      "outputType": { "paramType": "integer" },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(x) { if x > 100 { 15 } else if x > 0 { 10 } else { 5 } }"
      }
    }
  }
}"#;

const B15_SCALAR_UNPINNED_POLICY: &str = r#"
permit(principal is App::Agent, action == App::Action::"Score", resource is App::Gateway)
when { Risk::Tier(context.input.amount) >= 20 };
"#;

const B15_SCALAR_PINNED_POLICY: &str = r#"
permit(principal is App::Agent, action == App::Action::"Score", resource is App::Gateway)
when { context.input.amount == 42 && Risk::Tier(context.input.amount) >= 20 };
"#;

const B16_OLD_POLICY: &str = r#"
permit(principal is App::Agent, action == App::Action::"Transfer", resource is App::Gateway)
when { context.input.amount <= 1000 }
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (App::Action::"Transfer"::request{} && tp(t))
        )) == n && n <= 5
    )
};
"#;

const B16_NEW_POLICY: &str = r#"
permit(principal is App::Agent, action == App::Action::"Transfer", resource is App::Gateway)
when { context.input.amount <= 500 }
when temporal {
    formerly within 15m App::Action::"Ping"::notice{}
    && (exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (App::Action::"Transfer"::request{} && tp(t))
        )) == n && n <= 3
    ))
};
"#;

const B17_SCHEMA: &str = r#"
namespace App {
    entity Org;
    entity OU in [Org];
    entity Account in [OU];
    entity Agent in [Account] = { org: String, role: String };
    entity Resource = { owner: String, classification: String };
    type EnterpriseInput = { doc: String, amount: Long };
    type EnterpriseOutput = { ok: Bool };
    action "Read" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: EnterpriseInput, output?: EnterpriseOutput },
    };
    action "ExternalRead" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: EnterpriseInput, output?: EnterpriseOutput },
    };
    action "Cleanse" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: EnterpriseInput, output?: EnterpriseOutput },
    };
    action "Export" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: EnterpriseInput, output?: EnterpriseOutput },
    };
}
"#;

const B17_PROVIDERS_JSON: &str = r#"{
  "availableProviders": {
    "Org::RiskScore": {
      "argumentTypes": [{ "paramType": "integer" }],
      "outputType": { "paramType": "integer" },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(amount) { if amount > 10000 { 90 } else if amount > 1000 { 50 } else { 10 } }"
      }
    },
    "Org::LabelCheck": {
      "argumentTypes": [{ "paramType": "string" }],
      "outputType": { "paramType": "bool" },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(doc) { doc.starts_with(\"PUB:\") || doc.starts_with(\"SAFE:\") }"
      }
    },
    "Org::DlpScan": {
      "argumentTypes": [{ "paramType": "string" }],
      "outputType": {
        "paramType": "record",
        "fields": { "score": { "paramType": "decimal" } },
        "required": ["score"]
      },
      "availableMethods": {
        "above": {
          "argumentTypes": [{ "paramType": "decimal" }],
          "outputType": { "paramType": "bool" }
        }
      },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(doc) { if type_of(doc) == \"()\" { return #{ score: parse_decimal(\"0.00\") }; } let s = if doc.contains(\"SECRET\") { parse_decimal(\"0.95\") } else { parse_decimal(\"0.05\") }; #{ score: s } }\nfn above(o, thr) { if type_of(thr) == \"()\" { return false; } o.score > thr }"
      }
    }
  }
}"#;

const B17_POLICY: &str = r#"
@id("read_internal")
permit(principal in App::Org::"acme", action == App::Action::"Read", resource is App::Resource)
when {
    principal.org == "acme"
    && resource.owner == "acme"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
};

@id("read_public")
permit(principal in App::Org::"acme", action == App::Action::"Read", resource == App::Resource::"public-kb")
when {
    principal.org == "acme"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
};

@id("read_ou_finance")
permit(principal in App::OU::"finance", action == App::Action::"Read", resource is App::Resource)
when {
    principal.org == "acme"
    && resource.owner == "acme"
    && resource.classification == "internal"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.10.0.0/16"))
};

@id("cleanse_ops")
permit(principal in App::Org::"acme", action == App::Action::"Cleanse", resource is App::Resource)
when {
    principal.org == "acme"
    && principal.role == "reviewer"
    && resource.owner == "acme"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
};

@id("export_low_risk")
permit(principal in App::Org::"acme", action == App::Action::"Export", resource is App::Resource)
when {
    principal.org == "acme"
    && resource.owner == "acme"
    && resource.classification == "public"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
}
when guardrails {
    Org::RiskScore(context.input.amount) <= 50
    && Org::LabelCheck(context.input.doc) == true
}
when temporal {
    !(App::Action::"ExternalRead"::notice{})
    since within 10m App::Action::"Cleanse"::notice{ input.doc: context.input.doc }
};

@id("export_senior_reviewed")
permit(principal in App::OU::"security", action == App::Action::"Export", resource is App::Resource)
when {
    principal.org == "acme"
    && principal.role == "lead"
    && resource.owner == "acme"
    && context.vpc == "vpc-prod"
    && context.sourceIp.isInRange(ip("10.0.0.0/8"))
    && context.input.amount <= 5000
}
when temporal {
    !(App::Action::"ExternalRead"::notice{})
    since within 10m App::Action::"Cleanse"::notice{ input.doc: context.input.doc }
};

@id("forbid_high_dlp")
forbid(principal is App::Agent, action == App::Action::"Export", resource is App::Resource)
when guardrails { Org::DlpScan(context.input.doc).above(decimal("0.80")) == true };

@id("forbid_restricted_export")
forbid(principal is App::Agent, action == App::Action::"Export", resource is App::Resource)
when { resource.classification == "restricted" };

@id("forbid_untrusted_vpc")
forbid(principal is App::Agent, action, resource is App::Resource)
when { context.vpc != "vpc-prod" };

@id("forbid_guest_role")
forbid(principal is App::Agent, action == App::Action::"Export", resource is App::Resource)
when { principal.role == "guest" };

@id("forbid_burst_export")
forbid(principal is App::Agent, action == App::Action::"Export", resource is App::Resource)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (App::Action::"Export"::request{} && tp(t))
        )) == n && n > 10
    )
};

@id("forbid_outside_cidr")
forbid(principal is App::Agent, action, resource is App::Resource)
when { !(context.sourceIp.isInRange(ip("10.0.0.0/8"))) };
"#;

fn b17_perimeter_config() -> PerimeterConfig {
    PerimeterConfig {
        identity: IdentityPerimeter {
            trusted_orgs: vec!["acme".into()],
            trusted_org_attr: Some("org".into()),
            delegation_actions: Vec::new(),
            ..Default::default()
        },
        resource: ResourcePerimeter {
            trusted_owners: vec!["acme".into()],
            readonly_public_exemptions: vec![(
                r#"App::Action::"Read""#.into(),
                r#"App::Resource::"public-kb""#.into(),
            )],
            ..Default::default()
        },
        network: NetworkPerimeter {
            expected_vpcs: vec!["vpc-prod".into()],
            expected_cidrs: vec!["10.0.0.0/8".into()],
            source_ip_attr: Some("sourceIp".into()),
            vpc_attr: Some("vpc".into()),
            trusted_providers: vec![
                "Org::RiskScore".into(),
                "Org::LabelCheck".into(),
                "Org::DlpScan".into(),
            ],
            block_all_providers: false,
            ..Default::default()
        },
        flow: FlowPerimeter {
            untrusted_sources: vec![r#"App::Action::"ExternalRead"::notice"#.into()],
            sensitive_sinks: vec![r#"App::Action::"Export""#.into()],
            trusted_approvals: vec![r#"App::Action::"Cleanse"::notice"#.into()],
            critical_params: BTreeMap::from([(
                r#"App::Action::"Export""#.into(),
                vec!["context.input.doc".into()],
            )]),
            approval_lifetime_secs: Some(600),
            ..Default::default()
        },
        expected_isolation_keys: vec![vec!["callerPrincipal".into()], vec!["sessionId".into()]],
        quota_rules: Vec::new(),
        static_exemptions: Vec::new(),
        registry: None,
    }
}

const B18_SCHEMA: &str = r#"
namespace App {
    entity Gateway;
    entity Agent;
    action "OpenSession" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Halt" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "LedgerEntry" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { delta: Long } },
    };
    action "Settle" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
}
"#;

fn b18_signed_ledger_policy(limit: i64) -> String {
    let neg = -limit;
    format!(
        r#"
permit(principal is App::Agent, action == App::Action::"Settle", resource is App::Gateway)
when temporal {{
    (!(App::Action::"Halt"::notice{{}}) since within 1h App::Action::"OpenSession"::notice{{}})
    && (exists (net: Long). (
        (sum delta for (delta: Long), (t: Timepoint). where (
            formerly within 1h (App::Action::"LedgerEntry"::notice{{ input.delta: delta }} && tp(t))
        )) == net && net >= {neg} && net <= {limit}
    ))
}};
"#
    )
}

fn build_forced_long_chain(
    horizon: u64,
    clock: ClockDiscipline,
) -> std::result::Result<(ClockMonitorProgram, usize), ClockMonitorReject> {
    let mut b = ClockMonitorBuilder::new(1, clock)?;
    let atom_a = b.declare_atom();
    b.add_letter("A", vec![true], vec![1]);
    b.add_letter("not_A", vec![false], vec![1]);
    let n_a = b.atom(atom_a);
    let n_true = b.const_node(true);
    let n_y1 = b.previous(0, 1, n_true)?;
    let n_since = b.since(0, horizon, n_y1, n_a)?;
    let n_f = b.formerly(0, horizon - 1, n_a)?;
    let n_not_f = b.not(n_f)?;
    let target = b.and(n_since, n_not_f)?;
    Ok((b.build(), target))
}

/// 模块 B1b：新增 11..18 八组内联基准包实测，同时回传 Pack 17 缺陷检查的完整多样本结果供 B1d 复用。
async fn bench_extended_suite_11_to_18_with_pack17() -> (Vec<Value>, Pack17DefectRawRun) {
    let cfg = bench_config();
    let api_timeout = Some(cfg.solver_timeout_ms);
    let mut rows = Vec::new();
    let pack17_defects_raw: Pack17DefectRawRun;

    // 11_bapa_quorum_four_eyes (N = 25)
    {
        let sat_b = compile_inline(
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b11_quorum_sat_policy(25),
            None,
            &cfg,
        )
        .expect("11 sat 编译成功");
        let unsat_b = compile_inline(
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b11_quorum_unsat_policy(25),
            None,
            &cfg,
        )
        .expect("11 unsat 编译成功");
        let cert = classify_bundle(&sat_b, &cfg).expect("11 classify");
        let (sat_stats, sat_res) = bench_adaptive(|| check_always_denies(&sat_b, &cfg)).await;
        let (unsat_stats, unsat_res) = bench_adaptive(|| check_always_denies(&unsat_b, &cfg)).await;
        println!(
            "[B1b] 11_bapa_quorum_four_eyes: frag={}, sat {:.3} ms, unsat {:.3} ms",
            fragment_name(cert.fragment.as_ref()),
            sat_stats.median_ms,
            unsat_stats.median_ms
        );
        rows.push(json!({
            "id": "11_bapa_quorum_four_eyes",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "sat_quorum_25": with_stats_and_timeout(result_outcome_summary(&sat_res), &sat_stats, "api", api_timeout),
            "unsat_contra_25": with_stats_and_timeout(result_outcome_summary(&unsat_res), &unsat_stats, "api", api_timeout),
        }));
    }

    // 12_clock_monitor_session_mfa (8h + previous 60s)
    {
        let sat_b = compile_inline(
            B12_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b12_session_mfa_policy(28_800, false),
            None,
            &cfg,
        )
        .expect("12 sat 编译成功");
        let unsat_b = compile_inline(
            B12_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b12_session_mfa_policy(28_800, true),
            None,
            &cfg,
        )
        .expect("12 unsat 编译成功");
        let cert = classify_bundle(&sat_b, &cfg).expect("12 classify");
        let (sat_stats, sat_res) = bench_adaptive(|| check_always_denies(&sat_b, &cfg)).await;
        let (unsat_stats, unsat_res) = bench_adaptive(|| check_always_denies(&unsat_b, &cfg)).await;
        println!(
            "[B1b] 12_clock_monitor_session_mfa: frag={}, sat {:.3} ms, unsat {:.3} ms",
            fragment_name(cert.fragment.as_ref()),
            sat_stats.median_ms,
            unsat_stats.median_ms
        );
        rows.push(json!({
            "id": "12_clock_monitor_session_mfa",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "sat_8h": with_stats_and_timeout(result_outcome_summary(&sat_res), &sat_stats, "api", api_timeout),
            "unsat_8h": with_stats_and_timeout(result_outcome_summary(&unsat_res), &unsat_stats, "api", api_timeout),
        }));
    }

    // 13_clock_monitor_klru_cooldown (since within 4h + count_distinct(1h) >= 3)
    {
        let b = compile_inline(
            B13_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            B13_KLRU_POLICY,
            None,
            &cfg,
        )
        .expect("13 编译成功");
        let cert = classify_bundle(&b, &cfg).expect("13 classify");
        let (stats, res) = bench_adaptive(|| check_always_denies(&b, &cfg)).await;
        println!(
            "[B1b] 13_clock_monitor_klru_cooldown: frag={}, median {:.3} ms",
            fragment_name(cert.fragment.as_ref()),
            stats.median_ms
        );
        rows.push(json!({
            "id": "13_clock_monitor_klru_cooldown",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "check_always_denies": with_stats_and_timeout(result_outcome_summary(&res), &stats, "api", api_timeout),
        }));
    }

    // 14_convex_box_multi_sum_budget (6 categories, Delta = 10^6)
    {
        let schema = b14_convex_box_schema(6);
        let pol = b14_convex_box_policy(6, 1_000_000, 5_000_000);
        let b =
            compile_inline(&schema, UNPINNED_NOTICE_EVENTS, &pol, None, &cfg).expect("14 编译成功");
        let cert = classify_bundle(&b, &cfg).expect("14 classify");
        let (stats, res) = bench_adaptive(|| check_always_denies(&b, &cfg)).await;
        println!(
            "[B1b] 14_convex_box_multi_sum_budget: cert={}, full_slots_j={:?}, median {:.3} ms",
            bound_cert_name(cert.bound_certificate.as_ref()),
            cert.slot_schedule.as_ref().map(|s| s.full_slots_j),
            stats.median_ms
        );
        rows.push(json!({
            "id": "14_convex_box_multi_sum_budget",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "slot_schedule": cert.slot_schedule,
            "check_always_denies": with_stats_and_timeout(result_outcome_summary(&res), &stats, "api", api_timeout),
        }));
    }

    // 15_pure_rhai_risk_scorer (record + i64 arith + .starts_with + .len)
    {
        let unsat_b = compile_inline(
            B15_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            B15_POLICY_UNSAT,
            Some(B15_PROVIDERS_JSON),
            &cfg,
        )
        .expect("15 unsat 编译成功");
        let sat_b = compile_inline(
            B15_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            B15_POLICY_SAT,
            Some(B15_PROVIDERS_JSON),
            &cfg,
        )
        .expect("15 sat 编译成功");
        let spelling = detect_policy_spelling_sensitivity(&unsat_b);
        let (u_stats, u_res) = bench_adaptive(|| check_always_denies(&unsat_b, &cfg)).await;
        let (s_stats, s_res) = bench_adaptive(|| check_always_denies(&sat_b, &cfg)).await;
        println!(
            "[B1b] 15_pure_rhai_risk_scorer: unsat {:.3} ms, sat {:.3} ms (timeouts={}, unknowns={})",
            u_stats.median_ms,
            s_stats.median_ms,
            s_stats.counts.timeout_count,
            s_stats.counts.unknown_count
        );
        rows.push(json!({
            "id": "15_pure_rhai_risk_scorer",
            "spelling_sensitive": spelling,
            "unsat_ge_100": with_stats_and_timeout(result_outcome_summary(&u_res), &u_stats, "api", api_timeout),
            "sat_ge_80": with_stats_and_timeout(result_outcome_summary(&s_res), &s_stats, "api", api_timeout),
        }));
    }

    // 16_live_update_threshold_tightening (LiveUpdate { switch_at: 3 })
    {
        let actions: Vec<(String, bool)> = vec![("Ping".into(), false), ("Transfer".into(), true)];
        let schema = synth_actions_schema(&actions);
        let old_b = compile_inline(&schema, SYNTH_EVENTS, B16_OLD_POLICY, None, &cfg)
            .expect("16 old 编译成功");
        let new_b = compile_inline(&schema, SYNTH_EVENTS, B16_NEW_POLICY, None, &cfg)
            .expect("16 new 编译成功");
        let sched = DeploymentSchedule::LiveUpdate { switch_at: 3 };
        let (imp_stats, imp_res) =
            bench_adaptive(|| check_implies(&new_b, &old_b, sched, &cfg)).await;
        let (rev_stats, rev_res) =
            bench_adaptive(|| check_implies(&old_b, &new_b, sched, &cfg)).await;
        let (disj_stats, disj_res) =
            bench_adaptive(|| check_disjoint(&new_b, &old_b, sched, &cfg)).await;
        let fmt_cmp = |label: &str, r: &grimsel_symcc::Result<ComparisonReport>| {
            let rep = r
                .as_ref()
                .unwrap_or_else(|e| panic!("16_live_update {label} 意外失败: {e}"));
            json!({
                "passed": rep.passed,
                "inconclusive": rep.inconclusive,
                "all_proved_allowing_bounded": rep.all_proved_allowing_bounded(),
                "env_outcomes": rep.env_outcomes.iter().map(|e| json!({
                    "env": e.env.to_string(),
                    "outcome": outcome_summary(&e.outcome),
                })).collect::<Vec<_>>(),
            })
        };
        println!(
            "[B1b] 16_live_update_threshold_tightening: tighten {:.3} ms, loosen {:.3} ms, disjoint {:.3} ms",
            imp_stats.median_ms, rev_stats.median_ms, disj_stats.median_ms
        );
        rows.push(json!({
            "id": "16_live_update_threshold_tightening",
            "schedule": "live-update(switch_at=3)",
            "tighten_new_implies_old": with_stats_and_timeout(fmt_cmp("tighten", &imp_res), &imp_stats, "api", api_timeout),
            "loosen_old_implies_new": with_stats_and_timeout(fmt_cmp("loosen", &rev_res), &rev_stats, "api", api_timeout),
            "disjoint_pre_and_post_switch": with_stats_and_timeout(fmt_cmp("disjoint", &disj_res), &disj_stats, "api", api_timeout),
        }));
    }

    // 17_enterprise_data_perimeter_suite (org hierarchy + CIDR + 3 Rhai providers + perimeter + defects + SA + ceiling)
    {
        let b = compile_inline(
            B17_SCHEMA,
            ENTERPRISE_EVENTS,
            B17_POLICY,
            Some(B17_PROVIDERS_JSON),
            &cfg,
        )
        .expect("17 编译成功");
        let perim = b17_perimeter_config();
        let budget = AccessSummaryBudget {
            max_dims: 6,
            max_queries: 64,
            ..AccessSummaryBudget::default()
        };
        let (p_stats, p_res) = bench_adaptive(|| check_data_perimeter(&b, &perim, &cfg)).await;
        let d_raw = measure_pack17_defects(&b, &perim, &cfg, None).await;
        let d_stats = d_raw.stats.clone();
        let (findings, defect_warnings) = d_raw
            .samples
            .last()
            .expect("Pack 17 缺陷检查至少 1 个独立样本")
            .clone();
        let (sa_stats, sa_samples) =
            bench_adaptive_all(|| summarize_all_tiers_with_trace(&b, &budget, &cfg)).await;

        let pr = p_res.expect("17_enterprise check_data_perimeter 执行成功");
        pack17_defects_raw = d_raw;
        let sa_ok: Vec<(Vec<AccessSummaryResult>, SaTraceReport)> = sa_samples
            .into_iter()
            .enumerate()
            .map(|(idx, res)| {
                res.unwrap_or_else(|err| {
                    panic!(
                        "17_enterprise summarize_all_tiers_with_trace 第 {idx} 次样本意外失败: {err}"
                    )
                })
            })
            .collect();
        let all = &sa_ok[0].0;

        let cond_list: Vec<AccessSummaryResult> = all
            .iter()
            .filter(|r| r.sigma_kind == SigmaKind::Cond)
            .cloned()
            .collect();
        let may_list: Vec<AccessSummaryResult> = all
            .iter()
            .filter(|r| r.sigma_kind == SigmaKind::May)
            .cloned()
            .collect();
        // 严禁对 SigmaKind::Zero 导出红线；仅从 Cond / May 导出，并单独计时。
        let (ceil_stats, (cond_ceil_opt, may_ceil_opt)) = bench_adaptive(|| async {
            let cond_ceil = export_static_projection_ceiling(&cond_list).ok();
            let may_ceil = export_ceiling(&may_list).ok();
            (cond_ceil, may_ceil)
        })
        .await;

        let cond_unbounded = cond_list.iter().all(|r| {
            r.proof_scope
                .as_ref()
                .is_some_and(ProofScope::is_unbounded_global_proof)
        });
        let may_unbounded = may_list.iter().all(|r| {
            r.proof_scope
                .as_ref()
                .is_some_and(ProofScope::is_unbounded_global_proof)
        });
        let sa_refs: Vec<(&[AccessSummaryResult], Option<&SaTraceReport>)> = sa_ok
            .iter()
            .map(|(summaries, trace)| (summaries.as_slice(), Some(trace)))
            .collect();
        let mut sa_json = aggregate_sa_sample_statuses(&sa_refs);
        let map = sa_json.as_object_mut().expect("metrics 对象");
        map.insert(
            "total_queries_used".into(),
            Value::from(all.iter().map(|r| r.queries_used).sum::<usize>()),
        );
        map.insert("cond_unbounded".into(), Value::Bool(cond_unbounded));
        map.insert("may_unbounded".into(), Value::Bool(may_unbounded));
        map.insert(
            "cond_ceiling_bytes".into(),
            cond_ceil_opt
                .as_ref()
                .map(|s| Value::from(s.len()))
                .unwrap_or(Value::Null),
        );
        map.insert(
            "cond_ceiling_status".into(),
            Value::String(
                if cond_ceil_opt.is_some() {
                    "ok"
                } else {
                    "rejected"
                }
                .into(),
            ),
        );
        map.insert(
            "may_ceiling_bytes".into(),
            may_ceil_opt
                .as_ref()
                .map(|s| Value::from(s.len()))
                .unwrap_or(Value::Null),
        );
        map.insert(
            "may_ceiling_status".into(),
            Value::String(
                if may_ceil_opt.is_some() {
                    "ok"
                } else {
                    "rejected"
                }
                .into(),
            ),
        );
        map.insert(
            "sa_plus_ceiling_median_ms".into(),
            Value::from(round3(sa_stats.median_ms + ceil_stats.median_ms)),
        );

        let ceiling_export_json = with_stats_and_timeout(
            json!({
                "cond_ceiling_status": if cond_ceil_opt.is_some() { "ok" } else { "rejected" },
                "cond_ceiling_bytes": cond_ceil_opt.as_ref().map(String::len),
                "may_ceiling_status": if may_ceil_opt.is_some() { "ok" } else { "rejected" },
                "may_ceiling_bytes": may_ceil_opt.as_ref().map(String::len),
            }),
            &ceil_stats,
            "native-export",
            None,
        );
        let p_json = json!({
            "clean": pr.clean,
            "violation_count": pr.violations.len(),
            "warning_count": pr.warnings.len(),
        });
        let d_json = json!({
            "defect_count": findings.len(),
            "warning_count": defect_warnings.len(),
            "warnings": defect_warnings,
            "kinds": findings.iter().map(|f| f.kind.to_string()).collect::<Vec<_>>(),
        });
        println!(
            "[B1b] 17_enterprise_data_perimeter_suite: perim {:.3} ms, defects {:.3} ms, sa {:.3} ms, ceil_export {:.3} ms",
            p_stats.median_ms, d_stats.median_ms, sa_stats.median_ms, ceil_stats.median_ms
        );
        rows.push(json!({
            "id": "17_enterprise_data_perimeter_suite",
            "rule_count": 12,
            "provider_count": 3,
            "perimeter": with_stats_and_timeout(p_json, &p_stats, "api", api_timeout),
            "defects": with_stats_and_timeout(d_json, &d_stats, "api", api_timeout),
            "sa_and_ceiling": with_stats_and_timeout(sa_json, &sa_stats, "api", api_timeout),
            "ceiling_export": ceiling_export_json,
        }));
    }

    // 18_signed_ledger_net_exposure (signed sum + since -> honest Tier3BoundedK boundary case)
    {
        let k4_cfg = AnalysisConfig {
            max_history_k: 4,
            ..bench_config()
        };
        let k4_timeout = Some(k4_cfg.solver_timeout_ms);
        let tight_b = compile_inline(
            B18_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b18_signed_ledger_policy(5_000),
            None,
            &k4_cfg,
        )
        .expect("18 tight 编译成功");
        let loose_b = compile_inline(
            B18_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b18_signed_ledger_policy(10_000),
            None,
            &k4_cfg,
        )
        .expect("18 loose 编译成功");
        let cert = classify_bundle(&tight_b, &k4_cfg).expect("18 classify");
        assert_eq!(
            cert.tier,
            TierLevel::Tier3BoundedK(4),
            "18 有符号 sum + since 须诚实回退至 Tier3BoundedK(4)"
        );
        let (sat_stats, sat_res) = bench_adaptive(|| check_always_denies(&tight_b, &k4_cfg)).await;
        let (imp_stats, imp_res) = bench_adaptive(|| {
            check_implies(&tight_b, &loose_b, DeploymentSchedule::ColdStart, &k4_cfg)
        })
        .await;
        let imp_rep = imp_res.expect("18_signed_ledger check_implies 执行成功");
        let imp_json = json!({
            "passed": imp_rep.passed,
            "inconclusive": imp_rep.inconclusive,
            "all_proved_allowing_bounded": imp_rep.all_proved_allowing_bounded(),
        });
        println!(
            "[B1b] 18_signed_ledger_net_exposure: tier={:?}, sat {:.3} ms, imp {:.3} ms",
            cert.tier, sat_stats.median_ms, imp_stats.median_ms
        );
        rows.push(json!({
            "id": "18_signed_ledger_net_exposure",
            "tier": cert.tier,
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": cert.bound_certificate,
            "parikh_auto_routed": false,
            "check_always_denies": with_stats_and_timeout(result_outcome_summary(&sat_res), &sat_stats, "api", k4_timeout),
            "implies_tight_to_loose_k4": with_stats_and_timeout(imp_json, &imp_stats, "api", k4_timeout),
        }));
    }

    (rows, pack17_defects_raw)
}

// ---------------------------------------------------------------------------
// 模块 B1c：Strict-tick density 专项基准（单位密度合同命中 HorizonDensityBounded vs 超密度回退 Tier-3）

const STRICT_TICK_SCHEMA: &str = r#"
namespace App {
    entity Gateway;
    entity Agent;
    action "Login" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { user: String } },
    };
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { user: String, limit: Long } },
    };
    action "Revoke" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { user: String } },
    };
    action "Transfer" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { user: String, amount: Long } },
    };
}
"#;

/// 跨事件值绑定 `exists (u, limit)` + `since` 策略：自然绕过 FlatMultiplicity / BAPA / Mem0 / ClockMonitor，
/// 在 `StrictTicks` 且 `horizon_secs <= max_history_k` 时精准命中路由 E（`HorizonDensityBounded`），
/// 否则（`Nondecreasing` 超密度或 `horizon_secs > max_history_k`）诚实回退 Tier-3。
fn strict_tick_binder_policy(horizon_secs: u64, unsat_contradiction: bool) -> String {
    let contra = if unsat_contradiction {
        format!(
            "        && !(formerly within {horizon_secs}s App::Action::\"Approve\"::notice{{ input.user: u, input.limit: limit }})\n"
        )
    } else {
        String::new()
    };
    format!(
        r#"
permit(principal is App::Agent, action == App::Action::"Transfer", resource is App::Gateway)
when temporal {{
    exists (u: String). exists (limit: Long). (
        formerly within {horizon_secs}s App::Action::"Login"::notice{{ input.user: u }}
        && formerly within {horizon_secs}s App::Action::"Approve"::notice{{ input.user: u, input.limit: limit }}
        && context.input.user == u
        && context.input.amount <= limit
        && (
            !App::Action::"Revoke"::notice{{ input.user: u }}
            since within {horizon_secs}s
            App::Action::"Approve"::notice{{ input.user: u, input.limit: limit }}
        )
{contra}    )
}};
"#
    )
}

/// 密度突发对照策略：要求 `within {horizon_secs}s` 内至少出现 `required_logins` 次 `Login`
/// 且同时满足跨事件值绑定 `since`。当 `required_logins > horizon_secs` 时，
/// `StrictTicks`（单位密度 d0=1）可由 `HorizonDensityBounded` 全域无界证伪（Verified），
/// 而 `Nondecreasing`（允许同秒突发超密度）回退 Tier-3 并产出原生重放反例。
fn strict_tick_burst_policy(horizon_secs: u64, required_logins: u64) -> String {
    format!(
        r#"
permit(principal is App::Agent, action == App::Action::"Transfer", resource is App::Gateway)
when temporal {{
    exists (u: String). exists (limit: Long). (
        formerly within {horizon_secs}s App::Action::"Approve"::notice{{ input.user: u, input.limit: limit }}
        && context.input.user == u
        && context.input.amount <= limit
        && (
            !App::Action::"Revoke"::notice{{ input.user: u }}
            since within {horizon_secs}s
            App::Action::"Approve"::notice{{ input.user: u, input.limit: limit }}
        )
        && (exists (c: Long). (
            (count for (t: Timepoint). where (
                formerly within {horizon_secs}s (App::Action::"Login"::notice{{ input.user: u }} && tp(t))
            )) == c && c >= {required_logins}
        ))
    )
}};
"#
    )
}

struct StrictTickCaseSpec {
    id: &'static str,
    description: &'static str,
    clock: ClockDiscipline,
    horizon_secs: u64,
    max_history_k: usize,
    policy: String,
    expect_horizon_density_hit: bool,
}

fn strict_tick_density_specs() -> Vec<StrictTickCaseSpec> {
    vec![
        StrictTickCaseSpec {
            id: "strict_ticks_hit_h4_unsat",
            description: "unit-density StrictTicks with H=4s <= K=8 hits HorizonDensityBounded and certifies unbounded UNSAT",
            clock: ClockDiscipline::StrictTicks,
            horizon_secs: 4,
            max_history_k: 8,
            policy: strict_tick_binder_policy(4, true),
            expect_horizon_density_hit: true,
        },
        StrictTickCaseSpec {
            id: "strict_ticks_hit_h4_sat",
            description: "unit-density StrictTicks with H=4s <= K=8 hits HorizonDensityBounded and produces strict-tick counterexample",
            clock: ClockDiscipline::StrictTicks,
            horizon_secs: 4,
            max_history_k: 8,
            policy: strict_tick_binder_policy(4, false),
            expect_horizon_density_hit: true,
        },
        StrictTickCaseSpec {
            id: "strict_ticks_hit_h6_unsat",
            description: "unit-density StrictTicks with H=6s <= K=8 hits HorizonDensityBounded and certifies unbounded UNSAT",
            clock: ClockDiscipline::StrictTicks,
            horizon_secs: 6,
            max_history_k: 8,
            policy: strict_tick_binder_policy(6, true),
            expect_horizon_density_hit: true,
        },
        StrictTickCaseSpec {
            id: "nondecreasing_super_density_h4_unsat",
            description: "unbounded per-tick density (Nondecreasing) with H=4s falls back to Tier-3 BoundedFallback(K=8)",
            clock: ClockDiscipline::Nondecreasing,
            horizon_secs: 4,
            max_history_k: 8,
            policy: strict_tick_binder_policy(4, true),
            expect_horizon_density_hit: false,
        },
        StrictTickCaseSpec {
            id: "strict_ticks_over_cap_h12_unsat",
            description: "StrictTicks with H=12s exceeding max_history_k=8 falls back to Tier-3 BoundedFallback(K=8)",
            clock: ClockDiscipline::StrictTicks,
            horizon_secs: 12,
            max_history_k: 8,
            policy: strict_tick_binder_policy(12, true),
            expect_horizon_density_hit: false,
        },
        StrictTickCaseSpec {
            id: "density_burst_h2_need3_strict_ticks",
            description: "unit-density StrictTicks (H=2s, need 3 logins, K=6) hits HorizonDensityBounded(K=2) and proves burst impossible",
            clock: ClockDiscipline::StrictTicks,
            horizon_secs: 2,
            max_history_k: 6,
            policy: strict_tick_burst_policy(2, 3),
            expect_horizon_density_hit: true,
        },
        StrictTickCaseSpec {
            id: "density_burst_h2_need3_nondecreasing",
            description: "super-unit density Nondecreasing (H=2s, need 3 logins, K=6) falls back to Tier-3(K=6) and finds same-tick burst witness",
            clock: ClockDiscipline::Nondecreasing,
            horizon_secs: 2,
            max_history_k: 6,
            policy: strict_tick_burst_policy(2, 3),
            expect_horizon_density_hit: false,
        },
    ]
}

async fn bench_strict_tick_density_runs(fixed_runs: Option<usize>) -> Vec<Value> {
    let mut rows = Vec::new();
    for spec in strict_tick_density_specs() {
        let cfg = AnalysisConfig {
            clock: spec.clock,
            max_history_k: spec.max_history_k,
            ..bench_config()
        };
        let b = compile_inline(
            STRICT_TICK_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &spec.policy,
            None,
            &cfg,
        )
        .expect("Strict-tick density 策略编译成功");
        let qcert = query_level_classify_always_denies(&b, &cfg, "Transfer");
        let hit_route = matches!(
            qcert.fragment,
            Some(DecidableFragment::HorizonDensityBounded { .. })
        );
        assert_eq!(
            hit_route, spec.expect_horizon_density_hit,
            "Strict-tick 路由命中与预期不符: id={}, cert={qcert:?}",
            spec.id
        );
        if spec.expect_horizon_density_hit {
            assert_eq!(qcert.tier, TierLevel::Tier2ExactDecidable);
        } else {
            assert_eq!(qcert.tier, TierLevel::Tier3BoundedK(spec.max_history_k));
        }

        let (stats, res) = bench_runs(|| check_always_denies(&b, &cfg), fixed_runs).await;
        println!(
            "[StrictTick] {}: clock={}, H={}s, K={}, route={}, median {:.3} ms (IQR {:.3})",
            spec.id,
            spec.clock,
            spec.horizon_secs,
            spec.max_history_k,
            fragment_name(qcert.fragment.as_ref()),
            stats.median_ms,
            stats.iqr_ms
        );
        rows.push(with_stats_and_timeout(
            json!({
                "id": spec.id,
                "description": spec.description,
                "clock": spec.clock.to_string(),
                "horizon_secs": spec.horizon_secs,
                "max_history_k": spec.max_history_k,
                "unit_density_contract_hit": hit_route,
                "query_classification": cert_to_json(&qcert),
                "outcome": result_outcome_summary(&res),
            }),
            &stats,
            "api",
            Some(cfg.solver_timeout_ms),
        ));
    }
    rows
}

async fn bench_strict_tick_density() -> Vec<Value> {
    bench_strict_tick_density_runs(None).await
}

// ---------------------------------------------------------------------------
// 模块 B1d：复杂策略退化/回退与缺陷超时根因专项剖面（Row 09b + Pack 17）
// ---------------------------------------------------------------------------

struct Pack17DefectRawRun {
    stats: BenchStats,
    samples: Vec<(Vec<DefectFinding>, Vec<String>)>,
}

async fn measure_pack17_defects(
    bundle: &CompiledDogwoodBundle,
    perim: &PerimeterConfig,
    cfg: &AnalysisConfig,
    fixed_runs: Option<usize>,
) -> Pack17DefectRawRun {
    let (stats, raw_samples) = bench_runs_all(
        || run_static_defect_checks_with_warnings(bundle, Some(perim), cfg),
        fixed_runs,
    )
    .await;
    let samples = raw_samples
        .into_iter()
        .enumerate()
        .map(|(idx, res)| {
            res.unwrap_or_else(|err| {
                panic!(
                    "17_enterprise run_static_defect_checks_with_warnings 第 {idx} 次样本意外失败: {err}"
                )
            })
        })
        .collect();
    Pack17DefectRawRun { stats, samples }
}

/// 将 `run_static_defect_checks_with_warnings` 返回的未决告警文本解析为结构化根因对象
/// （提取检查项名称、策略/叶标识、目标环境、原因、超时归类及对应证明作用域）。
fn parse_defect_warning_structured(
    raw: &str,
    bundle: &CompiledDogwoodBundle,
    cfg: &AnalysisConfig,
) -> Value {
    let check_name = raw
        .find('[')
        .and_then(|start| {
            raw[start + 1..]
                .find(']')
                .map(|end| raw[start + 1..start + 1 + end].trim().to_string())
        })
        .unwrap_or_else(|| "UnknownCheck".to_string());

    let extract_kv = |key: &str| -> Option<String> {
        let pat = format!("{key}=");
        let start = raw.find(&pat)? + pat.len();
        let rest = &raw[start..];
        let end = rest
            .find(|c: char| c.is_whitespace() || c == ':' || c == ',')
            .unwrap_or(rest.len());
        let val = rest[..end].trim();
        if val.is_empty() {
            None
        } else {
            Some(val.to_string())
        }
    };
    let policy_id = extract_kv("policy");
    let leaf_id = extract_kv("leaf");

    let (env_str, reason) = if let Some(at_pos) = raw.find(" @ ") {
        let after_at = &raw[at_pos + 3..];
        if let Some(colon_pos) = after_at.find("): ") {
            let env_part = after_at[..=colon_pos].trim().to_string();
            let reason_part = after_at[colon_pos + 3..].trim().to_string();
            (Some(env_part), reason_part)
        } else if let Some(colon_pos) = after_at.find(": ") {
            let env_part = after_at[..colon_pos].trim().to_string();
            let reason_part = after_at[colon_pos + 2..].trim().to_string();
            (Some(env_part), reason_part)
        } else {
            (Some(after_at.trim().to_string()), raw.to_string())
        }
    } else if let Some(colon_pos) = raw.find(": ") {
        (None, raw[colon_pos + 2..].trim().to_string())
    } else {
        (None, raw.to_string())
    };

    let is_timeout = reason_indicates_timeout(&reason) || reason_indicates_timeout(raw);
    let is_bounded_proof_only = reason.contains("bounded proof only")
        || reason.contains("Tier3BoundedK")
        || reason.contains("cannot globally prove");
    let category = if is_timeout {
        "solver_timeout"
    } else if is_bounded_proof_only {
        "bounded_proof_only"
    } else if warning_indicates_non_timeout_unknown(raw) {
        "conservative_unknown"
    } else {
        "other"
    };

    let parsed_history_bound = reason.find("Tier3BoundedK(").and_then(|pos| {
        let rest = &reason[pos + "Tier3BoundedK(".len()..];
        let end = rest.find(')')?;
        rest[..end].parse::<usize>().ok()
    });

    let matched_env_cert = env_str.as_deref().and_then(|env_text| {
        let polarities = scan_bundle_leaf_polarities(bundle, false);
        bundle
            .envs()
            .iter()
            .find(|e| e.env_summary().to_string() == env_text)
            .and_then(|env_bundle| {
                let u = EventUniverse::build(&[bundle], env_bundle.env());
                classify_bundle_for_query(bundle, Some(&u), &polarities, cfg).ok()
            })
    });

    let inferred_tier = if is_timeout {
        "inconclusive-timeout".to_string()
    } else if let Some(k) = parsed_history_bound {
        format!("tier3-bounded-k({k})")
    } else if let Some(cert) = matched_env_cert.as_ref() {
        serde_json::to_value(cert.tier)
            .ok()
            .map(|v| v.to_string())
            .unwrap_or_else(|| "unknown".into())
    } else {
        "unknown".to_string()
    };

    let proof_scope = json!({
        "domain": cfg.domain,
        "clock": cfg.clock,
        "mirror": cfg.mirror,
        "decision_mode": cfg.decision_mode,
        "engine_mode": cfg.engine_mode,
        "tier_reported": inferred_tier,
        "history_bound": parsed_history_bound.or(if is_timeout { None } else { Some(cfg.max_history_k) }),
        "is_unbounded_global_proof": false,
        "per_query_solver_timeout_ms": cfg.solver_timeout_ms,
        "env_query_classification": matched_env_cert.as_ref().map(cert_to_json),
    });

    json!({
        "check_name": check_name,
        "policy_id": policy_id,
        "leaf_id": leaf_id,
        "env": env_str,
        "reason": reason,
        "category": category,
        "is_timeout": is_timeout,
        "proof_scope": proof_scope,
        "raw": raw,
    })
}

fn build_pack17_defects_profile(
    bundle: &CompiledDogwoodBundle,
    run: &Pack17DefectRawRun,
    cfg: &AnalysisConfig,
) -> Value {
    let whole_cert = classify_bundle(bundle, cfg).expect("Pack 17 整策略分类成功");
    let (findings, warnings) = run
        .samples
        .last()
        .expect("Pack 17 缺陷检查至少包含 1 个独立样本");
    let structured_warnings: Vec<Value> = warnings
        .iter()
        .map(|w| parse_defect_warning_structured(w, bundle, cfg))
        .collect();
    let structured_defects: Vec<Value> = findings
        .iter()
        .map(|f| {
            json!({
                "kind": f.kind.to_string(),
                "severity": f.severity,
                "policy_id": f.policy_id,
                "leaf_id": f.leaf_id,
                "envs": f.envs.iter().map(ToString::to_string).collect::<Vec<_>>(),
                "message": f.message,
                "proof_scope": f.proof_scope,
            })
        })
        .collect();

    let per_sample_runs: Vec<Value> = run
        .samples
        .iter()
        .zip(run.stats.samples_ms.iter())
        .enumerate()
        .map(|(idx, ((f, w), elapsed))| {
            let cls = (f.clone(), w.clone()).classify_sample();
            let timeout_warnings_count =
                w.iter().filter(|msg| reason_indicates_timeout(msg)).count();
            let bounded_warnings_count = w
                .iter()
                .filter(|msg| msg.contains("bounded proof only") || msg.contains("Tier3BoundedK"))
                .count();
            json!({
                "sample_index": idx,
                "elapsed_ms": round3(*elapsed),
                "defect_count": f.len(),
                "warning_count": w.len(),
                "timed_out": cls.timed_out,
                "non_timeout_unknown": cls.non_timeout_unknown,
                "timeout_warnings_count": timeout_warnings_count,
                "bounded_warnings_count": bounded_warnings_count,
            })
        })
        .collect();

    let library_default_timeout_ms = AnalysisConfig::default().solver_timeout_ms;
    let wall_to_timeout_ratio = round3(run.stats.median_ms / cfg.solver_timeout_ms as f64);

    let body = json!({
        "id": "17_enterprise_data_perimeter_suite",
        "rule_count": bundle.lowered().as_cedar().policies().count(),
        "provider_count": 3,
        "whole_policy_classification": cert_to_json(&whole_cert),
        "library_default_solver_timeout_ms": library_default_timeout_ms,
        "eval_api_solver_timeout_ms": cfg.solver_timeout_ms,
        "defect_count": findings.len(),
        "defect_kinds": findings.iter().map(|f| f.kind.to_string()).collect::<Vec<_>>(),
        "defects": structured_defects,
        "warning_count": warnings.len(),
        "raw_warnings": warnings,
        "structured_warnings": structured_warnings,
        "per_query_timeout_vs_wall_clock": {
            "per_query_solver_timeout_ms": cfg.solver_timeout_ms,
            "library_default_solver_timeout_ms": library_default_timeout_ms,
            "wall_clock_median_ms": round3(run.stats.median_ms),
            "wall_clock_iqr_ms": round3(run.stats.iqr_ms),
            "wall_clock_min_ms": round3(run.stats.min_ms),
            "wall_clock_max_ms": round3(run.stats.max_ms),
            "wall_clock_to_per_query_timeout_ratio": wall_to_timeout_ratio,
            "timeout_samples_count": run.stats.counts.timeout_count,
            "measured_samples_count": run.stats.samples_ms.len(),
            "explanation": "run_static_defect_checks_with_warnings runs all 6 static defect families across Pack 17's 12 rules, 4 RequestEnvs, and 3 Rhai providers; the Export temporal leaf (policy_10__temporal_0) triggers one bounded-only Tier3BoundedK(8) warning on UnsatisfiableTemporalGuard and hits the 12,000 ms per-query --tlimit-per cap on RedundantTemporalGuard, while remaining multi-provider and Tier-3 checks accumulate the full ~40 s wall-clock duration.",
        },
        "per_sample_runs": per_sample_runs,
    });
    with_stats_and_timeout(body, &run.stats, "api", Some(cfg.solver_timeout_ms))
}

async fn bench_row09b_root_cause_profile(fixed_runs: Option<usize>) -> Value {
    let dir = fixtures_dir().join("09_full_operator_matrix/09b_since_and_value_binder");
    let policy_path = dir.join("policies.dw");
    let default_cfg = bench_config();
    let default_bundle =
        compile_bundle(&dir, &policy_path, None, &default_cfg).expect("09b 编译成功");
    let whole_cert_k8 = classify_bundle(&default_bundle, &default_cfg).expect("09b 整策略分类成功");

    let polarities = scan_bundle_leaf_polarities(&default_bundle, false);
    let mut env_query_certs: BTreeMap<String, Value> = BTreeMap::new();
    for env_bundle in default_bundle.envs() {
        let u = EventUniverse::build(&[&default_bundle], env_bundle.env());
        let qcert = classify_bundle_for_query(&default_bundle, Some(&u), &polarities, &default_cfg)
            .expect("09b env 查询级分类成功");
        env_query_certs.insert(env_bundle.env_summary().to_string(), cert_to_json(&qcert));
    }

    let sa_budget = AccessSummaryBudget::default();
    let mut k_sensitivity_sweep = Vec::new();
    let mut default_k8_per_env_routing: Vec<Value> = Vec::new();
    let mut default_k8_transfer_evidence = Value::Null;
    let mut default_k8_summary_run = Value::Null;

    for k in [4usize, 8, 16] {
        let k_cfg = AnalysisConfig {
            max_history_k: k,
            ..bench_config()
        };
        let k_bundle =
            compile_bundle(&dir, &policy_path, None, &k_cfg).expect("09b K 敏感性编译成功");
        let k_whole_cert = classify_bundle(&k_bundle, &k_cfg).expect("09b K 分类成功");
        let (k_stats, k_samples_raw) = bench_runs_all(
            || summarize_all_tiers_with_trace(&k_bundle, &sa_budget, &k_cfg),
            fixed_runs,
        )
        .await;
        let k_samples: Vec<(Vec<AccessSummaryResult>, SaTraceReport)> = k_samples_raw
            .into_iter()
            .enumerate()
            .map(|(idx, r)| {
                r.unwrap_or_else(|err| {
                    panic!("09b K={k} summarize_all_tiers_with_trace 第 {idx} 次样本失败: {err}")
                })
            })
            .collect();
        let k_refs: Vec<(&[AccessSummaryResult], Option<&SaTraceReport>)> = k_samples
            .iter()
            .map(|(s, t)| (s.as_slice(), Some(t)))
            .collect();
        let k_agg = aggregate_sa_sample_statuses(&k_refs);
        let (first_summaries, first_trace) = &k_samples[0];

        let find_transfer = |kind: SigmaKind| {
            first_summaries
                .iter()
                .find(|s| s.env.action.contains("Transfer") && s.sigma_kind == kind)
                .expect("09b 必须存在 Transfer 摘要")
        };
        let tr_zero = find_transfer(SigmaKind::Zero);
        let tr_may = find_transfer(SigmaKind::May);
        let tr_cond = find_transfer(SigmaKind::Cond);

        let all_history_proof_scopes: Vec<Value> = first_summaries
            .iter()
            .filter(|s| s.sigma_kind != SigmaKind::Zero)
            .map(|s| {
                json!({
                    "env": s.env.to_string(),
                    "action": s.env.action,
                    "sigma_kind": s.sigma_kind,
                    "tier_used": s.proof_scope.as_ref().map(|p| p.tier_used),
                    "history_bound": s.proof_scope.as_ref().and_then(|p| p.history_bound),
                    "bound_certificate": s.proof_scope.as_ref().and_then(|p| p.bound_certificate.clone()),
                    "is_unbounded_global_proof": s.proof_scope.as_ref().is_some_and(ProofScope::is_unbounded_global_proof),
                    "global_minimality_certified": s.global_minimality_certified,
                    "truncated": s.truncated,
                    "queries_used": s.queries_used,
                    "total_cubes": s.cubes.len(),
                })
            })
            .collect();

        let total_summary_cubes: usize = first_summaries.iter().map(|s| s.cubes.len()).sum();

        if k == 8 {
            default_k8_per_env_routing = first_summaries
                .iter()
                .map(|s| {
                    let mut st = env_summary_status_json(s);
                    let map = st.as_object_mut().expect("env summary 对象");
                    let env_key = s.env.to_string();
                    map.insert(
                        "query_level_classification".into(),
                        env_query_certs
                            .get(&env_key)
                            .cloned()
                            .unwrap_or(Value::Null),
                    );
                    let trace_entry = first_trace
                        .envs
                        .iter()
                        .find(|te| te.env == s.env && te.sigma_kind == s.sigma_kind);
                    let step_outcomes: Vec<String> = trace_entry
                        .map(|te| te.steps.iter().map(|st| st.outcome.clone()).collect())
                        .unwrap_or_default();
                    map.insert("trace_steps_count".into(), Value::from(step_outcomes.len()));
                    map.insert("trace_step_outcomes".into(), json!(step_outcomes));
                    st
                })
                .collect();

            default_k8_transfer_evidence = json!({
                "whole_policy_tier": whole_cert_k8.tier,
                "whole_policy_bound_certificate": bound_cert_name(whole_cert_k8.bound_certificate.as_ref()),
                "whole_policy_is_certified_unbounded_route": whole_cert_k8.tier != TierLevel::Tier3BoundedK(8),
                "whole_policy_classifier_notes": whole_cert_k8.notes,
                "transfer_zero_tier_used": tr_zero.proof_scope.as_ref().map(|p| p.tier_used),
                "transfer_zero_history_bound": tr_zero.proof_scope.as_ref().and_then(|p| p.history_bound),
                "transfer_zero_is_unbounded_global_proof": tr_zero.proof_scope.as_ref().is_some_and(ProofScope::is_unbounded_global_proof),
                "transfer_cond_tier_used": tr_cond.proof_scope.as_ref().map(|p| p.tier_used),
                "transfer_cond_history_bound": tr_cond.proof_scope.as_ref().and_then(|p| p.history_bound),
                "transfer_cond_is_unbounded_global_proof": tr_cond.proof_scope.as_ref().is_some_and(ProofScope::is_unbounded_global_proof),
                "transfer_cond_global_minimality_certified": tr_cond.global_minimality_certified,
                "transfer_cond_truncated": tr_cond.truncated,
                "transfer_cond_queries_used": tr_cond.queries_used,
                "transfer_cond_total_cubes": tr_cond.cubes.len(),
                "transfer_cond_verified_irreducible_cubes": count_cube_status(tr_cond, CubeStatus::VerifiedIrreducible),
                "transfer_cond_proof_scope": tr_cond.proof_scope,
                "transfer_may_tier_used": tr_may.proof_scope.as_ref().map(|p| p.tier_used),
                "transfer_may_is_unbounded_global_proof": tr_may.proof_scope.as_ref().is_some_and(ProofScope::is_unbounded_global_proof),
                "transfer_may_global_minimality_certified": tr_may.global_minimality_certified,
                "transfer_may_queries_used": tr_may.queries_used,
                "transfer_may_total_cubes": tr_may.cubes.len(),
                "transfer_may_proof_scope": tr_may.proof_scope,
                "mechanism_explanation": "At whole-policy level, 09b contains cross-event value binding (exists u, limit) combined with negated-left `since`, so classify_bundle routes it to Tier3BoundedK(8) with BoundedFallback. During stratified abstraction of Transfer Sigma_cond, however, the asymmetric dual oracle handles deletion (OverUNSAT) via Tier1AbstractOver (proving the temporal-leaf-false branch globally UNSAT without bounded history) and certifies the surviving temporal-leaf-true cube via native trace replay (UnderSAT_K), yielding an unbounded global proof at Tier1AbstractOver and enabling zero-query projection (0 queries) for Sigma_may.",
            });

            default_k8_summary_run = with_stats_and_timeout(
                k_agg.clone(),
                &k_stats,
                "api",
                Some(k_cfg.solver_timeout_ms),
            );
        }

        let k_row = json!({
            "max_history_k": k,
            "whole_policy_classification": cert_to_json(&k_whole_cert),
            "zero_cubes": k_agg["zero_cubes"],
            "may_cubes": k_agg["may_cubes"],
            "cond_cubes": k_agg["cond_cubes"],
            "total_summary_cubes": total_summary_cubes,
            "queries_used_total": k_agg["queries_used_total"],
            "truncated": k_agg["truncated"],
            "is_unbounded_global_proof": k_agg["is_unbounded_global_proof"],
            "global_minimality_certified": k_agg["global_minimality_certified"],
            "transfer_cond_tier_used": tr_cond.proof_scope.as_ref().map(|p| p.tier_used),
            "transfer_cond_is_unbounded_global_proof": tr_cond.proof_scope.as_ref().is_some_and(ProofScope::is_unbounded_global_proof),
            "transfer_cond_proof_scope": tr_cond.proof_scope,
            "transfer_may_tier_used": tr_may.proof_scope.as_ref().map(|p| p.tier_used),
            "transfer_may_is_unbounded_global_proof": tr_may.proof_scope.as_ref().is_some_and(ProofScope::is_unbounded_global_proof),
            "transfer_may_queries_used": tr_may.queries_used,
            "transfer_may_proof_scope": tr_may.proof_scope,
            "all_history_proof_scopes": all_history_proof_scopes,
        });
        k_sensitivity_sweep.push(with_stats_and_timeout(
            k_row,
            &k_stats,
            "api",
            Some(k_cfg.solver_timeout_ms),
        ));
    }

    println!(
        "[B1d] 09b_since_and_value_binder: whole_tier={:?}, transfer_cond_tier={}, K={{4,8,16}} medians={:?}",
        whole_cert_k8.tier,
        default_k8_transfer_evidence["transfer_cond_tier_used"],
        k_sensitivity_sweep
            .iter()
            .map(|r| (r["max_history_k"].as_u64(), r["median_ms"].as_f64()))
            .collect::<Vec<_>>()
    );

    json!({
        "id": "09_full_operator_matrix/09b_since_and_value_binder",
        "whole_policy_classification": {
            "tier": whole_cert_k8.tier,
            "fragment": fragment_name(whole_cert_k8.fragment.as_ref()),
            "bound_certificate_kind": bound_cert_name(whole_cert_k8.bound_certificate.as_ref()),
            "bound_certificate": whole_cert_k8.bound_certificate,
            "is_certified_unbounded_route": !matches!(whole_cert_k8.tier, TierLevel::Tier3BoundedK(_)),
            "notes": whole_cert_k8.notes,
        },
        "transfer_cond_tier1_evidence": default_k8_transfer_evidence,
        "per_env_sigma_routing": default_k8_per_env_routing,
        "default_k8_summary_run": default_k8_summary_run,
        "k_sensitivity_sweep": k_sensitivity_sweep,
    })
}

async fn bench_b1d_degradation_root_causes_runs(
    pack17_override: Option<&Pack17DefectRawRun>,
    fixed_runs: Option<usize>,
) -> Value {
    let cfg = bench_config();
    let row_09b_profile = bench_row09b_root_cause_profile(fixed_runs).await;

    let b17 = compile_inline(
        B17_SCHEMA,
        ENTERPRISE_EVENTS,
        B17_POLICY,
        Some(B17_PROVIDERS_JSON),
        &cfg,
    )
    .expect("B1d Pack 17 编译成功");
    let perim = b17_perimeter_config();

    let owned_pack17;
    let pack17_raw = match pack17_override {
        Some(existing) => existing,
        None => {
            owned_pack17 = measure_pack17_defects(&b17, &perim, &cfg, fixed_runs).await;
            &owned_pack17
        }
    };
    let pack_17_defects_profile = build_pack17_defects_profile(&b17, pack17_raw, &cfg);
    println!(
        "[B1d] Pack 17 defects: median {:.3} ms (iqr {:.3} ms, timeouts={}/{}, defects={}, warnings={})",
        pack_17_defects_profile["median_ms"].as_f64().unwrap_or(0.0),
        pack_17_defects_profile["iqr_ms"].as_f64().unwrap_or(0.0),
        pack_17_defects_profile["timeout_count"],
        pack_17_defects_profile["samples_ms"]
            .as_array()
            .map(Vec::len)
            .unwrap_or(0),
        pack_17_defects_profile["defect_count"],
        pack_17_defects_profile["warning_count"],
    );

    let library_default_timeout_ms = AnalysisConfig::default().solver_timeout_ms;
    json!({
        "solver_timeout_disclosure": {
            "library_default_solver_timeout_ms": library_default_timeout_ms,
            "eval_api_solver_timeout_ms": BENCH_SOLVER_TIMEOUT_MS,
            "eval_cli_solver_timeout_ms": library_default_timeout_ms,
        },
        "row_09b_profile": row_09b_profile,
        "pack_17_defects_profile": pack_17_defects_profile,
    })
}

async fn bench_b1d_degradation_root_causes(pack17_override: Option<&Pack17DefectRawRun>) -> Value {
    bench_b1d_degradation_root_causes_runs(pack17_override, None).await
}

// ---------------------------------------------------------------------------
// 模块 B3：A1..A9 九维消融实验（严格使用真实 Tier2Config / MonitorSearchConfig 字段）
// ---------------------------------------------------------------------------

const A5_MEM0_SCHEMA: &str = r#"
namespace App {
    entity Gateway;
    entity Agent;
    action "Step1" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
    action "Step2" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
    action "Step3" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
    action "Approve" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
    action "Revoke" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
    action "Transfer" appliesTo { principal: [Agent], resource: [Gateway], context: { input: { user: String } } };
}
"#;

const A5_PINNED_NOTICE_EVENTS: &str = r#"max_window = 24h

decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
}

event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
}
"#;

const A5_MEM0_SAT_POLICY: &str = r#"
permit(principal is App::Agent, action == App::Action::"Transfer", resource is App::Gateway)
when temporal {
    !(App::Action::"Revoke"::notice{ input.user: context.input.user })
    since within 24h
    App::Action::"Approve"::notice{ input.user: context.input.user }
};
"#;

const A5_MEM0_UNSAT_POLICY: &str = r#"
permit(principal is App::Agent, action == App::Action::"Transfer", resource is App::Gateway)
when temporal {
    (!(App::Action::"Revoke"::notice{ input.user: context.input.user })
        since within 24h
        App::Action::"Approve"::notice{ input.user: context.input.user })
    && !(formerly within 24h App::Action::"Approve"::notice{ input.user: context.input.user })
};
"#;

/// 展开代价 `complete_k = 4` 的 `F_mem0` 策略（3 个正极性 `formerly` + 1 个 `since`），
/// 在 `mem0_complete_k_cap ∈ {0, 2, 12, 64}` 扫描中精准跨越 cap=2 与 cap=12 边界。
const A5_MEM0_CHAIN_K4_UNSAT_POLICY: &str = r#"
permit(principal is App::Agent, action == App::Action::"Transfer", resource is App::Gateway)
when temporal {
    formerly within 24h App::Action::"Step1"::notice{ input.user: context.input.user }
    && formerly within 24h App::Action::"Step2"::notice{ input.user: context.input.user }
    && formerly within 24h App::Action::"Step3"::notice{ input.user: context.input.user }
    && (!(App::Action::"Revoke"::notice{ input.user: context.input.user })
        since within 24h
        App::Action::"Approve"::notice{ input.user: context.input.user })
    && !(formerly within 24h App::Action::"Approve"::notice{ input.user: context.input.user })
};
"#;

struct A5CaseSpec {
    name: &'static str,
    description: &'static str,
    events: &'static str,
    policy: &'static str,
    clock: ClockDiscipline,
    engine_mode: EngineMode,
    enable_clock_monitor: bool,
}

fn a5_mem0_case_specs() -> Vec<A5CaseSpec> {
    vec![
        A5CaseSpec {
            name: "mem0_approval_sat_arrival",
            description: "Arrival+Partitioned full stack (ClockMonitor inapplicable to out-of-order clock), SAT approval",
            events: A5_PINNED_NOTICE_EVENTS,
            policy: A5_MEM0_SAT_POLICY,
            clock: ClockDiscipline::Arrival,
            engine_mode: EngineMode::Partitioned,
            enable_clock_monitor: true,
        },
        A5CaseSpec {
            name: "mem0_approval_unsat_arrival",
            description: "Arrival+Partitioned full stack, UNSAT approval: cap=0 falls back to Tier-3 Inconclusive; cap>=2 proves Verified",
            events: A5_PINNED_NOTICE_EVENTS,
            policy: A5_MEM0_UNSAT_POLICY,
            clock: ClockDiscipline::Arrival,
            engine_mode: EngineMode::Partitioned,
            enable_clock_monitor: true,
        },
        A5CaseSpec {
            name: "mem0_chain_k4_unsat_isolated",
            description: "Nondecreasing with ClockMonitor disabled, complete_k=4: crosses cap boundary between 2 (Tier-3) and 12 (SmallTraceMem0)",
            events: UNPINNED_NOTICE_EVENTS,
            policy: A5_MEM0_CHAIN_K4_UNSAT_POLICY,
            clock: ClockDiscipline::Nondecreasing,
            engine_mode: EngineMode::Global,
            enable_clock_monitor: false,
        },
        A5CaseSpec {
            name: "mem0_approval_unsat_monotone_full_stack",
            description: "Nondecreasing full stack (ClockMonitor enabled): query-level ProofScope switches cleanly from ClockMonitorDta (cap=0) to SmallTraceMem0 (cap>=2)",
            events: UNPINNED_NOTICE_EVENTS,
            policy: A5_MEM0_UNSAT_POLICY,
            clock: ClockDiscipline::Nondecreasing,
            engine_mode: EngineMode::Global,
            enable_clock_monitor: true,
        },
    ]
}

/// 恢复后的消融 A5：按目标环境的实际查询级 `EventUniverse` 与查询极性分类，并直接统计
/// `CheckOutcome` 携带的实际查询级 `ProofScope`，彻底消除旧版策略级与查询级口径错位。
async fn bench_ablation_a5_mem0_runs(fixed_runs: Option<usize>) -> Vec<Value> {
    let mut a5_rows = Vec::new();
    for spec in a5_mem0_case_specs() {
        let mut caps = Vec::new();
        for cap in [0usize, 2, 12, 64] {
            let mut mcfg = bench_config();
            mcfg.clock = spec.clock;
            mcfg.engine_mode = spec.engine_mode;
            mcfg.tier2.mem0_complete_k_cap = cap;
            mcfg.tier2.enable_clock_monitor = spec.enable_clock_monitor;
            let b = compile_inline(A5_MEM0_SCHEMA, spec.events, spec.policy, None, &mcfg)
                .expect("A5 编译成功");
            let qcert = query_level_classify_always_denies(&b, &mcfg, "Transfer");
            let (st, res) = bench_runs(|| check_always_denies(&b, &mcfg), fixed_runs).await;

            // 校验查询级 ProofScope 与查询级分类严格对齐（Proved 结果的 tier_used 必须与
            // 查询级分类一致，或由更强的 Tier-0/Tier-1 预检闭合）。
            let (actual_tier_used, actual_bound_cert, actual_unbounded, scope_aligned) = match &res
            {
                Ok(CheckOutcome::Proved { scope }) => {
                    let aligned = scope.tier_used == qcert.tier
                        || matches!(
                            scope.tier_used,
                            TierLevel::Tier0ZeroHistory | TierLevel::Tier1AbstractOver
                        );
                    assert!(
                        aligned,
                        "A5 查询级 ProofScope 与查询级分类错位: case={}, cap={}, scope={scope:?}, qcert={qcert:?}",
                        spec.name, cap
                    );
                    (
                        serde_json::to_value(scope.tier_used).unwrap_or(Value::Null),
                        scope
                            .bound_certificate
                            .as_ref()
                            .map(|c| serde_json::to_value(c).unwrap_or(Value::Null))
                            .unwrap_or(Value::Null),
                        Value::Bool(scope.is_unbounded_global_proof()),
                        Value::Bool(aligned),
                    )
                }
                Ok(CheckOutcome::SymbolicSat { scope, .. }) => (
                    serde_json::to_value(scope.tier_used).unwrap_or(Value::Null),
                    scope
                        .bound_certificate
                        .as_ref()
                        .map(|c| serde_json::to_value(c).unwrap_or(Value::Null))
                        .unwrap_or(Value::Null),
                    Value::Bool(scope.is_unbounded_global_proof()),
                    Value::Bool(scope.tier_used == qcert.tier),
                ),
                _ => (Value::Null, Value::Null, Value::Null, Value::Null),
            };

            caps.push(with_stats_and_timeout(
                json!({
                    "mem0_complete_k_cap": cap,
                    "query_classification": cert_to_json(&qcert),
                    "query_proof_scope": {
                        "tier_used": actual_tier_used,
                        "bound_certificate": actual_bound_cert,
                        "unbounded_global_proof": actual_unbounded,
                        "aligned_with_query_classification": scope_aligned,
                    },
                    "outcome": result_outcome_summary(&res),
                }),
                &st,
                "api",
                Some(mcfg.solver_timeout_ms),
            ));
        }
        println!("[A5] {} done", spec.name);
        a5_rows.push(json!({
            "case": spec.name,
            "description": spec.description,
            "clock": spec.clock.to_string(),
            "engine_mode": spec.engine_mode.to_string(),
            "enable_clock_monitor": spec.enable_clock_monitor,
            "caps": caps,
        }));
    }
    a5_rows
}

async fn bench_ablation_a5_mem0() -> Vec<Value> {
    bench_ablation_a5_mem0_runs(None).await
}

async fn bench_ablations_a1_to_a9() -> Value {
    let base = bench_config();
    let api_timeout = Some(base.solver_timeout_ms);

    // A1: 强制 Tier-3 BMC (K=8, 16) vs 全栈 Tier 0-3 路由（逐环境严格断言强制退化至 Tier-3）
    let mut a1_rows = Vec::new();
    let a1_cases: Vec<(&str, &str, &str, &str, String, bool)> = vec![
        (
            "11_bapa_quorum_unsat_25",
            "Release",
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            b11_quorum_unsat_policy(25),
            true,
        ),
        (
            "12_clock_monitor_mfa_unsat_8h",
            "Trade",
            B12_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            b12_session_mfa_policy(28_800, true),
            true,
        ),
        (
            "13_clock_monitor_klru_cooldown",
            "Deploy",
            B13_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            B13_KLRU_POLICY.to_string(),
            false,
        ),
    ];
    for (name, target_action, schema, evs, pol, expect_unsat) in &a1_cases {
        let full_b = compile_inline(schema, evs, pol, None, &base).expect("A1 full 编译");
        let full_qcert = query_level_classify_always_denies(&full_b, &base, target_action);
        assert_eq!(
            full_qcert.tier,
            TierLevel::Tier2ExactDecidable,
            "A1 {name} 全栈模式必须命中 Tier-2 认证路由: {full_qcert:?}"
        );
        let (full_s, full_r) = bench_adaptive(|| check_always_denies(&full_b, &base)).await;
        let mut bmc_entries = Vec::new();
        for k in [8usize, 16] {
            let bmc_cfg = AnalysisConfig {
                max_history_k: k,
                tier2: Tier2Config {
                    enable_bapa_distinct: false,
                    enable_clock_monitor: false,
                    mem0_complete_k_cap: 0,
                    ..Tier2Config::default()
                },
                ..bench_config()
            };
            let bmc_b = compile_inline(schema, evs, pol, None, &bmc_cfg).expect("A1 bmc 编译");
            // 逐环境严格断言强制 BMC 配置确实落入 Tier3BoundedK(k)（未误落入其他 Tier-2 路由）。
            let polarities = scan_bundle_leaf_polarities(&bmc_b, false);
            for env_bundle in bmc_b.envs() {
                let u = EventUniverse::build(&[&bmc_b], env_bundle.env());
                let ecert = classify_bundle_for_query(&bmc_b, Some(&u), &polarities, &bmc_cfg)
                    .expect("A1 bmc env classify");
                assert_eq!(
                    ecert.tier,
                    TierLevel::Tier3BoundedK(k),
                    "A1 {name} k={k} 环境 {} 须强制落入 Tier3BoundedK({k}): {ecert:?}",
                    env_bundle.env_summary()
                );
                assert!(
                    ecert.fragment.is_none(),
                    "A1 {name} k={k} 强制 Tier-3 不得命中任何 Tier-2 片段: {ecert:?}"
                );
            }
            let bmc_qcert = query_level_classify_always_denies(&bmc_b, &bmc_cfg, target_action);
            assert!(
                matches!(
                    bmc_qcert.bound_certificate,
                    Some(BoundCertificate::BoundedFallback { max_history_k }) if max_history_k == k
                ),
                "A1 {name} k={k} 须签发 BoundedFallback({k}): {bmc_qcert:?}"
            );

            let (bs, br) = bench_adaptive(|| check_always_denies(&bmc_b, &bmc_cfg)).await;
            if *expect_unsat {
                match br.as_ref().expect("A1 bmc UNSAT 执行成功") {
                    CheckOutcome::Proved { scope } => {
                        assert_eq!(
                            scope.tier_used,
                            TierLevel::Tier3BoundedK(k),
                            "A1 {name} k={k} UNSAT 实际 ProofScope 须为 Tier3BoundedK({k}): {scope:?}"
                        );
                        assert!(
                            !scope.is_unbounded_global_proof(),
                            "A1 {name} k={k} 强制 BMC 不得声称全域无界证明"
                        );
                    }
                    other => panic!("A1 {name} k={k} 预期有界 Proved，实际 {other:?}"),
                }
            }
            bmc_entries.push(with_stats_and_timeout(
                json!({
                    "k": k,
                    "forced_query_classification": cert_to_json(&bmc_qcert),
                    "outcome": result_outcome_summary(&br),
                }),
                &bs,
                "api",
                Some(bmc_cfg.solver_timeout_ms),
            ));
        }
        println!("[A1] {name}: full {:.3} ms", full_s.median_ms);
        a1_rows.push(json!({
            "case": name,
            "full_query_classification": cert_to_json(&full_qcert),
            "full_stack": with_stats_and_timeout(result_outcome_summary(&full_r), &full_s, "api", api_timeout),
            "forced_tier3_bmc": bmc_entries,
        }));
    }

    // A2: SA 持久会话复用 + core-guided refine 对照（使用真实 AccessSummaryBudget 字段，严禁吞错）
    let mut a2_rows = Vec::new();
    let d10_dir = fixtures_dir().join("10_defects_and_sa/10d_multi_tier_access_summary");
    let d10_bundle =
        compile_bundle(&d10_dir, &d10_dir.join("policies.dw"), None, &base).expect("10d 编译成功");
    let b17_bundle = compile_inline(
        B17_SCHEMA,
        ENTERPRISE_EVENTS,
        B17_POLICY,
        Some(B17_PROVIDERS_JSON),
        &base,
    )
    .expect("17 编译成功");
    for (name, bundle, max_q) in [
        ("10d_multi_tier", &d10_bundle, 128usize),
        ("17_enterprise", &b17_bundle, 64),
    ] {
        let bud_unguided = AccessSummaryBudget {
            max_dims: 6,
            max_queries: max_q,
            enable_core_guided_refine: false,
            enable_zero_query_may_projection: false,
            ..AccessSummaryBudget::default()
        };
        let bud_guided = AccessSummaryBudget {
            enable_core_guided_refine: true,
            ..bud_unguided.clone()
        };
        let bud_full = AccessSummaryBudget {
            enable_zero_query_may_projection: true,
            ..bud_guided.clone()
        };
        let (s_indep, r_indeps) = bench_adaptive_all(|| async {
            let (mut all, mut trace) =
                summarize_access_with_trace(bundle, SigmaKind::Zero, &bud_unguided, &base).await?;
            let (m, mt) =
                summarize_access_with_trace(bundle, SigmaKind::May, &bud_unguided, &base).await?;
            let (c, ct) =
                summarize_access_with_trace(bundle, SigmaKind::Cond, &bud_unguided, &base).await?;
            all.extend(m);
            all.extend(c);
            trace.envs.extend(mt.envs);
            trace.envs.extend(ct.envs);
            Ok::<(Vec<AccessSummaryResult>, SaTraceReport), grimsel_symcc::Error>((all, trace))
        })
        .await;
        let (s_guided, r_guideds) =
            bench_adaptive_all(|| summarize_all_tiers_with_trace(bundle, &bud_guided, &base)).await;
        let (s_full, r_fulls) =
            bench_adaptive_all(|| summarize_all_tiers_with_trace(bundle, &bud_full, &base)).await;
        let indep_ok: Vec<(Vec<AccessSummaryResult>, SaTraceReport)> = r_indeps
            .into_iter()
            .enumerate()
            .map(|(idx, r)| {
                r.unwrap_or_else(|e| {
                    panic!("A2 {name} separate_unguided 第 {idx} 次样本意外失败（严禁吞错）: {e}")
                })
            })
            .collect();
        let guided_ok: Vec<(Vec<AccessSummaryResult>, SaTraceReport)> = r_guideds
            .into_iter()
            .enumerate()
            .map(|(idx, r)| {
                r.unwrap_or_else(|e| {
                    panic!("A2 {name} shared_core_guided 第 {idx} 次样本意外失败（严禁吞错）: {e}")
                })
            })
            .collect();
        let full_ok: Vec<(Vec<AccessSummaryResult>, SaTraceReport)> = r_fulls
            .into_iter()
            .enumerate()
            .map(|(idx, r)| {
                r.unwrap_or_else(|e| {
                    panic!(
                        "A2 {name} shared_core_guided_plus_proj 第 {idx} 次样本意外失败（严禁吞错）: {e}"
                    )
                })
            })
            .collect();
        let indep_res = &indep_ok[0].0;
        let guided_res = &guided_ok[0].0;
        let full_res = &full_ok[0].0;
        println!(
            "[A2] {name}: separate_unguided {:.3} ms, shared_guided {:.3} ms, shared_guided_proj {:.3} ms",
            s_indep.median_ms, s_guided.median_ms, s_full.median_ms
        );
        a2_rows.push(json!({
            "case": name,
            "separate_unguided": with_stats_and_timeout(
                json!({
                    "queries_used_total": indep_res.iter().map(|r| r.queries_used).sum::<usize>(),
                    "truncated": indep_res.iter().any(|r| r.truncated),
                }),
                &s_indep,
                "api",
                api_timeout,
            ),
            "shared_core_guided": with_stats_and_timeout(
                json!({
                    "queries_used_total": guided_res.iter().map(|r| r.queries_used).sum::<usize>(),
                    "truncated": guided_res.iter().any(|r| r.truncated),
                }),
                &s_guided,
                "api",
                api_timeout,
            ),
            "shared_core_guided_plus_proj": with_stats_and_timeout(
                json!({
                    "queries_used_total": full_res.iter().map(|r| r.queries_used).sum::<usize>(),
                    "truncated": full_res.iter().any(|r| r.truncated),
                }),
                &s_full,
                "api",
                api_timeout,
            ),
        }));
    }

    // A3: lazy_slot_widening: false vs true
    let mut a3_rows = Vec::new();
    let f09a_dir = fixtures_dir().join("09_full_operator_matrix/09a_sum_quota_guard");
    let b14_schema_2 = b14_convex_box_schema(2);
    let b14_pol_2 = b14_convex_box_policy(2, 1_000_000, 5_000_000);
    let b14_schema_6 = b14_convex_box_schema(6);
    let b14_pol_6 = b14_convex_box_policy(6, 1_000_000, 5_000_000);
    for (name, bundle_opt) in [
        (
            "09a_sum_quota_guard",
            compile_bundle(&f09a_dir, &f09a_dir.join("policies.dw"), None, &base).expect("09a"),
        ),
        (
            "14_convex_box_2cat",
            compile_inline(
                &b14_schema_2,
                UNPINNED_NOTICE_EVENTS,
                &b14_pol_2,
                None,
                &base,
            )
            .expect("14_2"),
        ),
        (
            "14_convex_box_6cat",
            compile_inline(
                &b14_schema_6,
                UNPINNED_NOTICE_EVENTS,
                &b14_pol_6,
                None,
                &base,
            )
            .expect("14_6"),
        ),
    ] {
        let mut eager_cfg = bench_config();
        eager_cfg.tier2.lazy_slot_widening = false;
        let mut lazy_cfg = bench_config();
        lazy_cfg.tier2.lazy_slot_widening = true;
        let eager_cert = classify_bundle(&bundle_opt, &eager_cfg).expect("A3 eager cert");
        let lazy_cert = classify_bundle(&bundle_opt, &lazy_cfg).expect("A3 lazy cert");
        let (se, re) = bench_adaptive(|| check_always_denies(&bundle_opt, &eager_cfg)).await;
        let (sl, rl) = bench_adaptive(|| check_always_denies(&bundle_opt, &lazy_cfg)).await;
        println!(
            "[A3] {name}: eager {:.3} ms, lazy {:.3} ms",
            se.median_ms, sl.median_ms
        );
        a3_rows.push(json!({
            "case": name,
            "eager_false": with_stats_and_timeout(
                json!({
                    "stages": eager_cert.slot_schedule.as_ref().map(|s| &s.stages),
                    "full_slots_j": eager_cert.slot_schedule.as_ref().map(|s| s.full_slots_j),
                    "outcome": result_outcome_summary(&re),
                }),
                &se,
                "api",
                Some(eager_cfg.solver_timeout_ms),
            ),
            "lazy_true": with_stats_and_timeout(
                json!({
                    "stages": lazy_cert.slot_schedule.as_ref().map(|s| &s.stages),
                    "full_slots_j": lazy_cert.slot_schedule.as_ref().map(|s| s.full_slots_j),
                    "outcome": result_outcome_summary(&rl),
                }),
                &sl,
                "api",
                Some(lazy_cfg.solver_timeout_ms),
            ),
        }));
    }

    // A4: enable_convex_box_bound: false (IntegerCone) vs true (ConvexBox)
    let mut a4_rows = Vec::new();
    for (name, bundle) in [
        (
            "09a_sum_quota_guard",
            compile_bundle(&f09a_dir, &f09a_dir.join("policies.dw"), None, &base).expect("09a"),
        ),
        (
            "14_convex_box_2cat",
            compile_inline(
                &b14_schema_2,
                UNPINNED_NOTICE_EVENTS,
                &b14_pol_2,
                None,
                &base,
            )
            .expect("14_2"),
        ),
        (
            "14_convex_box_6cat",
            compile_inline(
                &b14_schema_6,
                UNPINNED_NOTICE_EVENTS,
                &b14_pol_6,
                None,
                &base,
            )
            .expect("14_6"),
        ),
    ] {
        let mut cone_cfg = bench_config();
        cone_cfg.tier2.enable_convex_box_bound = false;
        let mut box_cfg = bench_config();
        box_cfg.tier2.enable_convex_box_bound = true;
        let cone_cert = classify_bundle(&bundle, &cone_cfg).expect("A4 cone cert");
        let box_cert = classify_bundle(&bundle, &box_cfg).expect("A4 box cert");
        let j_cone = cone_cert.slot_schedule.as_ref().map(|s| s.full_slots_j);
        let j_box = box_cert.slot_schedule.as_ref().map(|s| s.full_slots_j);
        let (sc, rc) = bench_adaptive(|| check_always_denies(&bundle, &cone_cfg)).await;
        let (sb, rb) = bench_adaptive(|| check_always_denies(&bundle, &box_cfg)).await;
        let ratio = match (j_cone, j_box) {
            (Some(c), Some(b)) if b > 0 => Some(round3(c as f64 / b as f64)),
            _ => None,
        };
        println!(
            "[A4] {name}: J_cone={j_cone:?} ({:.3} ms) vs J_box={j_box:?} ({:.3} ms), ratio={ratio:?}",
            sc.median_ms, sb.median_ms
        );
        a4_rows.push(json!({
            "case": name,
            "slot_compression_ratio": ratio,
            "integer_cone_false": with_stats_and_timeout(
                json!({
                    "certificate": cone_cert.bound_certificate,
                    "full_slots_j": j_cone,
                    "dimension_d": cone_cert.slot_schedule.as_ref().map(|s| s.dimension_d),
                    "delta_bound": cone_cert.slot_schedule.as_ref().map(|s| s.delta_bound),
                    "outcome": result_outcome_summary(&rc),
                }),
                &sc,
                "api",
                Some(cone_cfg.solver_timeout_ms),
            ),
            "convex_box_true": with_stats_and_timeout(
                json!({
                    "certificate": box_cert.bound_certificate,
                    "full_slots_j": j_box,
                    "dimension_d": box_cert.slot_schedule.as_ref().map(|s| s.dimension_d),
                    "delta_bound": box_cert.slot_schedule.as_ref().map(|s| s.delta_bound),
                    "outcome": result_outcome_summary(&rb),
                }),
                &sb,
                "api",
                Some(box_cfg.solver_timeout_ms),
            ),
        }));
    }

    // A5: SmallTraceMem0 mem0_complete_k_cap 扫描（按查询级 ProofScope 统计）
    let a5_rows = bench_ablation_a5_mem0().await;

    // A6: ClockMonitor 窗口尺度扫描 W ∈ {10, 100, 1000, 10000, 86400} + enable_loop_acceleration 开关
    let mut a6_rows = Vec::new();
    for w in [10u64, 100, 1_000, 10_000, 86_400] {
        let (prog, target) =
            build_forced_long_chain(w, ClockDiscipline::Nondecreasing).expect("A6 monitor build");
        let cfg_on = MonitorSearchConfig {
            max_zones: 20_000,
            enable_loop_acceleration: true,
            verify_unsat_invariant: true,
        };
        let cfg_off = MonitorSearchConfig {
            max_zones: 20_000,
            enable_loop_acceleration: false,
            verify_unsat_invariant: true,
        };
        let (s_on, r_on) = bench_adaptive(|| async {
            check_monitor_target(
                &prog,
                &prog.alphabet,
                &TargetEvalMode::CustomNode(target),
                &cfg_on,
            )
        })
        .await;
        let (s_off, r_off) = bench_adaptive(|| async {
            check_monitor_target(
                &prog,
                &prog.alphabet,
                &TargetEvalMode::CustomNode(target),
                &cfg_off,
            )
        })
        .await;
        let fmt_mon = |r: &MonitorSearchResult| match r {
            MonitorSearchResult::Reachable {
                total_events,
                macro_used,
                explored_zones,
                ..
            } => json!({
                "status": "reachable",
                "total_events": total_events.to_string(),
                "macro_used": macro_used,
                "explored_zones": explored_zones,
            }),
            MonitorSearchResult::Unreachable {
                explored_states,
                explored_zones,
                inductive_verified,
            } => json!({
                "status": "unreachable",
                "explored_states": explored_states,
                "explored_zones": explored_zones,
                "inductive_verified": inductive_verified,
            }),
            MonitorSearchResult::ResourceCapped {
                reason,
                explored_zones,
            } => json!({
                "status": "resource-capped",
                "reason": reason,
                "explored_zones": explored_zones,
            }),
        };

        let mfa_b = compile_inline(
            B12_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &b12_session_mfa_policy(w, true),
            None,
            &base,
        )
        .expect("A6 e2e mfa 编译");
        let (s_e2e, r_e2e) = bench_adaptive(|| check_always_denies(&mfa_b, &base)).await;
        println!(
            "[A6] W={w}s: accel_on {:.3} ms, accel_off {:.3} ms, e2e_mfa_unsat {:.3} ms",
            s_on.median_ms, s_off.median_ms, s_e2e.median_ms
        );
        a6_rows.push(json!({
            "window_secs": w,
            "monitor_accel_on": with_stats_and_timeout(fmt_mon(&r_on), &s_on, "native-monitor", None),
            "monitor_accel_off": with_stats_and_timeout(fmt_mon(&r_off), &s_off, "native-monitor", None),
            "e2e_12_mfa_unsat": with_stats_and_timeout(result_outcome_summary(&r_e2e), &s_e2e, "api", api_timeout),
        }));
    }

    // A7: 零查询投影 Sigma_cond -> Sigma_may vs 直接求解 SigmaKind::May（基于 Trace 精确统计投影/回退/纯静态复用）
    let mut a7_rows = Vec::new();
    let f01_dir = fixtures_dir().join("01_zero_history_cold_start");
    let f01_bundle =
        compile_bundle(&f01_dir, &f01_dir.join("policies.dw"), None, &base).expect("01");
    for (name, bundle, max_q) in [
        ("01_zero_history_cold_start", &f01_bundle, 128usize),
        ("10d_multi_tier_access_summary", &d10_bundle, 128),
        ("17_enterprise_data_perimeter_suite", &b17_bundle, 64),
    ] {
        let bud_proj = AccessSummaryBudget {
            max_dims: 6,
            max_queries: max_q,
            enable_zero_query_may_projection: true,
            ..AccessSummaryBudget::default()
        };
        let bud_direct = AccessSummaryBudget {
            enable_zero_query_may_projection: false,
            ..bud_proj.clone()
        };
        let (sp, rp) =
            bench_adaptive(|| summarize_all_tiers_with_trace(bundle, &bud_proj, &base)).await;
        let (sd, rd) = bench_adaptive(|| {
            summarize_access_with_trace(bundle, SigmaKind::May, &bud_direct, &base)
        })
        .await;
        let (all, all_trace) = rp.unwrap_or_else(|e| {
            panic!("A7 {name} summarize_all_tiers_with_trace 意外失败（严禁吞错）: {e}")
        });
        let (direct, _direct_trace) = rd.unwrap_or_else(|e| {
            panic!("A7 {name} summarize_access_with_trace 意外失败（严禁吞错）: {e}")
        });
        let proj_may: Vec<&AccessSummaryResult> = all
            .iter()
            .filter(|r| r.sigma_kind == SigmaKind::May)
            .collect();
        let proj_q: usize = proj_may.iter().map(|r| r.queries_used).sum();
        let direct_q: usize = direct.iter().map(|r| r.queries_used).sum();
        let sets_eq = direct.iter().all(|d| {
            proj_may
                .iter()
                .find(|p| p.env == d.env)
                .is_some_and(|p| canonical_static_cube_set(p) == canonical_static_cube_set(d))
        });

        let mut projection_succeeded_envs = 0usize;
        let mut pure_static_reused_envs = 0usize;
        let mut no_decision_sig_envs = 0usize;
        let mut projection_fallback_envs = 0usize;
        let mut env_projection_status = Vec::new();
        for env_trace in all_trace
            .envs
            .iter()
            .filter(|t| t.sigma_kind == SigmaKind::May)
        {
            let status =
                if env_trace.steps.iter().any(|s| {
                    s.kind == "zero_query_projection" && s.outcome == "projected_from_cond"
                }) {
                    projection_succeeded_envs += 1;
                    "projected_from_cond"
                } else if env_trace
                    .steps
                    .iter()
                    .any(|s| s.kind == "pure_cedar_reuse" && s.outcome == "reused_from_zero")
                {
                    pure_static_reused_envs += 1;
                    "pure_static_reused"
                } else if env_trace
                    .steps
                    .iter()
                    .any(|s| s.kind == "fast_no_decision_sig")
                {
                    no_decision_sig_envs += 1;
                    "no_decision_sig"
                } else {
                    projection_fallback_envs += 1;
                    "fallback_direct_may"
                };
            env_projection_status.push(json!({
                "env": env_trace.env.to_string(),
                "status": status,
                "queries_used": env_trace.queries_used,
                "truncated": env_trace.truncated,
            }));
        }
        assert_eq!(
            projection_succeeded_envs
                + pure_static_reused_envs
                + no_decision_sig_envs
                + projection_fallback_envs,
            proj_may.len(),
            "A7 {name} 投影/复用/回退环境计数之和须等于 Sigma_may 环境总数"
        );
        let detail = json!({
            "projected_may_queries": proj_q,
            "direct_may_queries": direct_q,
            "projected_may_cubes": proj_may.iter().map(|r| r.cubes.len()).sum::<usize>(),
            "direct_may_cubes": direct.iter().map(|r| r.cubes.len()).sum::<usize>(),
            "cube_sets_equal": sets_eq,
            "all_tiers_total_queries": all.iter().map(|r| r.queries_used).sum::<usize>(),
            "total_may_envs": proj_may.len(),
            "projection_succeeded_envs": projection_succeeded_envs,
            "projection_fallback_envs": projection_fallback_envs,
            "pure_static_reused_envs": pure_static_reused_envs,
            "no_decision_sig_envs": no_decision_sig_envs,
            "env_projection_status": env_projection_status,
        });
        println!(
            "[A7] {name}: all_with_proj {:.3} ms (proj={projection_succeeded_envs}, fallback={projection_fallback_envs}, static_reuse={pure_static_reused_envs}), direct_may {:.3} ms",
            sp.median_ms, sd.median_ms
        );
        a7_rows.push(json!({
            "case": name,
            "comparison": detail,
            "all_tiers_zero_query_proj_stats": with_stats_and_timeout(json!({}), &sp, "api", api_timeout),
            "direct_sigma_may_stats": with_stats_and_timeout(json!({}), &sd, "api", api_timeout),
        }));
    }

    // A8: compile_pure_rhai: true vs (false, cegar=4) vs (false, cegar=0)
    let mut a8_rows = Vec::new();
    let a8_cases = [
        (
            "15_record_risk_scorer_unsat",
            B15_SCHEMA,
            B15_POLICY_UNSAT,
            B15_PROVIDERS_JSON,
        ),
        (
            "15_scalar_unpinned_unsat",
            B15_SCALAR_SCHEMA,
            B15_SCALAR_UNPINNED_POLICY,
            B15_SCALAR_PROVIDERS_JSON,
        ),
        (
            "15_scalar_pinned_42_unsat",
            B15_SCALAR_SCHEMA,
            B15_SCALAR_PINNED_POLICY,
            B15_SCALAR_PROVIDERS_JSON,
        ),
    ];
    for (name, schema, pol, prov) in a8_cases {
        let modes = [
            ("pure_compiled_smt", true, 4usize),
            ("point_refined_cegar_4", false, 4),
            ("uninterpreted_congruence_0", false, 0),
        ];
        let mut results = Vec::new();
        for (label, compile_pure, rounds) in modes {
            let mut rcfg = bench_config();
            rcfg.tier2.compile_pure_rhai = compile_pure;
            rcfg.tier2.provider_cegar_max_rounds = rounds;
            let b = compile_inline(schema, UNPINNED_NOTICE_EVENTS, pol, Some(prov), &rcfg)
                .expect("A8 编译");
            let (st, res) = bench_adaptive(|| check_always_denies(&b, &rcfg)).await;
            results.push(with_stats_and_timeout(
                json!({
                    "mode": label,
                    "compile_pure_rhai": compile_pure,
                    "provider_cegar_max_rounds": rounds,
                    "outcome": result_outcome_summary(&res),
                }),
                &st,
                "api",
                Some(rcfg.solver_timeout_ms),
            ));
        }
        println!("[A8] {name} done");
        a8_rows.push(json!({ "case": name, "modes": results }));
    }

    // A9: BapaDistinct 阈值扫描 N ∈ {2, 5, 10, 25, 50, 100} vs enable_bapa_distinct: false
    let mut a9_rows = Vec::new();
    for n in [2u64, 5, 10, 25, 50, 100] {
        let mut on_cfg = bench_config();
        on_cfg.tier2.enable_bapa_distinct = true;
        let mut off_cfg = bench_config();
        off_cfg.tier2.enable_bapa_distinct = false;
        let pol_sat = b11_quorum_sat_policy(n);
        let pol_unsat = b11_quorum_unsat_policy(n);
        let b_sat_on = compile_inline(B11_SCHEMA, UNPINNED_NOTICE_EVENTS, &pol_sat, None, &on_cfg)
            .expect("A9");
        let b_unsat_on = compile_inline(
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &pol_unsat,
            None,
            &on_cfg,
        )
        .expect("A9");
        let b_unsat_off = compile_inline(
            B11_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &pol_unsat,
            None,
            &off_cfg,
        )
        .expect("A9");
        let (ss_on, rs_on) = bench_adaptive(|| check_always_denies(&b_sat_on, &on_cfg)).await;
        let (su_on, ru_on) = bench_adaptive(|| check_always_denies(&b_unsat_on, &on_cfg)).await;
        let (su_off, ru_off) = bench_adaptive(|| check_always_denies(&b_unsat_off, &off_cfg)).await;
        println!(
            "[A9] N={n}: bapa_sat {:.3} ms, bapa_unsat {:.3} ms, bapa_off_unsat {:.3} ms",
            ss_on.median_ms, su_on.median_ms, su_off.median_ms
        );
        a9_rows.push(json!({
            "threshold_n": n,
            "bapa_enabled_sat": with_stats_and_timeout(result_outcome_summary(&rs_on), &ss_on, "api", Some(on_cfg.solver_timeout_ms)),
            "bapa_enabled_unsat": with_stats_and_timeout(result_outcome_summary(&ru_on), &su_on, "api", Some(on_cfg.solver_timeout_ms)),
            "bapa_disabled_unsat": with_stats_and_timeout(result_outcome_summary(&ru_off), &su_off, "api", Some(off_cfg.solver_timeout_ms)),
        }));
    }

    json!({
        "a1_bmc_vs_full_stack": a1_rows,
        "a2_session_and_core_guided_sa": a2_rows,
        "a3_lazy_slot_widening": a3_rows,
        "a4_convex_box_vs_integer_cone": a4_rows,
        "a5_mem0_complete_k_cap": a5_rows,
        "a6_clock_monitor_window_scale": a6_rows,
        "a7_zero_query_may_projection": a7_rows,
        "a8_pure_rhai_vs_cegar_vs_euf": a8_rows,
        "a9_bapa_distinct_threshold_sweep": a9_rows,
    })
}

// ---------------------------------------------------------------------------
// 模块 B2：合成策略构造（Curve 1/2/3/4/5 既有扩展曲线）
// ---------------------------------------------------------------------------

const SYNTH_EVENTS: &str = r#"max_window = 24h

decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource:  resourceType(A),
    requestId:       String,
}

event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource:  resourceType(A),
    requestId:       String,
}
"#;

fn synth_actions_schema(actions: &[(String, bool)]) -> String {
    let mut s = String::from(
        "namespace App {\n  type SystemContext = { now: datetime };\n  \
         type UserInput = { user: String };\n  \
         type AmountInput = { user: String, amount: Long };\n  \
         type EmptyOutput = {  };\n  entity Gateway;\n  entity Agent = { id: String };\n",
    );
    for (name, has_amount) in actions {
        let input = if *has_amount {
            "AmountInput"
        } else {
            "UserInput"
        };
        s.push_str(&format!(
            "  action \"{name}\" appliesTo {{ principal: [Agent], resource: [Gateway], \
             context: {{ input: {input}, output?: EmptyOutput, system: SystemContext }} }};\n"
        ));
    }
    s.push_str("}\n");
    s
}

fn write_synth_case(name: &str, actions: &[(String, bool)], files: &[(&str, String)]) -> PathBuf {
    let dir = scratch_dir().join(name);
    fs::create_dir_all(&dir).expect("创建合成夹具目录");
    fs::write(
        dir.join("actions.cedarschema"),
        synth_actions_schema(actions),
    )
    .expect("写 action schema");
    fs::write(dir.join("events.dwschema"), SYNTH_EVENTS).expect("写 event schema");
    for (file, content) in files {
        fs::write(dir.join(file), content).expect("写合成策略");
    }
    dir
}

/// Curve 1：w 条 permit 规则对同一事件体 `Ping::notice` 各取一个不同时间窗。
fn curve1_policy(w: usize) -> String {
    let mut s = String::new();
    for k in 0..w {
        let limit = 100 * k;
        let window = 2 * k + 1;
        s.push_str(&format!(
            "permit (\n    principal,\n    action == App::Action::\"Call\",\n    resource\n)\nwhen {{ context.input.amount >= {limit} }}\nwhen temporal {{\n    formerly within {window}m App::Action::\"Ping\"::notice{{ input.user: context.input.user }}\n}};\n"
        ));
    }
    s
}

/// Curve 2：09c 型历史计数门限（Ping 为 history-only notice，当前 Archive 不计入）。
fn curve2_policy(threshold: u64) -> String {
    format!(
        "permit (\n    principal,\n    action == App::Action::\"Archive\",\n    resource\n)\nwhen temporal {{\n    exists (n: Long). (\n        (count for (t: Timepoint). where (\n            formerly within 24h (App::Action::\"Ping\"::notice{{ input.user: context.input.user }} && tp(t))\n        )) == n && n >= {threshold}\n    )\n}};\n"
    )
}

/// Curve 1 — Tier-1 多时间窗扩展：W ∈ {1,2,4,8,12}。
async fn bench_curve1() -> Vec<Value> {
    let actions: Vec<(String, bool)> = vec![("Call".into(), true), ("Ping".into(), false)];
    let cfg = bench_config();
    let api_timeout = Some(cfg.solver_timeout_ms);
    let mut rows = Vec::new();
    for w in [1usize, 2, 4, 8, 12] {
        let dir = write_synth_case(
            &format!("curve1_w{w}"),
            &actions,
            &[("policies.dw", curve1_policy(w))],
        );
        let policy = dir.join("policies.dw");
        let bundle = compile_bundle(&dir, &policy, None, &cfg).expect("curve1 策略编译成功");
        let (ne_stats, ne_result) = bench(|| check_never_errors(&bundle, &cfg)).await;
        let ne_outcome = ne_result.expect("check_never_errors 执行成功");
        let never_errors = with_stats_and_timeout(
            json!({ "outcome": outcome_summary(&ne_outcome) }),
            &ne_stats,
            "api",
            api_timeout,
        );
        let mut argv = base_argv(&dir, None);
        argv.extend([
            "analyze".into(),
            "--policy".into(),
            policy.to_string_lossy().into_owned(),
        ]);
        let cli_timeout = Some(cli_effective_timeout_ms(&argv));
        let (a_stats, a_results) = bench_adaptive_all(|| run_cli_analyze_with_trace(&argv)).await;
        let runs: Vec<CliAnalyzeRun> = a_results
            .into_iter()
            .map(|r| r.expect("curve1 analyze 执行成功"))
            .collect();
        let analyze = with_stats_and_timeout(
            summarize_cli_analyze_samples(&runs),
            &a_stats,
            "cli",
            cli_timeout,
        );
        println!(
            "[Curve1] W={w}: never_errors {:.3} ms ({}), analyze {:.3} ms",
            ne_stats.median_ms,
            outcome_label(&ne_outcome),
            a_stats.median_ms
        );
        rows.push(
            json!({ "w_count": w, "check_never_errors": never_errors, "analyze_all": analyze }),
        );
    }
    rows
}

/// Curve 2 — Tier-2 计数阈值规模无关性：N ∈ {3,10,100,1000,25000}。
async fn bench_curve2() -> Vec<Value> {
    let actions: Vec<(String, bool)> = vec![("Ping".into(), false), ("Archive".into(), false)];
    let cfg = bench_config();
    let api_timeout = Some(cfg.solver_timeout_ms);
    let mut rows = Vec::new();
    for n in [3u64, 10, 100, 1_000, 25_000] {
        let dir = write_synth_case(
            &format!("curve2_n{n}"),
            &actions,
            &[
                ("policies_lo.dw", curve2_policy(n - 1)),
                ("policies_hi.dw", curve2_policy(n)),
            ],
        );
        let lo = compile_bundle(&dir, &dir.join("policies_lo.dw"), None, &cfg)
            .expect("curve2 宽策略编译成功");
        let hi = compile_bundle(&dir, &dir.join("policies_hi.dw"), None, &cfg)
            .expect("curve2 紧策略编译成功");
        let (stats, result) =
            bench(|| check_implies(&lo, &hi, DeploymentSchedule::ColdStart, &cfg)).await;
        let report = result.expect("check_implies 执行成功");
        assert!(!report.passed, "Curve2 N={n}: 宽策略蕴含紧策略必为假");
        let outcomes: Vec<Value> = report
            .env_outcomes
            .iter()
            .map(|e| json!({ "env": e.env.to_string(), "outcome": outcome_summary(&e.outcome) }))
            .collect();
        println!(
            "[Curve2] N={n}: check_implies {:.3} ms, outcomes={:?}",
            stats.median_ms,
            report
                .env_outcomes
                .iter()
                .map(|e| outcome_label(&e.outcome))
                .collect::<Vec<_>>()
        );
        rows.push(with_stats_and_timeout(
            json!({
                "threshold_n": n,
                "passed": report.passed,
                "inconclusive": report.inconclusive,
                "env_outcomes": outcomes,
            }),
            &stats,
            "api",
            api_timeout,
        ));
    }
    rows
}

/// Curve 3：R 条独立动作的 `sum(...) > Limit` forbid 规则 + 1 条 permit。
fn curve3_policy(r: usize) -> String {
    let mut s = String::from(
        "permit (\n    principal,\n    action == App::Action::\"Transfer\",\n    resource\n);\n",
    );
    for k in 0..r {
        let limit = 1000 + 100 * k;
        s.push_str(&format!(
            "forbid (\n    principal,\n    action == App::Action::\"Transfer\",\n    resource\n)\nwhen temporal {{\n    exists (total: Long). (\n        (sum a for (a: Long), (t: Timepoint). where (\n            formerly within 1h (App::Action::\"Pay{k}\"::notice{{ input.user: context.input.user, input.amount: a }} && tp(t))\n        )) == total && total > {limit}\n    )\n}};\n"
        ));
    }
    s
}

/// Curve 3 — Tier-2 加权 sum 规则规模：R ∈ {1,2,4,6,8}。
async fn bench_curve3() -> Vec<Value> {
    let cfg = bench_config();
    let api_timeout = Some(cfg.solver_timeout_ms);
    let mut rows = Vec::new();
    for r in [1usize, 2, 4, 6, 8] {
        let actions: Vec<(String, bool)> = std::iter::once(("Transfer".to_string(), true))
            .chain((0..r).map(|k| (format!("Pay{k}"), true)))
            .collect();
        let dir = write_synth_case(
            &format!("curve3_r{r}"),
            &actions,
            &[("policies.dw", curve3_policy(r))],
        );
        let policy = dir.join("policies.dw");
        let (v_stats, validate) =
            bench_adaptive(|| validate_workload(&dir, &policy, None, None)).await;
        let validate = with_stats_and_timeout(validate, &v_stats, "api", api_timeout);
        let bundle = compile_bundle(&dir, &policy, None, &cfg).expect("curve3 策略编译成功");
        let (ne_stats, ne_result) = bench(|| check_never_errors(&bundle, &cfg)).await;
        let ne_outcome = ne_result.expect("check_never_errors 执行成功");
        let never_errors = with_stats_and_timeout(
            json!({ "outcome": outcome_summary(&ne_outcome) }),
            &ne_stats,
            "api",
            api_timeout,
        );
        println!(
            "[Curve3] R={r}: validate {:.3} ms, never_errors {:.3} ms ({})",
            v_stats.median_ms,
            ne_stats.median_ms,
            outcome_label(&ne_outcome)
        );
        rows.push(
            json!({ "r_rules": r, "validate": validate, "check_never_errors": never_errors }),
        );
    }
    rows
}

/// Curve 4：固定 previous + since 时序链策略（复用夹具 09b 的 schema，只读引用）。
fn curve4_policy() -> String {
    String::from(
        "permit (\n    principal,\n    action == App::Action::\"Transfer\",\n    resource\n)\nwhen temporal {\n    exists (u: String). exists (limit: Long). (\n        formerly within 1h App::Action::\"Login\"::notice{ input.user: u }\n        && formerly within 1h App::Action::\"Approve\"::notice{ input.user: u, input.limit: limit }\n        && previous within 1h App::Action::\"Approve\"::notice{ input.user: u, input.limit: limit }\n        && context.input.user == u\n        && context.input.amount <= limit\n        && (\n            !App::Action::\"Revoke\"::notice{ input.user: u }\n            since within 1h\n            App::Action::\"Approve\"::notice{ input.user: u, input.limit: limit }\n        )\n    )\n};\n",
    )
}

/// Curve 4 — Tier-3 相对化链深度：horizon_k ∈ {2,4,6,8}（`--max-history`）。
async fn bench_curve4() -> Vec<Value> {
    let schema_dir = fixtures_dir().join("09_full_operator_matrix/09b_since_and_value_binder");
    let dir = scratch_dir().join("curve4");
    fs::create_dir_all(&dir).expect("创建 curve4 目录");
    let policy = dir.join("policies.dw");
    fs::write(&policy, curve4_policy()).expect("写 curve4 策略");
    let mut rows = Vec::new();
    for k in [2usize, 4, 6, 8] {
        let mut v_argv = base_argv(&schema_dir, None);
        v_argv.extend([
            "--max-history".into(),
            k.to_string(),
            "validate".into(),
            "--policy".into(),
            policy.to_string_lossy().into_owned(),
        ]);
        let v_timeout = Some(cli_effective_timeout_ms(&v_argv));
        let (v_stats, v_result) = bench_adaptive(|| run_cli(&v_argv)).await;
        let (v_code, v_out) = v_result.expect("curve4 validate 执行成功");
        let v_report: ValidateReport =
            serde_json::from_str(&v_out).expect("ValidateReport JSON 反序列化成功");
        let validate = with_stats_and_timeout(
            json!({
                "exit_code": v_code,
                "clean": v_report.clean,
                "defect_count": v_report.findings.len(),
            }),
            &v_stats,
            "cli",
            v_timeout,
        );
        let mut c_argv = base_argv(&schema_dir, None);
        c_argv.extend([
            "--max-history".into(),
            k.to_string(),
            "check-no-new-access".into(),
            "--old".into(),
            policy.to_string_lossy().into_owned(),
            "--new".into(),
            policy.to_string_lossy().into_owned(),
        ]);
        let c_timeout = Some(cli_effective_timeout_ms(&c_argv));
        let (c_stats, c_result) = bench_adaptive(|| run_cli(&c_argv)).await;
        let (c_code, c_out) = c_result.expect("curve4 check-implies 执行成功");
        let c_report: Value = serde_json::from_str(&c_out).expect("ComparisonReport JSON");
        let implies = with_stats_and_timeout(
            json!({
                "exit_code": c_code,
                "passed": c_report["passed"],
                "inconclusive": c_report.get("inconclusive").cloned().unwrap_or(Value::Null),
            }),
            &c_stats,
            "cli",
            c_timeout,
        );
        println!(
            "[Curve4] k={k}: validate {:.3} ms, check_implies {:.3} ms",
            v_stats.median_ms, c_stats.median_ms
        );
        rows.push(json!({ "horizon_k": k, "validate": validate, "check_implies": implies }));
    }
    rows
}

/// Curve 5 — 五维分层抽象查询预算扩展：夹具 10d 上 max_queries ∈ {3,8,16,64,256}。
async fn bench_curve5() -> Vec<Value> {
    let dir = fixtures_dir().join("10_defects_and_sa/10d_multi_tier_access_summary");
    let mut rows = Vec::new();
    for q in [3usize, 8, 16, 64, 256] {
        let mut argv = base_argv(&dir, None);
        argv.extend([
            "analyze".into(),
            "--policy".into(),
            dir.join("policies.dw").to_string_lossy().into_owned(),
            "--max-queries".into(),
            q.to_string(),
        ]);
        let cli_timeout = Some(cli_effective_timeout_ms(&argv));
        let (stats, results) = bench_adaptive_all(|| run_cli_analyze_with_trace(&argv)).await;
        let runs: Vec<CliAnalyzeRun> = results
            .into_iter()
            .map(|r| r.expect("curve5 analyze 执行成功"))
            .collect();
        let metrics = with_stats_and_timeout(
            summarize_cli_analyze_samples(&runs),
            &stats,
            "cli",
            cli_timeout,
        );
        println!(
            "[Curve5] max_queries={q}: analyze {:.3} ms, capped={}, truncated={}",
            stats.median_ms, metrics["budget_capped_cubes"], metrics["truncated"]
        );
        rows.push(json!({ "max_queries": q, "analyze_all": metrics }));
    }
    rows
}

// ---------------------------------------------------------------------------
// Curve 6：大规模多规则复合策略扩展曲线（16 / 32 / 64 / 128 条规则）
// ---------------------------------------------------------------------------

const CURVE6_SCHEMA: &str = r#"
namespace App {
    entity Org;
    entity OU in [Org];
    entity Account in [OU];
    entity Agent in [Account] = { org: String, role: String, tier: Long };
    entity Resource = { owner: String, classification: String, region: String };
    type MultiRuleInput = { doc: String, amount: Long, category: String };
    type MultiRuleOutput = { ok: Bool };
    action "Read" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: MultiRuleInput, output?: MultiRuleOutput },
    };
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: MultiRuleInput, output?: MultiRuleOutput },
    };
    action "Cleanse" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: MultiRuleInput, output?: MultiRuleOutput },
    };
    action "Export" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: { sessionId: String, vpc: String, sourceIp: ipaddr, input: MultiRuleInput, output?: MultiRuleOutput },
    };
}
"#;

/// 生成严格包含 `rule_count` 条规则（须为 8 的倍数：16 / 32 / 64 / 128）的复合企业策略：
/// 覆盖实体层级、CIDR 网段、标量/整数属性、`formerly` 清洗/审批时序门与 `count` 突发速率限制。
/// 随规则数增长，`category`、`tier`、CIDR 子网与时序窗口/阈值同步扩展，用于观测截断、未决与投影收益的平滑演进。
fn curve6_composite_policy(rule_count: usize) -> String {
    assert!(
        rule_count >= 16 && rule_count.is_multiple_of(8),
        "Curve 6 规则数须为 >= 16 且为 8 的倍数，实际 {rule_count}"
    );
    let groups = rule_count / 8;
    let mut s = String::new();
    for g in 0..groups {
        let region_idx = g % 4;
        let ou_idx = g % 4;
        let subnet_octet = (g % 200) + 1;
        let cleanse_win = 10 + (g % 6) * 5;
        let approve_win = 15 + (g % 4) * 5;
        let low_amt = 1_000 + g * 250;
        let lead_amt = 5_000 + g * 500;
        let burst_limit = 10 + g;

        let _ = writeln!(
            s,
            r#"@id("c6_g{g}_read_internal")
permit(principal in App::Org::"acme", action == App::Action::"Read", resource is App::Resource)
when {{
    resource.classification == "internal"
    && context.sourceIp.isInRange(ip("10.{subnet_octet}.0.0/16"))
}};

@id("c6_g{g}_approve_ops")
permit(principal in App::OU::"ou_{ou_idx}", action == App::Action::"Approve", resource is App::Resource)
when {{
    principal.tier >= {}
    && context.vpc == "vpc-prod"
}};

@id("c6_g{g}_cleanse_ops")
permit(principal in App::Org::"acme", action == App::Action::"Cleanse", resource is App::Resource)
when {{
    resource.region == "reg_{region_idx}"
    && context.input.category == "cat_{g}"
}};

@id("c6_g{g}_export_cleansed")
permit(principal in App::Org::"acme", action == App::Action::"Export", resource is App::Resource)
when {{
    resource.classification == "public"
    && context.input.category == "cat_{g}"
    && context.input.amount <= {low_amt}
}}
when temporal {{
    formerly within {cleanse_win}m App::Action::"Cleanse"::notice{{ input.doc: context.input.doc }}
}};

@id("c6_g{g}_export_approved")
permit(principal in App::OU::"ou_{ou_idx}", action == App::Action::"Export", resource is App::Resource)
when {{
    principal.role == "lead"
    && context.input.category == "cat_{g}"
    && context.input.amount <= {lead_amt}
}}
when temporal {{
    formerly within {approve_win}m App::Action::"Approve"::notice{{ input.doc: context.input.doc }}
}};

@id("c6_g{g}_forbid_restricted")
forbid(principal is App::Agent, action == App::Action::"Export", resource is App::Resource)
when {{ resource.classification == "restricted" && context.input.category == "cat_{g}" }};"#,
            g + 1,
        );

        if g == 0 {
            let _ = writeln!(
                s,
                r#"
@id("c6_global_forbid_untrusted_vpc")
forbid(principal is App::Agent, action == App::Action::"Export", resource is App::Resource)
when {{ context.vpc != "vpc-prod" }};"#
            );
        } else if g == 1 {
            let _ = writeln!(
                s,
                r#"
@id("c6_global_forbid_outside_cidr")
forbid(principal is App::Agent, action == App::Action::"Read", resource is App::Resource)
when {{ !(context.sourceIp.isInRange(ip("10.0.0.0/8"))) }};"#
            );
        } else {
            let guest_cap = 500 + g * 100;
            let _ = writeln!(
                s,
                r#"
@id("c6_g{g}_forbid_guest_high_amt")
forbid(principal is App::Agent, action == App::Action::"Export", resource is App::Resource)
when {{ principal.role == "guest" && context.input.category == "cat_{g}" && context.input.amount > {guest_cap} }};"#
            );
        }

        let _ = writeln!(
            s,
            r#"
@id("c6_g{g}_forbid_burst_export")
forbid(principal is App::Agent, action == App::Action::"Export", resource is App::Resource)
when {{ context.input.category == "cat_{g}" }}
when temporal {{
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (App::Action::"Export"::request{{}} && tp(t))
        )) == n && n > {burst_limit}
    )
}};
"#
        );
    }
    s
}

fn count_sexpr_nodes(expr: &SExpr) -> usize {
    match expr {
        SExpr::Symbol(_) | SExpr::StringLit(_) => 1,
        SExpr::List(items) => 1 + items.iter().map(count_sexpr_nodes).sum::<usize>(),
    }
}

/// 统计策略符号束在全部 `RequestEnv` 上的基础 SMT 断言规模（零求解器进程启动）。
async fn measure_bundle_smt_scale(bundle: &CompiledDogwoodBundle, cfg: &AnalysisConfig) -> Value {
    let mut smt_assert_commands_total = 0usize;
    let mut smt_top_level_items_total = 0usize;
    let mut smt_ast_nodes_total = 0usize;
    let mut smt_bytes_total = 0usize;
    let mut per_env = Vec::new();

    for env_bundle in bundle.envs() {
        let decision = env_bundle.decision_term(cfg.decision_mode).clone();
        let asserts = env_bundle.build_query_asserts([decision]);
        let captured = capture_cedar_block(asserts, env_bundle.symenv())
            .await
            .expect("capture_cedar_block 成功");
        let assert_cmds = captured
            .items
            .iter()
            .filter(|it| {
                it.expr
                    .as_list()
                    .and_then(|l| l.first())
                    .and_then(SExpr::as_symbol)
                    == Some("assert")
            })
            .count();
        let ast_nodes: usize = captured
            .items
            .iter()
            .map(|it| count_sexpr_nodes(&it.expr))
            .sum();
        let bytes = captured.raw_script.len();
        smt_assert_commands_total += assert_cmds;
        smt_top_level_items_total += captured.items.len();
        smt_ast_nodes_total += ast_nodes;
        smt_bytes_total += bytes;
        per_env.push(json!({
            "env": env_bundle.env_summary().to_string(),
            "assert_commands": assert_cmds,
            "top_level_items": captured.items.len(),
            "ast_nodes": ast_nodes,
            "raw_bytes": bytes,
        }));
    }

    json!({
        "compiled_rules_total": bundle.lowered().as_cedar().policies().count(),
        "executable_leaves_total": bundle.executable_leaves().len(),
        "env_count": bundle.envs().len(),
        "smt_assert_commands_total": smt_assert_commands_total,
        "smt_top_level_items_total": smt_top_level_items_total,
        "smt_ast_nodes_total": smt_ast_nodes_total,
        "smt_bytes_total": smt_bytes_total,
        "per_env": per_env,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Curve6Mode {
    SeparateUnguided,
    SharedCoreGuided,
    SharedCoreGuidedPlusProj,
}

impl Curve6Mode {
    fn as_str(self) -> &'static str {
        match self {
            Self::SeparateUnguided => "separate_unguided",
            Self::SharedCoreGuided => "shared_core_guided",
            Self::SharedCoreGuidedPlusProj => "shared_core_guided_plus_proj",
        }
    }

    fn from_str(s: &str) -> Self {
        match s {
            "separate_unguided" => Self::SeparateUnguided,
            "shared_core_guided" => Self::SharedCoreGuided,
            "shared_core_guided_plus_proj" => Self::SharedCoreGuidedPlusProj,
            other => panic!("未知的 Curve 6 求解模式: {other}"),
        }
    }

    fn budget(self) -> AccessSummaryBudget {
        let base = AccessSummaryBudget {
            max_dims: 6,
            max_queries: 128,
            enable_core_guided_refine: false,
            enable_zero_query_may_projection: false,
            ..AccessSummaryBudget::default()
        };
        match self {
            Self::SeparateUnguided => base,
            Self::SharedCoreGuided => AccessSummaryBudget {
                enable_core_guided_refine: true,
                ..base
            },
            Self::SharedCoreGuidedPlusProj => AccessSummaryBudget {
                enable_core_guided_refine: true,
                enable_zero_query_may_projection: true,
                ..base
            },
        }
    }

    async fn execute(
        self,
        bundle: &CompiledDogwoodBundle,
        cfg: &AnalysisConfig,
    ) -> grimsel_symcc::Result<(Vec<AccessSummaryResult>, SaTraceReport)> {
        let bud = self.budget();
        match self {
            Self::SeparateUnguided => {
                let (mut all, mut trace) =
                    summarize_access_with_trace(bundle, SigmaKind::Zero, &bud, cfg).await?;
                let (may, may_trace) =
                    summarize_access_with_trace(bundle, SigmaKind::May, &bud, cfg).await?;
                let (cond, cond_trace) =
                    summarize_access_with_trace(bundle, SigmaKind::Cond, &bud, cfg).await?;
                all.extend(may);
                all.extend(cond);
                trace.envs.extend(may_trace.envs);
                trace.envs.extend(cond_trace.envs);
                Ok((all, trace))
            }
            Self::SharedCoreGuided | Self::SharedCoreGuidedPlusProj => {
                summarize_all_tiers_with_trace(bundle, &bud, cfg).await
            }
        }
    }
}

fn shell_single_quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\"'\"'"))
}

/// 在计时与峰值 RSS 快照完成后执行一次轻量级线缆拦截 pass，真实统计当前求解模式下发送给 cvc5 的
/// 进程启动次数、实际 SMT 脚本字节数、顶层命令数、`assert` 数、`check-sat`/`check-sat-assuming`
/// 次数、声明命令数、`push/pop` 次数与 AST 节点总数（包含时序编码与全部增量断言）。
async fn capture_curve6_mode_smt_telemetry(
    bundle: &CompiledDogwoodBundle,
    mode: Curve6Mode,
    cfg: &AnalysisConfig,
) -> Value {
    let real_cvc5 =
        resolve_cvc5_path(cfg.cvc5_path.as_deref()).unwrap_or_else(|_| resolve_cvc5_for_version());
    let wire_dir = scratch_dir().join(format!(
        "curve6_smt_wire_{}_{}_{}",
        mode.as_str(),
        std::process::id(),
        next_temp_id()
    ));
    let logs_dir = wire_dir.join("logs");
    fs::create_dir_all(&logs_dir).expect("创建 Curve 6 SMT 线缆采集目录");
    let wrapper_path = wire_dir.join("cvc5_wire_capture.sh");
    let script = format!(
        "#!/usr/bin/env bash\nset -u\nlog=\"$(mktemp {}/proc_XXXXXXXX.smt2)\"\nexec {} \"$@\" < <(tee \"$log\")\n",
        shell_single_quote(&logs_dir.to_string_lossy()),
        shell_single_quote(&real_cvc5.to_string_lossy()),
    );
    fs::write(&wrapper_path, script).expect("写入 cvc5 线缆采集脚本");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut perms = fs::metadata(&wrapper_path)
            .expect("读取采集脚本权限")
            .permissions();
        perms.set_mode(0o755);
        fs::set_permissions(&wrapper_path, perms).expect("设置采集脚本可执行权限");
    }

    let capture_cfg = AnalysisConfig {
        cvc5_path: Some(wrapper_path),
        ..cfg.clone()
    };
    let _ = mode
        .execute(bundle, &capture_cfg)
        .await
        .unwrap_or_else(|e| {
            let _ = fs::remove_dir_all(&wire_dir);
            panic!("Curve 6 模式 {} SMT 线缆采集 pass 失败: {e}", mode.as_str())
        });

    // 等待子进程 stdin 关闭后 tee 完成最后一块磁盘刷写。
    tokio::time::sleep(Duration::from_millis(50)).await;

    let mut log_paths: Vec<PathBuf> = fs::read_dir(&logs_dir)
        .expect("读取 Curve 6 SMT 日志目录")
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(OsStr::to_str) == Some("smt2"))
        .collect();
    log_paths.sort();

    let mut cvc5_process_spawns = 0usize;
    let mut smt_wire_bytes_total = 0usize;
    let mut smt_top_level_commands_total = 0usize;
    let mut smt_assert_commands_total = 0usize;
    let mut smt_check_sat_calls_total = 0usize;
    let mut smt_check_sat_plain_calls = 0usize;
    let mut smt_check_sat_assuming_calls = 0usize;
    let mut smt_declare_commands_total = 0usize;
    let mut smt_push_pop_commands_total = 0usize;
    let mut smt_ast_nodes_total = 0usize;

    for path in &log_paths {
        let raw = fs::read_to_string(path).expect("读取捕获的 SMT 线缆文件");
        cvc5_process_spawns += 1;
        smt_wire_bytes_total += raw.len();
        let items = parse_smt_items(&raw).unwrap_or_else(|e| {
            panic!(
                "Curve 6 模式 {} SMT 线缆解析失败 ({}): {e}",
                mode.as_str(),
                path.display()
            )
        });
        smt_top_level_commands_total += items.len();
        for item in &items {
            smt_ast_nodes_total += count_sexpr_nodes(&item.expr);
            let head = item
                .expr
                .as_list()
                .and_then(|l| l.first())
                .and_then(SExpr::as_symbol);
            match head {
                Some("assert") => smt_assert_commands_total += 1,
                Some("check-sat") => {
                    smt_check_sat_calls_total += 1;
                    smt_check_sat_plain_calls += 1;
                }
                Some("check-sat-assuming") => {
                    smt_check_sat_calls_total += 1;
                    smt_check_sat_assuming_calls += 1;
                }
                Some(
                    "declare-const" | "declare-fun" | "declare-sort" | "declare-datatype"
                    | "declare-datatypes" | "define-fun" | "define-fun-rec" | "define-sort",
                ) => smt_declare_commands_total += 1,
                Some("push" | "pop") => smt_push_pop_commands_total += 1,
                _ => {}
            }
        }
    }

    let _ = fs::remove_dir_all(&wire_dir);
    assert!(
        cvc5_process_spawns > 0 && smt_check_sat_calls_total > 0,
        "Curve 6 模式 {} SMT 线缆采集必须捕获真实求解交互 (spawns={cvc5_process_spawns}, check_sat={smt_check_sat_calls_total})",
        mode.as_str()
    );

    let assertions_per_check_sat =
        round3(smt_assert_commands_total as f64 / smt_check_sat_calls_total as f64);
    let wire_bytes_per_check_sat =
        round3(smt_wire_bytes_total as f64 / smt_check_sat_calls_total as f64);

    json!({
        "telemetry_source": "cvc5-wire-capture-post-timing-pass",
        "cvc5_process_spawns": cvc5_process_spawns,
        "smt_wire_bytes_total": smt_wire_bytes_total,
        "smt_top_level_commands_total": smt_top_level_commands_total,
        "smt_assert_commands_total": smt_assert_commands_total,
        "smt_check_sat_calls_total": smt_check_sat_calls_total,
        "smt_check_sat_plain_calls": smt_check_sat_plain_calls,
        "smt_check_sat_assuming_calls": smt_check_sat_assuming_calls,
        "smt_declare_commands_total": smt_declare_commands_total,
        "smt_push_pop_commands_total": smt_push_pop_commands_total,
        "smt_ast_nodes_total": smt_ast_nodes_total,
        "smt_assertions_per_check_sat": assertions_per_check_sat,
        "smt_wire_bytes_per_check_sat": wire_bytes_per_check_sat,
    })
}

fn curve6_mode_payload(
    mode: Curve6Mode,
    rule_count: usize,
    samples: Vec<grimsel_symcc::Result<(Vec<AccessSummaryResult>, SaTraceReport)>>,
    rstats: &ResourceBenchStats,
    mode_smt_telemetry: Value,
    solver_timeout_ms: u64,
) -> Value {
    let ok_samples: Vec<(Vec<AccessSummaryResult>, SaTraceReport)> = samples
        .into_iter()
        .enumerate()
        .map(|(idx, res)| {
            res.unwrap_or_else(|err| {
                panic!(
                    "Curve 6 R={rule_count} 模式 {} 第 {idx} 次样本意外失败（严禁放行 error 对象）: {err}",
                    mode.as_str()
                )
            })
        })
        .collect();
    let sample_refs: Vec<(&[AccessSummaryResult], Option<&SaTraceReport>)> = ok_samples
        .iter()
        .map(|(summaries, trace)| (summaries.as_slice(), Some(trace)))
        .collect();
    let mut body = aggregate_sa_sample_statuses(&sample_refs);
    let map = body.as_object_mut().expect("curve6 mode 对象");
    map.insert("mode_smt_telemetry".into(), mode_smt_telemetry);
    map.extend(
        rstats
            .to_resource_json()
            .as_object()
            .expect("resource 对象")
            .clone(),
    );
    with_stats_and_timeout(body, &rstats.wall, "api", Some(solver_timeout_ms))
}

/// Curve 6 独立隔离进程 worker：默认运行立即返回（零开销），仅当父进程通过
/// `GRIMSEL_BENCH_CURVE6_WORKER=1` 拉起时执行单个 `(rule_count, mode)`，确保每个规模与模式的
/// `analyzer_peak_rss_kb`（本进程 `VmHWM`）与 `solver_child_peak_rss_kb`（子进程 `RUSAGE_CHILDREN`）
/// 完全相互隔离，绝不继承前序基准高水位。
#[tokio::test]
async fn curve6_isolated_worker_noop_unless_env() {
    if std::env::var("GRIMSEL_BENCH_CURVE6_WORKER").ok().as_deref() != Some("1") {
        return;
    }
    let rule_count: usize = std::env::var("GRIMSEL_BENCH_CURVE6_RULES")
        .expect("GRIMSEL_BENCH_CURVE6_RULES 必须设置")
        .parse()
        .expect("GRIMSEL_BENCH_CURVE6_RULES 须为合法 usize");
    let mode_name =
        std::env::var("GRIMSEL_BENCH_CURVE6_MODE").expect("GRIMSEL_BENCH_CURVE6_MODE 必须设置");
    let mode = Curve6Mode::from_str(&mode_name);
    let out_file = PathBuf::from(
        std::env::var("GRIMSEL_BENCH_CURVE6_OUT_FILE")
            .expect("GRIMSEL_BENCH_CURVE6_OUT_FILE 必须设置"),
    );
    let fixed_runs: Option<usize> = std::env::var("GRIMSEL_BENCH_CURVE6_FIXED_RUNS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok());

    let cfg = bench_config();
    let pol = curve6_composite_policy(rule_count);
    let bundle = compile_inline(CURVE6_SCHEMA, ENTERPRISE_EVENTS, &pol, None, &cfg)
        .expect("curve6 worker 复合策略编译成功");
    assert_eq!(
        bundle.lowered().as_cedar().policies().count(),
        rule_count,
        "curve6 worker 编译规则数必须严格等于 {rule_count}"
    );

    // 1) 在干净隔离进程内测量墙钟、求解器累计 CPU 与峰值 RSS（先冻结快照，再做线缆采集）。
    let (rstats, samples) =
        bench_with_resources_and_samples(|| mode.execute(&bundle, &cfg), fixed_runs).await;

    // 2) 在峰值 RSS 与耗时快照之后单独执行 1 次 SMT 线缆采集 pass，互不干扰。
    let mode_smt_telemetry = capture_curve6_mode_smt_telemetry(&bundle, mode, &cfg).await;

    let payload = curve6_mode_payload(
        mode,
        rule_count,
        samples,
        &rstats,
        mode_smt_telemetry,
        cfg.solver_timeout_ms,
    );
    if let Some(parent) = out_file.parent() {
        fs::create_dir_all(parent).expect("创建 Curve 6 worker 输出目录");
    }
    fs::write(
        &out_file,
        serde_json::to_string(&payload).expect("Curve 6 worker JSON 序列化成功"),
    )
    .expect("写入 Curve 6 worker 输出文件");
}

fn run_curve6_mode_isolated(
    rule_count: usize,
    mode: Curve6Mode,
    fixed_runs: Option<usize>,
) -> Value {
    let exe = std::env::current_exe().expect("获取当前 benchmarks 测试二进制路径");
    let iso_dir = scratch_dir().join("curve6_isolated");
    fs::create_dir_all(&iso_dir).expect("创建 curve6_isolated 目录");
    let out_path = iso_dir.join(format!(
        "r{rule_count}_{}_{}.json",
        mode.as_str(),
        next_temp_id()
    ));

    let mut cmd = Command::new(&exe);
    cmd.args([
        "--exact",
        "curve6_isolated_worker_noop_unless_env",
        "--nocapture",
        "--test-threads=1",
    ])
    .env("GRIMSEL_BENCH_CURVE6_WORKER", "1")
    .env("GRIMSEL_BENCH_CURVE6_RULES", rule_count.to_string())
    .env("GRIMSEL_BENCH_CURVE6_MODE", mode.as_str())
    .env("GRIMSEL_BENCH_CURVE6_OUT_FILE", &out_path);
    if let Some(n) = fixed_runs {
        cmd.env("GRIMSEL_BENCH_CURVE6_FIXED_RUNS", n.to_string());
    } else {
        cmd.env_remove("GRIMSEL_BENCH_CURVE6_FIXED_RUNS");
    }

    let output = cmd.output().expect("启动 Curve 6 隔离测量子进程失败");
    if !output.status.success() {
        let _ = fs::remove_file(&out_path);
        panic!(
            "Curve 6 隔离测量子进程失败 (R={rule_count}, mode={}, status={}):\n--- stdout ---\n{}\n--- stderr ---\n{}",
            mode.as_str(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }

    let raw = fs::read_to_string(&out_path).unwrap_or_else(|e| {
        panic!(
            "读取 Curve 6 隔离测量输出失败 ({}): {e}",
            out_path.display()
        )
    });
    let _ = fs::remove_file(&out_path);
    serde_json::from_str(&raw).expect("解析 Curve 6 隔离测量 JSON 失败")
}

/// Curve 6 — 大规模多规则复合策略扩展：R ∈ {16, 32, 64, 128}，
/// 每个 `(rule_count, mode)` 在独立隔离子进程中测量独立峰值 RSS、真实 SMT 线缆规模与逐样本状态。
async fn bench_curve6_for_counts(rule_counts: &[usize], fixed_runs: Option<usize>) -> Vec<Value> {
    let cfg = bench_config();
    let mut rows = Vec::new();
    let bud_full = Curve6Mode::SharedCoreGuidedPlusProj.budget();

    for &r in rule_counts {
        let pol = curve6_composite_policy(r);
        let bundle = compile_inline(CURVE6_SCHEMA, ENTERPRISE_EVENTS, &pol, None, &cfg)
            .expect("curve6 复合策略编译成功");
        assert_eq!(
            bundle.lowered().as_cedar().policies().count(),
            r,
            "curve6 编译规则数必须严格等于 {r}"
        );
        let cert = classify_bundle(&bundle, &cfg).expect("curve6 classify");
        let static_smt_scale = measure_bundle_smt_scale(&bundle, &cfg).await;

        let m_indep = run_curve6_mode_isolated(r, Curve6Mode::SeparateUnguided, fixed_runs);
        let m_guided = run_curve6_mode_isolated(r, Curve6Mode::SharedCoreGuided, fixed_runs);
        let m_full = run_curve6_mode_isolated(r, Curve6Mode::SharedCoreGuidedPlusProj, fixed_runs);

        println!(
            "[Curve6] R={r} (static_asserts={}): indep {:.3} ms (Q={}, wire_check_sat={}, analyzer_rss={:?}, solver_rss={:?}), guided {:.3} ms (Q={}, wire_check_sat={}, analyzer_rss={:?}, solver_rss={:?}), guided+proj {:.3} ms (Q={}, wire_check_sat={}, analyzer_rss={:?}, solver_rss={:?})",
            static_smt_scale["smt_assert_commands_total"],
            m_indep["median_ms"].as_f64().unwrap_or(0.0),
            m_indep["queries_used_total"],
            m_indep["mode_smt_telemetry"]["smt_check_sat_calls_total"],
            m_indep["analyzer_peak_rss_kb"].as_u64(),
            m_indep["solver_child_peak_rss_kb"].as_u64(),
            m_guided["median_ms"].as_f64().unwrap_or(0.0),
            m_guided["queries_used_total"],
            m_guided["mode_smt_telemetry"]["smt_check_sat_calls_total"],
            m_guided["analyzer_peak_rss_kb"].as_u64(),
            m_guided["solver_child_peak_rss_kb"].as_u64(),
            m_full["median_ms"].as_f64().unwrap_or(0.0),
            m_full["queries_used_total"],
            m_full["mode_smt_telemetry"]["smt_check_sat_calls_total"],
            m_full["analyzer_peak_rss_kb"].as_u64(),
            m_full["solver_child_peak_rss_kb"].as_u64(),
        );

        rows.push(json!({
            "rule_count": r,
            "classification": cert_to_json(&cert),
            "budget": {
                "max_dims": bud_full.max_dims,
                "max_queries": bud_full.max_queries,
            },
            "static_base_smt_scale": static_smt_scale.clone(),
            "smt_scale": static_smt_scale,
            "separate_unguided": m_indep,
            "shared_core_guided": m_guided,
            "shared_core_guided_plus_proj": m_full,
        }));
    }
    rows
}

async fn bench_curve6() -> Vec<Value> {
    bench_curve6_for_counts(&[16, 32, 64, 128], None).await
}

// ---------------------------------------------------------------------------
// Curve 7：真实多动作结构多规则时序扩展实验（Banking / Portfolio / Shipment × 8/16/32/64 规则 × 2 预算档位）
// ---------------------------------------------------------------------------

const CURVE7_EVENTS: &str = r#"max_window = 24h

decision event <A>::request {
    ...inputs(A),
    eventPrincipal: principalType(A),
    eventResource:  resourceType(A),
    requestId:      String,
    sessionId:      String,
}

event <A>::response {
    ...inputs(A),
    ...outputs(A),
    eventPrincipal: principalType(A),
    eventResource:  resourceType(A),
    requestId:      String,
    sessionId:      String,
}
"#;

const CURVE7_BANKING_SCHEMA: &str = r#"
namespace Banking {
    entity OAuthUser = { role: String, tier: Long };
    entity Gateway;
    type AckOutput = { ok: Bool };

    action "GetBalance" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { account_id: String, region: String },
            output?: AckOutput,
        },
    };
    action "AuditLog" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { account_id: String, region: String },
            output?: AckOutput,
        },
    };
    action "TransferFunds" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { account_id: String, amount: Long, channel: String, region: String },
            output?: AckOutput,
        },
    };
    action "WithdrawCash" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { account_id: String, amount: Long, channel: String, region: String },
            output?: AckOutput,
        },
    };
    action "ApproveTransfer" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { transfer_id: String, account_id: String, amount: Long, tier: String },
            output?: AckOutput,
        },
    };
    action "RejectTransfer" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { transfer_id: String, account_id: String, tier: String },
            output?: AckOutput,
        },
    };
    action "FreezeAccount" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { account_id: String, reason: String, region: String },
            output?: AckOutput,
        },
    };
}
"#;

const CURVE7_PORTFOLIO_SCHEMA: &str = r#"
namespace Portfolio {
    entity OAuthUser = { role: String, tier: Long };
    entity Gateway;
    type AckOutput = { ok: Bool };

    action "GetMarketPrice" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { symbol: String, market: String },
            output?: AckOutput,
        },
    };
    action "GetClientProfile" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { portfolio_id: String, risk_tier: String },
            output?: AckOutput,
        },
    };
    action "RiskCheck" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { portfolio_id: String, symbol: String, risk_tier: String },
            output?: AckOutput,
        },
    };
    action "BuyAsset" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { portfolio_id: String, symbol: String, cost: Long, desk: String },
            output?: AckOutput,
        },
    };
    action "SellAsset" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { portfolio_id: String, symbol: String, cost: Long, desk: String },
            output?: AckOutput,
        },
    };
    action "RebalancePortfolio" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { portfolio_id: String, risk_tier: String, desk: String },
            output?: AckOutput,
        },
    };
    action "ApproveTrade" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { portfolio_id: String, symbol: String, cost: Long, desk: String },
            output?: AckOutput,
        },
    };
}
"#;

const CURVE7_SHIPMENT_SCHEMA: &str = r#"
namespace Shipment {
    entity OAuthUser = { role: String, tier: Long };
    entity Gateway;
    type AckOutput = { ok: Bool };

    action "GetOrder" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { order_id: String, warehouse: String },
            output?: AckOutput,
        },
    };
    action "InspectReturn" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { order_id: String, warehouse: String },
            output?: AckOutput,
        },
    };
    action "CheckEligibility" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { order_id: String, warehouse: String, tier: String },
            output?: AckOutput,
        },
    };
    action "DispatchOrder" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { order_id: String, warehouse: String, amount: Long },
            output?: AckOutput,
        },
    };
    action "ReplaceShipment" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { order_id: String, warehouse: String, amount: Long },
            output?: AckOutput,
        },
    };
    action "IssueRefund" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { order_id: String, warehouse: String, amount: Long },
            output?: AckOutput,
        },
    };
    action "CloseTicket" appliesTo {
        principal: [OAuthUser],
        resource: [Gateway],
        context: {
            input: { order_id: String, resolution: String, warehouse: String },
            output?: AckOutput,
        },
    };
}
"#;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Curve7Template {
    BankingMultiAction,
    PortfolioMultiAction,
    ShipmentMultiAction,
}

impl Curve7Template {
    const ALL: [Self; 3] = [
        Self::BankingMultiAction,
        Self::PortfolioMultiAction,
        Self::ShipmentMultiAction,
    ];

    fn as_str(self) -> &'static str {
        match self {
            Self::BankingMultiAction => "banking_multi_action",
            Self::PortfolioMultiAction => "portfolio_multi_action",
            Self::ShipmentMultiAction => "shipment_multi_action",
        }
    }

    fn from_str(s: &str) -> Self {
        match s {
            "banking_multi_action" => Self::BankingMultiAction,
            "portfolio_multi_action" => Self::PortfolioMultiAction,
            "shipment_multi_action" => Self::ShipmentMultiAction,
            other => panic!("未知的 Curve 7 模板: {other}"),
        }
    }

    fn description(self) -> &'static str {
        match self {
            Self::BankingMultiAction => {
                "Multi-action banking workflow (TransferFunds, WithdrawCash, ApproveTransfer, RejectTransfer, FreezeAccount, GetBalance, AuditLog) with cross-action freshness, approval gates, approve/reject mutual exclusion, cumulative 24h sum caps, and 10m rate limits."
            }
            Self::PortfolioMultiAction => {
                "Multi-action portfolio workflow (BuyAsset, SellAsset, RiskCheck, RebalancePortfolio, ApproveTrade, GetMarketPrice, GetClientProfile) with buy/sell wash-sale mutual exclusion, cross-action symbol/portfolio bindings, and rolling count windows."
            }
            Self::ShipmentMultiAction => {
                "Multi-action shipment workflow (DispatchOrder, ReplaceShipment, IssueRefund, CheckEligibility, CloseTicket, GetOrder, InspectReturn) with cross-action state chains, replacement/refund mutual exclusion, and post-close mutation locks."
            }
        }
    }

    fn schema(self) -> &'static str {
        match self {
            Self::BankingMultiAction => CURVE7_BANKING_SCHEMA,
            Self::PortfolioMultiAction => CURVE7_PORTFOLIO_SCHEMA,
            Self::ShipmentMultiAction => CURVE7_SHIPMENT_SCHEMA,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Curve7BudgetProfile {
    BudgetDefault,
    BudgetExpanded,
}

impl Curve7BudgetProfile {
    fn as_str(self) -> &'static str {
        match self {
            Self::BudgetDefault => "budget_default",
            Self::BudgetExpanded => "budget_expanded",
        }
    }

    fn from_str(s: &str) -> Self {
        match s {
            "budget_default" => Self::BudgetDefault,
            "budget_expanded" => Self::BudgetExpanded,
            other => panic!("未知的 Curve 7 预算档位: {other}"),
        }
    }

    fn budget(self) -> AccessSummaryBudget {
        match self {
            Self::BudgetDefault => AccessSummaryBudget {
                max_dims: 6,
                max_queries: 128,
                enable_core_guided_refine: true,
                enable_zero_query_may_projection: true,
                ..AccessSummaryBudget::default()
            },
            Self::BudgetExpanded => AccessSummaryBudget {
                max_dims: 12,
                max_queries: 512,
                enable_core_guided_refine: true,
                enable_zero_query_may_projection: true,
                ..AccessSummaryBudget::default()
            },
        }
    }
}

/// 生成 Curve 7 真实多动作多规则时序策略（精确 8 / 16 / 32 / 64 条规则），
/// 将时序规则均匀分散在 5 个独立业务动作环境中，并保留跨动作顺序、审批、互斥与聚合依赖。
fn curve7_policy(template: Curve7Template, rule_count: usize) -> String {
    assert!(
        matches!(rule_count, 8 | 16 | 32 | 64),
        "Curve 7 规则数必须属于 {{8, 16, 32, 64}}，实际 {rule_count}"
    );
    let groups = rule_count / 8;
    match template {
        Curve7Template::BankingMultiAction => curve7_banking_policy(groups),
        Curve7Template::PortfolioMultiAction => curve7_portfolio_policy(groups),
        Curve7Template::ShipmentMultiAction => curve7_shipment_policy(groups),
    }
}

fn curve7_banking_policy(groups: usize) -> String {
    let mut s = String::new();
    for g in 0..groups {
        let reg = g % 2;
        let ch = g % 2;
        let tier_lbl = g % 3;
        let min_tier = (g % 2) + 1;
        // 真实银行标准 SLA 窗口档位（5m 实时核验/限速、30m 审批/审计/冻结有效窗、24h 日累计额度窗）。
        let bal_win = 5;
        let app_win = 30;
        let mut_win = 30;
        let aud_win = 30;
        let low_cap = if g % 4 < 2 { 5_000 } else { 10_000 };
        let high_hi = if g % 4 < 2 { 25_000 } else { 50_000 };
        let wd_cap = 5_000;
        let tx_rate = if g % 4 < 2 { 4 } else { 8 };
        let app_cap = if g % 4 < 2 { 20_000 } else { 50_000 };

        // 1) 基础查询 / 审计动作（纯静态）
        if g % 2 == 0 {
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_get_balance")
permit(principal is Banking::OAuthUser, action == Banking::Action::"GetBalance", resource is Banking::Gateway)
when {{ context.input.region == "reg_{reg}" && principal.tier >= {min_tier} }};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_audit_log")
permit(principal is Banking::OAuthUser, action == Banking::Action::"AuditLog", resource is Banking::Gateway)
when {{ context.input.region == "reg_{reg}" && principal.tier >= {min_tier} }};"#
            );
        }

        // 2) TransferFunds: 跨动作余额新鲜度 / 审批新鲜度 permit（R>=32 跨越默认 6 维）
        if g % 2 == 0 {
            let extra = if g >= 2 {
                format!(r#" && principal.role == "role_{}""#, g % 2)
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_transfer_bal_fresh")
permit(principal is Banking::OAuthUser, action == Banking::Action::"TransferFunds", resource is Banking::Gateway)
when {{
    context.input.channel == "ch_{ch}"
    && context.input.amount > 0
    && context.input.amount <= {low_cap}{extra}
}}
when temporal {{
    formerly within {bal_win}m Banking::Action::"GetBalance"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
            );
        } else {
            let extra = if g >= 3 {
                format!(" && principal.tier >= {min_tier}")
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_transfer_approved")
permit(principal is Banking::OAuthUser, action == Banking::Action::"TransferFunds", resource is Banking::Gateway)
when {{
    context.input.channel == "ch_{ch}"
    && context.input.amount > {low_cap}
    && context.input.amount <= {high_hi}{extra}
}}
when temporal {{
    formerly within {bal_win}m Banking::Action::"GetBalance"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
    && formerly within {app_win}m Banking::Action::"ApproveTransfer"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
            );
        }

        // 3) TransferFunds: 5m 转账速率限制 count + 冻结后阻断互斥 forbid
        if g % 2 == 0 {
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_transfer_rate_limit")
forbid(principal is Banking::OAuthUser, action == Banking::Action::"TransferFunds", resource is Banking::Gateway)
when {{ context.input.region == "reg_{reg}" }}
when temporal {{
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 5m (
                Banking::Action::"TransferFunds"::request{{}} && tp(t)
            )
        )) == n && n > {tx_rate}
    )
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_transfer_blocked_after_freeze")
forbid(principal is Banking::OAuthUser, action == Banking::Action::"TransferFunds", resource is Banking::Gateway)
when {{ context.input.region == "reg_{reg}" }}
when temporal {{
    formerly within {mut_win}m Banking::Action::"FreezeAccount"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
            );
        }

        // 4) WithdrawCash: 跨动作审批新鲜度 permit（保持紧凑维度，不叠加冗余维引发 sum 位分解爆炸）
        let _ = writeln!(
            s,
            r#"@id("c7_bank_g{g}_withdraw_approved")
permit(principal is Banking::OAuthUser, action == Banking::Action::"WithdrawCash", resource is Banking::Gateway)
when {{
    context.input.channel == "ch_0"
    && context.input.amount > 0
    && context.input.amount <= {wd_cap}
}}
when temporal {{
    formerly within {app_win}m Banking::Action::"ApproveTransfer"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
        );

        // 5) WithdrawCash: 30m 累计提现额度 sum（g=0/2/4/6）+ FreezeAccount 审计/审批扩展规则（g 奇数均衡分摊）
        if g % 2 == 0 {
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_withdraw_window_sum_cap")
forbid(principal is Banking::OAuthUser, action == Banking::Action::"WithdrawCash", resource is Banking::Gateway)
when {{ context.input.region == "reg_0" }}
when temporal {{
    exists (total: Long). (
        (sum amt for (amt: Long), (t: Timepoint). where (
            formerly within 30m (
                Banking::Action::"WithdrawCash"::request{{ input.amount: amt }}
                && amt >= 0 && amt <= 20000 && tp(t)
            )
        )) == total && total >= 20000
    )
}};"#
            );
        } else {
            let app_extra = if g >= 3 {
                format!(
                    r#" && principal.role == "role_{}" && principal.tier >= {min_tier}"#,
                    g % 2
                )
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_approve_audited_high")
permit(principal is Banking::OAuthUser, action == Banking::Action::"ApproveTransfer", resource is Banking::Gateway)
when {{
    context.input.tier == "t_{tier_lbl}"
    && context.input.amount > {low_cap}
    && context.input.amount <= {app_cap}{app_extra}
}}
when temporal {{
    formerly within {bal_win}m Banking::Action::"GetBalance"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
    && formerly within {aud_win}m Banking::Action::"AuditLog"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
            );
        }

        // 6) ApproveTransfer: 依赖 GetBalance 新鲜度 permit / 与 RejectTransfer 互斥 forbid
        if g % 2 == 0 {
            let app_extra = if g >= 4 {
                format!(
                    r#" && principal.role == "role_{}" && principal.tier >= {min_tier}"#,
                    g % 2
                )
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_approve_after_balance")
permit(principal is Banking::OAuthUser, action == Banking::Action::"ApproveTransfer", resource is Banking::Gateway)
when {{
    context.input.tier == "t_{tier_lbl}"
    && context.input.amount > 0
    && context.input.amount <= {app_cap}{app_extra}
}}
when temporal {{
    formerly within {bal_win}m Banking::Action::"GetBalance"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_approve_mutex_reject")
forbid(principal is Banking::OAuthUser, action == Banking::Action::"ApproveTransfer", resource is Banking::Gateway)
when {{ context.input.tier == "t_{tier_lbl}" }}
when temporal {{
    formerly within {mut_win}m Banking::Action::"RejectTransfer"::request{{
        eventResource: resource,
        input.transfer_id: context.input.transfer_id
    }}
}};"#
            );
        }

        // 7) RejectTransfer: 依赖 GetBalance 新鲜度 permit / 与 ApproveTransfer 互斥 forbid
        if g % 2 == 0 {
            let rej_extra = if g >= 4 {
                format!(r#" && principal.role == "role_{}""#, g % 2)
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_reject_after_balance")
permit(principal is Banking::OAuthUser, action == Banking::Action::"RejectTransfer", resource is Banking::Gateway)
when {{ context.input.tier == "t_{tier_lbl}"{rej_extra} }}
when temporal {{
    formerly within {bal_win}m Banking::Action::"GetBalance"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_reject_mutex_approve")
forbid(principal is Banking::OAuthUser, action == Banking::Action::"RejectTransfer", resource is Banking::Gateway)
when {{ context.input.tier == "t_{tier_lbl}" }}
when temporal {{
    formerly within {mut_win}m Banking::Action::"ApproveTransfer"::request{{
        eventResource: resource,
        input.transfer_id: context.input.transfer_id
    }}
}};"#
            );
        }

        // 8) FreezeAccount: 依赖 AuditLog permit / 冻结冷却防重复 forbid
        if g % 2 == 0 {
            let frz_extra = if g >= 4 {
                format!(
                    r#" && principal.role == "role_{}" && principal.tier >= {min_tier}"#,
                    g % 2
                )
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_freeze_after_audit")
permit(principal is Banking::OAuthUser, action == Banking::Action::"FreezeAccount", resource is Banking::Gateway)
when {{
    context.input.reason == "r_{ch}"
    && context.input.region == "reg_{reg}"{frz_extra}
}}
when temporal {{
    formerly within {aud_win}m Banking::Action::"AuditLog"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_bank_g{g}_freeze_cooldown")
forbid(principal is Banking::OAuthUser, action == Banking::Action::"FreezeAccount", resource is Banking::Gateway)
when {{ context.input.region == "reg_{reg}" }}
when temporal {{
    formerly within {mut_win}m Banking::Action::"FreezeAccount"::response{{
        eventResource: resource,
        input.account_id: context.input.account_id
    }}
}};"#
            );
        }
    }
    s
}

fn curve7_portfolio_policy(groups: usize) -> String {
    let mut s = String::new();
    for g in 0..groups {
        let desk = g % 2;
        let rt = g % 3;
        let min_tier = (g % 2) + 1;
        // 标准业务 SLA 窗口（行情 30s、画像 5m、风控 15m、审批 30m、wash-sale 互斥 5m）。
        let px_win_secs = 30;
        let prof_win = 5;
        let rc_win = 15;
        let app_win = 30;
        let wash_win = 5;
        let buy_cap = if g % 4 < 2 { 10_000 } else { 20_000 };
        let buy_hi = if g % 4 < 2 { 30_000 } else { 50_000 };
        let sell_cap = if g % 4 < 2 { 15_000 } else { 25_000 };
        let buy_rate = if g % 4 < 2 { 4 } else { 8 };
        let reb_rate = if g % 4 < 2 { 2 } else { 4 };

        // 1) 基础行情 / 客户画像（纯静态）
        if g % 2 == 0 {
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_get_price")
permit(principal is Portfolio::OAuthUser, action == Portfolio::Action::"GetMarketPrice", resource is Portfolio::Gateway)
when {{ context.input.market == "mkt_{desk}" && principal.tier >= {min_tier} }};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_get_profile")
permit(principal is Portfolio::OAuthUser, action == Portfolio::Action::"GetClientProfile", resource is Portfolio::Gateway)
when {{ context.input.risk_tier == "rt_{rt}" && principal.tier >= {min_tier} }};"#
            );
        }

        // 2) RiskCheck: 依赖客户画像新鲜度 + 跨动作 portfolio_id 绑定
        let rc_extra = if g >= 4 {
            format!(r#" && principal.role == "desk_{}""#, g % 2)
        } else {
            String::new()
        };
        let _ = writeln!(
            s,
            r#"@id("c7_port_g{g}_risk_check_after_profile")
permit(principal is Portfolio::OAuthUser, action == Portfolio::Action::"RiskCheck", resource is Portfolio::Gateway)
when {{ context.input.risk_tier == "rt_{rt}"{rc_extra} }}
when temporal {{
    formerly within {prof_win}m Portfolio::Action::"GetClientProfile"::response{{
        eventResource: resource,
        input.portfolio_id: context.input.portfolio_id
    }}
}};"#
        );

        // 3) BuyAsset: 跨动作行情 + 风控核查 / 高额审批新鲜度 permit（R>=32 跨越默认 6 维）
        if g % 2 == 0 {
            let role_clause = if g >= 2 {
                format!(r#" && principal.role == "desk_{}""#, g % 2)
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_buy_fresh_quote_and_risk")
permit(principal is Portfolio::OAuthUser, action == Portfolio::Action::"BuyAsset", resource is Portfolio::Gateway)
when {{
    context.input.desk == "d_{desk}"
    && context.input.cost > 0
    && context.input.cost <= {buy_cap}{role_clause}
}}
when temporal {{
    formerly within {px_win_secs}s Portfolio::Action::"GetMarketPrice"::response{{
        eventResource: resource,
        input.symbol: context.input.symbol
    }}
    && formerly within {rc_win}m Portfolio::Action::"RiskCheck"::response{{
        eventResource: resource,
        input.portfolio_id: context.input.portfolio_id
    }}
}};"#
            );
        } else {
            let tier_clause = if g >= 3 {
                format!(" && principal.tier >= {min_tier}")
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_buy_high_cost_approved")
permit(principal is Portfolio::OAuthUser, action == Portfolio::Action::"BuyAsset", resource is Portfolio::Gateway)
when {{
    context.input.desk == "d_{desk}"
    && context.input.cost > {buy_cap}
    && context.input.cost <= {buy_hi}{tier_clause}
}}
when temporal {{
    formerly within {app_win}m Portfolio::Action::"ApproveTrade"::response{{
        eventResource: resource,
        input.symbol: context.input.symbol
    }}
}};"#
            );
        }

        // 4) BuyAsset: 15m 买入频次计数窗口 / 刚卖出后冷却 forbid
        if g % 2 == 0 {
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_buy_count_window")
forbid(principal is Portfolio::OAuthUser, action == Portfolio::Action::"BuyAsset", resource is Portfolio::Gateway)
when {{ context.input.desk == "d_{desk}" }}
when temporal {{
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 15m (
                Portfolio::Action::"BuyAsset"::request{{ eventResource: resource }} && tp(t)
            )
        )) == n && n > {buy_rate}
    )
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_buy_mutex_recent_sell")
forbid(principal is Portfolio::OAuthUser, action == Portfolio::Action::"BuyAsset", resource is Portfolio::Gateway)
when {{ context.input.desk == "d_{desk}" }}
when temporal {{
    formerly within {wash_win}m Portfolio::Action::"SellAsset"::request{{
        eventResource: resource,
        input.symbol: context.input.symbol
    }}
}};"#
            );
        }

        // 5) SellAsset: 跨动作行情新鲜度 permit（R=64 叠加 role/tier + RiskCheck 跨过 6 维至 7 维）
        let sell_extra = if g >= 4 {
            format!(
                r#" && principal.tier >= {min_tier} && principal.role == "desk_{}""#,
                g % 2
            )
        } else if g >= 2 {
            format!(" && principal.tier >= {min_tier}")
        } else {
            String::new()
        };
        let sell_temporal = if g >= 4 {
            format!(
                r#"formerly within {px_win_secs}s Portfolio::Action::"GetMarketPrice"::response{{
        eventResource: resource,
        input.symbol: context.input.symbol
    }}
    && formerly within {rc_win}m Portfolio::Action::"RiskCheck"::response{{
        eventResource: resource,
        input.portfolio_id: context.input.portfolio_id
    }}"#
            )
        } else {
            format!(
                r#"formerly within {px_win_secs}s Portfolio::Action::"GetMarketPrice"::response{{
        eventResource: resource,
        input.symbol: context.input.symbol
    }}"#
            )
        };
        let _ = writeln!(
            s,
            r#"@id("c7_port_g{g}_sell_fresh_quote")
permit(principal is Portfolio::OAuthUser, action == Portfolio::Action::"SellAsset", resource is Portfolio::Gateway)
when {{
    context.input.desk == "d_{desk}"
    && context.input.cost > 0
    && context.input.cost <= {sell_cap}{sell_extra}
}}
when temporal {{
    {sell_temporal}
}};"#
        );

        // 6) SellAsset: 买卖互斥 wash-sale forbid（跨动作 symbol 历史绑定）
        let _ = writeln!(
            s,
            r#"@id("c7_port_g{g}_sell_mutex_buy_wash")
forbid(principal is Portfolio::OAuthUser, action == Portfolio::Action::"SellAsset", resource is Portfolio::Gateway)
when {{ context.input.desk == "d_{desk}" }}
when temporal {{
    formerly within {wash_win}m Portfolio::Action::"BuyAsset"::request{{
        eventResource: resource,
        input.symbol: context.input.symbol
    }}
}};"#
        );

        // 7) RebalancePortfolio: 依赖风控核查 permit / 1h 再平衡频次计数窗口 forbid
        if g % 2 == 0 {
            let reb_extra = if g >= 4 {
                format!(
                    r#" && principal.role == "desk_{}" && principal.tier >= {min_tier}"#,
                    g % 2
                )
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_rebalance_after_risk")
permit(principal is Portfolio::OAuthUser, action == Portfolio::Action::"RebalancePortfolio", resource is Portfolio::Gateway)
when {{
    context.input.risk_tier == "rt_{rt}"
    && context.input.desk == "d_{desk}"{reb_extra}
}}
when temporal {{
    formerly within {rc_win}m Portfolio::Action::"RiskCheck"::response{{
        eventResource: resource,
        input.portfolio_id: context.input.portfolio_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_rebalance_count_cap")
forbid(principal is Portfolio::OAuthUser, action == Portfolio::Action::"RebalancePortfolio", resource is Portfolio::Gateway)
when {{ context.input.desk == "d_{desk}" }}
when temporal {{
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 1h (
                Portfolio::Action::"RebalancePortfolio"::request{{ eventResource: resource }} && tp(t)
            )
        )) == n && n > {reb_rate}
    )
}};"#
            );
        }

        // 8) ApproveTrade: 依赖风控核查 permit / 刚卖出后禁止反向审批 forbid
        if g % 2 == 0 {
            let app_extra = if g >= 4 {
                format!(
                    r#" && principal.role == "desk_{}" && principal.tier >= {min_tier}"#,
                    g % 2
                )
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_approve_after_risk")
permit(principal is Portfolio::OAuthUser, action == Portfolio::Action::"ApproveTrade", resource is Portfolio::Gateway)
when {{
    context.input.desk == "d_{desk}"
    && context.input.cost > 0
    && context.input.cost <= {buy_hi}{app_extra}
}}
when temporal {{
    formerly within {rc_win}m Portfolio::Action::"RiskCheck"::response{{
        eventResource: resource,
        input.portfolio_id: context.input.portfolio_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_port_g{g}_approve_mutex_recent_sell")
forbid(principal is Portfolio::OAuthUser, action == Portfolio::Action::"ApproveTrade", resource is Portfolio::Gateway)
when {{ context.input.desk == "d_{desk}" }}
when temporal {{
    formerly within {wash_win}m Portfolio::Action::"SellAsset"::request{{
        eventResource: resource,
        input.symbol: context.input.symbol
    }}
}};"#
            );
        }
    }
    s
}

fn curve7_shipment_policy(groups: usize) -> String {
    let mut s = String::new();
    for g in 0..groups {
        let wh = g % 2;
        let tier_lbl = g % 3;
        let min_tier = (g % 2) + 1;
        // 标准业务 SLA 窗口（订单查询 5m、资格核查 10m、发货 30m、补发/退款互斥 15m、关单锁 60m）。
        let ord_win = 5;
        let elig_win = 10;
        let disp_win = 30;
        let mut_win = 15;
        let close_win = 60;
        let disp_cap = if g % 4 < 2 { 2_000 } else { 5_000 };
        let rep_cap = if g % 4 < 2 { 1_500 } else { 3_000 };
        let ref_cap = if g % 4 < 2 { 1_000 } else { 2_500 };
        let ref_hi = if g % 4 < 2 { 5_000 } else { 8_000 };

        // 1) 基础订单查询 / 退货质检（纯静态）
        if g % 2 == 0 {
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_get_order")
permit(principal is Shipment::OAuthUser, action == Shipment::Action::"GetOrder", resource is Shipment::Gateway)
when {{ context.input.warehouse == "wh_{wh}" && principal.tier >= {min_tier} }};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_inspect_return")
permit(principal is Shipment::OAuthUser, action == Shipment::Action::"InspectReturn", resource is Shipment::Gateway)
when {{ context.input.warehouse == "wh_{wh}" && principal.tier >= {min_tier} }};"#
            );
        }

        // 2) CheckEligibility: 跨动作依赖 GetOrder
        let elig_extra = if g >= 4 {
            format!(r#" && principal.role == "ops_{}""#, g % 2)
        } else {
            String::new()
        };
        let _ = writeln!(
            s,
            r#"@id("c7_ship_g{g}_elig_after_order")
permit(principal is Shipment::OAuthUser, action == Shipment::Action::"CheckEligibility", resource is Shipment::Gateway)
when {{
    context.input.warehouse == "wh_{wh}"
    && context.input.tier == "t_{tier_lbl}"{elig_extra}
}}
when temporal {{
    formerly within {ord_win}m Shipment::Action::"GetOrder"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
        );

        // 3) DispatchOrder: 需资格核查 permit / 关单后禁止发货 forbid
        if g % 2 == 0 {
            let role_clause = if g >= 4 {
                format!(
                    r#" && principal.role == "ops_{}" && principal.tier >= {min_tier}"#,
                    g % 2
                )
            } else if g >= 2 {
                format!(r#" && principal.role == "ops_{}""#, g % 2)
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_dispatch_after_elig")
permit(principal is Shipment::OAuthUser, action == Shipment::Action::"DispatchOrder", resource is Shipment::Gateway)
when {{
    context.input.warehouse == "wh_{wh}"
    && context.input.amount > 0
    && context.input.amount <= {disp_cap}{role_clause}
}}
when temporal {{
    formerly within {elig_win}m Shipment::Action::"CheckEligibility"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_dispatch_blocked_after_close")
forbid(principal is Shipment::OAuthUser, action == Shipment::Action::"DispatchOrder", resource is Shipment::Gateway)
when {{ context.input.warehouse == "wh_{wh}" }}
when temporal {{
    formerly within {close_win}m Shipment::Action::"CloseTicket"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        }

        // 4) ReplaceShipment: 跨动作状态链（资格核查 + 原始发货）permit（R>=32 跨过 6 维至 7–8 维）
        let rep_extra = if g >= 4 {
            format!(
                r#" && principal.tier >= {min_tier} && principal.role == "ops_{}""#,
                g % 2
            )
        } else if g >= 2 {
            format!(" && principal.tier >= {min_tier}")
        } else {
            String::new()
        };
        let _ = writeln!(
            s,
            r#"@id("c7_ship_g{g}_replace_state_chain")
permit(principal is Shipment::OAuthUser, action == Shipment::Action::"ReplaceShipment", resource is Shipment::Gateway)
when {{
    context.input.warehouse == "wh_{wh}"
    && context.input.amount > 0
    && context.input.amount <= {rep_cap}{rep_extra}
}}
when temporal {{
    formerly within {elig_win}m Shipment::Action::"CheckEligibility"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
    && formerly within {disp_win}m Shipment::Action::"DispatchOrder"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
        );

        // 5) ReplaceShipment: 互斥关闭（已退款或已关单则禁止补发）forbid
        if g % 2 == 0 {
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_replace_mutex_refund")
forbid(principal is Shipment::OAuthUser, action == Shipment::Action::"ReplaceShipment", resource is Shipment::Gateway)
when {{ context.input.warehouse == "wh_{wh}" }}
when temporal {{
    formerly within {mut_win}m Shipment::Action::"IssueRefund"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_replace_blocked_after_close")
forbid(principal is Shipment::OAuthUser, action == Shipment::Action::"ReplaceShipment", resource is Shipment::Gateway)
when {{ context.input.warehouse == "wh_{wh}" }}
when temporal {{
    formerly within {close_win}m Shipment::Action::"CloseTicket"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        }

        // 6) IssueRefund: 跨动作状态链（小额需订单 / 大额需退货质检）permit（R>=32 跨过 6 维至 7–8 维）
        if g % 2 == 0 {
            let ref_extra = if g >= 4 {
                format!(r#" && principal.role == "ops_{}""#, g % 2)
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_refund_after_order")
permit(principal is Shipment::OAuthUser, action == Shipment::Action::"IssueRefund", resource is Shipment::Gateway)
when {{
    context.input.warehouse == "wh_{wh}"
    && context.input.amount > 0
    && context.input.amount <= {ref_cap}{ref_extra}
}}
when temporal {{
    formerly within {ord_win}m Shipment::Action::"GetOrder"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        } else {
            let ref_extra = if g >= 3 {
                format!(" && principal.tier >= {min_tier}")
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_refund_after_inspect")
permit(principal is Shipment::OAuthUser, action == Shipment::Action::"IssueRefund", resource is Shipment::Gateway)
when {{
    context.input.warehouse == "wh_{wh}"
    && context.input.amount > {ref_cap}
    && context.input.amount <= {ref_hi}{ref_extra}
}}
when temporal {{
    formerly within {elig_win}m Shipment::Action::"InspectReturn"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        }

        // 7) IssueRefund: 互斥关闭（已补发或已关单则禁止退款）forbid
        if g % 2 == 0 {
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_refund_mutex_replace")
forbid(principal is Shipment::OAuthUser, action == Shipment::Action::"IssueRefund", resource is Shipment::Gateway)
when {{ context.input.warehouse == "wh_{wh}" }}
when temporal {{
    formerly within {mut_win}m Shipment::Action::"ReplaceShipment"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_refund_blocked_after_close")
forbid(principal is Shipment::OAuthUser, action == Shipment::Action::"IssueRefund", resource is Shipment::Gateway)
when {{ context.input.warehouse == "wh_{wh}" }}
when temporal {{
    formerly within {close_win}m Shipment::Action::"CloseTicket"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        }

        // 8) CloseTicket: 需已完成发货 permit / 禁止重复关单 forbid
        if g % 2 == 0 {
            let cl_extra = if g >= 4 {
                format!(
                    r#" && principal.role == "ops_{}" && principal.tier >= {min_tier}"#,
                    g % 2
                )
            } else {
                String::new()
            };
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_close_after_dispatch")
permit(principal is Shipment::OAuthUser, action == Shipment::Action::"CloseTicket", resource is Shipment::Gateway)
when {{
    context.input.resolution == "res_{wh}"
    && context.input.warehouse == "wh_{wh}"{cl_extra}
}}
when temporal {{
    formerly within {disp_win}m Shipment::Action::"DispatchOrder"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        } else {
            let _ = writeln!(
                s,
                r#"@id("c7_ship_g{g}_close_idempotent_forbid")
forbid(principal is Shipment::OAuthUser, action == Shipment::Action::"CloseTicket", resource is Shipment::Gateway)
when {{ context.input.resolution == "res_{wh}" }}
when temporal {{
    formerly within {close_win}m Shipment::Action::"CloseTicket"::response{{
        eventResource: resource,
        input.order_id: context.input.order_id
    }}
}};"#
            );
        }
    }
    s
}

/// 精确统计策略符号束中每个 `RequestEnv` 绑定的可执行时序叶数量（与 SA `temporal_lattice.rs` 同源）。
fn bundle_temporal_env_leaf_counts(bundle: &CompiledDogwoodBundle) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for env_bundle in bundle.envs() {
        let leaf_count = match env_bundle.symenv().request.context.type_of() {
            TermType::Record { rty } => bundle
                .executable_leaves()
                .iter()
                .filter(|leaf| rty.contains_key(leaf.id.as_str()))
                .count(),
            _ => 0,
        };
        out.insert(env_bundle.env_summary().to_string(), leaf_count);
    }
    out
}

fn proof_scope_bucket_key(summary: &AccessSummaryResult) -> String {
    match summary.proof_scope.as_ref() {
        Some(scope) => {
            let tier_str = match scope.tier_used {
                TierLevel::Tier0ZeroHistory => "tier0-zero-history".to_string(),
                TierLevel::Tier1AbstractOver => "tier1-abstract-over".to_string(),
                TierLevel::Tier2ExactDecidable => "tier2-exact-decidable".to_string(),
                TierLevel::Tier3BoundedK(k) => format!("tier3-bounded-k({k})"),
            };
            let bc = bound_cert_name(scope.bound_certificate.as_ref());
            let unb = if scope.is_unbounded_global_proof() {
                "unbounded"
            } else {
                "bounded"
            };
            format!("{tier_str}/{bc}/{unb}")
        }
        None => "none".to_string(),
    }
}

fn summarize_curve7_single_sample(
    summaries: &[AccessSummaryResult],
    env_leaf_counts: &BTreeMap<String, usize>,
) -> Value {
    let is_temporal_env = |s: &AccessSummaryResult| -> bool {
        env_leaf_counts
            .get(&s.env.to_string())
            .copied()
            .unwrap_or(0)
            > 0
    };
    let is_scope_unbounded = |s: &AccessSummaryResult| -> bool {
        s.proof_scope
            .as_ref()
            .is_some_and(ProofScope::is_unbounded_global_proof)
    };

    let all_history: Vec<&AccessSummaryResult> = summaries
        .iter()
        .filter(|s| s.sigma_kind != SigmaKind::Zero)
        .collect();
    let temporal_all_history: Vec<&AccessSummaryResult> = all_history
        .iter()
        .copied()
        .filter(|s| is_temporal_env(s))
        .collect();
    let temporal_cond: Vec<&AccessSummaryResult> = temporal_all_history
        .iter()
        .copied()
        .filter(|s| s.sigma_kind == SigmaKind::Cond)
        .collect();
    let temporal_may: Vec<&AccessSummaryResult> = temporal_all_history
        .iter()
        .copied()
        .filter(|s| s.sigma_kind == SigmaKind::May)
        .collect();

    let total_request_envs = env_leaf_counts.len();
    let temporal_request_envs = env_leaf_counts.values().filter(|&&c| c > 0).count();
    let static_only_request_envs = total_request_envs.saturating_sub(temporal_request_envs);

    let total_env_count = all_history.len();
    let temporal_env_count = temporal_all_history.len();
    let temporal_env_completed_count = temporal_all_history.iter().filter(|s| !s.truncated).count();
    let temporal_env_unbounded_scope_any_count = temporal_all_history
        .iter()
        .filter(|s| is_scope_unbounded(s))
        .count();
    let temporal_env_unbounded_global_count = temporal_all_history
        .iter()
        .filter(|s| !s.truncated && is_scope_unbounded(s))
        .count();
    let temporal_env_m2_certified_count = temporal_all_history
        .iter()
        .filter(|s| s.global_minimality_certified)
        .count();
    let temporal_cond_completed_count = temporal_cond.iter().filter(|s| !s.truncated).count();
    let temporal_may_completed_count = temporal_may.iter().filter(|s| !s.truncated).count();
    let temporal_undecided_env_count = temporal_all_history
        .iter()
        .filter(|s| {
            s.truncated
                || !is_scope_unbounded(s)
                || s.cubes
                    .iter()
                    .any(|c| c.status != CubeStatus::VerifiedIrreducible)
        })
        .count();
    let overall_undecided_env_count = all_history
        .iter()
        .filter(|s| {
            s.truncated
                || !is_scope_unbounded(s)
                || s.cubes
                    .iter()
                    .any(|c| c.status != CubeStatus::VerifiedIrreducible)
        })
        .count();

    // 按动作 RequestEnv 维度去重统计（同一含时序动作的 may 与 cond 均满足）。
    let mut temporal_action_completed_count = 0usize;
    let mut temporal_action_unbounded_global_count = 0usize;
    let mut temporal_action_m2_certified_count = 0usize;
    for (env_key, &leaf_cnt) in env_leaf_counts {
        if leaf_cnt == 0 {
            continue;
        }
        let env_ah: Vec<&AccessSummaryResult> = temporal_all_history
            .iter()
            .copied()
            .filter(|s| s.env.to_string() == *env_key)
            .collect();
        if !env_ah.is_empty() && env_ah.iter().all(|s| !s.truncated) {
            temporal_action_completed_count += 1;
        }
        if !env_ah.is_empty() && env_ah.iter().all(|s| !s.truncated && is_scope_unbounded(s)) {
            temporal_action_unbounded_global_count += 1;
        }
        if !env_ah.is_empty() && env_ah.iter().all(|s| s.global_minimality_certified) {
            temporal_action_m2_certified_count += 1;
        }
    }

    let mut proof_scope_distribution: BTreeMap<String, usize> = BTreeMap::new();
    for s in &all_history {
        *proof_scope_distribution
            .entry(proof_scope_bucket_key(s))
            .or_default() += 1;
    }
    let mut temporal_proof_scope_distribution: BTreeMap<String, usize> = BTreeMap::new();
    for s in &temporal_all_history {
        *temporal_proof_scope_distribution
            .entry(proof_scope_bucket_key(s))
            .or_default() += 1;
    }

    let total_summary_cubes: usize = summaries.iter().map(|s| s.cubes.len()).sum();
    let all_history_summary_cubes: usize = all_history.iter().map(|s| s.cubes.len()).sum();
    let temporal_summary_cubes: usize = summaries
        .iter()
        .filter(|s| is_temporal_env(s))
        .map(|s| s.cubes.len())
        .sum();
    let temporal_all_history_summary_cubes: usize =
        temporal_all_history.iter().map(|s| s.cubes.len()).sum();
    let total_queries: usize = summaries.iter().map(|s| s.queries_used).sum();
    let temporal_queries: usize = summaries
        .iter()
        .filter(|s| is_temporal_env(s))
        .map(|s| s.queries_used)
        .sum();

    let safe_rate = |num: usize, den: usize| -> f64 {
        if den > 0 {
            round3(num as f64 / den as f64)
        } else {
            0.0
        }
    };

    json!({
        "total_request_envs": total_request_envs,
        "temporal_request_envs": temporal_request_envs,
        "static_only_request_envs": static_only_request_envs,
        "total_env_count": total_env_count,
        "temporal_env_count": temporal_env_count,
        "temporal_env_completed_count": temporal_env_completed_count,
        "temporal_env_completion_rate": safe_rate(temporal_env_completed_count, temporal_env_count),
        "temporal_env_unbounded_global_count": temporal_env_unbounded_global_count,
        "temporal_env_unbounded_global_rate": safe_rate(temporal_env_unbounded_global_count, temporal_env_count),
        "temporal_env_unbounded_scope_any_count": temporal_env_unbounded_scope_any_count,
        "temporal_env_m2_certified_count": temporal_env_m2_certified_count,
        "temporal_env_m2_certified_rate": safe_rate(temporal_env_m2_certified_count, temporal_env_count),
        "temporal_cond_completed_count": temporal_cond_completed_count,
        "temporal_may_completed_count": temporal_may_completed_count,
        "temporal_action_completed_count": temporal_action_completed_count,
        "temporal_action_unbounded_global_count": temporal_action_unbounded_global_count,
        "temporal_action_m2_certified_count": temporal_action_m2_certified_count,
        "temporal_undecided_env_count": temporal_undecided_env_count,
        "inconclusive_rate": safe_rate(temporal_undecided_env_count, temporal_env_count),
        "overall_inconclusive_rate": safe_rate(overall_undecided_env_count, total_env_count),
        "proof_scope_distribution": proof_scope_distribution,
        "temporal_proof_scope_distribution": temporal_proof_scope_distribution,
        "total_summary_cubes": total_summary_cubes,
        "all_history_summary_cubes": all_history_summary_cubes,
        "temporal_summary_cubes": temporal_summary_cubes,
        "temporal_all_history_summary_cubes": temporal_all_history_summary_cubes,
        "total_queries": total_queries,
        "temporal_queries": temporal_queries,
    })
}

fn curve7_budget_payload(
    template: Curve7Template,
    rule_count: usize,
    budget_profile: Curve7BudgetProfile,
    env_leaf_counts: &BTreeMap<String, usize>,
    samples: Vec<grimsel_symcc::Result<(Vec<AccessSummaryResult>, SaTraceReport)>>,
    rstats: &ResourceBenchStats,
    solver_timeout_ms: u64,
) -> Value {
    let ok_samples: Vec<(Vec<AccessSummaryResult>, SaTraceReport)> = samples
        .into_iter()
        .enumerate()
        .map(|(idx, res)| {
            res.unwrap_or_else(|err| {
                panic!(
                    "Curve 7 template={} R={rule_count} budget={} 第 {idx} 次样本意外失败: {err}",
                    template.as_str(),
                    budget_profile.as_str()
                )
            })
        })
        .collect();
    let sample_refs: Vec<(&[AccessSummaryResult], Option<&SaTraceReport>)> = ok_samples
        .iter()
        .map(|(summaries, trace)| (summaries.as_slice(), Some(trace)))
        .collect();

    let mut body = aggregate_sa_sample_statuses(&sample_refs);
    let per_sample_c7: Vec<Value> = ok_samples
        .iter()
        .map(|(summaries, _)| summarize_curve7_single_sample(summaries, env_leaf_counts))
        .collect();

    let c7_comp_rates: Vec<f64> = per_sample_c7
        .iter()
        .map(|v| v["temporal_env_completion_rate"].as_f64().unwrap_or(0.0))
        .collect();
    let c7_unb_rates: Vec<f64> = per_sample_c7
        .iter()
        .map(|v| {
            v["temporal_env_unbounded_global_rate"]
                .as_f64()
                .unwrap_or(0.0)
        })
        .collect();
    let c7_m2_rates: Vec<f64> = per_sample_c7
        .iter()
        .map(|v| v["temporal_env_m2_certified_rate"].as_f64().unwrap_or(0.0))
        .collect();
    let c7_inc_rates: Vec<f64> = per_sample_c7
        .iter()
        .map(|v| v["inconclusive_rate"].as_f64().unwrap_or(0.0))
        .collect();

    let (comp_med, comp_min, comp_max) = ratio_median_min_max(&c7_comp_rates);
    let (unb_med, unb_min, unb_max) = ratio_median_min_max(&c7_unb_rates);
    let (m2_med, m2_min, m2_max) = ratio_median_min_max(&c7_m2_rates);
    let (inc_med, inc_min, inc_max) = ratio_median_min_max(&c7_inc_rates);

    let base_c7 = per_sample_c7
        .into_iter()
        .next()
        .expect("Curve 7 至少 1 个独立样本");
    let bud = budget_profile.budget();
    let map = body.as_object_mut().expect("curve7 payload 对象");
    if let Some(c7_map) = base_c7.as_object() {
        for (k, v) in c7_map {
            map.insert(k.clone(), v.clone());
        }
    }
    map.insert(
        "budget_profile".into(),
        Value::String(budget_profile.as_str().into()),
    );
    map.insert("max_dims".into(), Value::from(bud.max_dims));
    map.insert("max_queries".into(), Value::from(bud.max_queries));
    map.insert(
        "mode".into(),
        Value::String("shared_core_guided_plus_proj".into()),
    );
    map.insert("temporal_env_completion_rate".into(), Value::from(comp_med));
    map.insert(
        "temporal_env_completion_rate_min".into(),
        Value::from(comp_min),
    );
    map.insert(
        "temporal_env_completion_rate_max".into(),
        Value::from(comp_max),
    );
    map.insert(
        "temporal_env_unbounded_global_rate".into(),
        Value::from(unb_med),
    );
    map.insert(
        "temporal_env_unbounded_global_rate_min".into(),
        Value::from(unb_min),
    );
    map.insert(
        "temporal_env_unbounded_global_rate_max".into(),
        Value::from(unb_max),
    );
    map.insert("temporal_env_m2_certified_rate".into(), Value::from(m2_med));
    map.insert(
        "temporal_env_m2_certified_rate_min".into(),
        Value::from(m2_min),
    );
    map.insert(
        "temporal_env_m2_certified_rate_max".into(),
        Value::from(m2_max),
    );
    map.insert("inconclusive_rate".into(), Value::from(inc_med));
    map.insert("inconclusive_rate_min".into(), Value::from(inc_min));
    map.insert("inconclusive_rate_max".into(), Value::from(inc_max));

    let mut res_obj = rstats
        .to_resource_json()
        .as_object()
        .expect("resource 对象")
        .clone();
    res_obj.insert(
        "rss_isolation".into(),
        Value::String("isolated-subprocess-per-template-rule-budget".into()),
    );
    map.extend(res_obj);

    with_stats_and_timeout(body, &rstats.wall, "api", Some(solver_timeout_ms))
}

/// Curve 7 独立隔离进程 worker：默认运行立即返回（零开销），仅当父进程通过
/// `GRIMSEL_BENCH_CURVE7_WORKER=1` 拉起时执行单个 `(template, rule_count, budget_profile)`，
/// 确保每个点的 `analyzer_peak_rss_kb`、`solver_child_peak_rss_kb` 与 `analyzer_rss_after_kb` 严格隔离。
#[tokio::test]
async fn curve7_isolated_worker_noop_unless_env() {
    if std::env::var("GRIMSEL_BENCH_CURVE7_WORKER").ok().as_deref() != Some("1") {
        return;
    }
    let template_name = std::env::var("GRIMSEL_BENCH_CURVE7_TEMPLATE")
        .expect("GRIMSEL_BENCH_CURVE7_TEMPLATE 必须设置");
    let template = Curve7Template::from_str(&template_name);
    let rule_count: usize = std::env::var("GRIMSEL_BENCH_CURVE7_RULES")
        .expect("GRIMSEL_BENCH_CURVE7_RULES 必须设置")
        .parse()
        .expect("GRIMSEL_BENCH_CURVE7_RULES 须为合法 usize");
    let budget_name =
        std::env::var("GRIMSEL_BENCH_CURVE7_BUDGET").expect("GRIMSEL_BENCH_CURVE7_BUDGET 必须设置");
    let budget_profile = Curve7BudgetProfile::from_str(&budget_name);
    let out_file = PathBuf::from(
        std::env::var("GRIMSEL_BENCH_CURVE7_OUT_FILE")
            .expect("GRIMSEL_BENCH_CURVE7_OUT_FILE 必须设置"),
    );
    let fixed_runs: Option<usize> = std::env::var("GRIMSEL_BENCH_CURVE7_FIXED_RUNS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok());

    let cfg = bench_config();
    let pol = curve7_policy(template, rule_count);
    let bundle = compile_inline(template.schema(), CURVE7_EVENTS, &pol, None, &cfg)
        .expect("curve7 worker 策略编译成功");
    assert_eq!(
        bundle.lowered().as_cedar().policies().count(),
        rule_count,
        "curve7 worker 编译规则数必须严格等于 {rule_count}"
    );
    let env_leaf_counts = bundle_temporal_env_leaf_counts(&bundle);
    let bud = budget_profile.budget();

    let (rstats, samples) = bench_with_resources_and_samples(
        || summarize_all_tiers_with_trace(&bundle, &bud, &cfg),
        fixed_runs,
    )
    .await;

    let payload = curve7_budget_payload(
        template,
        rule_count,
        budget_profile,
        &env_leaf_counts,
        samples,
        &rstats,
        cfg.solver_timeout_ms,
    );
    if let Some(parent) = out_file.parent() {
        fs::create_dir_all(parent).expect("创建 Curve 7 worker 输出目录");
    }
    fs::write(
        &out_file,
        serde_json::to_string(&payload).expect("Curve 7 worker JSON 序列化成功"),
    )
    .expect("写入 Curve 7 worker 输出文件");
}

fn run_curve7_isolated(
    template: Curve7Template,
    rule_count: usize,
    budget_profile: Curve7BudgetProfile,
    fixed_runs: Option<usize>,
) -> Value {
    let exe = std::env::current_exe().expect("获取当前 benchmarks 测试二进制路径");
    let iso_dir = scratch_dir().join("curve7_isolated");
    fs::create_dir_all(&iso_dir).expect("创建 curve7_isolated 目录");
    let out_path = iso_dir.join(format!(
        "{}_r{}_{}_{}.json",
        template.as_str(),
        rule_count,
        budget_profile.as_str(),
        next_temp_id()
    ));

    let mut cmd = Command::new(&exe);
    cmd.args([
        "--exact",
        "curve7_isolated_worker_noop_unless_env",
        "--nocapture",
        "--test-threads=1",
    ])
    .env("GRIMSEL_BENCH_CURVE7_WORKER", "1")
    .env("GRIMSEL_BENCH_CURVE7_TEMPLATE", template.as_str())
    .env("GRIMSEL_BENCH_CURVE7_RULES", rule_count.to_string())
    .env("GRIMSEL_BENCH_CURVE7_BUDGET", budget_profile.as_str())
    .env("GRIMSEL_BENCH_CURVE7_OUT_FILE", &out_path);
    if let Some(n) = fixed_runs {
        cmd.env("GRIMSEL_BENCH_CURVE7_FIXED_RUNS", n.to_string());
    } else {
        cmd.env_remove("GRIMSEL_BENCH_CURVE7_FIXED_RUNS");
    }

    let output = cmd.output().expect("启动 Curve 7 隔离测量子进程失败");
    if !output.status.success() {
        let _ = fs::remove_file(&out_path);
        panic!(
            "Curve 7 隔离测量子进程失败 (template={}, R={rule_count}, budget={}, status={}):\n--- stdout ---\n{}\n--- stderr ---\n{}",
            template.as_str(),
            budget_profile.as_str(),
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }

    let raw = fs::read_to_string(&out_path).unwrap_or_else(|e| {
        panic!(
            "读取 Curve 7 隔离测量输出失败 ({}): {e}",
            out_path.display()
        )
    });
    let _ = fs::remove_file(&out_path);
    serde_json::from_str(&raw).expect("解析 Curve 7 隔离测量 JSON 失败")
}

async fn bench_curve7_for_specs(
    templates: &[Curve7Template],
    rule_counts: &[usize],
    fixed_runs: Option<usize>,
) -> Vec<Value> {
    let cfg = bench_config();
    let mut rows = Vec::new();
    let t_all = Instant::now();

    for &template in templates {
        for &r in rule_counts {
            let pol = curve7_policy(template, r);
            let bundle = compile_inline(template.schema(), CURVE7_EVENTS, &pol, None, &cfg)
                .expect("curve7 策略编译成功");
            assert_eq!(
                bundle.lowered().as_cedar().policies().count(),
                r,
                "curve7 编译规则数必须严格等于 {r}"
            );
            let env_leaf_counts = bundle_temporal_env_leaf_counts(&bundle);
            let total_request_envs = env_leaf_counts.len();
            let temporal_request_envs = env_leaf_counts.values().filter(|&&c| c > 0).count();
            assert!(
                temporal_request_envs >= 4,
                "Curve 7 须将时序规则分散至多个动作环境: template={}, R={r}, temporal_envs={temporal_request_envs}",
                template.as_str()
            );

            let cert = classify_bundle(&bundle, &cfg).expect("curve7 classify");
            let static_smt_scale = measure_bundle_smt_scale(&bundle, &cfg).await;

            let m_def =
                run_curve7_isolated(template, r, Curve7BudgetProfile::BudgetDefault, fixed_runs);
            let m_exp =
                run_curve7_isolated(template, r, Curve7BudgetProfile::BudgetExpanded, fixed_runs);

            println!(
                "[Curve7] {} R={r} (temp_envs={}/{}): default {:.3} ms (comp={}/{}, unb={}/{}, m2={}/{}, Q={}, rss={:?}/{:?}) | expanded {:.3} ms (comp={}/{}, unb={}/{}, m2={}/{}, Q={}, rss={:?}/{:?})",
                template.as_str(),
                temporal_request_envs,
                total_request_envs,
                m_def["median_ms"].as_f64().unwrap_or(0.0),
                m_def["temporal_env_completed_count"],
                m_def["temporal_env_count"],
                m_def["temporal_env_unbounded_global_count"],
                m_def["temporal_env_count"],
                m_def["temporal_env_m2_certified_count"],
                m_def["temporal_env_count"],
                m_def["total_queries"],
                m_def["analyzer_peak_rss_kb"].as_u64(),
                m_def["solver_child_peak_rss_kb"].as_u64(),
                m_exp["median_ms"].as_f64().unwrap_or(0.0),
                m_exp["temporal_env_completed_count"],
                m_exp["temporal_env_count"],
                m_exp["temporal_env_unbounded_global_count"],
                m_exp["temporal_env_count"],
                m_exp["temporal_env_m2_certified_count"],
                m_exp["temporal_env_count"],
                m_exp["total_queries"],
                m_exp["analyzer_peak_rss_kb"].as_u64(),
                m_exp["solver_child_peak_rss_kb"].as_u64(),
            );

            rows.push(json!({
                "template": template.as_str(),
                "template_description": template.description(),
                "rule_count": r,
                "classification": cert_to_json(&cert),
                "env_structure": {
                    "total_request_envs": total_request_envs,
                    "temporal_request_envs": temporal_request_envs,
                    "static_only_request_envs": total_request_envs.saturating_sub(temporal_request_envs),
                    "total_all_history_envs": total_request_envs * 2,
                    "temporal_all_history_envs": temporal_request_envs * 2,
                    "executable_leaves_total": bundle.executable_leaves().len(),
                    "env_temporal_leaf_counts": env_leaf_counts,
                },
                "static_base_smt_scale": static_smt_scale,
                "budget_default": m_def,
                "budget_expanded": m_exp,
            }));
        }
    }

    println!(
        "[Curve7] 完成 {} 组 ({} 个隔离测量点)，总墙钟 {:.2} s",
        rows.len(),
        rows.len() * 2,
        t_all.elapsed().as_secs_f64()
    );
    rows
}

async fn bench_curve7() -> Vec<Value> {
    bench_curve7_for_specs(&Curve7Template::ALL, &[8, 16, 32, 64], None).await
}

fn render_markdown_report(report: &Value) -> String {
    let env = &report["environment"];
    let mut md = String::new();
    let _ = writeln!(md, "# 全分级基准、多规则扩展与九维消融实测报告\n");
    let _ = writeln!(
        md,
        "数据来源：`docs/benchmarks/benchmarks.json`（由 `benchmarks.rs` `Instant` 真实测量自动生成）。\n"
    );
    let _ = writeln!(md, "## 1. 运行环境与采样配置\n");
    let _ = writeln!(md, "| 项目 | 实测值 |\n| --- | --- |");
    for (k, label) in [
        ("os", "OS"),
        ("arch", "架构"),
        ("kernel", "内核"),
        ("cpu_cores", "CPU 逻辑核数"),
        ("git_commit", "Git Commit"),
        ("git_dirty", "Git Dirty"),
        ("rustc_version", "rustc"),
        ("cargo_version", "cargo"),
        ("cvc5_version", "cvc5"),
        ("profile", "构建配置"),
        ("warmup_runs", "热身次数"),
        ("min_measured_runs", "最少测量样本数"),
        ("fast_measured_runs", "快速用例样本数"),
        (
            "library_default_solver_timeout_ms",
            "库默认单次求解超时 (ms)",
        ),
        ("eval_api_solver_timeout_ms", "评测 API 实验预算超时 (ms)"),
        ("eval_cli_solver_timeout_ms", "评测 CLI 单次求解超时 (ms)"),
        ("api_solver_timeout_ms", "API 单次求解超时 (ms)"),
        ("cli_default_solver_timeout_ms", "CLI 默认单次求解超时 (ms)"),
        ("timestamp_utc", "UTC 采样时间"),
    ] {
        let val = env
            .get(k)
            .map(|v| {
                v.as_str()
                    .map(str::to_string)
                    .unwrap_or_else(|| v.to_string())
            })
            .unwrap_or_else(|| "unavailable".into());
        let _ = writeln!(md, "| {label} | `{val}` |");
    }
    if let Some(host) = env.get("host_info") {
        let cpu_model = host["cpu_model"].as_str().unwrap_or("unavailable");
        let mem = host["memory_total_mib"]
            .as_u64()
            .map(|m| format!("{m} MiB"))
            .unwrap_or_else(|| "unavailable".into());
        let _ = writeln!(md, "| CPU 型号 | `{cpu_model}` |");
        let _ = writeln!(md, "| 总内存 | `{mem}` |");
    }

    let _ = writeln!(md, "\n## 2. B1：黄金夹具 `01`..`10`（19 行策略）\n");
    let _ = writeln!(
        md,
        "| 夹具 | 策略 | 片段 | analyze 中位/IQR (ms) | 立方体 (z/m/c) | Q | 截断 | 全域无界 | M2 | validate 中位 (ms) | 缺陷数 |\n| --- | --- | --- | ---: | --- | ---: | --- | --- | --- | ---: | ---: |"
    );
    if let Some(rows) = report["b1_golden_fixtures"].as_array() {
        for r in rows {
            let id = r["id"].as_str().unwrap_or("");
            let pol = r["policy"].as_str().unwrap_or("");
            let frag = r["classification"]["fragment"].as_str().unwrap_or("—");
            let am = match (
                r["analyze"]["median_ms"].as_f64(),
                r["analyze"]["iqr_ms"].as_f64(),
            ) {
                (Some(m), Some(iqr)) => format!("{m:.3} / {iqr:.3}"),
                (Some(m), None) => format!("{m:.3}"),
                _ => "—".into(),
            };
            let cubes = if r["analyze"]["status"] == "ok" {
                format!(
                    "{}/{}/{}",
                    r["analyze"]["zero_cubes"],
                    r["analyze"]["may_cubes"],
                    r["analyze"]["cond_cubes"]
                )
            } else {
                "compile-rejected".into()
            };
            let q = r["analyze"]["queries_used_total"]
                .as_u64()
                .map(|v| v.to_string())
                .unwrap_or_else(|| "—".into());
            let trunc = r["analyze"]["truncated"]
                .as_bool()
                .map(|b| b.to_string())
                .unwrap_or_else(|| "—".into());
            let unbounded = r["analyze"]["is_unbounded_global_proof"]
                .as_bool()
                .map(|b| b.to_string())
                .unwrap_or_else(|| "—".into());
            let minimal = r["analyze"]["global_minimality_certified"]
                .as_bool()
                .map(|b| b.to_string())
                .unwrap_or_else(|| "—".into());
            let vm = r["validate"]["median_ms"]
                .as_f64()
                .map(|v| format!("{v:.3}"))
                .unwrap_or_else(|| "—".into());
            let dc = r["validate"]["defect_count"]
                .as_u64()
                .map(|v| v.to_string())
                .unwrap_or_else(|| "—".into());
            let _ = writeln!(
                md,
                "| `{id}` | `{pol}` | `{frag}` | {am} | {cubes} | {q} | {trunc} | {unbounded} | {minimal} | {vm} | {dc} |"
            );
        }
    }

    let _ = writeln!(md, "\n## 3. B1b：扩展基准包 `11`..`18`\n");
    let _ = writeln!(
        md,
        "| 基准包 | 分类片段 / 说明 | 关键指标（中位 ms） |\n| --- | --- | --- |"
    );
    if let Some(rows) = report["b1b_extended_suite_11_to_18"].as_array() {
        for r in rows {
            let id = r["id"].as_str().unwrap_or("");
            let frag = r["fragment"]
                .as_str()
                .or_else(|| r["schedule"].as_str())
                .unwrap_or("—");
            let summary = match id {
                "11_bapa_quorum_four_eyes" => format!(
                    "sat={} ({:.3} ms), unsat={} ({:.3} ms)",
                    r["sat_quorum_25"]["label"].as_str().unwrap_or("?"),
                    r["sat_quorum_25"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["unsat_contra_25"]["label"].as_str().unwrap_or("?"),
                    r["unsat_contra_25"]["median_ms"].as_f64().unwrap_or(0.0),
                ),
                "12_clock_monitor_session_mfa" => format!(
                    "sat_8h={} ({:.3} ms), unsat_8h={} ({:.3} ms)",
                    r["sat_8h"]["label"].as_str().unwrap_or("?"),
                    r["sat_8h"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["unsat_8h"]["label"].as_str().unwrap_or("?"),
                    r["unsat_8h"]["median_ms"].as_f64().unwrap_or(0.0),
                ),
                "13_clock_monitor_klru_cooldown" => format!(
                    "{} ({:.3} ms)",
                    r["check_always_denies"]["label"].as_str().unwrap_or("?"),
                    r["check_always_denies"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                ),
                "14_convex_box_multi_sum_budget" => format!(
                    "J={}, {} ({:.3} ms)",
                    r["slot_schedule"]["full_slots_j"],
                    r["check_always_denies"]["label"].as_str().unwrap_or("?"),
                    r["check_always_denies"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                ),
                "15_pure_rhai_risk_scorer" => format!(
                    "unsat={} ({:.3} ms), sat={} ({:.3} ms, timeouts={})",
                    r["unsat_ge_100"]["label"].as_str().unwrap_or("?"),
                    r["unsat_ge_100"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["sat_ge_80"]["label"].as_str().unwrap_or("?"),
                    r["sat_ge_80"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["sat_ge_80"]["timeout_count"],
                ),
                "16_live_update_threshold_tightening" => format!(
                    "tighten passed={} ({:.3} ms), loosen passed={} ({:.3} ms), disjoint passed={} ({:.3} ms)",
                    r["tighten_new_implies_old"]["passed"],
                    r["tighten_new_implies_old"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                    r["loosen_old_implies_new"]["passed"],
                    r["loosen_old_implies_new"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                    r["disjoint_pre_and_post_switch"]["passed"],
                    r["disjoint_pre_and_post_switch"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                ),
                "17_enterprise_data_perimeter_suite" => format!(
                    "perim {:.3} ms (clean={}), defects {:.3} ms (n={}), sa {:.3} ms (may_q={}, ceil_cond={}, ceil_may={}), ceil_export {:.3} ms",
                    r["perimeter"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["perimeter"]["clean"],
                    r["defects"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["defects"]["defect_count"],
                    r["sa_and_ceiling"]["median_ms"].as_f64().unwrap_or(0.0),
                    r["sa_and_ceiling"]["may_queries_used"],
                    r["sa_and_ceiling"]["cond_ceiling_status"]
                        .as_str()
                        .unwrap_or("?"),
                    r["sa_and_ceiling"]["may_ceiling_status"]
                        .as_str()
                        .unwrap_or("?"),
                    r["ceiling_export"]["median_ms"].as_f64().unwrap_or(0.0),
                ),
                "18_signed_ledger_net_exposure" => format!(
                    "sat={} ({:.3} ms), imp_k4 passed={} inconclusive={} ({:.3} ms)",
                    r["check_always_denies"]["label"].as_str().unwrap_or("?"),
                    r["check_always_denies"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                    r["implies_tight_to_loose_k4"]["passed"],
                    r["implies_tight_to_loose_k4"]["inconclusive"],
                    r["implies_tight_to_loose_k4"]["median_ms"]
                        .as_f64()
                        .unwrap_or(0.0),
                ),
                _ => r.to_string(),
            };
            let _ = writeln!(md, "| `{id}` | `{frag}` | {summary} |");
        }
    }

    let _ = writeln!(md, "\n## 4. B1c：Strict-tick density 专项基准\n");
    let _ = writeln!(
        md,
        "| 用例 | 时钟 | H (s) | K | 路由片段 | 结论 / 全域无界 | 中位/IQR (ms) |\n| --- | --- | ---: | ---: | --- | --- | ---: |"
    );
    if let Some(rows) = report["b1c_strict_tick_density"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| `{}` | `{}` | {} | {} | `{}` | {} ({}) / {} | {:.3} / {:.3} |",
                r["id"].as_str().unwrap_or(""),
                r["clock"].as_str().unwrap_or("?"),
                r["horizon_secs"],
                r["max_history_k"],
                r["query_classification"]["fragment"]
                    .as_str()
                    .unwrap_or("?"),
                r["outcome"]["label"].as_str().unwrap_or("?"),
                r["outcome"]["verdict"].as_str().unwrap_or("?"),
                r["outcome"]["unbounded_global_proof"],
                r["median_ms"].as_f64().unwrap_or(0.0),
                r["iqr_ms"].as_f64().unwrap_or(0.0),
            );
        }
    }

    let _ = writeln!(
        md,
        "\n## 4b. B1d：退化与回退根因专项剖面（Row 09b + Pack 17）\n"
    );
    if let Some(b1d) = report.get("b1d_degradation_root_causes")
        && b1d.is_object()
    {
        if let Some(r09b) = b1d.get("row_09b_profile") {
            let ev = &r09b["transfer_cond_tier1_evidence"];
            let _ = writeln!(
                md,
                "### Row `09b_since_and_value_binder` 分层路由与 $K$ 敏感性\n\n\
                 - 整策略分类：`{}`（`bound_certificate = {}`）；`Transfer` `Sigma_cond` 实际路由：`{}`（全域无界：`{}`，M2：`{}`，查询数：`{}`）；`Transfer` `Sigma_may` 实际路由：`{}`（查询数：`{}`，零查询投影）。\n",
                r09b["whole_policy_classification"]["tier"],
                r09b["whole_policy_classification"]["bound_certificate_kind"]
                    .as_str()
                    .unwrap_or("?"),
                ev["transfer_cond_tier_used"],
                ev["transfer_cond_is_unbounded_global_proof"],
                ev["transfer_cond_global_minimality_certified"],
                ev["transfer_cond_queries_used"],
                ev["transfer_may_tier_used"],
                ev["transfer_may_queries_used"],
            );
            let _ = writeln!(
                md,
                "| K | 整策略分类 | Transfer cond 路由 / 全域无界 | Transfer may Q | 立方体 (z/m/c) | 总查询 | 中位/IQR (ms) | 超时数 |\n| ---: | --- | --- | ---: | --- | ---: | ---: | ---: |"
            );
            if let Some(ks) = r09b["k_sensitivity_sweep"].as_array() {
                for row in ks {
                    let _ = writeln!(
                        md,
                        "| {} | `{}` | `{}` / {} | {} | {}/{}/{} | {} | {:.3} / {:.3} | {} |",
                        row["max_history_k"],
                        row["whole_policy_classification"]["tier"],
                        row["transfer_cond_tier_used"],
                        row["transfer_cond_is_unbounded_global_proof"],
                        row["transfer_may_queries_used"],
                        row["zero_cubes"],
                        row["may_cubes"],
                        row["cond_cubes"],
                        row["queries_used_total"],
                        row["median_ms"].as_f64().unwrap_or(0.0),
                        row["iqr_ms"].as_f64().unwrap_or(0.0),
                        row["timeout_count"],
                    );
                }
            }
        }
        if let Some(p17) = b1d.get("pack_17_defects_profile") {
            let cmp = &p17["per_query_timeout_vs_wall_clock"];
            let _ = writeln!(
                md,
                "\n### Pack 17 缺陷检查超时与结构化未决告警\n\n\
                 - 单次求解超时预算：`{} ms`（库默认 `{} ms`）；整次墙钟中位/IQR：`{:.3} / {:.3} ms`（约 `{}×` 单次查询预算）；超时样本：`{}/{}`；检出缺陷数：`{}`；未决告警数：`{}`。\n",
                cmp["per_query_solver_timeout_ms"],
                cmp["library_default_solver_timeout_ms"],
                p17["median_ms"].as_f64().unwrap_or(0.0),
                p17["iqr_ms"].as_f64().unwrap_or(0.0),
                cmp["wall_clock_to_per_query_timeout_ratio"],
                p17["timeout_count"],
                p17["samples_ms"].as_array().map(Vec::len).unwrap_or(0),
                p17["defect_count"],
                p17["warning_count"],
            );
            let _ = writeln!(
                md,
                "| 检查项 | 策略 / 叶 | 目标环境 | 类别 | 证明作用域 tier / 无界 | 原因 |\n| --- | --- | --- | --- | --- | --- |"
            );
            if let Some(ws) = p17["structured_warnings"].as_array() {
                for w in ws {
                    let _ = writeln!(
                        md,
                        "| `{}` | `{}` / `{}` | `{}` | `{}` | `{}` / {} | {} |",
                        w["check_name"].as_str().unwrap_or("?"),
                        w["policy_id"].as_str().unwrap_or("?"),
                        w["leaf_id"].as_str().unwrap_or("?"),
                        w["env"].as_str().unwrap_or("?"),
                        w["category"].as_str().unwrap_or("?"),
                        w["proof_scope"]["tier_reported"].as_str().unwrap_or("?"),
                        w["proof_scope"]["is_unbounded_global_proof"],
                        w["reason"].as_str().unwrap_or("?"),
                    );
                }
            }
        }
    }

    let _ = writeln!(
        md,
        "\n## 5. Curve 6：大规模多规则复合策略扩展（16–128 规则）\n"
    );
    let _ = writeln!(
        md,
        "| 规则数 | 模式 | 真实 SMT Asserts / Check-Sat / 字节 | 墙钟中位/IQR (ms) | 求解器累计 CPU (ms) | Analyzer / Solver 峰值 RSS (KiB) | 查询数 | 截断比例 | 未决比例 | 全域证明比例 |\n| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    if let Some(rows) = report["b2_scaling_curves"]["curve6_multi_rule_scaling"].as_array() {
        for r in rows {
            let rc = r["rule_count"].as_u64().unwrap_or(0);
            for (key, label) in [
                ("separate_unguided", "独立会话"),
                ("shared_core_guided", "共享+core"),
                ("shared_core_guided_plus_proj", "共享+core+投影"),
            ] {
                let m = &r[key];
                let tel = &m["mode_smt_telemetry"];
                let smt_col = format!(
                    "{} / {} / {}",
                    tel["smt_assert_commands_total"],
                    tel["smt_check_sat_calls_total"],
                    tel["smt_wire_bytes_total"]
                );
                let rss_col = format!(
                    "{} / {}",
                    m["analyzer_peak_rss_kb"]
                        .as_u64()
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "—".into()),
                    m["solver_child_peak_rss_kb"]
                        .as_u64()
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "—".into()),
                );
                let _ = writeln!(
                    md,
                    "| {rc} | {label} | {smt_col} | {:.3} / {:.3} | {} | {rss_col} | {} | {} | {} | {} |",
                    m["median_ms"].as_f64().unwrap_or(0.0),
                    m["iqr_ms"].as_f64().unwrap_or(0.0),
                    m["solver_time_median_ms"]
                        .as_f64()
                        .map(|v| format!("{v:.3}"))
                        .unwrap_or_else(|| "—".into()),
                    m["queries_used_total"],
                    m["truncation_ratio"],
                    m["undecided_env_ratio"],
                    m["unbounded_global_proof_ratio"],
                );
            }
        }
    }

    let _ = writeln!(
        md,
        "\n## 5b. Curve 7：真实多动作结构多规则时序扩展（8–64 规则，默认 vs 扩展预算）\n"
    );
    let _ = writeln!(
        md,
        "| 模板 | 规则数 | 预算档位 (dims/Q) | 含时序环境完成 / 总数 | 含时序全域无界 | 含时序 M2 | 未决率 | 立方体 (总/时序) | 总查询 | 墙钟中位/IQR (ms) | 超时数 | Analyzer / Solver 峰值 RSS (KiB) |\n| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"
    );
    if let Some(rows) =
        report["b2_scaling_curves"]["curve7_realistic_multi_rule_temporal_scaling"].as_array()
    {
        for r in rows {
            let tpl = r["template"].as_str().unwrap_or("?");
            let rc = r["rule_count"].as_u64().unwrap_or(0);
            for (key, label) in [
                ("budget_default", "default (6/128)"),
                ("budget_expanded", "expanded (12/512)"),
            ] {
                let m = &r[key];
                let rss_col = format!(
                    "{} / {}",
                    m["analyzer_peak_rss_kb"]
                        .as_u64()
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "—".into()),
                    m["solver_child_peak_rss_kb"]
                        .as_u64()
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "—".into()),
                );
                let _ = writeln!(
                    md,
                    "| `{tpl}` | {rc} | {label} | {}/{} ({}) | {}/{} ({}) | {}/{} ({}) | {} | {} / {} | {} | {:.3} / {:.3} | {} | {rss_col} |",
                    m["temporal_env_completed_count"],
                    m["temporal_env_count"],
                    m["temporal_env_completion_rate"],
                    m["temporal_env_unbounded_global_count"],
                    m["temporal_env_count"],
                    m["temporal_env_unbounded_global_rate"],
                    m["temporal_env_m2_certified_count"],
                    m["temporal_env_count"],
                    m["temporal_env_m2_certified_rate"],
                    m["inconclusive_rate"],
                    m["total_summary_cubes"],
                    m["temporal_summary_cubes"],
                    m["total_queries"],
                    m["median_ms"].as_f64().unwrap_or(0.0),
                    m["iqr_ms"].as_f64().unwrap_or(0.0),
                    m["timeout_count"],
                );
            }
        }
    }

    let _ = writeln!(md, "\n## 6. B3：A1–A9 九维消融摘要\n");
    let ab = &report["b3_ablations"];

    let _ = writeln!(md, "### A4：`ConvexBox` vs `IntegerCone`\n");
    let _ = writeln!(
        md,
        "| 用例 | $J_{{\\mathrm{{cone}}}}$ | Cone 中位 (ms) | $J_{{\\mathrm{{box}}}}$ | Box 中位 (ms) | 槽位压缩比 |\n| --- | ---: | ---: | ---: | ---: | ---: |"
    );
    if let Some(rows) = ab["a4_convex_box_vs_integer_cone"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| `{}` | {} | {:.3} | {} | {:.3} | {}× |",
                r["case"].as_str().unwrap_or(""),
                r["integer_cone_false"]["full_slots_j"],
                r["integer_cone_false"]["median_ms"].as_f64().unwrap_or(0.0),
                r["convex_box_true"]["full_slots_j"],
                r["convex_box_true"]["median_ms"].as_f64().unwrap_or(0.0),
                r["slot_compression_ratio"],
            );
        }
    }

    let _ = writeln!(
        md,
        "\n### A5：`SmallTraceMem0` 完备界上限扫描（查询级 `ProofScope`）\n"
    );
    let _ = writeln!(
        md,
        "| 用例 | cap | 查询级路由片段 | 实际 `tier_used` | 全域无界 | 结论 | 中位/IQR (ms) |\n| --- | ---: | --- | --- | --- | --- | ---: |"
    );
    if let Some(rows) = ab["a5_mem0_complete_k_cap"].as_array() {
        for case_row in rows {
            let cname = case_row["case"].as_str().unwrap_or("");
            if let Some(caps) = case_row["caps"].as_array() {
                for c in caps {
                    let _ = writeln!(
                        md,
                        "| `{cname}` | {} | `{}` | `{}` | {} | {} ({}) | {:.3} / {:.3} |",
                        c["mem0_complete_k_cap"],
                        c["query_classification"]["fragment"]
                            .as_str()
                            .unwrap_or("?"),
                        c["query_proof_scope"]["tier_used"],
                        c["query_proof_scope"]["unbounded_global_proof"],
                        c["outcome"]["label"].as_str().unwrap_or("?"),
                        c["outcome"]["verdict"].as_str().unwrap_or("?"),
                        c["median_ms"].as_f64().unwrap_or(0.0),
                        c["iqr_ms"].as_f64().unwrap_or(0.0),
                    );
                }
            }
        }
    }

    let _ = writeln!(md, "\n### A6：`ClockMonitor` 窗口尺度扫描\n");
    let _ = writeln!(
        md,
        "| W (s) | Accel ON (ms / status / zones) | Accel OFF (ms / status / zones) | E2E MFA UNSAT (ms / label) |\n| ---: | --- | --- | --- |"
    );
    if let Some(rows) = ab["a6_clock_monitor_window_scale"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| {} | {:.3} / {} / {} | {:.3} / {} / {} | {:.3} / {} |",
                r["window_secs"],
                r["monitor_accel_on"]["median_ms"].as_f64().unwrap_or(0.0),
                r["monitor_accel_on"]["status"].as_str().unwrap_or("?"),
                r["monitor_accel_on"]["explored_zones"],
                r["monitor_accel_off"]["median_ms"].as_f64().unwrap_or(0.0),
                r["monitor_accel_off"]["status"].as_str().unwrap_or("?"),
                r["monitor_accel_off"]["explored_zones"],
                r["e2e_12_mfa_unsat"]["median_ms"].as_f64().unwrap_or(0.0),
                r["e2e_12_mfa_unsat"]["label"].as_str().unwrap_or("?"),
            );
        }
    }

    let _ = writeln!(
        md,
        "\n### A7：零查询投影 $\\Sigma_{{\\mathrm{{cond}}}} \\implies \\Sigma_{{\\mathrm{{may}}}}$\n"
    );
    let _ = writeln!(
        md,
        "| 用例 | 投影 May 查询 | 直接 May 查询 | 投影/回退/纯静态复用 | 立方体集合等价 | All(含投影) ms | 直接 May ms |\n| --- | ---: | ---: | --- | --- | ---: | ---: |"
    );
    if let Some(rows) = ab["a7_zero_query_may_projection"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| `{}` | {} | {} | {} / {} / {} | {} | {:.3} | {:.3} |",
                r["case"].as_str().unwrap_or(""),
                r["comparison"]["projected_may_queries"],
                r["comparison"]["direct_may_queries"],
                r["comparison"]["projection_succeeded_envs"],
                r["comparison"]["projection_fallback_envs"],
                r["comparison"]["pure_static_reused_envs"],
                r["comparison"]["cube_sets_equal"],
                r["all_tiers_zero_query_proj_stats"]["median_ms"]
                    .as_f64()
                    .unwrap_or(0.0),
                r["direct_sigma_may_stats"]["median_ms"]
                    .as_f64()
                    .unwrap_or(0.0),
            );
        }
    }

    let _ = writeln!(md, "\n### A9：`BapaDistinct` 去数阈值扫描\n");
    let _ = writeln!(
        md,
        "| N | BAPA SAT (ms / label) | BAPA UNSAT (ms / label / unbounded) | BAPA OFF UNSAT (ms / label / unbounded) |\n| ---: | --- | --- | --- |"
    );
    if let Some(rows) = ab["a9_bapa_distinct_threshold_sweep"].as_array() {
        for r in rows {
            let _ = writeln!(
                md,
                "| {} | {:.3} / {} | {:.3} / {} / {} | {:.3} / {} / {} |",
                r["threshold_n"],
                r["bapa_enabled_sat"]["median_ms"].as_f64().unwrap_or(0.0),
                r["bapa_enabled_sat"]["label"].as_str().unwrap_or("?"),
                r["bapa_enabled_unsat"]["median_ms"].as_f64().unwrap_or(0.0),
                r["bapa_enabled_unsat"]["label"].as_str().unwrap_or("?"),
                r["bapa_enabled_unsat"]["unbounded_global_proof"],
                r["bapa_disabled_unsat"]["median_ms"]
                    .as_f64()
                    .unwrap_or(0.0),
                r["bapa_disabled_unsat"]["label"].as_str().unwrap_or("?"),
                r["bapa_disabled_unsat"]["unbounded_global_proof"],
            );
        }
    }

    let _ = writeln!(
        md,
        "\n> 完整 `A1`–`A9`、`B1c`、`B1d` 与 `Curve 1–7` 原始样本数组与逐环境证明状态见 `docs/benchmarks/benchmarks.json`。"
    );
    md
}

fn check_formal_min_runs_gate(min_runs: usize) -> std::result::Result<(), String> {
    if min_runs < DEFAULT_MIN_MEASURED_RUNS {
        return Err(format!(
            "正式基准导出入口禁止 BENCH_MIN_RUNS < {DEFAULT_MIN_MEASURED_RUNS}（当前 {min_runs}）；快速验证请运行 smoke 单测"
        ));
    }
    Ok(())
}

fn check_clean_workspace_gate(
    git_dirty: bool,
    allow_dirty: bool,
) -> std::result::Result<(), String> {
    if git_dirty && !allow_dirty {
        return Err(
            "正式基准导出拒绝 dirty 工作区（git_dirty=true）；请先冻结干净提交，或在开发期显式设置 BENCH_ALLOW_DIRTY=1"
                .into(),
        );
    }
    Ok(())
}

fn validate_samples_tree_checked(
    v: &Value,
    min_runs: usize,
    path: &str,
) -> std::result::Result<(), String> {
    match v {
        Value::Object(map) => {
            if map.get("status").and_then(Value::as_str) == Some("error") {
                return Err(format!(
                    "基准报告节点 {path} 出现意外错误对象（严禁静默导出）: {v}"
                ));
            }
            if let Some(samples) = map.get("samples_ms").and_then(Value::as_array) {
                if samples.len() < min_runs {
                    return Err(format!(
                        "基准项 {path} 样本数 {} 低于下限 {min_runs}",
                        samples.len()
                    ));
                }
                for required in [
                    "median_ms",
                    "iqr_ms",
                    "min_ms",
                    "max_ms",
                    "timeout_count",
                    "unknown_count",
                    "error_count",
                    "ok_count",
                    "invocation",
                    "solver_timeout_ms",
                ] {
                    if !map.contains_key(required) {
                        return Err(format!("基准项 {path} 缺失必填字段 `{required}`"));
                    }
                }
                let tc = map["timeout_count"]
                    .as_u64()
                    .ok_or_else(|| format!("基准项 {path} timeout_count 非 u64"))?;
                let uc = map["unknown_count"]
                    .as_u64()
                    .ok_or_else(|| format!("基准项 {path} unknown_count 非 u64"))?;
                let ec = map["error_count"]
                    .as_u64()
                    .ok_or_else(|| format!("基准项 {path} error_count 非 u64"))?;
                let oc = map["ok_count"]
                    .as_u64()
                    .ok_or_else(|| format!("基准项 {path} ok_count 非 u64"))?;
                if (tc + uc + ec + oc) as usize != samples.len() {
                    return Err(format!(
                        "基准项 {path} 状态计数总和 ({tc}+{uc}+{ec}+{oc}) 须等于 samples_ms.len() ({})",
                        samples.len()
                    ));
                }
            }
            for (k, val) in map {
                let child = format!("{path}.{k}");
                validate_samples_tree_checked(val, min_runs, &child)?;
            }
        }
        Value::Array(items) => {
            for (idx, item) in items.iter().enumerate() {
                let child = format!("{path}[{idx}]");
                validate_samples_tree_checked(item, min_runs, &child)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn validate_samples_tree(v: &Value, min_runs: usize, path: &str) {
    validate_samples_tree_checked(v, min_runs, path).unwrap_or_else(|e| panic!("{e}"));
}

fn validate_full_report_schema_checked(
    report: &Value,
    min_runs: usize,
) -> std::result::Result<(), String> {
    check_formal_min_runs_gate(min_runs)?;
    for key in [
        "git_commit",
        "git_dirty",
        "timestamp_utc",
        "rustc_version",
        "cvc5_version",
        "host_info",
        "environment",
    ] {
        if !report.get(key).is_some_and(|v| !v.is_null()) {
            return Err(format!("正式报告缺失顶级必填字段 `{key}`"));
        }
    }

    let env_obj = &report["environment"];
    if env_obj["library_default_solver_timeout_ms"].as_u64()
        != Some(AnalysisConfig::default().solver_timeout_ms)
        || env_obj["eval_api_solver_timeout_ms"].as_u64() != Some(BENCH_SOLVER_TIMEOUT_MS)
        || env_obj["eval_cli_solver_timeout_ms"].as_u64()
            != Some(AnalysisConfig::default().solver_timeout_ms)
    {
        return Err(
            "正式报告 environment 缺失或错配 library_default/eval_api/eval_cli 超时口径字段".into(),
        );
    }

    let b1 = report["b1_golden_fixtures"]
        .as_array()
        .ok_or_else(|| "缺失 b1_golden_fixtures 数组".to_string())?;
    if b1.len() != 19 {
        return Err(format!("B1 必须包含全部 19 行策略，实际 {}", b1.len()));
    }
    for row in b1 {
        let id = row["id"]
            .as_str()
            .ok_or_else(|| "B1 某行缺失 id".to_string())?;
        if id.contains("invalid_negative_window") {
            if row["analyze"]["status"] != "compile-rejected"
                || row["validate"]["status"] != "compile-rejected"
            {
                return Err(format!("B1 {id} 预期 compile-rejected"));
            }
        } else {
            if row["analyze"]["status"] != "ok" {
                return Err(format!("B1 {id} analyze 须为 ok"));
            }
            if !row["analyze"]["env_summaries"]
                .as_array()
                .is_some_and(|a| !a.is_empty())
            {
                return Err(format!("B1 {id} 缺失 env_summaries"));
            }
            if !row["analyze"]["per_sample_status"]
                .as_array()
                .is_some_and(|a| a.len() >= min_runs)
            {
                return Err(format!("B1 {id} 缺失 per_sample_status"));
            }
        }
    }

    let b1b = report["b1b_extended_suite_11_to_18"]
        .as_array()
        .ok_or_else(|| "缺失 b1b_extended_suite_11_to_18 数组".to_string())?;
    let expected_b1b = [
        "11_bapa_quorum_four_eyes",
        "12_clock_monitor_session_mfa",
        "13_clock_monitor_klru_cooldown",
        "14_convex_box_multi_sum_budget",
        "15_pure_rhai_risk_scorer",
        "16_live_update_threshold_tightening",
        "17_enterprise_data_perimeter_suite",
        "18_signed_ledger_net_exposure",
    ];
    if b1b.len() != expected_b1b.len() {
        return Err(format!("B1b 必须含全部 8 组基准包，实际 {}", b1b.len()));
    }
    for expected_id in expected_b1b {
        let found = b1b
            .iter()
            .find(|r| r["id"] == expected_id)
            .ok_or_else(|| format!("B1b 缺失基准包 `{expected_id}`"))?;
        if expected_id == "17_enterprise_data_perimeter_suite" {
            for sub in ["perimeter", "defects", "sa_and_ceiling", "ceiling_export"] {
                if found.get(sub).and_then(|v| v.get("samples_ms")).is_none() {
                    return Err(format!("Pack 17 缺失计时段 `{sub}`"));
                }
            }
        }
    }

    let b1c = report["b1c_strict_tick_density"]
        .as_array()
        .ok_or_else(|| "缺失 b1c_strict_tick_density 数组".to_string())?;
    if b1c.len() != 7 {
        return Err(format!(
            "B1c Strict-tick density 必须含全部 7 组对照，实际 {}",
            b1c.len()
        ));
    }

    let b1d = &report["b1d_degradation_root_causes"];
    if !b1d.is_object() {
        return Err("缺失 b1d_degradation_root_causes 对象".into());
    }
    let r09b = &b1d["row_09b_profile"];
    if !r09b["whole_policy_classification"]["notes"]
        .as_array()
        .is_some_and(|n| !n.is_empty())
    {
        return Err("B1d Row 09b 缺失 whole_policy_classification.notes".into());
    }
    if r09b["transfer_cond_tier1_evidence"]["transfer_cond_is_unbounded_global_proof"]
        != Value::Bool(true)
    {
        return Err("B1d Row 09b 缺失 Transfer cond 全域无界证明证据".into());
    }
    if r09b["k_sensitivity_sweep"].as_array().map(Vec::len) != Some(3) {
        return Err("B1d Row 09b k_sensitivity_sweep 须覆盖 K ∈ {4, 8, 16}".into());
    }
    let p17 = &b1d["pack_17_defects_profile"];
    if !p17["structured_warnings"]
        .as_array()
        .is_some_and(|w| w.len() >= 2)
    {
        return Err("B1d Pack 17 须包含至少 2 条结构化未决告警".into());
    }

    let curves = &report["b2_scaling_curves"];
    for (curve_key, expected_len) in [
        ("curve1_tier1_multi_window", 5usize),
        ("curve2_tier2_count_threshold", 5),
        ("curve3_tier2_sum_rules", 5),
        ("curve4_tier3_horizon_k", 4),
        ("curve5_max_queries_budget", 5),
        ("curve6_multi_rule_scaling", 4),
        ("curve7_realistic_multi_rule_temporal_scaling", 12),
    ] {
        let arr = curves[curve_key]
            .as_array()
            .ok_or_else(|| format!("缺失扩展曲线 `{curve_key}`"))?;
        if arr.len() != expected_len {
            return Err(format!(
                "扩展曲线 `{curve_key}` 行数不符预期: {} != {expected_len}",
                arr.len()
            ));
        }
    }
    let curve6 = curves["curve6_multi_rule_scaling"]
        .as_array()
        .ok_or_else(|| "缺失 curve6 数组".to_string())?;
    let expected_rules = [16u64, 32, 64, 128];
    for (row, &exp_r) in curve6.iter().zip(expected_rules.iter()) {
        if row["rule_count"].as_u64() != Some(exp_r) {
            return Err(format!("Curve 6 缺失规则规模 {exp_r}"));
        }
        if !row["static_base_smt_scale"]["smt_assert_commands_total"].is_u64() {
            return Err(format!("Curve 6 R={exp_r} 缺失 static_base_smt_scale"));
        }
        for mode in [
            "separate_unguided",
            "shared_core_guided",
            "shared_core_guided_plus_proj",
        ] {
            let m = &row[mode];
            if m.get("peak_combined_rss_kib").is_some() {
                return Err(format!(
                    "Curve 6 R={exp_r} {mode} 不得包含虚假相加的 peak_combined_rss_kib"
                ));
            }
            if !m["analyzer_peak_rss_kb"].is_u64() || !m["solver_child_peak_rss_kb"].is_u64() {
                return Err(format!("Curve 6 R={exp_r} {mode} 缺失独立峰值 RSS 字段"));
            }
            if m["rss_isolation"] != "isolated-subprocess-per-rule-mode" {
                return Err(format!("Curve 6 R={exp_r} {mode} 缺失隔离标记"));
            }
            if !m["mode_smt_telemetry"]["smt_check_sat_calls_total"].is_u64()
                || !m["mode_smt_telemetry"]["smt_assert_commands_total"].is_u64()
            {
                return Err(format!("Curve 6 R={exp_r} {mode} 缺失按模式 SMT 线缆遥测"));
            }
            if !m["ratio_denominators"]["truncation_denominator_envs"].is_u64() {
                return Err(format!("Curve 6 R={exp_r} {mode} 缺失 ratio_denominators"));
            }
            let samples_len = m["samples_ms"]
                .as_array()
                .ok_or_else(|| format!("Curve 6 R={exp_r} {mode} 缺失 samples_ms"))?
                .len();
            let pss_len = m["per_sample_status"]
                .as_array()
                .ok_or_else(|| format!("Curve 6 R={exp_r} {mode} 缺失 per_sample_status"))?
                .len();
            if pss_len != samples_len {
                return Err(format!(
                    "Curve 6 R={exp_r} {mode} per_sample_status 长度 ({pss_len}) != samples_ms ({samples_len})"
                ));
            }
        }
    }

    let curve7 = curves["curve7_realistic_multi_rule_temporal_scaling"]
        .as_array()
        .ok_or_else(|| "缺失 curve7_realistic_multi_rule_temporal_scaling 数组".to_string())?;
    if curve7.len() != 12 {
        return Err(format!(
            "Curve 7 须覆盖 3 模板 × 4 规则规模共 12 行，实际 {}",
            curve7.len()
        ));
    }
    for row in curve7 {
        let tpl = row["template"]
            .as_str()
            .ok_or_else(|| "Curve 7 某行缺失 template".to_string())?;
        let rc = row["rule_count"]
            .as_u64()
            .ok_or_else(|| format!("Curve 7 {tpl} 缺失 rule_count"))?;
        if !matches!(rc, 8 | 16 | 32 | 64) {
            return Err(format!("Curve 7 {tpl} 规则数 {rc} 非预期"));
        }
        for bkey in ["budget_default", "budget_expanded"] {
            let m = &row[bkey];
            if m.get("peak_combined_rss_kib").is_some() {
                return Err(format!(
                    "Curve 7 {tpl} R={rc} {bkey} 不得包含虚假相加的 peak_combined_rss_kib"
                ));
            }
            if !m["analyzer_peak_rss_kb"].is_u64()
                || !m["solver_child_peak_rss_kb"].is_u64()
                || !m["temporal_env_count"].is_u64()
                || !m["temporal_env_completed_count"].is_u64()
                || !m["temporal_env_unbounded_global_count"].is_u64()
                || !m["temporal_env_m2_certified_count"].is_u64()
                || !m["proof_scope_distribution"].is_object()
                || !m["inconclusive_rate"].is_f64()
                || !m["total_summary_cubes"].is_u64()
                || !m["temporal_summary_cubes"].is_u64()
                || !m["total_queries"].is_u64()
            {
                return Err(format!(
                    "Curve 7 {tpl} R={rc} {bkey} 缺失必填时序细分指标或隔离 RSS 字段"
                ));
            }
            if m["rss_isolation"] != "isolated-subprocess-per-template-rule-budget" {
                return Err(format!("Curve 7 {tpl} R={rc} {bkey} 缺失隔离 RSS 标记"));
            }
        }
    }

    let abl = &report["b3_ablations"];
    for (ab_key, expected_len) in [
        ("a1_bmc_vs_full_stack", 3usize),
        ("a2_session_and_core_guided_sa", 2),
        ("a3_lazy_slot_widening", 3),
        ("a4_convex_box_vs_integer_cone", 3),
        ("a5_mem0_complete_k_cap", 4),
        ("a6_clock_monitor_window_scale", 5),
        ("a7_zero_query_may_projection", 3),
        ("a8_pure_rhai_vs_cegar_vs_euf", 3),
        ("a9_bapa_distinct_threshold_sweep", 6),
    ] {
        let arr = abl[ab_key]
            .as_array()
            .ok_or_else(|| format!("缺失消融模块 `{ab_key}`"))?;
        if arr.len() != expected_len {
            return Err(format!(
                "消融模块 `{ab_key}` 行数不符预期: {} != {expected_len}",
                arr.len()
            ));
        }
    }
    for row in abl["a1_bmc_vs_full_stack"].as_array().unwrap() {
        if !row["full_query_classification"].is_object() {
            return Err("A1 缺失 full_query_classification".into());
        }
        for bmc in row["forced_tier3_bmc"]
            .as_array()
            .ok_or_else(|| "A1 缺失 forced_tier3_bmc".to_string())?
        {
            if !bmc["forced_query_classification"].is_object() {
                return Err("A1 缺失 forced_query_classification".into());
            }
        }
    }
    for row in abl["a7_zero_query_may_projection"].as_array().unwrap() {
        let cmp = &row["comparison"];
        for k in [
            "projection_succeeded_envs",
            "projection_fallback_envs",
            "pure_static_reused_envs",
            "env_projection_status",
        ] {
            if cmp.get(k).is_none() {
                return Err(format!("A7 comparison 缺失 `{k}`"));
            }
        }
    }

    validate_samples_tree_checked(report, min_runs, "report")
}

/// 正式导出前全量结构与完整性门禁：校验必含顶级元数据、全部基准条目清单、字段完备性、
/// 样本数下限（>= 5）以及零意外 error 对象。
fn validate_full_report_schema(report: &Value, min_runs: usize) {
    validate_full_report_schema_checked(report, min_runs).unwrap_or_else(|e| panic!("{e}"));
}

fn cleanup_scratch_prefix(prefix: &str) {
    if let Ok(entries) = fs::read_dir(scratch_dir()) {
        for entry in entries.flatten() {
            if entry.file_name().to_string_lossy().starts_with(prefix) {
                let _ = fs::remove_dir_all(entry.path());
            }
        }
    }
}

/// 默认冒烟单测：校验 manifest 完整性、环境元数据、无退化采样统计、全部曲线（Curve 1–6）、
/// 新增 Strict-tick density、A5 与 11..18 内联基准可编译且分类准确（零求解器调用）。
#[tokio::test]
async fn smoke_benchmark_construction_compiles_and_manifest_complete() {
    let manifest = load_manifest();
    assert_eq!(manifest.len(), 17, "manifest 必须含 17 组黄金夹具");
    for entry in &manifest {
        assert!(
            entry.dir.join("actions.cedarschema").is_file(),
            "{}",
            entry.id
        );
        assert!(entry.dir.join("events.dwschema").is_file(), "{}", entry.id);
        for p in &entry.policies {
            assert!(entry.dir.join(p).is_file(), "{}/{}", entry.id, p);
        }
    }

    // 校验元数据必填字段与类型。
    let env = capture_environment();
    assert!(env["git_commit"].as_str().is_some_and(|s| !s.is_empty()));
    assert!(env["git_dirty"].is_boolean());
    assert!(env["timestamp_utc"].as_str().is_some_and(|s| !s.is_empty()));
    assert!(env["rustc_version"].as_str().is_some_and(|s| !s.is_empty()));
    assert!(env["cvc5_version"].as_str().is_some_and(|s| !s.is_empty()));
    assert!(env["host_info"].is_object());
    assert_eq!(
        env["library_default_solver_timeout_ms"],
        AnalysisConfig::default().solver_timeout_ms
    );
    assert_eq!(env["eval_api_solver_timeout_ms"], BENCH_SOLVER_TIMEOUT_MS);
    assert_eq!(
        env["eval_cli_solver_timeout_ms"],
        AnalysisConfig::default().solver_timeout_ms
    );
    assert_eq!(env["api_solver_timeout_ms"], BENCH_SOLVER_TIMEOUT_MS);
    assert_eq!(
        env["cli_default_solver_timeout_ms"],
        AnalysisConfig::default().solver_timeout_ms
    );

    // 校验 BenchStats 统计指标（median / iqr / min / max / timeout / unknown / error / ok）。
    let sample_stats = BenchStats::from_samples_with_counts(
        vec![10.0, 20.0, 30.0, 40.0, 50.0],
        SampleOutcomeCounts {
            timeout_count: 1,
            unknown_count: 1,
            error_count: 0,
            ok_count: 3,
        },
    );
    assert_eq!(sample_stats.median_ms, 30.0);
    assert_eq!(sample_stats.iqr_ms, 20.0);
    assert_eq!(sample_stats.min_ms, 10.0);
    assert_eq!(sample_stats.max_ms, 50.0);
    assert_eq!(sample_stats.counts.timeout_count, 1);
    assert_eq!(sample_stats.counts.unknown_count, 1);
    assert_eq!(sample_stats.counts.ok_count, 3);

    // 校验 SampleOutcomeClassifier 精确区分超时、非超时保守 Unknown、SA trace timeout_handoff_bfs 与缺陷告警。
    let timeout_outcome = CheckOutcome::Unknown {
        reason: "cvc5 returned unknown (:reason-unknown = timeout, possible --tlimit-per timeout)"
            .into(),
    };
    let tc = timeout_outcome.classify_sample();
    assert!(tc.timed_out && !tc.non_timeout_unknown && !tc.errored);

    let conservative_unknown = CheckOutcome::Unknown {
        reason: "conservative fallback (cvc5 theory inconclusive :reason-unknown = incomplete)"
            .into(),
    };
    let uc = conservative_unknown.classify_sample();
    assert!(!uc.timed_out && uc.non_timeout_unknown && !uc.errored);

    let synthetic_trace: SaTraceReport = serde_json::from_value(json!({
        "envs": [{
            "env": { "principal": "App::Agent", "action": "App::Action::\"Export\"", "resource": "App::Resource" },
            "sigma_kind": "cond",
            "dimensions": [],
            "total_state_space": 1,
            "steps": [{
                "step": 0,
                "kind": "core_guided",
                "state": {},
                "outcome": "timeout_handoff_bfs"
            }],
            "cubes": [],
            "queries_used": 1,
            "truncated": false
        }]
    }))
    .expect("构造合成 SaTraceReport 成功");
    let trc = (Vec::<AccessSummaryResult>::new(), synthetic_trace).classify_sample();
    assert!(
        trc.timed_out,
        "SA timeout_handoff_bfs 须精确计入 timeout_count"
    );

    let defect_timeout = (
        Vec::<DefectFinding>::new(),
        vec![
            "cvc5 returned unknown (:reason-unknown = timeout, possible --tlimit-per timeout)"
                .to_string(),
        ],
    )
        .classify_sample();
    assert!(defect_timeout.timed_out && !defect_timeout.non_timeout_unknown);
    let defect_unknown = (
        Vec::<DefectFinding>::new(),
        vec!["Inconclusive defect check on env: UninterpretedCongruence".to_string()],
    )
        .classify_sample();
    assert!(!defect_unknown.timed_out && defect_unknown.non_timeout_unknown);

    // 校验 BENCHMARKS_OUT / BENCHMARKS_MD_OUT 路径解析与默认值回落。
    let fake_root = Path::new("/tmp/grimsel_path_test_root");
    let (def_json, def_md) = resolve_export_paths_with(None, None, fake_root);
    assert_eq!(def_json, fake_root.join("docs/benchmarks/benchmarks.json"));
    assert_eq!(def_md, fake_root.join("docs/benchmarks/benchmarks.md"));
    let (ov_json, ov_md) = resolve_export_paths_with(
        Some(OsStr::new("/tmp/custom_out.json")),
        Some(OsStr::new("/tmp/custom_out.md")),
        fake_root,
    );
    assert_eq!(ov_json, PathBuf::from("/tmp/custom_out.json"));
    assert_eq!(ov_md, PathBuf::from("/tmp/custom_out.md"));

    // 校验正式入口最小样本门禁、git_dirty 门禁与结构校验器。
    assert!(check_formal_min_runs_gate(1).is_err());
    assert!(check_formal_min_runs_gate(4).is_err());
    assert!(check_formal_min_runs_gate(5).is_ok());
    assert!(check_clean_workspace_gate(true, false).is_err());
    assert!(check_clean_workspace_gate(true, true).is_ok());
    assert!(check_clean_workspace_gate(false, false).is_ok());

    let err_payload = json!({ "status": "error", "error": "boom" });
    assert!(
        validate_samples_tree_checked(&err_payload, 5, "err_test").is_err(),
        "validate_samples_tree_checked 必须拒绝意外 status=error 对象"
    );
    let short_payload = json!({
        "samples_ms": [1.0],
        "median_ms": 1.0,
        "iqr_ms": 0.0,
        "min_ms": 1.0,
        "max_ms": 1.0,
        "timeout_count": 0,
        "unknown_count": 0,
        "error_count": 0,
        "ok_count": 1,
        "invocation": "api",
        "solver_timeout_ms": 12000,
    });
    assert!(
        validate_samples_tree_checked(&short_payload, 5, "short_test").is_err(),
        "validate_samples_tree_checked 必须拒绝少于 5 个样本的正式条目"
    );
    assert!(
        validate_full_report_schema_checked(&json!({ "git_commit": "abc" }), 5).is_err(),
        "validate_full_report_schema_checked 必须拒绝缺失必含条目的不完整报告"
    );

    let (stats, value) = bench(|| async { 7u32 }).await;
    assert_eq!(value, 7);
    assert!(stats.samples_ms.len() >= min_measured_runs());
    assert!(stats.median_ms >= 0.0 && stats.iqr_ms >= 0.0 && stats.min_ms <= stats.max_ms);
    assert_eq!(stats.counts.timeout_count, 0);
    assert_eq!(stats.counts.ok_count, stats.samples_ms.len());

    let cfg = bench_config();
    let actions: Vec<(String, bool)> = vec![("Call".into(), true), ("Ping".into(), false)];
    let dir = write_synth_case(
        "smoke_curve1",
        &actions,
        &[("policies.dw", curve1_policy(2))],
    );
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve1 冒烟策略编译成功");

    let actions: Vec<(String, bool)> = vec![("Ping".into(), false), ("Archive".into(), false)];
    let dir = write_synth_case(
        "smoke_curve2",
        &actions,
        &[("policies.dw", curve2_policy(3))],
    );
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve2 冒烟策略编译成功");

    let actions: Vec<(String, bool)> = vec![("Transfer".into(), true), ("Pay0".into(), true)];
    let dir = write_synth_case(
        "smoke_curve3",
        &actions,
        &[("policies.dw", curve3_policy(1))],
    );
    compile_bundle(&dir, &dir.join("policies.dw"), None, &cfg).expect("curve3 冒烟策略编译成功");

    let schema_dir = fixtures_dir().join("09_full_operator_matrix/09b_since_and_value_binder");
    let dir = scratch_dir().join("smoke_curve4");
    fs::create_dir_all(&dir).expect("创建 smoke_curve4 目录");
    let policy = dir.join("policies.dw");
    fs::write(&policy, curve4_policy()).expect("写 curve4 冒烟策略");
    compile_bundle(&schema_dir, &policy, None, &cfg).expect("curve4 冒烟策略编译成功");

    // 校验 Curve 6 (16 / 32 / 64 / 128 规则) 全部可编译且规则数与片段准确（零 cvc5 调用）。
    for r in [16usize, 32, 64, 128] {
        let b = compile_inline(
            CURVE6_SCHEMA,
            ENTERPRISE_EVENTS,
            &curve6_composite_policy(r),
            None,
            &cfg,
        )
        .expect("Curve 6 复合策略编译成功");
        assert_eq!(b.lowered().as_cedar().policies().count(), r);
        let c = classify_bundle(&b, &cfg).expect("Curve 6 classify");
        assert_eq!(
            c.fragment,
            Some(DecidableFragment::FlatMultiplicity),
            "Curve 6 R={r} 须命中 FlatMultiplicity: {c:?}"
        );
    }

    // 校验 Strict-tick density 全部对照规格可编译且静态路由命中预期（零 cvc5 调用）。
    for spec in strict_tick_density_specs() {
        let scfg = AnalysisConfig {
            clock: spec.clock,
            max_history_k: spec.max_history_k,
            ..bench_config()
        };
        let b = compile_inline(
            STRICT_TICK_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            &spec.policy,
            None,
            &scfg,
        )
        .expect("Strict-tick density 编译成功");
        let qcert = query_level_classify_always_denies(&b, &scfg, "Transfer");
        let hit = matches!(
            qcert.fragment,
            Some(DecidableFragment::HorizonDensityBounded { .. })
        );
        assert_eq!(
            hit, spec.expect_horizon_density_hit,
            "Strict-tick 静态路由不符: {}, cert={qcert:?}",
            spec.id
        );
    }

    // 校验 A5 全部用例可编译且查询级分类按 cap 准确切换（零 cvc5 调用）。
    for spec in a5_mem0_case_specs() {
        for cap in [0usize, 2, 12, 64] {
            let mut mcfg = bench_config();
            mcfg.clock = spec.clock;
            mcfg.engine_mode = spec.engine_mode;
            mcfg.tier2.mem0_complete_k_cap = cap;
            mcfg.tier2.enable_clock_monitor = spec.enable_clock_monitor;
            let b = compile_inline(A5_MEM0_SCHEMA, spec.events, spec.policy, None, &mcfg)
                .expect("A5 编译成功");
            let qcert = query_level_classify_always_denies(&b, &mcfg, "Transfer");
            if spec.name == "mem0_chain_k4_unsat_isolated" {
                if cap < 4 {
                    assert_eq!(qcert.tier, TierLevel::Tier3BoundedK(mcfg.max_history_k));
                } else {
                    assert!(matches!(
                        qcert.fragment,
                        Some(DecidableFragment::SmallTraceMem0 { complete_k: 4, .. })
                    ));
                }
            }
        }
    }

    // 校验新增内联基准 11..18 全部可编译且静态分类命中预期片段（零 cvc5 调用）。
    let b11 = compile_inline(
        B11_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &b11_quorum_sat_policy(25),
        None,
        &cfg,
    )
    .expect("11_bapa_quorum_four_eyes 编译成功");
    let b11_u = compile_inline(
        B11_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &b11_quorum_unsat_policy(25),
        None,
        &cfg,
    )
    .expect("11_bapa_quorum_unsat 编译成功");
    let c11 = classify_bundle(&b11, &cfg).expect("11 classify");
    assert!(
        matches!(c11.fragment, Some(DecidableFragment::BapaDistinct { .. })),
        "11 须命中 BapaDistinct: {c11:?}"
    );
    let _ = classify_bundle(&b11_u, &cfg).expect("11 unsat classify");

    let b12 = compile_inline(
        B12_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &b12_session_mfa_policy(28_800, false),
        None,
        &cfg,
    )
    .expect("12_clock_monitor_session_mfa 编译成功");
    let c12 = classify_bundle(&b12, &cfg).expect("12 classify");
    assert!(
        matches!(
            c12.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        ),
        "12 须命中 PropositionalClockMonitor: {c12:?}"
    );

    let b13 = compile_inline(
        B13_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B13_KLRU_POLICY,
        None,
        &cfg,
    )
    .expect("13_clock_monitor_klru_cooldown 编译成功");
    let c13 = classify_bundle(&b13, &cfg).expect("13 classify");
    assert!(
        matches!(
            c13.fragment,
            Some(DecidableFragment::PropositionalClockMonitor {
                has_lru_registers: true,
                ..
            })
        ),
        "13 须命中带 LRU 寄存器的 PropositionalClockMonitor: {c13:?}"
    );

    let b14_s = b14_convex_box_schema(6);
    let b14_p = b14_convex_box_policy(6, 1_000_000, 5_000_000);
    let b14 = compile_inline(&b14_s, UNPINNED_NOTICE_EVENTS, &b14_p, None, &cfg)
        .expect("14_convex_box_multi_sum_budget 编译成功");
    let c14 = classify_bundle(&b14, &cfg).expect("14 classify");
    assert!(
        matches!(
            c14.bound_certificate,
            Some(BoundCertificate::ConvexBox { .. })
        ),
        "14 须命中 ConvexBox: {c14:?}"
    );

    compile_inline(
        B15_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B15_POLICY_UNSAT,
        Some(B15_PROVIDERS_JSON),
        &cfg,
    )
    .expect("15_pure_rhai_risk_scorer unsat 编译成功");
    compile_inline(
        B15_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B15_POLICY_SAT,
        Some(B15_PROVIDERS_JSON),
        &cfg,
    )
    .expect("15_pure_rhai_risk_scorer sat 编译成功");
    compile_inline(
        B15_SCALAR_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B15_SCALAR_UNPINNED_POLICY,
        Some(B15_SCALAR_PROVIDERS_JSON),
        &cfg,
    )
    .expect("15 scalar unpinned 编译成功");
    compile_inline(
        B15_SCALAR_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        B15_SCALAR_PINNED_POLICY,
        Some(B15_SCALAR_PROVIDERS_JSON),
        &cfg,
    )
    .expect("15 scalar pinned 编译成功");

    let b16_s = synth_actions_schema(&[("Ping".into(), false), ("Transfer".into(), true)]);
    compile_inline(&b16_s, SYNTH_EVENTS, B16_OLD_POLICY, None, &cfg).expect("16 old 编译成功");
    compile_inline(&b16_s, SYNTH_EVENTS, B16_NEW_POLICY, None, &cfg).expect("16 new 编译成功");

    compile_inline(
        B17_SCHEMA,
        ENTERPRISE_EVENTS,
        B17_POLICY,
        Some(B17_PROVIDERS_JSON),
        &cfg,
    )
    .expect("17_enterprise_data_perimeter_suite 编译成功");

    let b18 = compile_inline(
        B18_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &b18_signed_ledger_policy(10_000),
        None,
        &cfg,
    )
    .expect("18_signed_ledger_net_exposure 编译成功");
    let c18 = classify_bundle(&b18, &cfg).expect("18 classify");
    assert!(
        matches!(c18.tier, TierLevel::Tier3BoundedK(_)),
        "18 有符号 ledger sum + since 须诚实回退 Tier3BoundedK: {c18:?}"
    );

    // 校验 A1 强制 BMC 配置在全部 3 个用例与全部 RequestEnv 上均严格落入 Tier3BoundedK（零 cvc5 调用）。
    for (name, schema, pol) in [
        (
            "11_bapa_quorum_unsat_25",
            B11_SCHEMA,
            b11_quorum_unsat_policy(25),
        ),
        (
            "12_clock_monitor_mfa_unsat_8h",
            B12_SCHEMA,
            b12_session_mfa_policy(28_800, true),
        ),
        (
            "13_clock_monitor_klru_cooldown",
            B13_SCHEMA,
            B13_KLRU_POLICY.to_string(),
        ),
    ] {
        let bmc_cfg = AnalysisConfig {
            max_history_k: 8,
            tier2: Tier2Config {
                enable_bapa_distinct: false,
                enable_clock_monitor: false,
                mem0_complete_k_cap: 0,
                ..Tier2Config::default()
            },
            ..bench_config()
        };
        let bmc_b = compile_inline(schema, UNPINNED_NOTICE_EVENTS, &pol, None, &bmc_cfg)
            .expect("A1 smoke 编译");
        let pols = scan_bundle_leaf_polarities(&bmc_b, false);
        for env_bundle in bmc_b.envs() {
            let u = EventUniverse::build(&[&bmc_b], env_bundle.env());
            let ecert = classify_bundle_for_query(&bmc_b, Some(&u), &pols, &bmc_cfg)
                .expect("A1 smoke env classify");
            assert_eq!(
                ecert.tier,
                TierLevel::Tier3BoundedK(8),
                "A1 smoke {name} env {} 须落入 Tier3BoundedK(8): {ecert:?}",
                env_bundle.env_summary()
            );
            assert!(ecert.fragment.is_none());
        }
    }

    let f01 = fixtures_dir().join("01_zero_history_cold_start");
    let mut argv = base_argv(&f01, None);
    argv.extend([
        "analyze".into(),
        "--policy".into(),
        f01.join("policies.dw").to_string_lossy().into_owned(),
    ]);
    assert_eq!(
        cli_effective_timeout_ms(&argv),
        AnalysisConfig::default().solver_timeout_ms
    );
    cleanup_scratch_prefix("smoke");
}

/// 端到端 smoke 单测：真实调用 cvc5 验证 Strict-tick density（命中 `HorizonDensityBounded` vs 回退 Tier-3）
/// 与恢复后的消融 A5（`SmallTraceMem0` 查询级 `ProofScope` 对齐），并校验 JSON 序列化完备性。
#[tokio::test]
async fn smoke_strict_tick_density_and_a5_mem0_end_to_end() {
    let strict_rows = bench_strict_tick_density_runs(Some(1)).await;
    assert_eq!(strict_rows.len(), 7);
    let find_st = |id: &str| {
        strict_rows
            .iter()
            .find(|r| r["id"] == id)
            .expect("Strict-tick 用例存在")
    };
    let h4_unsat = find_st("strict_ticks_hit_h4_unsat");
    assert_eq!(h4_unsat["unit_density_contract_hit"], true);
    assert_eq!(h4_unsat["outcome"]["label"], "Proved");
    assert_eq!(h4_unsat["outcome"]["unbounded_global_proof"], true);
    assert_eq!(h4_unsat["outcome"]["verdict"], "Verified");

    let h4_sat = find_st("strict_ticks_hit_h4_sat");
    assert_eq!(h4_sat["unit_density_contract_hit"], true);
    assert_eq!(h4_sat["outcome"]["label"], "Counterexample");

    let nd_unsat = find_st("nondecreasing_super_density_h4_unsat");
    assert_eq!(nd_unsat["unit_density_contract_hit"], false);
    assert_eq!(nd_unsat["outcome"]["label"], "Proved");
    assert_eq!(nd_unsat["outcome"]["unbounded_global_proof"], false);
    assert_eq!(nd_unsat["outcome"]["verdict"], "Inconclusive");

    let over_cap = find_st("strict_ticks_over_cap_h12_unsat");
    assert_eq!(over_cap["unit_density_contract_hit"], false);
    assert_eq!(over_cap["outcome"]["label"], "Proved");
    assert_eq!(over_cap["outcome"]["unbounded_global_proof"], false);

    let burst_strict = find_st("density_burst_h2_need3_strict_ticks");
    assert_eq!(burst_strict["unit_density_contract_hit"], true);
    assert_eq!(burst_strict["outcome"]["label"], "Proved");
    assert_eq!(burst_strict["outcome"]["unbounded_global_proof"], true);

    let burst_nd = find_st("density_burst_h2_need3_nondecreasing");
    assert_eq!(burst_nd["unit_density_contract_hit"], false);
    assert_eq!(burst_nd["outcome"]["label"], "Counterexample");

    let a5_rows = bench_ablation_a5_mem0_runs(Some(1)).await;
    assert_eq!(a5_rows.len(), 4);
    let find_a5 = |name: &str| {
        a5_rows
            .iter()
            .find(|r| r["case"] == name)
            .expect("A5 用例存在")
    };
    let arr_unsat = find_a5("mem0_approval_unsat_arrival");
    assert_eq!(
        arr_unsat["caps"][0]["query_proof_scope"]["unbounded_global_proof"], false,
        "Arrival UNSAT cap=0 须回退 Tier-3 有界证明"
    );
    assert_eq!(
        arr_unsat["caps"][1]["query_proof_scope"]["unbounded_global_proof"], true,
        "Arrival UNSAT cap=2 须命中 SmallTraceMem0 无界证明"
    );
    let chain_k4 = find_a5("mem0_chain_k4_unsat_isolated");
    assert_eq!(
        chain_k4["caps"][0]["query_proof_scope"]["unbounded_global_proof"],
        false
    );
    assert_eq!(
        chain_k4["caps"][1]["query_proof_scope"]["unbounded_global_proof"], false,
        "complete_k=4 在 cap=2 时仍须回退 Tier-3"
    );
    assert_eq!(
        chain_k4["caps"][2]["query_proof_scope"]["unbounded_global_proof"], true,
        "complete_k=4 在 cap=12 时须升格为 SmallTraceMem0 无界证明"
    );

    let payload = json!({
        "b1c_strict_tick_density": strict_rows,
        "a5_mem0_complete_k_cap": a5_rows,
    });
    validate_samples_tree(&payload, 1, "smoke_strict_a5");
    let serialized = serde_json::to_string(&payload).expect("JSON 序列化成功");
    assert!(serialized.contains("HorizonDensityBounded"));
    assert!(serialized.contains("SmallTraceMem0"));
}

/// 端到端 smoke 单测：校验 B1 逐环境状态字段（区分 Row 01 认证路由与 Row 09b 默认 K=8 Tier-3 BoundedFallback）、
/// Curve 6 独立隔离进程峰值 RSS、按模式真实 SMT 线缆规模、逐样本状态聚合及报告序列化。
#[tokio::test]
async fn smoke_b1_env_status_and_curve6_schema_serialization() {
    let f01_dir = fixtures_dir().join("01_zero_history_cold_start");
    let mut argv01 = base_argv(&f01_dir, None);
    argv01.extend([
        "analyze".into(),
        "--policy".into(),
        f01_dir.join("policies.dw").to_string_lossy().into_owned(),
    ]);
    let cli_timeout_01 = cli_effective_timeout_ms(&argv01);
    let (s01, r01s) = bench_runs_all(|| run_cli_analyze_with_trace(&argv01), Some(1)).await;
    let runs01: Vec<CliAnalyzeRun> = r01s
        .into_iter()
        .map(|r| r.expect("01 analyze 成功"))
        .collect();
    let m01 = with_stats_and_timeout(
        summarize_cli_analyze_samples(&runs01),
        &s01,
        "cli",
        Some(cli_timeout_01),
    );
    assert_eq!(m01["truncated"], false);
    assert_eq!(m01["is_unbounded_global_proof"], true);
    assert_eq!(m01["may_unbounded_global_proof"], true);
    assert_eq!(m01["cond_unbounded_global_proof"], true);
    assert_eq!(m01["solver_timeout_ms"], 60_000);
    assert_eq!(m01["timeout_count"], 0);
    assert_eq!(m01["unknown_count"], 0);
    assert_eq!(m01["per_sample_status"].as_array().map(Vec::len), Some(1));
    assert!(m01["env_summaries"].as_array().is_some_and(|arr| {
        !arr.is_empty()
            && arr
                .iter()
                .filter(|e| e["sigma_kind"] != "zero")
                .all(|e| e["is_unbounded_global_proof"] == true)
    }));

    // Row 09b：使用 CLI 默认 K=8（严禁用 --max-history 4 缩短），逐环境断言证明状态。
    let f09b_dir = fixtures_dir().join("09_full_operator_matrix/09b_since_and_value_binder");
    let cfg = bench_config();
    let b09b =
        compile_bundle(&f09b_dir, &f09b_dir.join("policies.dw"), None, &cfg).expect("09b 编译成功");
    let c09b_cert = classify_bundle(&b09b, &cfg).expect("09b classify");
    assert_eq!(
        c09b_cert.tier,
        TierLevel::Tier3BoundedK(8),
        "09b 默认 K=8 策略级路由须落入 Tier3BoundedK(8): {c09b_cert:?}"
    );
    assert_eq!(
        bound_cert_name(c09b_cert.bound_certificate.as_ref()),
        "BoundedFallback"
    );

    let mut argv09b = base_argv(&f09b_dir, None);
    argv09b.extend([
        "analyze".into(),
        "--policy".into(),
        f09b_dir.join("policies.dw").to_string_lossy().into_owned(),
    ]);
    let cli_timeout_09b = cli_effective_timeout_ms(&argv09b);
    let (s09b, r09bs) = bench_runs_all(|| run_cli_analyze_with_trace(&argv09b), Some(1)).await;
    let runs09b: Vec<CliAnalyzeRun> = r09bs
        .into_iter()
        .map(|r| r.expect("09b 默认 K=8 analyze 成功"))
        .collect();
    let m09b = with_stats_and_timeout(
        summarize_cli_analyze_samples(&runs09b),
        &s09b,
        "cli",
        Some(cli_timeout_09b),
    );
    assert_eq!(m09b["truncated"], false, "09b 默认 K=8 在预算内未截断");
    assert_eq!(
        m09b["zero_unbounded_global_proof"], false,
        "09b Sigma_zero 在含时序叶策略上为 K=0 有界快照"
    );
    let envs09b = m09b["env_summaries"].as_array().expect("09b env_summaries");
    assert!(!envs09b.is_empty());
    for e in envs09b {
        assert!(e["truncated"].is_boolean());
        assert!(e["is_unbounded_global_proof"].is_boolean());
        assert!(e["global_minimality_certified"].is_boolean());
        assert!(e["verified_irreducible_cubes"].is_u64());
        assert!(e["may_cubes"].is_u64());
        assert!(e["budget_capped_cubes"].is_u64());
        assert!(e.get("proof_scope").is_some_and(|v| !v.is_null()));
    }
    let transfer_envs: Vec<&Value> = envs09b
        .iter()
        .filter(|e| e["action"].as_str().is_some_and(|a| a.contains("Transfer")))
        .collect();
    assert_eq!(
        transfer_envs.len(),
        3,
        "09b Transfer 须含 zero/may/cond 三层逐环境证明状态: {transfer_envs:?}"
    );
    let transfer_zero = transfer_envs
        .iter()
        .find(|e| e["sigma_kind"] == "zero")
        .expect("09b Transfer zero");
    assert_eq!(transfer_zero["is_unbounded_global_proof"], false);
    assert_eq!(transfer_zero["history_bound"], 0);
    for kind in ["may", "cond"] {
        let te = transfer_envs
            .iter()
            .find(|e| e["sigma_kind"] == kind)
            .expect("09b Transfer may/cond");
        assert_eq!(te["truncated"], false);
        assert_eq!(te["may_cubes"], 0);
        assert_eq!(te["budget_capped_cubes"], 0);
        assert!(
            te["verified_irreducible_cubes"]
                .as_u64()
                .is_some_and(|n| n >= 1),
            "09b 默认 K=8 Transfer {kind} 须包含已原生重放认证的不可约立方体: {te}"
        );
        assert_eq!(te["global_minimality_certified"], true);
        assert_eq!(te["is_unbounded_global_proof"], true);
    }

    // 同步校验真实 SA 退化至 Tier-3 有界证明时（如 Nondecreasing 下不可满足跨事件 since），
    // `summarize_results_metrics` 能准确报告 `is_unbounded_global_proof == false` 与明确分母。
    let t3_unsat_cfg = AnalysisConfig {
        clock: ClockDiscipline::Nondecreasing,
        max_history_k: 4,
        ..bench_config()
    };
    let t3_unsat_b = compile_inline(
        STRICT_TICK_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        &strict_tick_binder_policy(4, true),
        None,
        &t3_unsat_cfg,
    )
    .expect("Tier-3 UNSAT 策略编译成功");
    let (t3_sa, t3_trace) =
        summarize_all_tiers_with_trace(&t3_unsat_b, &AccessSummaryBudget::default(), &t3_unsat_cfg)
            .await
            .expect("Tier-3 UNSAT SA 成功");
    let t3_metrics = aggregate_sa_sample_statuses(&[(t3_sa.as_slice(), Some(&t3_trace))]);
    assert_eq!(t3_metrics["truncated"], false);
    assert_eq!(
        t3_metrics["is_unbounded_global_proof"], false,
        "Tier-3 有界 UNSAT 摘要须诚实标记 is_unbounded_global_proof=false: {t3_metrics}"
    );
    assert!(t3_metrics["ratio_denominators"]["unbounded_global_proof_denominator_envs"].is_u64());

    // 验证 Curve 6 (R=16) 独立隔离进程端到端三模式求解、独立峰值 RSS、按模式真实 SMT 线缆规模与逐样本状态。
    let curve6_smoke = bench_curve6_for_counts(&[16], Some(1)).await;
    assert_eq!(curve6_smoke.len(), 1);
    let c6 = &curve6_smoke[0];
    assert_eq!(c6["rule_count"], 16);
    assert!(
        c6["static_base_smt_scale"]["smt_assert_commands_total"]
            .as_u64()
            .is_some_and(|n| n > 0)
    );
    for mode in [
        "separate_unguided",
        "shared_core_guided",
        "shared_core_guided_plus_proj",
    ] {
        let m = &c6[mode];
        assert_eq!(m["invocation"], "api");
        assert_eq!(m["solver_timeout_ms"], BENCH_SOLVER_TIMEOUT_MS);
        assert!(m["queries_used_total"].as_u64().is_some());
        assert!(m["truncation_ratio"].as_f64().is_some());
        assert!(m["undecided_env_ratio"].as_f64().is_some());
        assert!(m["unbounded_global_proof_ratio"].as_f64().is_some());
        assert_eq!(m["rss_isolation"], "isolated-subprocess-per-rule-mode");
        assert!(m.get("peak_combined_rss_kib").is_none());
        assert!(m["analyzer_peak_rss_kb"].as_u64().is_some_and(|k| k > 0));
        assert!(
            m["solver_child_peak_rss_kb"]
                .as_u64()
                .is_some_and(|k| k > 0)
        );
        assert!(m["solver_time_median_ms"].as_f64().is_some());
        assert_eq!(m["per_sample_status"].as_array().map(Vec::len), Some(1));
        assert!(m["ratio_denominators"]["truncation_denominator_envs"].is_u64());
        let tel = &m["mode_smt_telemetry"];
        assert!(tel["cvc5_process_spawns"].as_u64().is_some_and(|n| n > 0));
        assert!(
            tel["smt_assert_commands_total"]
                .as_u64()
                .is_some_and(|n| n > 0)
        );
        assert!(
            tel["smt_check_sat_calls_total"]
                .as_u64()
                .is_some_and(|n| n > 0)
        );
        assert!(tel["smt_wire_bytes_total"].as_u64().is_some_and(|n| n > 0));
    }
    let indep_spawns = c6["separate_unguided"]["mode_smt_telemetry"]["cvc5_process_spawns"]
        .as_u64()
        .expect("indep spawns");
    let guided_spawns = c6["shared_core_guided"]["mode_smt_telemetry"]["cvc5_process_spawns"]
        .as_u64()
        .expect("guided spawns");
    let guided_cs = c6["shared_core_guided"]["mode_smt_telemetry"]["smt_check_sat_calls_total"]
        .as_u64()
        .expect("guided check-sat");
    let full_cs =
        c6["shared_core_guided_plus_proj"]["mode_smt_telemetry"]["smt_check_sat_calls_total"]
            .as_u64()
            .expect("full check-sat");
    assert!(
        indep_spawns > guided_spawns,
        "Curve 6 真实 SMT 线缆遥测须体现独立会话进程启动数 ({indep_spawns}) > 共享会话 ({guided_spawns})"
    );
    assert!(
        guided_cs > full_cs,
        "Curve 6 真实 SMT 线缆遥测须体现叠加零查询投影后 check-sat 次数下降 ({guided_cs} -> {full_cs})"
    );

    // 验证完整报告 JSON 结构与 Markdown 渲染均可无错序列化（不写入 docs/benchmarks/）。
    let env = capture_environment();
    let mock_report = json!({
        "suite": "benchmarks",
        "git_commit": env["git_commit"],
        "git_dirty": env["git_dirty"],
        "timestamp_utc": env["timestamp_utc"],
        "rustc_version": env["rustc_version"],
        "cvc5_version": env["cvc5_version"],
        "host_info": env["host_info"],
        "environment": env,
        "b1_golden_fixtures": [
            { "id": "01_zero_history_cold_start", "policy": "policies.dw", "classification": { "fragment": "FlatMultiplicity" }, "analyze": m01, "validate": { "median_ms": 0.0, "defect_count": 0 } },
            { "id": "09b_since_and_value_binder", "policy": "policies.dw", "classification": { "fragment": "None" }, "analyze": m09b, "validate": { "median_ms": 0.0, "defect_count": 0 } },
        ],
        "b1b_extended_suite_11_to_18": [],
        "b1c_strict_tick_density": [],
        "b2_scaling_curves": {
            "curve6_multi_rule_scaling": curve6_smoke,
        },
        "b3_ablations": {},
    });
    let md = render_markdown_report(&mock_report);
    assert!(md.contains("Git Dirty"));
    assert!(md.contains("Curve 6"));
    assert!(md.contains("Analyzer / Solver 峰值 RSS"));
    assert!(md.contains("09b_since_and_value_binder"));
}

/// 常态单元测试（非 `#[ignore]`）：校验 Curve 7 全部 12 份多动作多规则策略精确生成（8/16/32/64 规则、
/// 多动作时序分散与跨动作依赖）、隔离 worker 端到端细分指标、`b1d_degradation_root_causes`
/// 剖面结构完整性（Row 09b 整策略 Tier-3 vs Transfer cond Tier-1 全域证明 + K∈{4,8,16} 扫描、
/// Pack 17 结构化告警解析）与超时口径元数据披露。
#[tokio::test]
async fn smoke_curve7_and_b1d_degradation_root_causes() {
    let cfg = bench_config();

    // 1) 超时口径元数据校准校验。
    let env = capture_environment();
    assert_eq!(env["library_default_solver_timeout_ms"], 60_000);
    assert_eq!(env["eval_api_solver_timeout_ms"], 12_000);
    assert_eq!(env["eval_cli_solver_timeout_ms"], 60_000);

    // 2) Curve 7 全部 3 模板 × 4 规则规模（12 份策略包）规则数、多动作时序分散与分类验证（零 cvc5 调用）。
    for &template in &Curve7Template::ALL {
        for &r in &[8usize, 16, 32, 64] {
            let pol = curve7_policy(template, r);
            let bundle = compile_inline(template.schema(), CURVE7_EVENTS, &pol, None, &cfg)
                .unwrap_or_else(|e| {
                    panic!("Curve 7 模板 {} R={r} 编译失败: {e}", template.as_str())
                });
            assert_eq!(
                bundle.lowered().as_cedar().policies().count(),
                r,
                "Curve 7 {} 规则总数必须严格等于 {r}",
                template.as_str()
            );
            let leaf_counts = bundle_temporal_env_leaf_counts(&bundle);
            let temporal_envs = leaf_counts.values().filter(|&&c| c > 0).count();
            assert!(
                temporal_envs >= 5,
                "Curve 7 {} R={r} 必须包含至少 5 个含时序叶动作环境，实际 {temporal_envs}: {leaf_counts:?}",
                template.as_str()
            );
            let cert = classify_bundle(&bundle, &cfg).expect("Curve 7 classify");
            assert_eq!(
                cert.fragment,
                Some(DecidableFragment::FlatMultiplicity),
                "Curve 7 {} R={r} 须命中 FlatMultiplicity: {cert:?}",
                template.as_str()
            );
        }
    }

    // 3) Curve 7 端到端隔离子进程 worker 校验（单模板 R=8，两档预算各 1 样本，极速完成）。
    let c7_smoke =
        bench_curve7_for_specs(&[Curve7Template::BankingMultiAction], &[8], Some(1)).await;
    assert_eq!(c7_smoke.len(), 1);
    let c7_row = &c7_smoke[0];
    assert_eq!(c7_row["template"], "banking_multi_action");
    assert_eq!(c7_row["rule_count"], 8);
    assert_eq!(c7_row["env_structure"]["total_request_envs"], 7);
    assert_eq!(c7_row["env_structure"]["temporal_request_envs"], 5);
    for bkey in ["budget_default", "budget_expanded"] {
        let m = &c7_row[bkey];
        assert_eq!(m["temporal_env_count"], 10);
        assert!(
            m["temporal_env_completed_count"]
                .as_u64()
                .is_some_and(|n| n >= 8),
            "Curve 7 Banking R=8 {bkey} 应跑通绝大多数含时序环境: {m}"
        );
        assert!(
            m["temporal_env_unbounded_global_count"]
                .as_u64()
                .is_some_and(|n| n >= 8),
            "Curve 7 Banking R=8 {bkey} 应取得全域无界证明: {m}"
        );
        assert!(m["temporal_env_m2_certified_count"].as_u64().is_some());
        assert!(m["proof_scope_distribution"].is_object());
        assert!(m["inconclusive_rate"].as_f64().is_some());
        assert!(m["total_summary_cubes"].as_u64().is_some());
        assert!(m["temporal_summary_cubes"].as_u64().is_some());
        assert!(m["total_queries"].as_u64().is_some_and(|q| q > 0));
        assert!(m["analyzer_peak_rss_kb"].as_u64().is_some_and(|k| k > 0));
        assert!(
            m["solver_child_peak_rss_kb"]
                .as_u64()
                .is_some_and(|k| k > 0)
        );
        assert!(m["analyzer_rss_after_kb"].as_u64().is_some_and(|k| k > 0));
        assert_eq!(
            m["rss_isolation"],
            "isolated-subprocess-per-template-rule-budget"
        );
        assert!(m.get("peak_combined_rss_kib").is_none());
    }

    // 4) Row 09b 深度分层剖面端到端校验（1 样本快速验证整策略 Tier-3 + Transfer cond Tier-1 + K∈{4,8,16}）。
    let row_09b = bench_row09b_root_cause_profile(Some(1)).await;
    assert_eq!(
        row_09b["whole_policy_classification"]["bound_certificate_kind"],
        "BoundedFallback"
    );
    assert!(
        row_09b["whole_policy_classification"]["notes"]
            .as_array()
            .is_some_and(|n| !n.is_empty()),
        "Row 09b 整策略分类须保留 classifier.notes 精确原因"
    );
    let ev = &row_09b["transfer_cond_tier1_evidence"];
    assert_eq!(ev["transfer_cond_tier_used"], "tier1-abstract-over");
    assert_eq!(ev["transfer_cond_is_unbounded_global_proof"], true);
    assert_eq!(ev["transfer_cond_global_minimality_certified"], true);
    assert_eq!(ev["transfer_may_tier_used"], "tier1-abstract-over");
    assert_eq!(ev["transfer_may_queries_used"], 0);
    assert_eq!(
        row_09b["per_env_sigma_routing"].as_array().map(Vec::len),
        Some(12)
    );
    let k_sweep = row_09b["k_sensitivity_sweep"]
        .as_array()
        .expect("k_sensitivity_sweep 数组");
    assert_eq!(k_sweep.len(), 3);
    let ks: Vec<u64> = k_sweep
        .iter()
        .filter_map(|r| r["max_history_k"].as_u64())
        .collect();
    assert_eq!(ks, vec![4, 8, 16]);
    for row in k_sweep {
        assert_eq!(row["transfer_cond_tier_used"], "tier1-abstract-over");
        assert_eq!(row["transfer_cond_is_unbounded_global_proof"], true);
        assert!(row["median_ms"].as_f64().is_some());
        assert!(row["iqr_ms"].as_f64().is_some());
        assert!(row["total_summary_cubes"].as_u64().is_some());
    }

    // 5) Pack 17 结构化告警解析与剖面字段完整性单元测试（零求解器超时等待）。
    let b17 = compile_inline(
        B17_SCHEMA,
        ENTERPRISE_EVENTS,
        B17_POLICY,
        Some(B17_PROVIDERS_JSON),
        &cfg,
    )
    .expect("Pack 17 编译成功");
    let sample_warnings = vec![
        "Inconclusive defect check [UnsatisfiableTemporalGuard] policy=policy_10 leaf=policy_10__temporal_0 @ (App::Agent, App::Action::\"Export\", App::Resource): bounded proof only (Tier3BoundedK(8), K=Some(8)), cannot globally prove unsatisfiability".to_string(),
        "Inconclusive defect check [RedundantTemporalGuard] policy=policy_10 leaf=policy_10__temporal_0 @ (App::Agent, App::Action::\"Export\", App::Resource): cvc5 returned unknown (:reason-unknown = timeout, possible --tlimit-per timeout)".to_string(),
    ];
    let w0 = parse_defect_warning_structured(&sample_warnings[0], &b17, &cfg);
    assert_eq!(w0["check_name"], "UnsatisfiableTemporalGuard");
    assert_eq!(w0["policy_id"], "policy_10");
    assert_eq!(w0["leaf_id"], "policy_10__temporal_0");
    assert_eq!(w0["category"], "bounded_proof_only");
    assert_eq!(w0["is_timeout"], false);
    assert_eq!(w0["proof_scope"]["history_bound"], 8);
    assert_eq!(w0["proof_scope"]["is_unbounded_global_proof"], false);

    let w1 = parse_defect_warning_structured(&sample_warnings[1], &b17, &cfg);
    assert_eq!(w1["check_name"], "RedundantTemporalGuard");
    assert_eq!(w1["category"], "solver_timeout");
    assert_eq!(w1["is_timeout"], true);
    assert_eq!(w1["proof_scope"]["per_query_solver_timeout_ms"], 12_000);
    assert_eq!(w1["proof_scope"]["is_unbounded_global_proof"], false);

    let synth_pack17_run = Pack17DefectRawRun {
        stats: BenchStats::from_samples_with_counts(
            vec![40_000.0; 5],
            SampleOutcomeCounts {
                timeout_count: 5,
                unknown_count: 0,
                error_count: 0,
                ok_count: 0,
            },
        ),
        samples: vec![(Vec::new(), sample_warnings); 5],
    };
    let pack17_prof = build_pack17_defects_profile(&b17, &synth_pack17_run, &cfg);
    assert_eq!(pack17_prof["warning_count"], 2);
    assert_eq!(
        pack17_prof["structured_warnings"].as_array().map(Vec::len),
        Some(2)
    );
    assert_eq!(pack17_prof["timeout_count"], 5);
    assert_eq!(
        pack17_prof["per_query_timeout_vs_wall_clock"]["per_query_solver_timeout_ms"],
        12_000
    );
    assert_eq!(
        pack17_prof["per_query_timeout_vs_wall_clock"]["library_default_solver_timeout_ms"],
        60_000
    );

    // 6) Markdown 报告同步渲染 Curve 7 与 B1d 章节。
    let mock = json!({
        "environment": env,
        "b1_golden_fixtures": [],
        "b1b_extended_suite_11_to_18": [],
        "b1c_strict_tick_density": [],
        "b1d_degradation_root_causes": {
            "row_09b_profile": row_09b,
            "pack_17_defects_profile": pack17_prof,
        },
        "b2_scaling_curves": {
            "curve6_multi_rule_scaling": [],
            "curve7_realistic_multi_rule_temporal_scaling": c7_smoke,
        },
        "b3_ablations": {},
    });
    let md = render_markdown_report(&mock);
    assert!(md.contains("库默认单次求解超时 (ms)"));
    assert!(md.contains("评测 API 实验预算超时 (ms)"));
    assert!(md.contains("Curve 7"));
    assert!(md.contains("banking_multi_action"));
    assert!(md.contains("B1d：退化与回退根因专项剖面"));
    assert!(md.contains("UnsatisfiableTemporalGuard"));
    assert!(md.contains("RedundantTemporalGuard"));

    cleanup_scratch_prefix("curve7");
}

/// 独立实测入口（默认 noop，仅当 `GRIMSEL_BENCH_RUN_CURVE7_B1D_STANDALONE=1` 时执行）：
/// 用于在 Release 模式下独立全量实测 Curve 7（3 模板 × 4 规则 × 2 预算 = 24 隔离点，真实 >=5 样本）
/// 与 `b1d_degradation_root_causes`（Row 09b + Pack 17，真实 >=5 样本），输出至
/// `BENCHMARKS_OUT` / `BENCHMARKS_MD_OUT`（严禁覆盖 `docs/benchmarks/`）。
#[tokio::test]
async fn curve7_and_b1d_standalone_noop_unless_env() {
    if std::env::var("GRIMSEL_BENCH_RUN_CURVE7_B1D_STANDALONE")
        .ok()
        .as_deref()
        != Some("1")
    {
        return;
    }
    let min_runs = min_measured_runs();
    check_formal_min_runs_gate(min_runs).unwrap_or_else(|e| panic!("{e}"));
    let environment = capture_environment();
    let t_total = Instant::now();

    let t_c7 = Instant::now();
    let curve7 = bench_curve7().await;
    let curve7_wall_secs = round3(t_c7.elapsed().as_secs_f64());

    let t_b1d = Instant::now();
    let b1d = bench_b1d_degradation_root_causes(None).await;
    let b1d_wall_secs = round3(t_b1d.elapsed().as_secs_f64());
    let total_wall_secs = round3(t_total.elapsed().as_secs_f64());

    let report = json!({
        "suite": "r2_t02_curve7_and_b1d_standalone",
        "git_commit": environment["git_commit"],
        "git_dirty": environment["git_dirty"],
        "timestamp_utc": environment["timestamp_utc"],
        "rustc_version": environment["rustc_version"],
        "cvc5_version": environment["cvc5_version"],
        "host_info": environment["host_info"],
        "environment": environment,
        "timings_summary": {
            "curve7_wall_secs": curve7_wall_secs,
            "b1d_wall_secs": b1d_wall_secs,
            "total_wall_secs": total_wall_secs,
        },
        "b1_golden_fixtures": [],
        "b1b_extended_suite_11_to_18": [],
        "b1c_strict_tick_density": [],
        "b1d_degradation_root_causes": b1d,
        "b2_scaling_curves": {
            "curve6_multi_rule_scaling": [],
            "curve7_realistic_multi_rule_temporal_scaling": curve7,
        },
        "b3_ablations": {},
    });

    validate_samples_tree(&report, min_runs, "standalone_report");

    let json_path = std::env::var_os("BENCHMARKS_OUT")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/tmp/grimsel-benchmarks-smoke.json"));
    let md_path = std::env::var_os("BENCHMARKS_MD_OUT")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/tmp/grimsel-benchmarks-smoke.md"));
    if let Some(parent) = json_path.parent() {
        fs::create_dir_all(parent).expect("创建 standalone JSON 输出目录");
    }
    if let Some(parent) = md_path.parent() {
        fs::create_dir_all(parent).expect("创建 standalone MD 输出目录");
    }
    fs::write(
        &json_path,
        serde_json::to_string_pretty(&report).expect("standalone JSON 序列化成功"),
    )
    .expect("写 standalone JSON");
    fs::write(&md_path, render_markdown_report(&report)).expect("写 standalone MD");
    cleanup_scratch_prefix("curve7");
    println!(
        "[benchmarks standalone] 完成！Curve7={curve7_wall_secs}s, B1d={b1d_wall_secs}s, Total={total_wall_secs}s -> {} / {}",
        json_path.display(),
        md_path.display()
    );
}

/// 全量基准、Strict-tick density、Curve 1–6 与 A1–A9 消融（真实耗时测量，release 模式运行）：
/// `cargo test --release -p grimsel-analyzer --test benchmarks -- --ignored --nocapture`
/// 支持 `BENCHMARKS_OUT` / `BENCHMARKS_MD_OUT` 指定导出路径；正式入口强制 `min_runs >= 5`
/// 且默认拒绝 `git_dirty == true`（开发期仅在显式设置 `BENCH_ALLOW_DIRTY=1` 时放行）。
#[tokio::test]
#[ignore]
async fn run_full_benchmarks_and_export() {
    let min_runs = min_measured_runs();
    check_formal_min_runs_gate(min_runs).unwrap_or_else(|e| panic!("{e}"));
    let root = repo_root();
    let allow_dirty = allow_dirty_export();
    let environment = capture_environment();
    let start_commit = environment["git_commit"]
        .as_str()
        .expect("git_commit")
        .to_string();
    let start_dirty = environment["git_dirty"].as_bool().expect("git_dirty");
    check_clean_workspace_gate(start_dirty, allow_dirty).unwrap_or_else(|e| panic!("{e}"));
    println!("[env] {environment}");

    let b1 = bench_golden_fixtures().await;
    assert_eq!(
        b1.len(),
        19,
        "17 组夹具中 05 与 09d 各含 2 份策略，共 19 行"
    );
    for row in &b1 {
        if row["id"]
            .as_str()
            .expect("id")
            .contains("invalid_negative_window")
        {
            assert_eq!(row["validate"]["status"], "compile-rejected");
            assert_eq!(row["validate"]["clean"], false);
        }
        if row["id"]
            .as_str()
            .expect("id")
            .contains("09b_since_and_value_binder")
        {
            assert_eq!(
                row["classification"]["bound_certificate"],
                "BoundedFallback"
            );
            assert_eq!(row["classification"]["is_certified_unbounded_route"], false);
            assert_eq!(row["analyze"]["truncated"], false);
            assert!(row["analyze"]["env_summaries"].as_array().is_some());
        }
    }

    let (b1b, pack17_defects_raw) = bench_extended_suite_11_to_18_with_pack17().await;
    assert_eq!(b1b.len(), 8, "扩展基准包 11..18 共 8 组");

    let b1c = bench_strict_tick_density().await;
    assert_eq!(b1c.len(), 7, "Strict-tick density 专项基准共 7 组对照");

    let b1d = bench_b1d_degradation_root_causes(Some(&pack17_defects_raw)).await;

    let curve1 = bench_curve1().await;
    let curve2 = bench_curve2().await;
    let curve3 = bench_curve3().await;
    let curve4 = bench_curve4().await;
    let curve5 = bench_curve5().await;
    let curve6 = bench_curve6().await;
    let curve7 = bench_curve7().await;

    let over_budget = curve2.last().expect("curve2 非空");
    assert!(
        over_budget["env_outcomes"]
            .as_array()
            .expect("env_outcomes 数组")
            .iter()
            .any(|e| e["outcome"]["status"] == "symbolic-sat"),
        "N=25000 必须签发 SymbolicSatOverBudget: {over_budget}"
    );
    assert_eq!(
        curve5[0]["analyze_all"]["truncated"], true,
        "max_queries=3 必触发预算封顶"
    );
    assert_eq!(curve6.len(), 4, "Curve 6 须覆盖 16/32/64/128 四档规则规模");
    assert_eq!(
        curve7.len(),
        12,
        "Curve 7 须覆盖 3 模板 × 4 规则规模共 12 组"
    );

    let ablations = bench_ablations_a1_to_a9().await;

    let end_commit = command_stdout(
        Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"]),
    );
    let end_dirty = detect_git_dirty(&root);
    assert_eq!(
        end_commit, start_commit,
        "全量基准运行期间 Git HEAD 发生漂移: {start_commit} -> {end_commit}"
    );
    check_clean_workspace_gate(end_dirty, allow_dirty)
        .unwrap_or_else(|e| panic!("运行结束校验失败: {e}"));

    let report = json!({
        "suite": "benchmarks",
        "git_commit": environment["git_commit"],
        "git_dirty": end_dirty,
        "timestamp_utc": environment["timestamp_utc"],
        "rustc_version": environment["rustc_version"],
        "cvc5_version": environment["cvc5_version"],
        "host_info": environment["host_info"],
        "environment": environment,
        "b1_golden_fixtures": b1,
        "b1b_extended_suite_11_to_18": b1b,
        "b1c_strict_tick_density": b1c,
        "b1d_degradation_root_causes": b1d,
        "b2_scaling_curves": {
            "curve1_tier1_multi_window": curve1,
            "curve2_tier2_count_threshold": curve2,
            "curve3_tier2_sum_rules": curve3,
            "curve4_tier3_horizon_k": curve4,
            "curve5_max_queries_budget": curve5,
            "curve6_multi_rule_scaling": curve6,
            "curve7_realistic_multi_rule_temporal_scaling": curve7,
        },
        "b3_ablations": ablations,
    });
    validate_full_report_schema(&report, min_runs);

    let (json_path, md_path) = resolve_export_paths();
    if let Some(parent) = json_path.parent() {
        fs::create_dir_all(parent).expect("创建 JSON 输出目录");
    }
    if let Some(parent) = md_path.parent() {
        fs::create_dir_all(parent).expect("创建 Markdown 输出目录");
    }
    fs::write(
        &json_path,
        serde_json::to_string_pretty(&report).expect("基准报告序列化成功"),
    )
    .expect("写 benchmarks.json");
    fs::write(&md_path, render_markdown_report(&report)).expect("写 benchmarks.md");
    cleanup_scratch_prefix("curve");
    println!(
        "基准数据已写入 {} 与 {}",
        json_path.display(),
        md_path.display()
    );
}
