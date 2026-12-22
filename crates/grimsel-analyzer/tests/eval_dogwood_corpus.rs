//! Dogwood 1.2.0 Official 700-Directory Regression Corpus Evaluation Suite.
//!
//! Evaluates Grimsel Analyzer against the full upstream `dogwood@c7124710` official regression
//! corpus (`578 temporal_only` + `28 mixed` + `94 provider_only` = `700` directories,
//! `1,184` paired traces, `3,972` official expected verdicts), strictly separated from and
//! cross-audited against the 43 tutorial/blog policies in `fixtures/external_aws_agentcore/`.
//!
//! Three-stage evaluation pipeline (`#[ignore] fn eval_dogwood_official_corpus_and_export_json`):
//! - Stage 1: Full 700-directory compilation, unsupported-reason classification, decidability
//!   routing & provider tier distribution, and static Cedar ceiling export + strict validation.
//! - Stage 2: Full 1,184 paired traces (3,972 expected verdicts) native Dogwood agreement,
//!   Cedar ceiling one-way soundness (`ceiling_soundness_mismatches == 0`), static deny filter
//!   rate (`ceiling_deny_filter_rate`), and SA summary coverage soundness (`sa_coverage_misses == 0`).
//! - Stage 3: Deterministic stratified sample of 120 unique compilable policies covering all
//!   source groups, routes, operators, and four structural slices (`provider_cases`,
//!   `cross_event_binding_cases`, `nested_temporal_cases`, `multi_rule_cases`) with full
//!   three-tier SA (`summarize_all_tiers_with_trace`), `run_static_defect_checks_with_warnings`,
//!   and multi-sample timing (1 warmup + >= 5/10 measured runs; zero single-sample items).
//!
//! Environment variables:
//! - `DOGWOOD_CORPUS_DIR`: optional path to the read-only upstream `dogwood` repository root
//!   (or `dogwood-language` / `tests/passing` directory). Defaults to `../../../dogwood` relative
//!   to `CARGO_MANIFEST_DIR`.
//! - `GRIMSEL_DOGWOOD_CORPUS_OUT`: optional JSON export path. Defaults to
//!   `docs/benchmarks/dogwood-corpus.json` relative to the `grimsel-analyzer` workspace root.

#![recursion_limit = "256"]
#![allow(clippy::type_complexity)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use cedar_policy::{
    Authorizer as CedarAuthorizer, Decision as CedarDecision, PolicySet as CedarPolicySet,
    Schema as CedarSchema, ValidationMode, Validator as CedarValidator,
};
use cedar_policy_symcc::term_type::TermType;
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, CmpOp, Condition, ConditionKind, Predicate, Term as TemporalTerm,
    WithinSpec,
};
use dogwood_language::{
    Authorizer as DogwoodAuthorizer, Decision as DogwoodDecision, Event, InMemoryTemporalEngine,
    LoweredPolicySet, PartitionKey, PolicySchema, ProviderDeclarations, Rejection, ServiceSchema,
    TemporalBindings, TemporalEngine, TemporalField, parse_trace,
};
use grimsel_analyzer::perimeter::run_static_defect_checks_with_warnings;
use grimsel_analyzer::report::Severity;
use grimsel_analyzer::sa::{
    AccessSummaryBudget, AccessSummaryResult, CubeStatus, SigmaKind, SummaryCube, TOP_LABEL,
    export_ceiling, export_static_projection_ceiling_with_schema, summarize_access,
    summarize_all_tiers_with_trace,
};
use grimsel_symcc::encoder::bundle_env_provider_tier;
use grimsel_symcc::{
    AnalysisConfig, BoundCertificate, ClockDiscipline, CompiledDogwoodBundle, CompiledEnvBundle,
    DecidableFragment, DecisionKind, DeploymentSchedule, ExecutableTemporalLeaf, ProofScope,
    ProviderModelTier, TierCertificate, TierLevel, WitnessStatus, apply_decision_mode,
    classify_bundle, resolve_cvc5_path,
};
use serde::Deserialize;
use serde_json::{Value as JsonValue, json};
use sha2::{Digest, Sha256};

// ---------------------------------------------------------------------------
// Constants & Configuration
// ---------------------------------------------------------------------------

const SINGLE_QUERY_SOLVER_TIMEOUT_MS: u64 = 12_000;
const WARMUP_RUNS: usize = 1;
const MIN_MEASURED_RUNS: usize = 5;
const FAST_MEASURED_RUNS: usize = 10;
const FAST_CASE_THRESHOLD_MS: f64 = 100.0;
const STRATIFIED_SAMPLE_SEED: u64 = 0xD060_0D12_0700_0120;
const STRATIFIED_TARGET_SIZE: usize = 120;

const STAGE1_CEILING_MAX_DIMS: usize = 6;
const STAGE1_CEILING_MAX_QUERIES: usize = 32;
const STAGE3_SA_MAX_DIMS: usize = 6;
const STAGE3_SA_MAX_QUERIES: usize = 32;

const CANONICAL_ROUTE_KEYS: [&str; 11] = [
    "Tier0ZeroHistory",
    "Tier1AbstractOver",
    "FlatMultiplicity",
    "SmallTraceMem0",
    "BapaDistinct",
    "PropositionalClockMonitor",
    "HorizonDensityBounded",
    "ParikhTerminal",
    "PureCompiledSmt",
    "LiveUpdate",
    "Tier3BoundedK",
];

// ---------------------------------------------------------------------------
// Path Resolution & Local Path Scrubbing (Zero Absolute Path Leakage)
// ---------------------------------------------------------------------------

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn external_tutorial_corpus_dir() -> PathBuf {
    repo_root().join("fixtures/external_aws_agentcore")
}

fn resolve_export_path() -> PathBuf {
    if let Some(custom) = std::env::var_os("GRIMSEL_DOGWOOD_CORPUS_OUT")
        && !custom.is_empty()
    {
        return PathBuf::from(custom);
    }
    repo_root().join("docs/benchmarks/dogwood-corpus.json")
}

#[derive(Debug, Clone)]
struct DogwoodCorpusLayout {
    repo_root: Option<PathBuf>,
    passing_dir: PathBuf,
    request_response_event_schema_path: PathBuf,
    temporal_shared_schema_path: PathBuf,
    provider_shared_schema_path: PathBuf,
}

fn resolve_dogwood_layout() -> DogwoodCorpusLayout {
    let raw = std::env::var_os("DOGWOOD_CORPUS_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../dogwood"));

    let mut candidate = raw.clone();
    // Walk up if DOGWOOD_CORPUS_DIR points to a nested subdirectory such as tests/passing or tests/corpus.
    for _ in 0..6 {
        let direct_repo_passing = candidate.join("dogwood-language/tests/passing");
        if direct_repo_passing.join("temporal_only/corpus").is_dir() {
            let lang_dir = candidate.join("dogwood-language");
            return DogwoodCorpusLayout {
                repo_root: Some(candidate),
                passing_dir: direct_repo_passing.clone(),
                request_response_event_schema_path: lang_dir
                    .join("tests/fixtures/request_response.dwschema"),
                temporal_shared_schema_path: direct_repo_passing
                    .join("temporal_only/shared_schema.cedarschema"),
                provider_shared_schema_path: direct_repo_passing
                    .join("provider_only/shared_schema.cedarschema"),
            };
        }

        let lang_passing = candidate.join("tests/passing");
        if lang_passing.join("temporal_only/corpus").is_dir() {
            let repo_opt = candidate
                .parent()
                .filter(|p| p.join(".git").exists())
                .map(Path::to_path_buf);
            return DogwoodCorpusLayout {
                repo_root: repo_opt,
                passing_dir: lang_passing.clone(),
                request_response_event_schema_path: candidate
                    .join("tests/fixtures/request_response.dwschema"),
                temporal_shared_schema_path: lang_passing
                    .join("temporal_only/shared_schema.cedarschema"),
                provider_shared_schema_path: lang_passing
                    .join("provider_only/shared_schema.cedarschema"),
            };
        }

        if candidate.join("temporal_only/corpus").is_dir()
            && candidate.join("mixed/corpus").is_dir()
            && candidate.join("provider_only/corpus").is_dir()
        {
            let tests_dir = candidate.parent().unwrap_or(candidate.as_path());
            let lang_dir = tests_dir.parent().unwrap_or(tests_dir);
            let repo_opt = lang_dir
                .parent()
                .filter(|p| p.join(".git").exists())
                .map(Path::to_path_buf);
            return DogwoodCorpusLayout {
                repo_root: repo_opt,
                passing_dir: candidate.clone(),
                request_response_event_schema_path: tests_dir
                    .join("fixtures/request_response.dwschema"),
                temporal_shared_schema_path: candidate
                    .join("temporal_only/shared_schema.cedarschema"),
                provider_shared_schema_path: candidate
                    .join("provider_only/shared_schema.cedarschema"),
            };
        }

        if !candidate.pop() {
            break;
        }
    }

    panic!(
        "Unable to locate Dogwood 1.2.0 official passing corpus (temporal_only/mixed/provider_only). \
         Set DOGWOOD_CORPUS_DIR or place the read-only dogwood repo at ../../../dogwood."
    );
}

#[derive(Debug, Clone)]
struct PathScrubber {
    replacements: Vec<(String, &'static str)>,
}

impl PathScrubber {
    fn new(layout: &DogwoodCorpusLayout) -> Self {
        let mut pairs: Vec<(String, &'static str)> = Vec::new();
        let mut push_path = |p: &Path, label: &'static str| {
            if let Ok(canon) = fs::canonicalize(p) {
                let s = canon.to_string_lossy().to_string();
                if !s.is_empty() {
                    pairs.push((s, label));
                }
            }
            let raw = p.to_string_lossy().to_string();
            if !raw.is_empty() {
                pairs.push((raw, label));
            }
        };

        if let Some(ref dr) = layout.repo_root {
            push_path(dr, "<DOGWOOD_CORPUS_DIR>");
        }
        push_path(&layout.passing_dir, "<DOGWOOD_PASSING_DIR>");
        push_path(&repo_root(), "<GRIMSEL_REPO_ROOT>");
        if let Ok(home) = std::env::var("HOME")
            && !home.trim().is_empty()
        {
            pairs.push((home, "<HOME>"));
        }
        // Sort longest-first so specific roots are scrubbed before generic HOME prefix.
        pairs.sort_by_key(|pair| std::cmp::Reverse(pair.0.len()));
        pairs.dedup_by(|a, b| a.0 == b.0);
        Self {
            replacements: pairs,
        }
    }

    fn scrub(&self, text: &str) -> String {
        let mut out = text.to_string();
        for (needle, repl) in &self.replacements {
            if !needle.is_empty() && out.contains(needle.as_str()) {
                out = out.replace(needle.as_str(), repl);
            }
        }
        out
    }
}

fn assert_no_local_path_leak(json_text: &str) {
    if let Ok(home) = std::env::var("HOME")
        && !home.trim().is_empty()
    {
        assert!(
            !json_text.contains(home.trim()),
            "Exported JSON leaked HOME local path prefix"
        );
    }
    assert!(
        !json_text.contains("/home/"),
        "Exported JSON leaked a /home/ absolute path"
    );
    assert!(
        !json_text.contains("/Users/"),
        "Exported JSON leaked a /Users/ absolute path"
    );
}

// ---------------------------------------------------------------------------
// Metadata, Statistics & Hashing Helpers
// ---------------------------------------------------------------------------

fn command_stdout_opt(cmd: &mut Command) -> Option<String> {
    cmd.output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn read_cpu_model() -> String {
    if let Ok(raw) = fs::read_to_string("/proc/cpuinfo") {
        for line in raw.lines() {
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

fn capture_metadata(layout: &DogwoodCorpusLayout, scrubber: &PathScrubber) -> JsonValue {
    let rustc_path = Path::new(env!("CARGO")).with_file_name("rustc");
    let cvc5_resolved = resolve_cvc5_path(None).ok();
    let cvc5_version = cvc5_resolved
        .as_ref()
        .and_then(|p| command_stdout_opt(Command::new(p).arg("--version")))
        .and_then(|s| s.lines().next().map(str::to_string))
        .map(|s| scrubber.scrub(&s))
        .unwrap_or_else(|| "unavailable".into());

    let root = repo_root();
    let git_commit = command_stdout_opt(
        Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"]),
    )
    .unwrap_or_else(|| "unavailable".into());
    let git_short_commit = command_stdout_opt(Command::new("git").current_dir(&root).args([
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

    let dogwood_corpus_commit = layout
        .repo_root
        .as_ref()
        .and_then(|dr| {
            command_stdout_opt(
                Command::new("git")
                    .current_dir(dr)
                    .args(["rev-parse", "HEAD"]),
            )
        })
        .unwrap_or_else(|| "unavailable".into());

    let library_default_solver_timeout_ms = AnalysisConfig::default().solver_timeout_ms;
    let cpu_cores = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(0);

    json!({
        "git_commit": git_commit,
        "git_short_commit": git_short_commit,
        "git_dirty": git_dirty,
        "git_status_available": git_status_available,
        "timestamp_utc": command_stdout_opt(Command::new("date").arg("-u").arg("+%Y-%m-%dT%H:%M:%SZ"))
            .unwrap_or_else(|| "unavailable".into()),
        "timestamp_unix_secs": SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_secs(),
        "rustc_version": scrubber.scrub(
            &command_stdout_opt(Command::new(rustc_path).arg("--version"))
                .unwrap_or_else(|| "unavailable".into())
        ),
        "cargo_version": scrubber.scrub(
            &command_stdout_opt(Command::new(env!("CARGO")).arg("--version"))
                .unwrap_or_else(|| "unavailable".into())
        ),
        "cvc5_version": cvc5_version,
        "dogwood_corpus_commit": dogwood_corpus_commit,
        "dogwood_language_version": "1.2.0",
        "library_default_solver_timeout_ms": library_default_solver_timeout_ms,
        "eval_api_solver_timeout_ms": SINGLE_QUERY_SOLVER_TIMEOUT_MS,
        "single_query_solver_timeout_ms": SINGLE_QUERY_SOLVER_TIMEOUT_MS,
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

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(digest.len() * 2);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn normalize_ws(src: &str) -> String {
    src.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn strip_line_comments_raw(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let mut in_str = false;
        let mut escaped = false;
        let mut prev_slash = false;
        let mut cut = line.len();
        for (idx, ch) in line.char_indices() {
            if in_str {
                if escaped {
                    escaped = false;
                } else if ch == '\\' {
                    escaped = true;
                } else if ch == '"' {
                    in_str = false;
                }
                prev_slash = false;
            } else if ch == '"' {
                in_str = true;
                prev_slash = false;
            } else if ch == '/' {
                if prev_slash {
                    cut = idx - 1;
                    break;
                }
                prev_slash = true;
            } else {
                prev_slash = false;
            }
        }
        out.push_str(&line[..cut]);
        out.push('\n');
    }
    out
}

fn strip_line_comments_and_normalize_ws(src: &str) -> String {
    normalize_ws(&strip_line_comments_raw(src))
}

/// Strips Cedar/Dogwood metadata annotations (`@<ident>("...")`), `//` line comments, and
/// collapses whitespace so rules that differ only in `@id(...)` / `@description(...)` headers
/// map to the same canonical body hash.
fn strip_annotations_comments_and_normalize_ws(src: &str) -> String {
    let no_comments = strip_line_comments_raw(src);
    let bytes = no_comments.as_bytes();
    let mut out = String::with_capacity(no_comments.len());
    let mut i = 0usize;
    let mut in_str = false;
    let mut escaped = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            let ch = no_comments[i..].chars().next().unwrap();
            out.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_str = false;
            }
            i += ch.len_utf8();
            continue;
        }
        if b == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b'@'
            && i + 1 < bytes.len()
            && (bytes[i + 1].is_ascii_alphabetic() || bytes[i + 1] == b'_')
        {
            let mut j = i + 2;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            let mut k = j;
            while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if k < bytes.len() && bytes[k] == b'(' {
                k += 1;
                while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                    k += 1;
                }
                if k < bytes.len() && bytes[k] == b'"' {
                    k += 1;
                    let mut ann_esc = false;
                    let mut closed_str = false;
                    while k < bytes.len() {
                        let cb = bytes[k];
                        if ann_esc {
                            ann_esc = false;
                        } else if cb == b'\\' {
                            ann_esc = true;
                        } else if cb == b'"' {
                            k += 1;
                            closed_str = true;
                            break;
                        }
                        k += 1;
                    }
                    if closed_str {
                        while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                            k += 1;
                        }
                        if k < bytes.len() && bytes[k] == b')' {
                            out.push(' ');
                            i = k + 1;
                            continue;
                        }
                    }
                }
            }
        }
        let ch = no_comments[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }

    normalize_ws(&out)
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

fn round4(v: f64) -> f64 {
    (v * 10_000.0).round() / 10_000.0
}

fn rate_opt(num: usize, den: usize) -> Option<f64> {
    if den == 0 {
        None
    } else {
        Some(round4(num as f64 / den as f64))
    }
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    assert!(!sorted.is_empty(), "samples must not be empty");
    if sorted.len() == 1 {
        return sorted[0];
    }
    let idx = p.clamp(0.0, 1.0) * (sorted.len() - 1) as f64;
    let lo = idx.floor() as usize;
    let hi = idx.ceil() as usize;
    let frac = idx - lo as f64;
    sorted[lo] + frac * (sorted[hi] - sorted[lo])
}

#[derive(Debug, Clone, Copy, Default)]
struct SampleOutcomeCounts {
    ok_count: usize,
    timeout_count: usize,
    unknown_count: usize,
    error_count: usize,
}

impl SampleOutcomeCounts {
    fn record(&mut self, timed_out: bool, unknown: bool, errored: bool) {
        if timed_out {
            self.timeout_count += 1;
        } else if errored {
            self.error_count += 1;
        } else if unknown {
            self.unknown_count += 1;
        } else {
            self.ok_count += 1;
        }
    }
}

#[derive(Debug, Clone)]
struct TimingStats {
    samples_ms: Vec<f64>,
    median_ms: f64,
    mean_ms: f64,
    iqr_ms: f64,
    min_ms: f64,
    max_ms: f64,
    counts: SampleOutcomeCounts,
}

impl TimingStats {
    fn from_samples(samples: Vec<f64>, counts: SampleOutcomeCounts) -> Self {
        assert!(!samples.is_empty(), "TimingStats requires >= 1 sample");
        let mut sorted = samples.clone();
        sorted.sort_by(f64::total_cmp);
        let median_ms = percentile_sorted(&sorted, 0.50);
        let q1 = percentile_sorted(&sorted, 0.25);
        let q3 = percentile_sorted(&sorted, 0.75);
        let mean_ms = sorted.iter().sum::<f64>() / sorted.len() as f64;
        Self {
            samples_ms: samples,
            median_ms,
            mean_ms,
            iqr_ms: (q3 - q1).max(0.0),
            min_ms: sorted[0],
            max_ms: sorted[sorted.len() - 1],
            counts,
        }
    }

    fn to_json(&self) -> JsonValue {
        json!({
            "sample_count": self.samples_ms.len(),
            "median_ms": round3(self.median_ms),
            "mean_ms": round3(self.mean_ms),
            "iqr_ms": round3(self.iqr_ms),
            "min_ms": round3(self.min_ms),
            "max_ms": round3(self.max_ms),
            "ok_count": self.counts.ok_count,
            "timeout_count": self.counts.timeout_count,
            "unknown_count": self.counts.unknown_count,
            "error_count": self.counts.error_count,
            "samples_ms": self.samples_ms.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
        })
    }
}

fn summarize_medians(values: &[f64]) -> JsonValue {
    if values.is_empty() {
        return json!(null);
    }
    let mut s = values.to_vec();
    s.sort_by(f64::total_cmp);
    let p50 = percentile_sorted(&s, 0.50);
    let q1 = percentile_sorted(&s, 0.25);
    let q3 = percentile_sorted(&s, 0.75);
    let p95 = percentile_sorted(&s, 0.95);
    let mean = s.iter().sum::<f64>() / s.len() as f64;
    json!({
        "count": s.len(),
        "median_ms": round3(p50),
        "iqr_ms": round3((q3 - q1).max(0.0)),
        "p95_ms": round3(p95),
        "mean_ms": round3(mean),
        "min_ms": round3(s[0]),
        "max_ms": round3(s[s.len() - 1]),
    })
}

fn eval_config() -> AnalysisConfig {
    AnalysisConfig {
        solver_timeout_ms: SINGLE_QUERY_SOLVER_TIMEOUT_MS,
        ..AnalysisConfig::default()
    }
}

// ---------------------------------------------------------------------------
// Section 1: Official 700-Directory Corpus Loader & Tutorial Overlap Audit
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum CorpusGroup {
    TemporalOnly,
    Mixed,
    ProviderOnly,
}

impl CorpusGroup {
    const ALL: [Self; 3] = [Self::TemporalOnly, Self::Mixed, Self::ProviderOnly];

    fn as_str(self) -> &'static str {
        match self {
            Self::TemporalOnly => "temporal_only",
            Self::Mixed => "mixed",
            Self::ProviderOnly => "provider_only",
        }
    }
}

#[derive(Debug, Clone)]
struct OfficialTrace {
    index: String,
    trace_log: String,
    expected_lines: Vec<String>,
}

#[derive(Debug, Clone)]
struct OfficialCase {
    group: CorpusGroup,
    case_id: String,
    policy_src: String,
    schema_src: String,
    event_schema_src: String,
    providers_path: Option<PathBuf>,
    skip_validation_present: bool,
    exact_policy_hash: String,
    norm_ws_policy_hash: String,
    no_comment_policy_hash: String,
    no_annotation_policy_hash: String,
    bundle_hash: String,
    traces: Vec<OfficialTrace>,
}

fn read_sorted_files(dir: &Path, prefix: &str, ext: &str) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read_dir failed: {e}"))
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with(prefix))
                && p.extension().and_then(|e| e.to_str()) == Some(ext)
        })
        .collect();
    files.sort();
    files
}

fn norm_verdict_lines(raw: &str) -> Vec<String> {
    raw.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(str::to_string)
        .collect()
}

fn build_providers_fingerprint(dir: &Path, providers_path: Option<&Path>) -> String {
    let Some(pp) = providers_path else {
        return String::new();
    };
    let mut acc = fs::read_to_string(pp).unwrap_or_default();
    let mut rhai_files: Vec<PathBuf> = fs::read_dir(dir)
        .ok()
        .into_iter()
        .flatten()
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("rhai"))
        .collect();
    rhai_files.sort();
    for rf in rhai_files {
        let fname = rf.file_name().and_then(|n| n.to_str()).unwrap_or_default();
        acc.push_str("\n---RHAI:");
        acc.push_str(fname);
        acc.push_str("---\n");
        acc.push_str(&fs::read_to_string(&rf).unwrap_or_default());
    }
    sha256_hex(acc.as_bytes())
}

fn load_official_corpus(layout: &DogwoodCorpusLayout) -> Vec<OfficialCase> {
    let default_event_schema = fs::read_to_string(&layout.request_response_event_schema_path)
        .expect("read shared request_response.dwschema");
    let temporal_shared_schema = fs::read_to_string(&layout.temporal_shared_schema_path)
        .expect("read temporal_only/shared_schema.cedarschema");
    let provider_shared_schema = fs::read_to_string(&layout.provider_shared_schema_path)
        .expect("read provider_only/shared_schema.cedarschema");

    let mut cases = Vec::new();
    for group in CorpusGroup::ALL {
        let corpus_dir = layout.passing_dir.join(group.as_str()).join("corpus");
        let mut dirs: Vec<PathBuf> = fs::read_dir(&corpus_dir)
            .unwrap_or_else(|e| panic!("read_dir {} failed: {e}", group.as_str()))
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.is_dir())
            .collect();
        dirs.sort();

        for dir in dirs {
            let name = dir
                .file_name()
                .expect("case dir name")
                .to_string_lossy()
                .to_string();
            let case_id = format!("{}/{name}", group.as_str());

            let policy_files = read_sorted_files(&dir, "policy_", "dw");
            let policy_src = policy_files
                .iter()
                .map(|p| fs::read_to_string(p).expect("read policy_*.dw"))
                .collect::<Vec<_>>()
                .join("\n");

            let own_schema = dir.join("schema.cedarschema");
            let has_custom_schema = own_schema.exists();
            let schema_src = if has_custom_schema {
                fs::read_to_string(&own_schema).expect("read schema.cedarschema")
            } else {
                match group {
                    CorpusGroup::ProviderOnly => provider_shared_schema.clone(),
                    CorpusGroup::TemporalOnly | CorpusGroup::Mixed => {
                        temporal_shared_schema.clone()
                    }
                }
            };

            let own_event = dir.join("event.dwschema");
            let has_custom_event_schema = own_event.exists();
            let event_schema_src = if has_custom_event_schema {
                fs::read_to_string(&own_event).expect("read event.dwschema")
            } else {
                default_event_schema.clone()
            };

            let prov_file = dir.join("providers.json");
            let providers_path = prov_file.exists().then_some(prov_file);
            let providers_fingerprint =
                build_providers_fingerprint(&dir, providers_path.as_deref());
            let skip_validation_present = dir.join("skip_validation.txt").exists();

            let exact_policy_hash = sha256_hex(policy_src.trim().as_bytes());
            let norm_ws_policy_hash = sha256_hex(normalize_ws(&policy_src).as_bytes());
            let no_comment_policy_hash =
                sha256_hex(strip_line_comments_and_normalize_ws(&policy_src).as_bytes());
            let no_annotation_policy_hash =
                sha256_hex(strip_annotations_comments_and_normalize_ws(&policy_src).as_bytes());
            let bundle_key = format!(
                "{}|{}|{}|{}",
                sha256_hex(policy_src.as_bytes()),
                sha256_hex(schema_src.as_bytes()),
                sha256_hex(event_schema_src.as_bytes()),
                providers_fingerprint
            );
            let bundle_hash = sha256_hex(bundle_key.as_bytes());

            let mut traces = Vec::new();
            for trace_path in read_sorted_files(&dir, "trace_", "log") {
                let stem = trace_path
                    .file_stem()
                    .expect("trace stem")
                    .to_string_lossy()
                    .to_string();
                let index = stem.trim_start_matches("trace_").to_string();
                let expected_path = dir.join(format!("expected_{index}.out"));
                if expected_path.exists() {
                    let trace_log = fs::read_to_string(&trace_path).expect("read trace_*.log");
                    let expected_raw =
                        fs::read_to_string(&expected_path).expect("read expected_*.out");
                    traces.push(OfficialTrace {
                        index,
                        trace_log,
                        expected_lines: norm_verdict_lines(&expected_raw),
                    });
                }
            }

            cases.push(OfficialCase {
                group,
                case_id,
                policy_src,
                schema_src,
                event_schema_src,
                providers_path,
                skip_validation_present,
                exact_policy_hash,
                norm_ws_policy_hash,
                no_comment_policy_hash,
                no_annotation_policy_hash,
                bundle_hash,
                traces,
            });
        }
    }

    cases
}

#[derive(Debug, Clone, Deserialize)]
struct TutorialManifest {
    entries: Vec<TutorialEntry>,
}

#[derive(Debug, Clone, Deserialize)]
struct TutorialEntry {
    id: String,
    policy: String,
    source_group: String,
}

#[derive(Debug, Clone)]
struct DedupAndOverlapAudit {
    total_directories: usize,
    total_traces: usize,
    total_expected_verdicts: usize,
    tutorial_entries_checked: usize,
    json: JsonValue,
}

fn audit_dedup_and_tutorial_overlap(cases: &[OfficialCase]) -> DedupAndOverlapAudit {
    let mut total_traces = 0usize;
    let mut total_verdicts = 0usize;
    let mut all_exact = BTreeSet::new();
    let mut all_ws = BTreeSet::new();
    let mut all_nc = BTreeSet::new();
    let mut all_no_ann = BTreeSet::new();
    let mut all_bundles = BTreeSet::new();

    let mut by_ws: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut by_nc: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut by_no_ann: BTreeMap<&str, Vec<&str>> = BTreeMap::new();

    let mut per_group_json = BTreeMap::new();
    for group in CorpusGroup::ALL {
        let mut g_dirs = 0usize;
        let mut g_traces = 0usize;
        let mut g_verdicts = 0usize;
        let mut g_no_trace_dirs = 0usize;
        let mut g_exact = BTreeSet::new();
        let mut g_ws = BTreeSet::new();
        let mut g_nc = BTreeSet::new();
        let mut g_no_ann = BTreeSet::new();
        let mut g_bundles = BTreeSet::new();

        for c in cases.iter().filter(|c| c.group == group) {
            g_dirs += 1;
            if c.traces.is_empty() {
                g_no_trace_dirs += 1;
            }
            let c_traces = c.traces.len();
            let c_verdicts: usize = c.traces.iter().map(|t| t.expected_lines.len()).sum();
            g_traces += c_traces;
            g_verdicts += c_verdicts;
            total_traces += c_traces;
            total_verdicts += c_verdicts;

            g_exact.insert(c.exact_policy_hash.as_str());
            g_ws.insert(c.norm_ws_policy_hash.as_str());
            g_nc.insert(c.no_comment_policy_hash.as_str());
            g_no_ann.insert(c.no_annotation_policy_hash.as_str());
            g_bundles.insert(c.bundle_hash.as_str());

            all_exact.insert(c.exact_policy_hash.as_str());
            all_ws.insert(c.norm_ws_policy_hash.as_str());
            all_nc.insert(c.no_comment_policy_hash.as_str());
            all_no_ann.insert(c.no_annotation_policy_hash.as_str());
            all_bundles.insert(c.bundle_hash.as_str());

            by_ws
                .entry(c.norm_ws_policy_hash.as_str())
                .or_default()
                .push(c.case_id.as_str());
            by_nc
                .entry(c.no_comment_policy_hash.as_str())
                .or_default()
                .push(c.case_id.as_str());
            by_no_ann
                .entry(c.no_annotation_policy_hash.as_str())
                .or_default()
                .push(c.case_id.as_str());
        }

        per_group_json.insert(
            group.as_str().to_string(),
            json!({
                "directories": g_dirs,
                "directories_without_traces": g_no_trace_dirs,
                "unique_exact_trimmed_policies": g_exact.len(),
                "unique_normalized_ws_policies": g_ws.len(),
                "unique_comment_stripped_policies": g_nc.len(),
                "unique_annotation_stripped_policies": g_no_ann.len(),
                "unique_effective_bundles": g_bundles.len(),
                "paired_traces": g_traces,
                "expected_verdicts": g_verdicts,
            }),
        );
    }

    let tutorial_dir = external_tutorial_corpus_dir();
    let manifest_raw = fs::read_to_string(tutorial_dir.join("manifest.json"))
        .expect("read fixtures/external_aws_agentcore/manifest.json");
    let manifest: TutorialManifest =
        serde_json::from_str(&manifest_raw).expect("parse external tutorial manifest.json");

    let mut overlap_ws_entries = Vec::new();
    let mut overlap_nc_entries = Vec::new();
    let mut overlap_no_ann_entries = Vec::new();
    let mut matched_official_dirs_no_ann: BTreeSet<&str> = BTreeSet::new();
    for entry in &manifest.entries {
        let p_src = fs::read_to_string(tutorial_dir.join(&entry.policy))
            .unwrap_or_else(|e| panic!("read tutorial policy {}: {e}", entry.policy));
        let ws_h = sha256_hex(normalize_ws(&p_src).as_bytes());
        let nc_h = sha256_hex(strip_line_comments_and_normalize_ws(&p_src).as_bytes());
        let no_ann_h = sha256_hex(strip_annotations_comments_and_normalize_ws(&p_src).as_bytes());
        if let Some(matches) = by_ws.get(ws_h.as_str()) {
            overlap_ws_entries.push(json!({
                "tutorial_id": entry.id,
                "tutorial_source_group": entry.source_group,
                "match_kind": "whitespace_normalized_sha256",
                "official_corpus_dir": matches[0],
                "official_case_ids": matches,
            }));
        }
        if let Some(matches) = by_nc.get(nc_h.as_str()) {
            overlap_nc_entries.push(json!({
                "tutorial_id": entry.id,
                "tutorial_source_group": entry.source_group,
                "match_kind": "comment_stripped_whitespace_normalized_sha256",
                "official_corpus_dir": matches[0],
                "official_case_ids": matches,
            }));
        }
        if let Some(matches) = by_no_ann.get(no_ann_h.as_str()) {
            for &m in matches {
                matched_official_dirs_no_ann.insert(m);
            }
            overlap_no_ann_entries.push(json!({
                "tutorial_id": entry.id,
                "tutorial_source_group": entry.source_group,
                "match_kind": "annotation_comment_stripped_whitespace_normalized_sha256",
                "official_corpus_dir": matches[0],
                "official_case_ids": matches,
            }));
        }
    }

    let overlap_ws_count = overlap_ws_entries.len();
    let overlap_no_comment_count = overlap_nc_entries.len();
    let overlap_no_annotation_count = overlap_no_ann_entries.len();
    let distinct_from_43_tutorial_official_directories_count = cases
        .len()
        .saturating_sub(matched_official_dirs_no_ann.len());

    let json_val = json!({
        "strictly_separated_from_43_tutorial_corpus": true,
        "separation_note": "Official Dogwood 1.2.0 passing regression directories (temporal_only + mixed + provider_only) are evaluated and reported independently from the 43 tutorial/blog fixtures in fixtures/external_aws_agentcore/; annotation-stripped rule-body overlap is explicitly disclosed alongside literal and comment-stripped hashes.",
        "total_directories": cases.len(),
        "total_paired_traces": total_traces,
        "total_expected_verdicts": total_verdicts,
        "unique_exact_trimmed_policies_total": all_exact.len(),
        "unique_normalized_ws_policies_total": all_ws.len(),
        "unique_comment_stripped_policies_total": all_nc.len(),
        "unique_annotation_stripped_policies_total": all_no_ann.len(),
        "unique_effective_bundles_total": all_bundles.len(),
        "by_group": per_group_json,
        "tutorial_corpus_entries_checked": manifest.entries.len(),
        "overlap_with_43_tutorial_corpus_count": overlap_ws_count,
        "overlap_with_43_tutorial_corpus_comment_stripped_count": overlap_no_comment_count,
        "overlap_with_43_tutorial_corpus_annotation_stripped_count": overlap_no_annotation_count,
        "distinct_from_43_tutorial_official_directories_count": distinct_from_43_tutorial_official_directories_count,
        "overlap_entries": overlap_ws_entries,
        "overlap_entries_comment_stripped": overlap_nc_entries,
        "overlap_entries_annotation_stripped": overlap_no_ann_entries,
    });

    DedupAndOverlapAudit {
        total_directories: cases.len(),
        total_traces,
        total_expected_verdicts: total_verdicts,
        tutorial_entries_checked: manifest.entries.len(),
        json: json_val,
    }
}

// ---------------------------------------------------------------------------
// Section 2: Compilation, AST Structure Extraction & Routing Helpers
// ---------------------------------------------------------------------------

fn build_schemas_for_case(
    case: &OfficialCase,
) -> std::result::Result<(ServiceSchema, PolicySchema), String> {
    let policy_schema = PolicySchema::from_cedarschema_str(&case.schema_src)
        .map_err(|e| format!("PolicySchema parse error: {e}"))?;
    let mut svc_builder = ServiceSchema::builder().event_schema_str(&case.event_schema_src);
    if let Some(ref prov_path) = case.providers_path {
        let decls = ProviderDeclarations::from_json_file(prov_path)
            .map_err(|e| format!("ProviderDeclarations load error: {e}"))?;
        svc_builder = svc_builder.providers(decls);
    }
    let service_schema = svc_builder
        .build()
        .map_err(|e| format!("ServiceSchema build error: {e}"))?;
    Ok((service_schema, policy_schema))
}

fn compile_official_case(
    case: &OfficialCase,
    cfg: &AnalysisConfig,
) -> std::result::Result<CompiledDogwoodBundle, String> {
    let (service_schema, policy_schema) = build_schemas_for_case(case)?;
    CompiledDogwoodBundle::from_source(&case.policy_src, &service_schema, &policy_schema, cfg)
        .map_err(|e| e.to_string())
}

fn categorize_compile_failure(case: &OfficialCase, err_msg: &str) -> &'static str {
    let lower = err_msg.to_ascii_lowercase();
    if case.skip_validation_present && lower.contains("dogwood policy validation failed") {
        return "intentional_skip_validation_runtime_fixture";
    }
    if lower.contains("dogwood policy validation failed") {
        if lower.contains("exceeds the maximum allowed window") || lower.contains("max_window") {
            return "dogwood_validator_max_window_exceeded";
        }
        if lower.contains("does not vary with the current timepoint")
            || lower.contains("monitors nothing")
        {
            return "dogwood_validator_constant_temporal_conjunct";
        }
        if lower.contains("arithmetic") || lower.contains("experimental") {
            return "experimental_arithmetic_or_syntax";
        }
        if lower.contains("provider") {
            return "dogwood_validator_provider_error";
        }
        return "dogwood_validator_other";
    }
    if lower.contains("invalid temporal window") {
        return "invalid_temporal_window";
    }
    if lower.contains("arithmetic") || lower.contains("experimental") {
        return "experimental_arithmetic_or_syntax";
    }
    if lower.contains("providerdeclarations") || lower.contains("provider") {
        return "provider_declaration_or_extension_error";
    }
    if lower.contains("symcc") || lower.contains("symbolic compilation") {
        if lower.contains("datetime") || lower.contains("duration") {
            return "cedar_symcc_datetime_or_duration_unsupported";
        }
        if lower.contains("decimal") {
            return "cedar_symcc_decimal_unsupported";
        }
        if lower.contains("tag") {
            return "cedar_symcc_entity_tags_unsupported";
        }
        if lower.contains("action") && lower.contains("group") {
            return "cedar_symcc_action_group_unsupported";
        }
        return "cedar_symcc_unsupported_feature";
    }
    if lower.contains("emptyrequestenvs") || lower.contains("no applicable requestenv") {
        return "empty_request_envs";
    }
    if lower.contains("dogwood frontend") || lower.contains("parse") || lower.contains("lowering") {
        return "dogwood_frontend_parse_or_lowering_error";
    }
    "other_compile_error"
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

fn canonical_route_from_cert(cert: &TierCertificate) -> &'static str {
    match cert.tier {
        TierLevel::Tier0ZeroHistory => "Tier0ZeroHistory",
        TierLevel::Tier1AbstractOver => "Tier1AbstractOver",
        TierLevel::Tier2ExactDecidable => match cert.fragment {
            Some(DecidableFragment::FlatMultiplicity) => "FlatMultiplicity",
            Some(DecidableFragment::SmallTraceMem0 { .. }) => "SmallTraceMem0",
            Some(DecidableFragment::BapaDistinct { .. }) => "BapaDistinct",
            Some(DecidableFragment::PropositionalClockMonitor { .. }) => {
                "PropositionalClockMonitor"
            }
            Some(DecidableFragment::HorizonDensityBounded { .. }) => "HorizonDensityBounded",
            Some(DecidableFragment::ParikhTerminal { .. }) => "ParikhTerminal",
            Some(DecidableFragment::PropositionalAutomaton) => "PropositionalClockMonitor",
            None => "Tier3BoundedK",
        },
        TierLevel::Tier3BoundedK(_) => "Tier3BoundedK",
    }
}

fn canonical_route_from_scope(scope: &ProofScope) -> &'static str {
    match scope.tier_used {
        TierLevel::Tier0ZeroHistory => "Tier0ZeroHistory",
        TierLevel::Tier1AbstractOver => "Tier1AbstractOver",
        TierLevel::Tier2ExactDecidable => match &scope.bound_certificate {
            Some(
                BoundCertificate::IntegerCone { .. }
                | BoundCertificate::ConvexBox { .. }
                | BoundCertificate::ExistsCountFinite { .. },
            ) => "FlatMultiplicity",
            Some(BoundCertificate::SmallTraceMem0 { .. }) => "SmallTraceMem0",
            Some(BoundCertificate::BapaDistinct { .. }) => "BapaDistinct",
            Some(BoundCertificate::ClockMonitorDta { .. }) => "PropositionalClockMonitor",
            Some(BoundCertificate::HorizonDensity { .. }) => "HorizonDensityBounded",
            Some(BoundCertificate::ParikhTerminal { .. }) => "ParikhTerminal",
            Some(BoundCertificate::ZeroHistory) => "Tier0ZeroHistory",
            Some(BoundCertificate::BoundedFallback { .. }) | None => "Tier3BoundedK",
        },
        TierLevel::Tier3BoundedK(_) => "Tier3BoundedK",
    }
}

fn init_canonical_route_map() -> BTreeMap<String, usize> {
    let mut m = BTreeMap::new();
    for k in CANONICAL_ROUTE_KEYS {
        m.insert(k.to_string(), 0);
    }
    m
}

fn bundle_provider_tier_summary(
    bundle: &CompiledDogwoodBundle,
    cfg: &AnalysisConfig,
) -> (bool, ProviderModelTier) {
    let has_providers = bundle.lowered().provider_fields().next().is_some();
    if !has_providers {
        return (false, ProviderModelTier::None);
    }
    let mut saw_exact = false;
    let mut saw_uninterpreted = false;
    let mut saw_contract = false;
    for env_bundle in bundle.envs() {
        match bundle_env_provider_tier(bundle, env_bundle, cfg) {
            ProviderModelTier::None => {}
            ProviderModelTier::ExactKnown => saw_exact = true,
            ProviderModelTier::PointRefined | ProviderModelTier::UninterpretedCongruence => {
                saw_uninterpreted = true
            }
            ProviderModelTier::ContractOverApprox => saw_contract = true,
        }
    }
    let tier = if saw_contract {
        ProviderModelTier::ContractOverApprox
    } else if saw_uninterpreted {
        ProviderModelTier::UninterpretedCongruence
    } else if saw_exact {
        ProviderModelTier::ExactKnown
    } else {
        ProviderModelTier::None
    };
    (true, tier)
}

fn provider_tier_label(t: ProviderModelTier) -> &'static str {
    match t {
        ProviderModelTier::None => "None",
        ProviderModelTier::ExactKnown => "PureCompiledSmt",
        ProviderModelTier::UninterpretedCongruence => "UninterpretedCongruence",
        ProviderModelTier::ContractOverApprox => "ContractOverApprox",
        ProviderModelTier::PointRefined => "PointRefined",
    }
}

#[derive(Debug, Clone)]
struct PolicyStructuralFeatures {
    rule_count: usize,
    temporal_leaf_count: usize,
    provider_field_count: usize,
    env_count: usize,
    has_providers: bool,
    provider_tier: ProviderModelTier,
    has_cross_event_binding: bool,
    has_nested_temporal: bool,
    is_multi_rule: bool,
    max_temporal_depth: usize,
    operator_tags: BTreeSet<String>,
    primary_operator: String,
}

#[derive(Default)]
struct AstWalkAcc {
    operator_tags: BTreeSet<String>,
    max_temporal_depth: usize,
    has_cross_event_binding: bool,
    /// Map of bound non-timepoint variable name -> (bind_temporal_depth, predicate_sites, cross_depth_used)
    binder_stats: BTreeMap<String, (usize, usize, bool)>,
    /// Variables currently in scope with their binding temporal depth and whether they are Timepoint.
    scope_stack: Vec<(String, usize, bool)>,
}

impl AstWalkAcc {
    fn record_var_use(&mut self, name: &str, current_depth: usize, in_predicate: bool) {
        if let Some((bind_depth, is_tp)) = self
            .scope_stack
            .iter()
            .rev()
            .find(|(n, _, _)| n == name)
            .map(|(_, d, tp)| (*d, *tp))
        {
            if is_tp {
                return;
            }
            let entry = self
                .binder_stats
                .entry(format!("{name}@{bind_depth}"))
                .or_insert((bind_depth, 0, false));
            if in_predicate {
                entry.1 += 1;
            }
            if current_depth != bind_depth {
                entry.2 = true;
            }
        }
    }

    fn walk_term(&mut self, term: &TemporalTerm, depth: usize, in_predicate: bool) {
        match term {
            TemporalTerm::Var(name) => self.record_var_use(name, depth, in_predicate),
            TemporalTerm::Array(items) => {
                for it in items {
                    self.walk_term(it, depth, in_predicate);
                }
            }
            TemporalTerm::Arith { left, right, .. } => {
                self.operator_tags.insert("arithmetic".to_string());
                self.walk_term(left, depth, in_predicate);
                self.walk_term(right, depth, in_predicate);
            }
            TemporalTerm::Agg(agg) => self.walk_agg(agg, depth),
            _ => {}
        }
    }

    fn walk_agg(&mut self, agg: &AggExpr, depth: usize) {
        let base_len = self.scope_stack.len();
        match &agg.kind {
            AggExprKind::Count { for_vars, body } => {
                let has_tp = for_vars
                    .iter()
                    .any(|v| v.ty.render().eq_ignore_ascii_case("Timepoint"));
                if has_tp {
                    self.operator_tags.insert("count".to_string());
                } else {
                    self.operator_tags.insert("count_distinct".to_string());
                }
                for v in for_vars {
                    let is_tp = v.ty.render().eq_ignore_ascii_case("Timepoint");
                    self.scope_stack.push((v.name().to_string(), depth, is_tp));
                }
                self.walk_cond(body, depth);
            }
            AggExprKind::Sum {
                bound_var: _,
                for_vars,
                body,
            } => {
                self.operator_tags.insert("sum".to_string());
                for v in for_vars {
                    let is_tp = v.ty.render().eq_ignore_ascii_case("Timepoint");
                    self.scope_stack.push((v.name().to_string(), depth, is_tp));
                }
                self.walk_cond(body, depth);
            }
            AggExprKind::Call(_) => {
                self.operator_tags.insert("agg_call".to_string());
            }
        }
        self.scope_stack.truncate(base_len);
    }

    fn walk_cond(&mut self, cond: &Condition, depth: usize) {
        if depth > self.max_temporal_depth {
            self.max_temporal_depth = depth;
        }
        match &cond.kind {
            ConditionKind::And { left, right } | ConditionKind::Or { left, right } => {
                self.walk_cond(left, depth);
                self.walk_cond(right, depth);
            }
            ConditionKind::Not { inner } => {
                self.walk_cond(inner, depth);
            }
            ConditionKind::Formerly { body, .. } => {
                self.operator_tags.insert("formerly".to_string());
                self.walk_cond(body, depth + 1);
            }
            ConditionKind::Previous { body, .. } => {
                self.operator_tags.insert("previous".to_string());
                self.walk_cond(body, depth + 1);
            }
            ConditionKind::Since { left, right, .. } => {
                self.operator_tags.insert("since".to_string());
                self.walk_cond(left, depth + 1);
                self.walk_cond(right, depth + 1);
            }
            ConditionKind::Predicate(pred) => {
                for arg in &pred.args {
                    self.walk_term(&arg.value, depth, true);
                }
            }
            ConditionKind::Comparison { left, right, .. } => {
                self.walk_term(left, depth, false);
                self.walk_term(right, depth, false);
            }
            ConditionKind::Exists { var, body } => {
                self.operator_tags.insert("exists".to_string());
                let is_tp = var.ty.render().eq_ignore_ascii_case("Timepoint");
                self.scope_stack
                    .push((var.name().to_string(), depth, is_tp));
                self.walk_cond(body, depth);
                self.scope_stack.pop();
            }
            ConditionKind::Tp { .. }
            | ConditionKind::Call(_)
            | ConditionKind::SigilRef { .. }
            | ConditionKind::Refine { .. } => {}
        }
    }

    fn finalize(mut self) -> Self {
        for &(_bind_depth, pred_sites, cross_depth) in self.binder_stats.values() {
            if pred_sites >= 2 || (pred_sites >= 1 && cross_depth) {
                self.has_cross_event_binding = true;
            }
        }
        self
    }
}

fn extract_structural_features(
    bundle: &CompiledDogwoodBundle,
    cfg: &AnalysisConfig,
) -> PolicyStructuralFeatures {
    let rule_count = bundle.lowered().as_cedar().policies().count();
    let temporal_leaf_count = bundle.executable_leaves().len();
    let provider_field_count = bundle.lowered().provider_fields().count();
    let env_count = bundle.envs().len();
    let (has_providers, provider_tier) = bundle_provider_tier_summary(bundle, cfg);

    // Inspect nonrelativized (authored) temporal leaves so pin-relativization does not inflate
    // cross-event binding counts.
    let mut acc = AstWalkAcc::default();
    for field in bundle.lowered().nonrelativized_temporal_fields() {
        acc.walk_cond(&field.condition.condition, 0);
    }
    let acc = acc.finalize();

    let mut operator_tags = acc.operator_tags;
    if has_providers {
        operator_tags.insert("provider".to_string());
    }
    if temporal_leaf_count == 0 && !has_providers {
        operator_tags.insert("pure_cedar".to_string());
    }

    let primary_operator = if operator_tags.contains("count_distinct") {
        "count_distinct"
    } else if operator_tags.contains("sum") {
        "sum"
    } else if operator_tags.contains("count") {
        "count"
    } else if operator_tags.contains("since") {
        "since"
    } else if operator_tags.contains("previous") {
        "previous"
    } else if operator_tags.contains("formerly") {
        "formerly"
    } else if has_providers {
        "provider"
    } else {
        "pure_cedar"
    }
    .to_string();

    PolicyStructuralFeatures {
        rule_count,
        temporal_leaf_count,
        provider_field_count,
        env_count,
        has_providers,
        provider_tier,
        has_cross_event_binding: acc.has_cross_event_binding,
        has_nested_temporal: acc.max_temporal_depth >= 2,
        is_multi_rule: rule_count >= 2,
        max_temporal_depth: acc.max_temporal_depth,
        operator_tags,
        primary_operator,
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

fn classify_ceiling_rejection(err: &str) -> &'static str {
    let lower = err.to_ascii_lowercase();
    if lower.contains("not an unbounded global proof") {
        if lower.contains("contractoverapprox") {
            "non_unbounded_contract_over_approx_provider"
        } else if lower.contains("tier3boundedk") || lower.contains("boundedfallback") {
            "non_unbounded_tier3_bounded_fallback"
        } else {
            "non_unbounded_proof_scope"
        }
    } else if lower.contains("single_parent_axioms") {
        "single_parent_axioms_required"
    } else if lower.contains("lacks proof_scope") {
        "missing_proof_scope_non_top"
    } else if lower.contains("strict cedar validation failed") {
        "strict_cedar_validation_failed"
    } else if lower.contains("sa failed") {
        "sa_error_before_ceiling"
    } else {
        "other_ceiling_error"
    }
}

// ---------------------------------------------------------------------------
// Section 3: Stage 2 Trace Replay, Ceiling Soundness & SA Coverage Matcher
// ---------------------------------------------------------------------------

struct RecordingTemporalEngine {
    inner: InMemoryTemporalEngine,
    last_bindings: Arc<Mutex<TemporalBindings>>,
}

impl RecordingTemporalEngine {
    fn new(shared: Arc<Mutex<TemporalBindings>>) -> Self {
        Self {
            inner: InMemoryTemporalEngine::new(),
            last_bindings: shared,
        }
    }
}

impl TemporalEngine for RecordingTemporalEngine {
    fn prepare(
        &mut self,
        leaves: &[TemporalField],
        schema: &dogwood_language::cedar::Schema,
        events: &[dogwood_language::EventSignature],
    ) -> std::result::Result<(), dogwood_language::Error> {
        self.inner.prepare(leaves, schema, events)
    }

    fn observe(&mut self, event: &Event) {
        self.inner.observe(event);
    }

    fn try_observe(&mut self, event: &Event) -> std::result::Result<(), Rejection> {
        self.inner.try_observe(event)
    }

    fn set_generation(&mut self, generation: u64) {
        self.inner.set_generation(generation);
    }

    fn evaluate(&mut self) -> std::result::Result<TemporalBindings, String> {
        let bindings = self.inner.evaluate()?;
        if let Ok(mut guard) = self.last_bindings.lock() {
            *guard = bindings.clone();
        }
        Ok(bindings)
    }

    fn supports_partitioning(&self) -> bool {
        self.inner.supports_partitioning()
    }

    fn set_partition_keys(&mut self, keys: &[PartitionKey]) {
        self.inner.set_partition_keys(keys);
    }

    fn set_authored_leaves(&mut self, authored: &[TemporalField]) {
        self.inner.set_authored_leaves(authored);
    }

    fn supports_policy_update(&self) -> bool {
        self.inner.supports_policy_update()
    }
}

// Temporal dimension label back-mapper mirroring `sa/temporal_lattice.rs` so Stage 2 verifies
// exact `Sigma_cond` temporal predicates against native Dogwood leaf bindings.

#[derive(Debug, Clone)]
struct TemporalAggLeafSpec {
    leaf_id: String,
    op: CmpOp,
    lit: i64,
    non_negative: bool,
}

#[derive(Debug, Clone)]
struct TemporalWinLeafSpec {
    leaf_id: String,
    window_secs: u64,
    negated: bool,
}

#[derive(Debug, Clone)]
enum TemporalDimSpec {
    AggInterval(Vec<TemporalAggLeafSpec>),
    Window(Vec<TemporalWinLeafSpec>),
    DirectLeaf(String),
}

fn strip_leading_nots_local(mut cond: &Condition) -> (&Condition, bool) {
    let mut neg = false;
    while let ConditionKind::Not { inner } = &cond.kind {
        cond = inner.as_ref();
        neg = !neg;
    }
    (cond, neg)
}

fn flip_cmp_local(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
        other => other,
    }
}

fn negate_cmp_local(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::NotEq,
        CmpOp::NotEq => CmpOp::Eq,
        CmpOp::Lt => CmpOp::Ge,
        CmpOp::Le => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Le,
        CmpOp::Ge => CmpOp::Lt,
    }
}

fn eval_int_cmp_local(lhs: i128, op: CmpOp, rhs: i128) -> bool {
    match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::NotEq => lhs != rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    }
}

fn within_concrete_u64_local(spec: &WithinSpec) -> Option<u64> {
    let WithinSpec::Concrete(iv) = spec else {
        return None;
    };
    let secs = iv.checked_seconds()?;
    if secs <= 0 {
        None
    } else {
        u64::try_from(secs).ok()
    }
}

fn match_agg_eq_var_local<'a>(cond: &'a Condition, var_name: &str) -> Option<&'a AggExpr> {
    let ConditionKind::Comparison {
        op: CmpOp::Eq,
        left,
        right,
    } = &cond.kind
    else {
        return None;
    };
    match (left, right) {
        (TemporalTerm::Agg(a), TemporalTerm::Var(v)) if v == var_name => Some(a.as_ref()),
        (TemporalTerm::Var(v), TemporalTerm::Agg(a)) if v == var_name => Some(a.as_ref()),
        _ => None,
    }
}

fn match_var_cmp_int_local(cond: &Condition, var_name: &str) -> Option<(CmpOp, i64)> {
    let ConditionKind::Comparison { op, left, right } = &cond.kind else {
        return None;
    };
    match (left, right) {
        (TemporalTerm::Var(v), TemporalTerm::Integer(n)) if v == var_name => Some((*op, *n)),
        (TemporalTerm::Integer(n), TemporalTerm::Var(v)) if v == var_name => {
            Some((flip_cmp_local(*op), *n))
        }
        _ => None,
    }
}

fn extract_agg_cmp_local(cond: &Condition) -> Option<(&AggExpr, CmpOp, i64)> {
    match &cond.kind {
        ConditionKind::Comparison { op, left, right } => match (left, right) {
            (TemporalTerm::Agg(agg), TemporalTerm::Integer(n)) => Some((agg, *op, *n)),
            (TemporalTerm::Integer(n), TemporalTerm::Agg(agg)) => {
                Some((agg, flip_cmp_local(*op), *n))
            }
            _ => None,
        },
        ConditionKind::Exists { var, body } => {
            let ConditionKind::And { left, right } = &body.kind else {
                return None;
            };
            let name = var.name();
            if let (Some(agg), Some((op, lit))) = (
                match_agg_eq_var_local(left, name),
                match_var_cmp_int_local(right, name),
            ) {
                Some((agg, op, lit))
            } else if let (Some(agg), Some((op, lit))) = (
                match_agg_eq_var_local(right, name),
                match_var_cmp_int_local(left, name),
            ) {
                Some((agg, op, lit))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn lookup_alpha_var_local(env: &[String], name: &str) -> String {
    env.iter()
        .rposition(|bound| bound == name)
        .map_or_else(|| name.to_string(), |idx| format!("_bv{idx}"))
}

fn canonical_agg_sig_local(agg: &AggExpr, env: &mut Vec<String>) -> String {
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            let base = env.len();
            let mut vs = Vec::with_capacity(for_vars.len());
            for (offset, v) in for_vars.iter().enumerate() {
                env.push(v.name().to_string());
                vs.push(format!("_bv{}:{}", base + offset, v.ty.render()));
            }
            let body_sig = canonical_cond_sig_local(body, env);
            env.truncate(base);
            format!("cnt[{}]({})", vs.join(","), body_sig)
        }
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            let base = env.len();
            let mut vs = Vec::with_capacity(for_vars.len());
            for (offset, v) in for_vars.iter().enumerate() {
                env.push(v.name().to_string());
                vs.push(format!("_bv{}:{}", base + offset, v.ty.render()));
            }
            let bv_sig = lookup_alpha_var_local(env, bound_var.name());
            let body_sig = canonical_cond_sig_local(body, env);
            env.truncate(base);
            format!("sum({bv_sig})[{}]({body_sig})", vs.join(","))
        }
        AggExprKind::Call(c) => format!("call({})", c.name),
    }
}

fn canonical_pred_sig_local(p: &Predicate, env: &mut Vec<String>) -> String {
    let mut args: Vec<String> = p
        .args
        .iter()
        .map(|a| format!("{}={}", a.name, canonical_term_sig_local(&a.value, env)))
        .collect();
    args.sort();
    format!(
        "{}::{}::{}[{}]",
        p.namespace.join("::"),
        p.action,
        p.kind,
        args.join(",")
    )
}

fn canonical_term_sig_local(term: &TemporalTerm, env: &mut Vec<String>) -> String {
    match term {
        TemporalTerm::Var(name) => format!("Var({})", lookup_alpha_var_local(env, name)),
        TemporalTerm::Array(items) => {
            let elems: Vec<String> = items
                .iter()
                .map(|it| canonical_term_sig_local(it, env))
                .collect();
            format!("[{}]", elems.join(","))
        }
        TemporalTerm::Agg(agg) => canonical_agg_sig_local(agg, env),
        TemporalTerm::Arith { op, left, right } => format!(
            "({op:?} {} {})",
            canonical_term_sig_local(left, env),
            canonical_term_sig_local(right, env)
        ),
        other => format!("{other:?}"),
    }
}

fn canonical_cond_sig_local(cond: &Condition, env: &mut Vec<String>) -> String {
    match &cond.kind {
        ConditionKind::Predicate(p) => canonical_pred_sig_local(p, env),
        ConditionKind::And { left, right } => format!(
            "(&& {} {})",
            canonical_cond_sig_local(left, env),
            canonical_cond_sig_local(right, env)
        ),
        ConditionKind::Or { left, right } => format!(
            "(|| {} {})",
            canonical_cond_sig_local(left, env),
            canonical_cond_sig_local(right, env)
        ),
        ConditionKind::Not { inner } => format!("(! {})", canonical_cond_sig_local(inner, env)),
        ConditionKind::Formerly { within, body } => format!(
            "(F {:?} {})",
            within_concrete_u64_local(within),
            canonical_cond_sig_local(body, env)
        ),
        ConditionKind::Previous { within, body } => format!(
            "(P {:?} {})",
            within_concrete_u64_local(within),
            canonical_cond_sig_local(body, env)
        ),
        ConditionKind::Since {
            left,
            within,
            right,
        } => format!(
            "(S {:?} {} {})",
            within_concrete_u64_local(within),
            canonical_cond_sig_local(left, env),
            canonical_cond_sig_local(right, env)
        ),
        ConditionKind::Comparison { op, left, right } => format!(
            "({op:?} {} {})",
            canonical_term_sig_local(left, env),
            canonical_term_sig_local(right, env)
        ),
        ConditionKind::Tp { var } => format!("(tp {})", lookup_alpha_var_local(env, var.name())),
        ConditionKind::Exists { var, body } => {
            let idx = env.len();
            env.push(var.name().to_string());
            let body_sig = canonical_cond_sig_local(body, env);
            env.pop();
            format!("(E _bv{idx}:{} {body_sig})", var.ty.render())
        }
        other => format!("{other:?}"),
    }
}

fn short_cond_label_local(cond: &Condition) -> String {
    match &cond.kind {
        ConditionKind::Predicate(p) => format!("{}::{}", p.action, p.kind),
        ConditionKind::Formerly { within, body } => {
            let w = within_concrete_u64_local(within).unwrap_or(0);
            format!("{}@{w}s", short_cond_label_local(body))
        }
        ConditionKind::And { left, right } => {
            if matches!(left.kind, ConditionKind::Tp { .. }) {
                short_cond_label_local(right)
            } else if matches!(right.kind, ConditionKind::Tp { .. }) {
                short_cond_label_local(left)
            } else {
                format!(
                    "{}&&{}",
                    short_cond_label_local(left),
                    short_cond_label_local(right)
                )
            }
        }
        ConditionKind::Not { inner } => format!("!{}", short_cond_label_local(inner)),
        _ => "cond".to_string(),
    }
}

fn short_agg_label_local(agg: &AggExpr) -> String {
    match &agg.kind {
        AggExprKind::Count { body, .. } => format!("count({})", short_cond_label_local(body)),
        AggExprKind::Sum {
            bound_var, body, ..
        } => format!(
            "sum({}, {})",
            bound_var.name(),
            short_cond_label_local(body)
        ),
        AggExprKind::Call(c) => c.name.clone(),
    }
}

fn agg_group_emits_lattice(items: &[TemporalAggLeafSpec]) -> bool {
    let mut cuts = BTreeSet::new();
    for item in items {
        let v = i128::from(item.lit);
        match item.op {
            CmpOp::Lt | CmpOp::Ge => {
                cuts.insert(v);
            }
            CmpOp::Le | CmpOp::Gt => {
                cuts.insert(v + 1);
            }
            CmpOp::Eq | CmpOp::NotEq => {
                cuts.insert(v);
                cuts.insert(v + 1);
            }
        }
    }
    let non_neg = items.iter().all(|g| g.non_negative);
    let cut_vec: Vec<i128> = cuts.into_iter().filter(|&c| !non_neg || c > 0).collect();
    if cut_vec.is_empty() {
        return false;
    }
    let mut sigs = BTreeSet::new();
    for idx in 0..=cut_vec.len() {
        let lo = if idx == 0 {
            if non_neg { Some(0) } else { None }
        } else {
            Some(cut_vec[idx - 1])
        };
        let hi = cut_vec.get(idx).copied();
        let sample = match (lo, hi) {
            (Some(l), _) => l,
            (None, Some(h)) => h - 1,
            (None, None) => 0,
        };
        let sig: Vec<bool> = items
            .iter()
            .map(|it| eval_int_cmp_local(sample, it.op, i128::from(it.lit)))
            .collect();
        sigs.insert(sig);
    }
    sigs.len() >= 2
}

fn build_env_temporal_dim_specs(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    clock: ClockDiscipline,
) -> BTreeMap<String, TemporalDimSpec> {
    let TermType::Record { rty } = env_bundle.symenv().request.context.type_of() else {
        return BTreeMap::new();
    };
    let mut agg_groups: BTreeMap<String, (String, Vec<TemporalAggLeafSpec>)> = BTreeMap::new();
    let mut win_groups: BTreeMap<String, (String, Vec<TemporalWinLeafSpec>)> = BTreeMap::new();
    let mut fallback: Vec<&ExecutableTemporalLeaf> = Vec::new();

    for leaf in bundle.executable_leaves() {
        if !rty.contains_key(leaf.id.as_str()) {
            continue;
        }
        let (cond, neg) = strip_leading_nots_local(&leaf.condition);
        if let Some((agg, mut op, lit)) = extract_agg_cmp_local(cond) {
            if neg {
                op = negate_cmp_local(op);
            }
            let agg_key = canonical_agg_sig_local(agg, &mut Vec::new());
            let label = short_agg_label_local(agg);
            let non_negative = matches!(&agg.kind, AggExprKind::Count { .. });
            agg_groups
                .entry(agg_key)
                .or_insert_with(|| (label, Vec::new()))
                .1
                .push(TemporalAggLeafSpec {
                    leaf_id: leaf.id.clone(),
                    op,
                    lit,
                    non_negative,
                });
            continue;
        }
        let allow_mono_ordered = clock != ClockDiscipline::Arrival || !leaf.relativized;
        let win_match = match &cond.kind {
            ConditionKind::Formerly { within, body } => {
                within_concrete_u64_local(within).map(|w| {
                    (
                        format!("F|{}", canonical_cond_sig_local(body, &mut Vec::new())),
                        format!("formerly({})", short_cond_label_local(body)),
                        w,
                    )
                })
            }
            ConditionKind::Previous { within, body } if allow_mono_ordered => {
                within_concrete_u64_local(within).map(|w| {
                    (
                        format!("P|{}", canonical_cond_sig_local(body, &mut Vec::new())),
                        format!("previous({})", short_cond_label_local(body)),
                        w,
                    )
                })
            }
            ConditionKind::Since {
                left,
                within,
                right,
            } if allow_mono_ordered => within_concrete_u64_local(within).map(|w| {
                (
                    format!(
                        "S|{}|{}",
                        canonical_cond_sig_local(left, &mut Vec::new()),
                        canonical_cond_sig_local(right, &mut Vec::new())
                    ),
                    format!(
                        "since({},{})",
                        short_cond_label_local(left),
                        short_cond_label_local(right)
                    ),
                    w,
                )
            }),
            _ => None,
        };
        if let Some((gkey, prefix, w)) = win_match {
            win_groups
                .entry(gkey)
                .or_insert_with(|| (prefix, Vec::new()))
                .1
                .push(TemporalWinLeafSpec {
                    leaf_id: leaf.id.clone(),
                    window_secs: w,
                    negated: neg,
                });
            continue;
        }
        fallback.push(leaf);
    }

    let mut ordered: Vec<(String, TemporalDimSpec)> = Vec::new();
    for (_, (label, items)) in agg_groups {
        if agg_group_emits_lattice(&items) {
            ordered.push((
                format!("temporal:{label}"),
                TemporalDimSpec::AggInterval(items),
            ));
        }
    }
    for (_, (prefix, items)) in win_groups {
        let distinct_wins: BTreeSet<u64> = items.iter().map(|i| i.window_secs).collect();
        let key = if distinct_wins.len() >= 2 {
            format!("temporal:{prefix}")
        } else {
            let w = *distinct_wins.iter().next().unwrap_or(&0);
            format!("temporal:{prefix}@{w}s")
        };
        ordered.push((key, TemporalDimSpec::Window(items)));
    }
    for leaf in fallback {
        ordered.push((
            format!("temporal:{}", leaf.id),
            TemporalDimSpec::DirectLeaf(leaf.id.clone()),
        ));
    }

    let mut used = BTreeSet::new();
    let mut next_suffix: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = BTreeMap::new();
    for (mut key, spec) in ordered {
        if !used.insert(key.clone()) {
            let base = key.clone();
            let counter = next_suffix.entry(base.clone()).or_insert(2);
            let mut cand = format!("{base}#{counter}");
            while !used.insert(cand.clone()) {
                *counter += 1;
                cand = format!("{base}#{counter}");
            }
            *counter += 1;
            key = cand;
        }
        out.insert(key, spec);
    }
    out
}

fn compile_temporal_pred_checks(
    key: &str,
    label: &str,
    specs: &BTreeMap<String, TemporalDimSpec>,
) -> Vec<(String, bool)> {
    if label == TOP_LABEL || label == "any" {
        return Vec::new();
    }
    let Some(spec) = specs.get(key) else {
        panic!("Unable to locate temporal dimension `{key}` (label=`{label}`)");
    };
    match spec {
        TemporalDimSpec::DirectLeaf(lid) => match label {
            "true" => vec![(lid.clone(), true)],
            "false" => vec![(lid.clone(), false)],
            other => panic!("Unrecognized DirectLeaf temporal label `{key}` -> `{other}`"),
        },
        TemporalDimSpec::Window(items) => {
            let (want_pos, win_str) = if let Some(rest) = label.strip_prefix("!within ") {
                (false, rest)
            } else if let Some(rest) = label.strip_prefix("within ") {
                (true, rest)
            } else {
                panic!("Unrecognized Window temporal label `{key}` -> `{label}`");
            };
            let w: u64 = win_str
                .strip_suffix('s')
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or_else(|| panic!("Invalid window seconds in `{key}` -> `{label}`"));
            items
                .iter()
                .filter(|it| it.window_secs == w)
                .map(|it| {
                    let expected = if want_pos { !it.negated } else { it.negated };
                    (it.leaf_id.clone(), expected)
                })
                .collect()
        }
        TemporalDimSpec::AggInterval(items) => {
            let first_branch = label.split(" || ").next().unwrap_or(label).trim();
            let sample: i128 = if let Some(h) = first_branch.strip_prefix("< ") {
                h.parse::<i128>().expect("parse < bound") - 1
            } else if let Some(l) = first_branch.strip_prefix(">= ") {
                l.parse::<i128>().expect("parse >= bound")
            } else if let Some(v) = first_branch.strip_prefix("== ") {
                v.parse::<i128>().expect("parse == bound")
            } else if let Some(body) = first_branch
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(')'))
            {
                let (lo, _hi) = body.split_once(", ").expect("parse [lo, hi)");
                lo.parse::<i128>().expect("parse interval lo")
            } else {
                panic!("Unrecognized AggInterval temporal label `{key}` -> `{label}`");
            };
            items
                .iter()
                .map(|it| {
                    (
                        it.leaf_id.clone(),
                        eval_int_cmp_local(sample, it.op, i128::from(it.lit)),
                    )
                })
                .collect()
        }
    }
}

struct CompiledCubeMatcher {
    static_pset: CedarPolicySet,
    temporal_checks: Vec<(String, bool)>,
}

struct CompiledSummaryMatcher {
    by_action: BTreeMap<String, Vec<CompiledCubeMatcher>>,
}

impl CompiledSummaryMatcher {
    fn compile(
        bundle: &CompiledDogwoodBundle,
        results: &[AccessSummaryResult],
        cfg: &AnalysisConfig,
    ) -> std::result::Result<Self, String> {
        let mut by_action: BTreeMap<String, Vec<CompiledCubeMatcher>> = BTreeMap::new();
        for res in results {
            let env_bundle = bundle.envs().iter().find(|e| *e.env_summary() == res.env);
            let temporal_specs = env_bundle
                .map(|eb| build_env_temporal_dim_specs(bundle, eb, cfg.clock))
                .unwrap_or_default();
            let entry = by_action.entry(res.env.action.clone()).or_default();
            for cube in &res.cubes {
                let single_res = AccessSummaryResult {
                    env: res.env.clone(),
                    sigma_kind: SigmaKind::May,
                    dimensions: res.dimensions.clone(),
                    cubes: vec![SummaryCube {
                        temporal_predicates: BTreeMap::new(),
                        ..cube.clone()
                    }],
                    queries_used: 0,
                    truncated: false,
                    global_minimality_certified: true,
                    proof_scope: Some(ProofScope::from_config(
                        cfg,
                        ProviderModelTier::None,
                        TierLevel::Tier0ZeroHistory,
                    )),
                    single_parent_axioms: Vec::new(),
                    required_entity_attr_has_tests: Vec::new(),
                    minimality_cert: None,
                };
                let static_src = export_ceiling(&[single_res])
                    .map_err(|e| format!("export single-cube matcher failed: {e}"))?;
                let static_pset = CedarPolicySet::from_str(&static_src)
                    .map_err(|e| format!("parse single-cube matcher failed: {e}"))?;
                let mut temporal_checks = Vec::new();
                for (tk, tl) in &cube.temporal_predicates {
                    temporal_checks.extend(compile_temporal_pred_checks(tk, tl, &temporal_specs));
                }
                entry.push(CompiledCubeMatcher {
                    static_pset,
                    temporal_checks,
                });
            }
        }
        Ok(Self { by_action })
    }

    fn covers(
        &self,
        lowered: &LoweredPolicySet,
        ev: &Event,
        leaf_bindings: &TemporalBindings,
    ) -> std::result::Result<(bool, bool), String> {
        let (req, entities) = lowered.decision_request(ev)?;
        let action_uid = req.action().map(ToString::to_string).unwrap_or_else(|| {
            if ev.namespace().is_empty() {
                format!("Action::\"{}\"", ev.action())
            } else {
                format!("{}::\"{}\"", ev.namespace().join("::"), ev.action())
            }
        });
        let Some(cubes) = self.by_action.get(&action_uid) else {
            return Ok((false, false));
        };
        let auth = CedarAuthorizer::new();
        let has_temporal_predicates = cubes.iter().any(|c| !c.temporal_checks.is_empty());
        let covered = cubes.iter().any(|c| {
            auth.is_authorized(&req, &c.static_pset, &entities)
                .decision()
                == CedarDecision::Allow
                && c.temporal_checks
                    .iter()
                    .all(|(lid, exp)| leaf_bindings.get(lid).copied() == Some(*exp))
        });
        Ok((covered, has_temporal_predicates))
    }
}

// ---------------------------------------------------------------------------
// Section 4: Stage 1 Data Structures & Execution
// ---------------------------------------------------------------------------

#[derive(Clone)]
struct CachedStage1Summary {
    may_results: Vec<AccessSummaryResult>,
    ceiling_exported: bool,
    ceiling_strict_valid: bool,
    ceiling_pset: Option<CedarPolicySet>,
    ceiling_rejection_category: Option<String>,
    executed_routes: BTreeMap<String, usize>,
}

struct Stage1CaseRecord {
    case_idx: usize,
    compiled: bool,
    compile_error: Option<String>,
    unsupported_category: Option<String>,
    cert: Option<TierCertificate>,
    features: Option<PolicyStructuralFeatures>,
    canonical_route: Option<String>,
}

struct Stage1Output {
    records: Vec<Stage1CaseRecord>,
    compiled_bundles: BTreeMap<String, Arc<CompiledDogwoodBundle>>,
    cached_summaries: BTreeMap<String, CachedStage1Summary>,
    bundle_elapsed_ms: BTreeMap<String, f64>,
    summary_json: JsonValue,
}

async fn run_stage1_for_cases(
    cases: &[OfficialCase],
    cfg: &AnalysisConfig,
    scrubber: &PathScrubber,
    parallel_workers: usize,
) -> Stage1Output {
    let t0 = Instant::now();
    let stage1_budget = AccessSummaryBudget {
        max_dims: STAGE1_CEILING_MAX_DIMS,
        max_queries: STAGE1_CEILING_MAX_QUERIES,
        enable_core_guided_refine: true,
        enable_zero_query_may_projection: true,
        ..AccessSummaryBudget::default()
    };

    let mut records = Vec::with_capacity(cases.len());
    let mut compiled_bundles: BTreeMap<String, Arc<CompiledDogwoodBundle>> = BTreeMap::new();
    let mut bundle_schemas: BTreeMap<String, String> = BTreeMap::new();
    let mut unique_bundle_order: Vec<String> = Vec::new();

    for (idx, case) in cases.iter().enumerate() {
        if let Some(existing) = compiled_bundles.get(&case.bundle_hash) {
            let cert = classify_bundle(existing, cfg).expect("classify_bundle");
            let features = extract_structural_features(existing, cfg);
            let route = canonical_route_from_cert(&cert).to_string();
            records.push(Stage1CaseRecord {
                case_idx: idx,
                compiled: true,
                compile_error: None,
                unsupported_category: None,
                cert: Some(cert),
                features: Some(features),
                canonical_route: Some(route),
            });
            continue;
        }

        match compile_official_case(case, cfg) {
            Ok(bundle) => {
                let cert = classify_bundle(&bundle, cfg).expect("classify_bundle");
                let features = extract_structural_features(&bundle, cfg);
                let route = canonical_route_from_cert(&cert).to_string();
                let arc_bundle = Arc::new(bundle);
                compiled_bundles.insert(case.bundle_hash.clone(), arc_bundle);
                bundle_schemas.insert(case.bundle_hash.clone(), case.schema_src.clone());
                unique_bundle_order.push(case.bundle_hash.clone());
                records.push(Stage1CaseRecord {
                    case_idx: idx,
                    compiled: true,
                    compile_error: None,
                    unsupported_category: None,
                    cert: Some(cert),
                    features: Some(features),
                    canonical_route: Some(route),
                });
            }
            Err(err) => {
                let scrubbed = scrubber.scrub(&err);
                let cat = categorize_compile_failure(case, &scrubbed).to_string();
                records.push(Stage1CaseRecord {
                    case_idx: idx,
                    compiled: false,
                    compile_error: Some(scrubbed),
                    unsupported_category: Some(cat),
                    cert: None,
                    features: None,
                    canonical_route: None,
                });
            }
        }
    }

    let compile_classify_ms = t0.elapsed().as_secs_f64() * 1000.0;

    // Run Stage 1 static Cedar ceiling export (`summarize_access(SigmaKind::May)`) for all unique
    // compiled bundles. Bounded worker threads keep 700-case ceiling generation fast without
    // affecting Stage 3's strictly single-threaded multi-sample timing measurements.
    let ceil_t0 = Instant::now();
    // Schedule Stage 1 bundles longest-job-first (Tier-3 & larger env count first) with dynamic
    // work-stealing across workers so slow bundles never pile up sequentially on one core.
    let mut work_order = unique_bundle_order.clone();
    work_order.sort_by(|a, b| {
        let ba = compiled_bundles.get(a).expect("bundle a");
        let bb = compiled_bundles.get(b).expect("bundle b");
        let t3a = classify_bundle(ba, cfg)
            .map(|c| matches!(c.tier, TierLevel::Tier3BoundedK(_)))
            .unwrap_or(false);
        let t3b = classify_bundle(bb, cfg)
            .map(|c| matches!(c.tier, TierLevel::Tier3BoundedK(_)))
            .unwrap_or(false);
        t3b.cmp(&t3a)
            .then_with(|| bb.envs().len().cmp(&ba.envs().len()))
            .then_with(|| a.cmp(b))
    });

    let workers = parallel_workers.clamp(1, 12).min(work_order.len().max(1));
    let mut bundle_elapsed_ms: Vec<(String, f64)> = Vec::new();
    let cached_summaries: BTreeMap<String, CachedStage1Summary> = if workers <= 1 {
        let mut map = BTreeMap::new();
        for bhash in &work_order {
            let bundle = Arc::clone(compiled_bundles.get(bhash).expect("bundle"));
            let schema_src = bundle_schemas.get(bhash).expect("schema");
            let bt0 = Instant::now();
            let summary = compute_stage1_ceiling_for_bundle(
                &bundle,
                schema_src,
                &stage1_budget,
                cfg,
                scrubber,
            )
            .await;
            bundle_elapsed_ms.push((bhash.clone(), bt0.elapsed().as_secs_f64() * 1000.0));
            map.insert(bhash.clone(), summary);
        }
        map
    } else {
        let next_idx = AtomicUsize::new(0);
        let work_ref = &work_order;
        let next_ref = &next_idx;
        let bundles_ref = &compiled_bundles;
        let schemas_ref = &bundle_schemas;
        let budget_ref = &stage1_budget;
        let cfg_ref = cfg;
        let scrubber_ref = scrubber;

        let partials: Vec<Vec<(String, CachedStage1Summary, f64)>> = std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(move || {
                        let rt = tokio::runtime::Builder::new_current_thread()
                            .enable_all()
                            .build()
                            .expect("stage1 worker tokio runtime");
                        rt.block_on(async move {
                            let mut out = Vec::new();
                            loop {
                                let i = next_ref.fetch_add(1, Ordering::Relaxed);
                                if i >= work_ref.len() {
                                    break;
                                }
                                let bhash = &work_ref[i];
                                let bundle = Arc::clone(bundles_ref.get(bhash).expect("bundle"));
                                let schema_src = schemas_ref.get(bhash).expect("schema");
                                let bt0 = Instant::now();
                                let summary = compute_stage1_ceiling_for_bundle(
                                    &bundle,
                                    schema_src,
                                    budget_ref,
                                    cfg_ref,
                                    scrubber_ref,
                                )
                                .await;
                                let ems = bt0.elapsed().as_secs_f64() * 1000.0;
                                out.push((bhash.clone(), summary, ems));
                            }
                            out
                        })
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("stage1 worker panicked"))
                .collect()
        });
        let mut map = BTreeMap::new();
        for part in partials {
            for (k, v, ems) in part {
                bundle_elapsed_ms.push((k.clone(), ems));
                map.insert(k, v);
            }
        }
        map
    };
    let ceiling_export_wall_ms = ceil_t0.elapsed().as_secs_f64() * 1000.0;
    let bundle_elapsed_map: BTreeMap<String, f64> = bundle_elapsed_ms.iter().cloned().collect();
    bundle_elapsed_ms.sort_by(|a, b| b.1.total_cmp(&a.1));
    if !bundle_elapsed_ms.is_empty() && cases.len() >= 100 {
        eprintln!("[dogwood-corpus] Stage 1 top-10 slowest unique bundles:");
        for (bh, ms) in bundle_elapsed_ms.iter().take(10) {
            let rep_case = cases
                .iter()
                .find(|c| c.bundle_hash == *bh)
                .map(|c| c.case_id.as_str())
                .unwrap_or("?");
            eprintln!("  - {rep_case}: {:.1} ms", ms);
        }
    }

    // Aggregate Stage 1 metrics overall and per group.
    let mut total_compiled = 0usize;
    let mut total_unsupported = 0usize;
    let mut unsupported_reason_breakdown: BTreeMap<String, usize> = BTreeMap::new();
    let mut unsupported_cases_json = Vec::new();
    let mut static_route_dist = init_canonical_route_map();
    let mut executed_route_dist = init_canonical_route_map();
    let mut tier_dist: BTreeMap<String, usize> = BTreeMap::new();
    let mut fragment_dist: BTreeMap<String, usize> = BTreeMap::new();
    let mut bound_cert_dist: BTreeMap<String, usize> = BTreeMap::new();
    let mut provider_tier_dist: BTreeMap<String, usize> = BTreeMap::new();
    let mut ceiling_exported_dirs = 0usize;
    let mut ceiling_strict_valid_dirs = 0usize;
    let mut ceiling_rejected_reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut unique_compiled_ws = BTreeSet::new();
    let mut slice_counts_compiled: BTreeMap<&'static str, usize> = BTreeMap::from([
        ("provider_cases", 0),
        ("cross_event_binding_cases", 0),
        ("nested_temporal_cases", 0),
        ("multi_rule_cases", 0),
    ]);

    let mut per_group_summary = BTreeMap::new();
    for group in CorpusGroup::ALL {
        let mut g_total = 0usize;
        let mut g_compiled = 0usize;
        let mut g_unsupported = 0usize;
        let mut g_unique_ws_compiled = BTreeSet::new();
        let mut g_routes = init_canonical_route_map();
        let mut g_provider_tiers: BTreeMap<String, usize> = BTreeMap::new();
        let mut g_ceil_exp = 0usize;
        let mut g_ceil_valid = 0usize;
        let mut g_unsup_reasons: BTreeMap<String, usize> = BTreeMap::new();

        for rec in records.iter().filter(|r| cases[r.case_idx].group == group) {
            let case = &cases[rec.case_idx];
            g_total += 1;
            if rec.compiled {
                g_compiled += 1;
                total_compiled += 1;
                g_unique_ws_compiled.insert(case.norm_ws_policy_hash.as_str());
                unique_compiled_ws.insert(case.norm_ws_policy_hash.as_str());

                let cert = rec.cert.as_ref().expect("cert");
                let feats = rec.features.as_ref().expect("features");
                let route = rec.canonical_route.as_ref().expect("route");

                *g_routes.entry(route.clone()).or_insert(0) += 1;
                *static_route_dist.entry(route.clone()).or_insert(0) += 1;
                if feats.has_providers && feats.provider_tier == ProviderModelTier::ExactKnown {
                    *g_routes.entry("PureCompiledSmt".to_string()).or_insert(0) += 1;
                    *static_route_dist
                        .entry("PureCompiledSmt".to_string())
                        .or_insert(0) += 1;
                }

                *tier_dist.entry(tier_name(cert.tier)).or_insert(0) += 1;
                *fragment_dist
                    .entry(fragment_name(cert.fragment.as_ref()))
                    .or_insert(0) += 1;
                *bound_cert_dist
                    .entry(bound_cert_name(cert.bound_certificate.as_ref()))
                    .or_insert(0) += 1;

                let pt_label = provider_tier_label(feats.provider_tier).to_string();
                *g_provider_tiers.entry(pt_label.clone()).or_insert(0) += 1;
                *provider_tier_dist.entry(pt_label).or_insert(0) += 1;

                if feats.has_providers {
                    *slice_counts_compiled.get_mut("provider_cases").unwrap() += 1;
                }
                if feats.has_cross_event_binding {
                    *slice_counts_compiled
                        .get_mut("cross_event_binding_cases")
                        .unwrap() += 1;
                }
                if feats.has_nested_temporal {
                    *slice_counts_compiled
                        .get_mut("nested_temporal_cases")
                        .unwrap() += 1;
                }
                if feats.is_multi_rule {
                    *slice_counts_compiled.get_mut("multi_rule_cases").unwrap() += 1;
                }

                let cached = cached_summaries
                    .get(&case.bundle_hash)
                    .expect("cached stage1 summary");
                for (rk, cnt) in &cached.executed_routes {
                    *executed_route_dist.entry(rk.clone()).or_insert(0) += cnt;
                }
                if cached.ceiling_exported {
                    g_ceil_exp += 1;
                    ceiling_exported_dirs += 1;
                }
                if cached.ceiling_strict_valid {
                    g_ceil_valid += 1;
                    ceiling_strict_valid_dirs += 1;
                }
                if let Some(ref rej) = cached.ceiling_rejection_category {
                    *ceiling_rejected_reasons.entry(rej.clone()).or_insert(0) += 1;
                }
            } else {
                g_unsupported += 1;
                total_unsupported += 1;
                let cat = rec
                    .unsupported_category
                    .clone()
                    .unwrap_or_else(|| "unknown".into());
                *g_unsup_reasons.entry(cat.clone()).or_insert(0) += 1;
                *unsupported_reason_breakdown.entry(cat.clone()).or_insert(0) += 1;
                unsupported_cases_json.push(json!({
                    "case_id": case.case_id,
                    "group": case.group.as_str(),
                    "skip_validation_present": case.skip_validation_present,
                    "reason_category": cat,
                    "error": rec.compile_error.as_deref().unwrap_or(""),
                }));
            }
        }

        per_group_summary.insert(
            group.as_str().to_string(),
            json!({
                "total_directories": g_total,
                "compiled_directories": g_compiled,
                "unsupported_directories": g_unsupported,
                "compile_support_rate": rate_opt(g_compiled, g_total),
                "unique_normalized_compiled_policies": g_unique_ws_compiled.len(),
                "route_distribution": g_routes,
                "provider_tier_distribution": g_provider_tiers,
                "ceiling_exported_directories": g_ceil_exp,
                "ceiling_strict_valid_directories": g_ceil_valid,
                "ceiling_export_rate_of_compiled": rate_opt(g_ceil_exp, g_compiled),
                "ceiling_strict_valid_rate_of_exported": rate_opt(g_ceil_valid, g_ceil_exp),
                "ceiling_strict_valid_rate_of_compiled": rate_opt(g_ceil_valid, g_compiled),
                "unsupported_reason_breakdown": g_unsup_reasons,
            }),
        );
    }

    let unique_ceil_exported = cached_summaries
        .values()
        .filter(|s| s.ceiling_exported)
        .count();
    let unique_ceil_valid = cached_summaries
        .values()
        .filter(|s| s.ceiling_strict_valid)
        .count();

    let summary_json = json!({
        "total_directories": cases.len(),
        "compiled_directories": total_compiled,
        "unsupported_directories": total_unsupported,
        "compile_support_rate": rate_opt(total_compiled, cases.len()),
        "unique_normalized_compiled_policies": unique_compiled_ws.len(),
        "unique_compiled_effective_bundles": compiled_bundles.len(),
        "stage1_ceiling_budget": {
            "max_dims": STAGE1_CEILING_MAX_DIMS,
            "max_queries": STAGE1_CEILING_MAX_QUERIES,
        },
        "route_distribution_static_classifier": static_route_dist,
        "route_distribution_note": "PureCompiledSmt is an orthogonal provider compilation tag counted alongside the primary temporal tier (e.g., Tier0ZeroHistory or FlatMultiplicity). LiveUpdate is 0 because official single-version regression directories do not define policy update schedules.",
        "executed_proof_scope_route_hits_stage1": executed_route_dist,
        "tier_distribution": tier_dist,
        "fragment_distribution": fragment_dist,
        "bound_certificate_distribution": bound_cert_dist,
        "provider_tier_distribution": provider_tier_dist,
        "compiled_structural_slice_counts": slice_counts_compiled,
        "ceiling_export": {
            "exported_directories": ceiling_exported_dirs,
            "strict_valid_directories": ceiling_strict_valid_dirs,
            "export_rate_of_compiled": rate_opt(ceiling_exported_dirs, total_compiled),
            "strict_valid_rate_of_exported": rate_opt(ceiling_strict_valid_dirs, ceiling_exported_dirs),
            "strict_valid_rate_of_compiled": rate_opt(ceiling_strict_valid_dirs, total_compiled),
            "unique_bundles_exported": unique_ceil_exported,
            "unique_bundles_strict_valid": unique_ceil_valid,
            "rejection_reason_breakdown": ceiling_rejected_reasons,
        },
        "unsupported_reason_breakdown": unsupported_reason_breakdown,
        "unsupported_cases": unsupported_cases_json,
        "by_group": per_group_summary,
        "timing_ms": {
            "compile_and_classify_wall_ms": round3(compile_classify_ms),
            "stage1_ceiling_export_wall_ms": round3(ceiling_export_wall_ms),
            "stage1_total_wall_ms": round3(t0.elapsed().as_secs_f64() * 1000.0),
            "parallel_workers_used": workers,
        },
    });

    Stage1Output {
        records,
        compiled_bundles,
        cached_summaries,
        bundle_elapsed_ms: bundle_elapsed_map,
        summary_json,
    }
}

async fn compute_stage1_ceiling_for_bundle(
    bundle: &CompiledDogwoodBundle,
    schema_src: &str,
    budget: &AccessSummaryBudget,
    cfg: &AnalysisConfig,
    scrubber: &PathScrubber,
) -> CachedStage1Summary {
    let mut executed_routes = init_canonical_route_map();
    match summarize_access(bundle, SigmaKind::May, budget, cfg).await {
        Err(e) => {
            let msg = format!(
                "SA failed before ceiling export: {}",
                scrubber.scrub(&e.to_string())
            );
            let cat = classify_ceiling_rejection(&msg).to_string();
            CachedStage1Summary {
                may_results: Vec::new(),
                ceiling_exported: false,
                ceiling_strict_valid: false,
                ceiling_pset: None,
                ceiling_rejection_category: Some(cat),
                executed_routes,
            }
        }
        Ok(may_results) => {
            for r in &may_results {
                if let Some(scope) = &r.proof_scope {
                    *executed_routes
                        .entry(canonical_route_from_scope(scope).to_string())
                        .or_insert(0) += 1;
                    if scope.provider_tier == ProviderModelTier::ExactKnown {
                        *executed_routes
                            .entry("PureCompiledSmt".to_string())
                            .or_insert(0) += 1;
                    }
                    if matches!(scope.schedule, DeploymentSchedule::LiveUpdate { switch_at } if switch_at > 0)
                    {
                        *executed_routes.entry("LiveUpdate".to_string()).or_insert(0) += 1;
                    }
                }
            }

            let (ceiling_exported, ceiling_strict_valid, ceiling_pset, ceiling_error) =
                match CedarSchema::from_cedarschema_str(schema_src) {
                    Err(e) => (
                        false,
                        false,
                        None,
                        Some(scrubber.scrub(&format!("schema parse error: {e}"))),
                    ),
                    Ok((cedar_schema, _)) => {
                        match export_static_projection_ceiling_with_schema(
                            &may_results,
                            &cedar_schema,
                        ) {
                            Err(e) => (
                                false,
                                false,
                                None,
                                Some(scrubber.scrub(&format!("export failed: {e}"))),
                            ),
                            Ok(ceil_src) => {
                                let parsed_pset = CedarPolicySet::from_str(&ceil_src).ok();
                                match validate_cedar_ceiling_strict(schema_src, &ceil_src) {
                                    Ok(()) => (true, true, parsed_pset, None),
                                    Err(ve) => {
                                        (true, false, parsed_pset, Some(scrubber.scrub(&ve)))
                                    }
                                }
                            }
                        }
                    }
                };
            let ceiling_rejection_category = ceiling_error
                .as_deref()
                .map(|e| classify_ceiling_rejection(e).to_string());

            CachedStage1Summary {
                may_results,
                ceiling_exported,
                ceiling_strict_valid,
                ceiling_pset,
                ceiling_rejection_category,
                executed_routes,
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Section 5: Stage 2 Execution (All 1,184 Traces / 3,972 Verdicts)
// ---------------------------------------------------------------------------

#[derive(Default)]
struct GroupStage2Acc {
    traces_total: usize,
    traces_matched: usize,
    expected_verdicts_total: usize,
    expected_verdicts_matched: usize,
    compiled_traces_total: usize,
    compiled_verdicts_total: usize,
    ceiling_allow_checks: usize,
    ceiling_soundness_mismatches: usize,
    ceiling_deny_checks: usize,
    ceiling_deny_filtered: usize,
    ceiling_overapprox_allow: usize,
    sa_may_coverage_checks: usize,
    sa_may_coverage_misses: usize,
    cedar_raw_vs_host_strict_divergences: usize,
    decision_request_errors: usize,
}

impl GroupStage2Acc {
    fn to_json(&self) -> JsonValue {
        json!({
            "traces_total": self.traces_total,
            "traces_matched": self.traces_matched,
            "expected_verdicts_total": self.expected_verdicts_total,
            "expected_verdicts_matched": self.expected_verdicts_matched,
            "native_expected_verdict_agreement": rate_opt(self.expected_verdicts_matched, self.expected_verdicts_total),
            "compiled_traces_total": self.compiled_traces_total,
            "compiled_verdicts_total": self.compiled_verdicts_total,
            "ceiling_allow_checks": self.ceiling_allow_checks,
            "ceiling_soundness_mismatches": self.ceiling_soundness_mismatches,
            "ceiling_deny_checks": self.ceiling_deny_checks,
            "ceiling_deny_filtered": self.ceiling_deny_filtered,
            "ceiling_overapprox_allow": self.ceiling_overapprox_allow,
            "ceiling_deny_filter_rate": rate_opt(self.ceiling_deny_filtered, self.ceiling_deny_checks),
            "ceiling_overapprox_rate": rate_opt(self.ceiling_overapprox_allow, self.ceiling_deny_checks),
            "sa_may_coverage_checks": self.sa_may_coverage_checks,
            "sa_may_coverage_misses": self.sa_may_coverage_misses,
            "cedar_raw_vs_host_strict_divergences": self.cedar_raw_vs_host_strict_divergences,
            "decision_request_errors": self.decision_request_errors,
        })
    }
}

struct Stage2Output {
    traces_total: usize,
    expected_verdicts_total: usize,
    expected_verdicts_matched: usize,
    ceiling_soundness_mismatches: usize,
    sa_may_coverage_misses: usize,
    summary_json: JsonValue,
}

fn run_stage2_for_cases(
    cases: &[OfficialCase],
    stage1: &Stage1Output,
    cfg: &AnalysisConfig,
    scrubber: &PathScrubber,
) -> Stage2Output {
    let t0 = Instant::now();
    let cedar_auth = CedarAuthorizer::new();

    // Pre-compile Stage 1 Sigma_may matchers per unique compiled bundle so Stage 2 verifies SA
    // coverage on every compiled trace without recompiling matchers per trace.
    let mut may_matchers: BTreeMap<String, CompiledSummaryMatcher> = BTreeMap::new();
    let mut matcher_compile_errors = 0usize;
    for (bhash, cached) in &stage1.cached_summaries {
        if !cached.may_results.is_empty()
            && let Some(bundle) = stage1.compiled_bundles.get(bhash)
        {
            match CompiledSummaryMatcher::compile(bundle, &cached.may_results, cfg) {
                Ok(m) => {
                    may_matchers.insert(bhash.clone(), m);
                }
                Err(_) => {
                    matcher_compile_errors += 1;
                }
            }
        }
    }

    let mut per_group: BTreeMap<CorpusGroup, GroupStage2Acc> = BTreeMap::new();
    for g in CorpusGroup::ALL {
        per_group.insert(g, GroupStage2Acc::default());
    }
    let mut total = GroupStage2Acc::default();
    let mut native_mismatches: Vec<JsonValue> = Vec::new();
    let mut soundness_mismatch_details: Vec<JsonValue> = Vec::new();
    let mut sa_miss_details: Vec<JsonValue> = Vec::new();

    for rec in &stage1.records {
        let case = &cases[rec.case_idx];
        if case.traces.is_empty() {
            continue;
        }
        let g_acc = per_group.get_mut(&case.group).expect("group acc");

        // Build schemas once per case for native replay (works even for skip_validation cases).
        let lowered_base = if let Some(bundle) = stage1.compiled_bundles.get(&case.bundle_hash) {
            Ok(bundle.lowered().clone())
        } else {
            build_schemas_for_case(case).and_then(|(svc, ps)| {
                LoweredPolicySet::from_str(&case.policy_src, &svc, &ps)
                    .map_err(|e| scrubber.scrub(&e.to_string()))
            })
        };

        let lowered_base = match lowered_base {
            Ok(l) => l,
            Err(err) => {
                for tr in &case.traces {
                    let n_exp = tr.expected_lines.len();
                    g_acc.traces_total += 1;
                    g_acc.expected_verdicts_total += n_exp;
                    total.traces_total += 1;
                    total.expected_verdicts_total += n_exp;
                    native_mismatches.push(json!({
                        "case_id": case.case_id,
                        "trace": tr.index,
                        "error": err,
                    }));
                }
                continue;
            }
        };

        let cached_s1 = if rec.compiled {
            stage1.cached_summaries.get(&case.bundle_hash)
        } else {
            None
        };
        let ceiling_pset = cached_s1.and_then(|c| c.ceiling_pset.as_ref());
        let may_matcher = if rec.compiled {
            may_matchers.get(&case.bundle_hash)
        } else {
            None
        };

        for tr in &case.traces {
            g_acc.traces_total += 1;
            total.traces_total += 1;
            let n_exp = tr.expected_lines.len();
            g_acc.expected_verdicts_total += n_exp;
            total.expected_verdicts_total += n_exp;
            if rec.compiled {
                g_acc.compiled_traces_total += 1;
                total.compiled_traces_total += 1;
                g_acc.compiled_verdicts_total += n_exp;
                total.compiled_verdicts_total += n_exp;
            }

            let events = match parse_trace(&tr.trace_log) {
                Ok(evs) => evs,
                Err(e) => {
                    native_mismatches.push(json!({
                        "case_id": case.case_id,
                        "trace": tr.index,
                        "error": scrubber.scrub(&format!("parse_trace failed: {e:?}")),
                    }));
                    continue;
                }
            };

            let shared_leaves = Arc::new(Mutex::new(TemporalBindings::new()));
            let mut authorizer = DogwoodAuthorizer::builder(lowered_base.clone())
                .temporal_engine(RecordingTemporalEngine::new(Arc::clone(&shared_leaves)))
                .build()
                .expect("build native Dogwood Authorizer");

            let mut got_lines = Vec::new();
            for (step_idx, ev) in events.iter().enumerate() {
                if let Ok(mut guard) = shared_leaves.lock() {
                    guard.clear();
                }
                let ts = ev.timestamp();
                if let Some(resp) = authorizer.is_authorized(ev) {
                    let native_allowed = resp.decision() == DogwoodDecision::Allow;
                    got_lines.push(format!("@{ts} (time point {step_idx}): {native_allowed}"));

                    if rec.compiled {
                        let (hs_dec, _errs) = apply_decision_mode(&resp, cfg.decision_mode);
                        if native_allowed && hs_dec == DecisionKind::Deny {
                            g_acc.cedar_raw_vs_host_strict_divergences += 1;
                            total.cedar_raw_vs_host_strict_divergences += 1;
                        }
                        let leaves_snap =
                            shared_leaves.lock().map(|g| g.clone()).unwrap_or_default();

                        // (a) & (b): Ceiling one-way soundness & static deny filter rate.
                        if let Some(c_pset) = ceiling_pset {
                            match lowered_base.decision_request(ev) {
                                Ok((req, entities)) => {
                                    let ceil_allow = cedar_auth
                                        .is_authorized(&req, c_pset, &entities)
                                        .decision()
                                        == CedarDecision::Allow;
                                    match hs_dec {
                                        DecisionKind::Allow => {
                                            g_acc.ceiling_allow_checks += 1;
                                            total.ceiling_allow_checks += 1;
                                            if !ceil_allow {
                                                g_acc.ceiling_soundness_mismatches += 1;
                                                total.ceiling_soundness_mismatches += 1;
                                                soundness_mismatch_details.push(json!({
                                                    "case_id": case.case_id,
                                                    "trace": tr.index,
                                                    "step": step_idx,
                                                }));
                                            }
                                        }
                                        DecisionKind::Deny => {
                                            g_acc.ceiling_deny_checks += 1;
                                            total.ceiling_deny_checks += 1;
                                            if ceil_allow {
                                                g_acc.ceiling_overapprox_allow += 1;
                                                total.ceiling_overapprox_allow += 1;
                                            } else {
                                                g_acc.ceiling_deny_filtered += 1;
                                                total.ceiling_deny_filtered += 1;
                                            }
                                        }
                                    }
                                }
                                Err(_) => {
                                    g_acc.decision_request_errors += 1;
                                    total.decision_request_errors += 1;
                                }
                            }
                        }

                        // (c): Stage 1 Sigma_may SA coverage soundness on every compiled Allow point.
                        if hs_dec == DecisionKind::Allow
                            && let Some(m) = may_matcher
                        {
                            g_acc.sa_may_coverage_checks += 1;
                            total.sa_may_coverage_checks += 1;
                            match m.covers(&lowered_base, ev, &leaves_snap) {
                                Ok((true, _)) => {}
                                Ok((false, _)) => {
                                    g_acc.sa_may_coverage_misses += 1;
                                    total.sa_may_coverage_misses += 1;
                                    eprintln!(
                                        "[dogwood-corpus] SA_MAY_MISS: case={} trace={} step={} action={:?} ceiling_exported={}",
                                        case.case_id,
                                        tr.index,
                                        step_idx,
                                        ev.action(),
                                        cached_s1.is_some_and(|c| c.ceiling_exported),
                                    );
                                    sa_miss_details.push(json!({
                                        "case_id": case.case_id,
                                        "trace": tr.index,
                                        "step": step_idx,
                                        "tier": "Sigma_may",
                                    }));
                                }
                                Err(_) => {
                                    g_acc.decision_request_errors += 1;
                                    total.decision_request_errors += 1;
                                }
                            }
                        }
                    }
                }
            }

            if got_lines == tr.expected_lines {
                g_acc.traces_matched += 1;
                total.traces_matched += 1;
                g_acc.expected_verdicts_matched += n_exp;
                total.expected_verdicts_matched += n_exp;
            } else {
                let matched_lines = got_lines
                    .iter()
                    .zip(tr.expected_lines.iter())
                    .filter(|(a, b)| a == b)
                    .count();
                g_acc.expected_verdicts_matched += matched_lines;
                total.expected_verdicts_matched += matched_lines;
                native_mismatches.push(json!({
                    "case_id": case.case_id,
                    "trace": tr.index,
                    "expected_len": n_exp,
                    "got_len": got_lines.len(),
                }));
            }
        }
    }

    let by_group_json: BTreeMap<String, JsonValue> = per_group
        .into_iter()
        .map(|(g, acc)| (g.as_str().to_string(), acc.to_json()))
        .collect();

    let summary_json = json!({
        "overall": total.to_json(),
        "by_group": by_group_json,
        "matcher_compile_errors": matcher_compile_errors,
        "native_mismatch_count": native_mismatches.len(),
        "native_mismatches": native_mismatches,
        "ceiling_soundness_mismatch_details": soundness_mismatch_details,
        "sa_may_coverage_miss_details": sa_miss_details,
        "timing_ms": {
            "stage2_wall_ms": round3(t0.elapsed().as_secs_f64() * 1000.0),
        },
    });

    Stage2Output {
        traces_total: total.traces_total,
        expected_verdicts_total: total.expected_verdicts_total,
        expected_verdicts_matched: total.expected_verdicts_matched,
        ceiling_soundness_mismatches: total.ceiling_soundness_mismatches,
        sa_may_coverage_misses: total.sa_may_coverage_misses,
        summary_json,
    }
}

// ---------------------------------------------------------------------------
// Section 6: Deterministic Stratified Sampler (120 Unique Compilable Policies)
// ---------------------------------------------------------------------------

struct SplitMix64(u64);

impl SplitMix64 {
    fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = (self.next_u64() as usize) % (i + 1);
            slice.swap(i, j);
        }
    }
}

#[derive(Debug, Clone)]
struct SamplingCandidate {
    case_idx: usize,
    case_id: String,
    group: CorpusGroup,
    norm_ws_policy_hash: String,
    route_key: String,
    primary_operator: String,
    has_providers: bool,
    is_pure_compiled_smt: bool,
    has_cross_event_binding: bool,
    has_nested_temporal: bool,
    is_multi_rule: bool,
    has_traces: bool,
}

fn build_unique_sampling_candidates(
    cases: &[OfficialCase],
    records: &[Stage1CaseRecord],
) -> Vec<SamplingCandidate> {
    // Deduplicate compiled cases by normalized policy text hash, preferring entries with traces
    // and deterministic lowest case_id.
    let mut best_by_hash: BTreeMap<&str, &Stage1CaseRecord> = BTreeMap::new();
    for rec in records {
        if !rec.compiled {
            continue;
        }
        let c = &cases[rec.case_idx];
        best_by_hash
            .entry(c.norm_ws_policy_hash.as_str())
            .and_modify(|cur| {
                let cur_c = &cases[cur.case_idx];
                let better = (!c.traces.is_empty() && cur_c.traces.is_empty())
                    || (c.traces.is_empty() == cur_c.traces.is_empty()
                        && c.case_id < cur_c.case_id);
                if better {
                    *cur = rec;
                }
            })
            .or_insert(rec);
    }

    let mut candidates: Vec<SamplingCandidate> = best_by_hash
        .into_values()
        .map(|rec| {
            let c = &cases[rec.case_idx];
            let feats = rec.features.as_ref().expect("features");
            let route = rec.canonical_route.as_ref().expect("route").clone();
            SamplingCandidate {
                case_idx: rec.case_idx,
                case_id: c.case_id.clone(),
                group: c.group,
                norm_ws_policy_hash: c.norm_ws_policy_hash.clone(),
                route_key: route,
                primary_operator: feats.primary_operator.clone(),
                has_providers: feats.has_providers,
                is_pure_compiled_smt: feats.has_providers
                    && feats.provider_tier == ProviderModelTier::ExactKnown,
                has_cross_event_binding: feats.has_cross_event_binding,
                has_nested_temporal: feats.has_nested_temporal,
                is_multi_rule: feats.is_multi_rule,
                has_traces: !c.traces.is_empty(),
            }
        })
        .collect();
    candidates.sort_by(|a, b| a.case_id.cmp(&b.case_id));
    candidates
}

fn stratified_sample_unique_policies(
    candidates: &[SamplingCandidate],
    target_size: usize,
    seed: u64,
) -> Vec<SamplingCandidate> {
    let target = target_size.min(candidates.len());
    let mut rng = SplitMix64::new(seed);
    let mut selected_indices: BTreeSet<usize> = BTreeSet::new();

    let mut pick_from = |pool: Vec<usize>, quota: usize, selected: &mut BTreeSet<usize>| {
        let mut avail: Vec<usize> = pool.into_iter().filter(|i| !selected.contains(i)).collect();
        // Prioritize cases with traces inside each stratum while preserving seeded shuffle within tiers.
        let (mut with_tr, mut without_tr): (Vec<usize>, Vec<usize>) =
            avail.drain(..).partition(|&i| candidates[i].has_traces);
        rng.shuffle(&mut with_tr);
        rng.shuffle(&mut without_tr);
        with_tr.extend(without_tr);
        for idx in with_tr.into_iter().take(quota) {
            if selected.len() >= target {
                break;
            }
            selected.insert(idx);
        }
    };

    // Phase A1: Round-robin across all non-empty (group, route_key) strata (up to 3 per stratum)
    // so every corpus group and decidability route is guaranteed representation even at small target sizes.
    let mut by_group_route: BTreeMap<(CorpusGroup, String), Vec<usize>> = BTreeMap::new();
    for (i, c) in candidates.iter().enumerate() {
        by_group_route
            .entry((c.group, c.route_key.clone()))
            .or_default()
            .push(i);
    }
    let group_route_pools: Vec<Vec<usize>> = by_group_route.into_values().collect();
    for _round in 0..3 {
        for pool in &group_route_pools {
            pick_from(pool.clone(), 1, &mut selected_indices);
        }
    }

    // Phase A2: Cover PureCompiledSmt provider cases explicitly (at least 10 if available).
    let pure_smt_pool: Vec<usize> = (0..candidates.len())
        .filter(|&i| candidates[i].is_pure_compiled_smt)
        .collect();
    let pure_smt_quota = if target >= 40 { 10 } else { 2 };
    pick_from(pure_smt_pool, pure_smt_quota, &mut selected_indices);

    // Phase A3: Ensure strong representation of `mixed` corpus (up to 18 for 120-sample runs).
    let mixed_pool: Vec<usize> = (0..candidates.len())
        .filter(|&i| candidates[i].group == CorpusGroup::Mixed)
        .collect();
    let cur_mixed = selected_indices
        .iter()
        .filter(|&&i| candidates[i].group == CorpusGroup::Mixed)
        .count();
    let mixed_floor = if target >= 40 { 18 } else { 3 };
    if cur_mixed < mixed_floor {
        pick_from(mixed_pool, mixed_floor - cur_mixed, &mut selected_indices);
    }

    // Phase A4: Ensure every primary operator is represented (round-robin up to 3 each).
    let mut by_op: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, c) in candidates.iter().enumerate() {
        by_op.entry(c.primary_operator.clone()).or_default().push(i);
    }
    let op_pools: Vec<Vec<usize>> = by_op.into_values().collect();
    for _round in 0..3 {
        for pool in &op_pools {
            pick_from(pool.clone(), 1, &mut selected_indices);
        }
    }

    // Phase B: Guarantee generous floor across all four required structural slices.
    let slice_floor_target = if target >= 40 { 24 } else { 2 };
    let slice_floors: [(&str, usize, fn(&SamplingCandidate) -> bool); 4] = [
        ("provider_cases", slice_floor_target, |c| c.has_providers),
        ("cross_event_binding_cases", slice_floor_target, |c| {
            c.has_cross_event_binding
        }),
        ("nested_temporal_cases", slice_floor_target, |c| {
            c.has_nested_temporal
        }),
        ("multi_rule_cases", slice_floor_target, |c| c.is_multi_rule),
    ];
    for (_label, floor, pred) in slice_floors {
        let current = selected_indices
            .iter()
            .filter(|&&i| pred(&candidates[i]))
            .count();
        if current < floor {
            let pool: Vec<usize> = (0..candidates.len())
                .filter(|&i| pred(&candidates[i]))
                .collect();
            pick_from(pool, floor - current, &mut selected_indices);
        }
    }

    // Phase C: Proportional fill across (group, route_key, primary_operator) strata to reach exact target.
    if selected_indices.len() < target {
        let mut strata: BTreeMap<(CorpusGroup, String, String), Vec<usize>> = BTreeMap::new();
        for (i, c) in candidates.iter().enumerate() {
            if !selected_indices.contains(&i) {
                strata
                    .entry((c.group, c.route_key.clone(), c.primary_operator.clone()))
                    .or_default()
                    .push(i);
            }
        }
        let mut strata_vecs: Vec<Vec<usize>> = strata
            .into_values()
            .map(|mut v| {
                rng.shuffle(&mut v);
                v
            })
            .collect();
        // Round-robin proportionally across remaining strata until exact target reached.
        let mut made_progress = true;
        while selected_indices.len() < target && made_progress {
            made_progress = false;
            for bucket in &mut strata_vecs {
                if selected_indices.len() >= target {
                    break;
                }
                if let Some(idx) = bucket.pop() {
                    selected_indices.insert(idx);
                    made_progress = true;
                }
            }
        }
    }

    let mut out: Vec<SamplingCandidate> = selected_indices
        .into_iter()
        .map(|i| candidates[i].clone())
        .collect();
    out.sort_by(|a, b| a.case_id.cmp(&b.case_id));
    out
}

// ---------------------------------------------------------------------------
// Section 7: Stage 3 Execution (Full SA + Defects + Proofs + Multi-Sample Timing
//            + Full 3-Tier SA Coverage Verification)
// ---------------------------------------------------------------------------

fn warning_is_timeout(w: &str) -> bool {
    let lower = w.to_ascii_lowercase();
    lower.contains("timeout") || lower.contains("tlimit") || lower.contains("solverunknown")
}

fn warning_is_bounded_inconclusive(w: &str) -> bool {
    let lower = w.to_ascii_lowercase();
    lower.contains("bounded")
        || lower.contains("inconclusive")
        || lower.contains("unknown")
        || lower.contains("tier3")
        || lower.contains("k=")
}

fn sa_results_hit_timeout(results: &[AccessSummaryResult]) -> bool {
    results.iter().any(|r| {
        r.cubes.iter().any(|c| {
            c.note
                .as_deref()
                .is_some_and(|n| n.to_ascii_lowercase().contains("timeout"))
        })
    })
}

fn verify_stage3_full_sa_coverage_on_traces(
    case: &OfficialCase,
    bundle: &CompiledDogwoodBundle,
    all_tiers: &[AccessSummaryResult],
    cfg: &AnalysisConfig,
) -> (usize, usize, usize, Vec<JsonValue>) {
    if case.traces.is_empty() {
        return (0, 0, 0, Vec::new());
    }
    let zero_res: Vec<AccessSummaryResult> = all_tiers
        .iter()
        .filter(|r| r.sigma_kind == SigmaKind::Zero)
        .cloned()
        .collect();
    let may_res: Vec<AccessSummaryResult> = all_tiers
        .iter()
        .filter(|r| r.sigma_kind == SigmaKind::May)
        .cloned()
        .collect();
    let cond_res: Vec<AccessSummaryResult> = all_tiers
        .iter()
        .filter(|r| r.sigma_kind == SigmaKind::Cond)
        .cloned()
        .collect();

    let Ok(zero_matcher) = CompiledSummaryMatcher::compile(bundle, &zero_res, cfg) else {
        return (0, 0, 0, Vec::new());
    };
    let Ok(may_matcher) = CompiledSummaryMatcher::compile(bundle, &may_res, cfg) else {
        return (0, 0, 0, Vec::new());
    };
    let Ok(cond_matcher) = CompiledSummaryMatcher::compile(bundle, &cond_res, cfg) else {
        return (0, 0, 0, Vec::new());
    };

    let lowered = bundle.lowered();
    let mut checks = 0usize;
    let mut cond_temporal_checks = 0usize;
    let mut misses = 0usize;
    let mut miss_details = Vec::new();

    for tr in &case.traces {
        let Ok(events) = parse_trace(&tr.trace_log) else {
            continue;
        };
        let shared = Arc::new(Mutex::new(TemporalBindings::new()));
        let mut az = DogwoodAuthorizer::builder(lowered.clone())
            .temporal_engine(RecordingTemporalEngine::new(Arc::clone(&shared)))
            .build()
            .expect("build Stage 3 coverage Authorizer");

        for (step_idx, ev) in events.iter().enumerate() {
            if let Ok(mut g) = shared.lock() {
                g.clear();
            }
            let Some(resp) = az.is_authorized(ev) else {
                continue;
            };
            let (hs_dec, _) = apply_decision_mode(&resp, cfg.decision_mode);
            if hs_dec != DecisionKind::Allow {
                continue;
            }
            let leaves = shared.lock().map(|g| g.clone()).unwrap_or_default();

            checks += 1;
            if let Ok((false, _)) = may_matcher.covers(lowered, ev, &leaves) {
                misses += 1;
                miss_details.push(json!({
                    "case_id": case.case_id,
                    "trace": tr.index,
                    "step": step_idx,
                    "tier": "Sigma_may",
                }));
            }

            checks += 1;
            if let Ok((ok, checked_t)) = cond_matcher.covers(lowered, ev, &leaves) {
                if checked_t {
                    cond_temporal_checks += 1;
                }
                if !ok {
                    misses += 1;
                    miss_details.push(json!({
                        "case_id": case.case_id,
                        "trace": tr.index,
                        "step": step_idx,
                        "tier": "Sigma_cond",
                    }));
                }
            }

            if step_idx == 0 {
                checks += 1;
                if let Ok((false, _)) = zero_matcher.covers(lowered, ev, &leaves) {
                    misses += 1;
                    miss_details.push(json!({
                        "case_id": case.case_id,
                        "trace": tr.index,
                        "step": step_idx,
                        "tier": "Sigma_zero",
                    }));
                }
            }
        }
    }

    (checks, cond_temporal_checks, misses, miss_details)
}

#[derive(Default)]
struct SliceStatsAcc {
    count: usize,
    sa_succeeded: usize,
    sa_untruncated: usize,
    sa_all_minimal: usize,
    sa_any_unbounded_proof: usize,
    sa_all_envs_unbounded_proof: usize,
    sa_any_bounded_fallback: usize,
    sa_may_zero_query_projected: usize,
    cold_start_proven_separated: usize,
    ceiling_strict_valid: usize,
    defects_succeeded: usize,
    policies_with_defects: usize,
    total_defect_findings: usize,
    policies_with_unresolved_warnings: usize,
    total_unresolved_warnings: usize,
    policies_with_timeout: usize,
    sa_medians_ms: Vec<f64>,
    defects_medians_ms: Vec<f64>,
    total_medians_ms: Vec<f64>,
}

impl SliceStatsAcc {
    fn to_json(&self) -> JsonValue {
        json!({
            "sample_count": self.count,
            "sa_succeeded_count": self.sa_succeeded,
            "sa_untruncated_count": self.sa_untruncated,
            "sa_all_minimal_count": self.sa_all_minimal,
            "sa_any_unbounded_proof_count": self.sa_any_unbounded_proof,
            "sa_all_envs_unbounded_proof_count": self.sa_all_envs_unbounded_proof,
            "sa_any_bounded_fallback_count": self.sa_any_bounded_fallback,
            "sa_may_zero_query_projected_count": self.sa_may_zero_query_projected,
            "cold_start_proven_separated_count": self.cold_start_proven_separated,
            "ceiling_strict_valid_count": self.ceiling_strict_valid,
            "defects_succeeded_count": self.defects_succeeded,
            "policies_with_defects_count": self.policies_with_defects,
            "total_defect_findings": self.total_defect_findings,
            "policies_with_unresolved_warnings_count": self.policies_with_unresolved_warnings,
            "unresolved_rate": rate_opt(self.policies_with_unresolved_warnings, self.count),
            "total_unresolved_warnings": self.total_unresolved_warnings,
            "policies_with_timeout_count": self.policies_with_timeout,
            "sa_latency_summary": summarize_medians(&self.sa_medians_ms),
            "defects_latency_summary": summarize_medians(&self.defects_medians_ms),
            "total_latency_summary": summarize_medians(&self.total_medians_ms),
        })
    }
}

struct Stage3Output {
    sample_count: usize,
    single_sample_timing_items: usize,
    sa_full_coverage_checks: usize,
    sa_full_coverage_misses: usize,
    summary_json: JsonValue,
}

fn resolve_stage3_workers_from(env_val: Option<&str>) -> usize {
    env_val
        .and_then(|s| s.trim().parse::<usize>().ok())
        .map(|n| n.max(1))
        .unwrap_or(1)
}

fn resolve_stage3_workers() -> usize {
    let raw = std::env::var("DOGWOOD_STAGE3_WORKERS").ok();
    resolve_stage3_workers_from(raw.as_deref())
}

fn collect_sa_timeout_notes(
    results: &[AccessSummaryResult],
    scrubber: &PathScrubber,
) -> Vec<String> {
    let mut notes = Vec::new();
    for r in results {
        for c in &r.cubes {
            if let Some(note) = c.note.as_deref()
                && note.to_ascii_lowercase().contains("timeout")
            {
                notes.push(scrubber.scrub(&format!("SA timeout [{}]: {note}", r.env)));
            }
        }
    }
    notes
}

#[derive(Debug, Default, Clone)]
struct CrossRunOutcomeAgg {
    warnings_union_set: BTreeSet<String>,
    max_unresolved_warning_count_across_runs: usize,
    max_timeout_warning_count_across_runs: usize,
    any_run_sa_truncated: bool,
    any_run_sa_timeout: bool,
    any_run_sa_error: bool,
    any_run_def_error: bool,
}

impl CrossRunOutcomeAgg {
    #[allow(clippy::too_many_arguments)]
    fn record_run(
        &mut self,
        sa_timed_out: bool,
        sa_truncated: bool,
        sa_timeout_notes: &[String],
        sa_error: Option<&str>,
        sa_error_is_timeout: bool,
        def_warnings: &[String],
        def_error: Option<&str>,
        def_error_is_timeout: bool,
    ) {
        self.any_run_sa_truncated |= sa_truncated;
        self.any_run_sa_timeout |= sa_timed_out || sa_error_is_timeout;

        let mut run_unresolved = def_warnings.len();
        let mut run_timeouts = def_warnings
            .iter()
            .filter(|w| warning_is_timeout(w))
            .count();
        for w in def_warnings {
            self.warnings_union_set.insert(w.clone());
        }
        if let Some(err) = def_error {
            self.any_run_def_error = true;
            let tagged = format!("Defect check error: {err}");
            self.warnings_union_set.insert(tagged);
            run_unresolved += 1;
            if def_error_is_timeout || warning_is_timeout(err) {
                run_timeouts += 1;
            }
        }
        if !sa_timeout_notes.is_empty() {
            for note in sa_timeout_notes {
                self.warnings_union_set.insert(note.clone());
            }
            run_unresolved += sa_timeout_notes.len();
            run_timeouts += sa_timeout_notes.len();
        } else if sa_timed_out && sa_error.is_none() {
            self.warnings_union_set
                .insert("SA solver timeout observed during measured run".to_string());
            run_unresolved += 1;
            run_timeouts += 1;
        }
        if let Some(err) = sa_error {
            self.any_run_sa_error = true;
            let tagged = format!("SA error: {err}");
            self.warnings_union_set.insert(tagged);
            run_unresolved += 1;
            if sa_error_is_timeout || warning_is_timeout(err) {
                run_timeouts += 1;
            }
        }

        if run_unresolved > self.max_unresolved_warning_count_across_runs {
            self.max_unresolved_warning_count_across_runs = run_unresolved;
        }
        if run_timeouts > self.max_timeout_warning_count_across_runs {
            self.max_timeout_warning_count_across_runs = run_timeouts;
        }
    }

    fn warnings_union(&self) -> Vec<String> {
        self.warnings_union_set.iter().cloned().collect()
    }

    fn timeout_warning_count_union(&self) -> usize {
        self.warnings_union_set
            .iter()
            .filter(|w| warning_is_timeout(w))
            .count()
    }

    fn bounded_warning_count_union(&self) -> usize {
        self.warnings_union_set
            .iter()
            .filter(|w| !warning_is_timeout(w) && warning_is_bounded_inconclusive(w))
            .count()
    }

    fn classify_case(
        &self,
        tot_timing_timeout_count: usize,
        last_sa_ok: bool,
        last_def_ok: bool,
    ) -> (bool, bool) {
        let has_timeout = tot_timing_timeout_count > 0
            || self.any_run_sa_timeout
            || self.max_timeout_warning_count_across_runs > 0;
        let has_unresolved = has_timeout
            || !self.warnings_union_set.is_empty()
            || self.max_unresolved_warning_count_across_runs > 0
            || self.any_run_sa_truncated
            || self.any_run_sa_error
            || self.any_run_def_error
            || !last_sa_ok
            || !last_def_ok;
        (has_timeout, has_unresolved)
    }
}

struct Stage3CaseExec {
    sample_ord: usize,
    case_idx: usize,
    cand: SamplingCandidate,
    consistent_across_runs: bool,
    single_sample_violation: bool,
    sa_timing: TimingStats,
    def_timing: TimingStats,
    tot_timing: TimingStats,
    sa_ok: bool,
    sa_error: Option<String>,
    zero_cubes: usize,
    may_cubes: usize,
    cond_cubes: usize,
    zero_queries: usize,
    may_queries: usize,
    cond_queries: usize,
    verified_irreducible_cubes: usize,
    may_status_cubes: usize,
    budget_capped_cubes: usize,
    sa_truncated: bool,
    sa_all_minimal: bool,
    unbounded_envs: usize,
    bounded_fallback_envs: usize,
    missing_scope_envs: usize,
    total_full_history_envs: usize,
    zero_query_may_projected: bool,
    cold_start_proven_separated: bool,
    ceiling_exported: bool,
    ceiling_strict_valid: bool,
    ceiling_error: Option<String>,
    case_cov_checks: usize,
    case_cov_cond_temporal_checks: usize,
    case_cov_misses: usize,
    case_cov_miss_details: Vec<JsonValue>,
    executed_routes: BTreeMap<String, usize>,
    defects_ok: bool,
    defects_error: Option<String>,
    findings_json: Vec<JsonValue>,
    findings_kinds: Vec<String>,
    last_run_warnings: Vec<String>,
    cross_run_agg: CrossRunOutcomeAgg,
}

#[allow(clippy::too_many_arguments)]
async fn eval_single_stage3_sample(
    sample_ord: usize,
    total_samples: usize,
    cand: &SamplingCandidate,
    case: &OfficialCase,
    rec: &Stage1CaseRecord,
    bundle: Arc<CompiledDogwoodBundle>,
    stage3_budget: &AccessSummaryBudget,
    cfg: &AnalysisConfig,
    scrubber: &PathScrubber,
    min_runs: usize,
    fast_runs: usize,
) -> Stage3CaseExec {
    let feats = rec.features.as_ref().expect("compiled features");

    let w_sa_t0 = Instant::now();
    let w_sa = summarize_all_tiers_with_trace(&bundle, stage3_budget, cfg).await;
    let w_sa_ms = w_sa_t0.elapsed().as_secs_f64() * 1000.0;

    let w_def_t0 = Instant::now();
    let w_def = run_static_defect_checks_with_warnings(&bundle, None, cfg).await;
    let w_def_ms = w_def_t0.elapsed().as_secs_f64() * 1000.0;

    let warmup_total_ms = w_sa_ms + w_def_ms;
    if total_samples >= 20 && warmup_total_ms >= 1500.0 {
        eprintln!(
            "[dogwood-corpus] Stage 3 [{:>3}/{}] warmup SLOW {} (route={}, envs={}, prov={}): w_sa={:.1}ms, w_def={:.1}ms",
            sample_ord + 1,
            total_samples,
            case.case_id,
            cand.route_key,
            feats.env_count,
            provider_tier_label(feats.provider_tier),
            w_sa_ms,
            w_def_ms,
        );
    }
    let measured_runs = if warmup_total_ms < FAST_CASE_THRESHOLD_MS {
        fast_runs.max(min_runs)
    } else {
        min_runs
    };

    let mut sa_samples = Vec::with_capacity(measured_runs);
    let mut def_samples = Vec::with_capacity(measured_runs);
    let mut tot_samples = Vec::with_capacity(measured_runs);
    let mut sa_counts = SampleOutcomeCounts::default();
    let mut def_counts = SampleOutcomeCounts::default();
    let mut tot_counts = SampleOutcomeCounts::default();

    let mut last_sa = w_sa;
    let mut last_def = w_def;
    let mut ref_signature: Option<(usize, usize, usize, usize, usize)> = None;
    let mut consistent_across_runs = true;
    let mut cross_run_agg = CrossRunOutcomeAgg::default();

    for _ in 0..measured_runs {
        let s0 = Instant::now();
        let sa_res = summarize_all_tiers_with_trace(&bundle, stage3_budget, cfg).await;
        let sa_ms = s0.elapsed().as_secs_f64() * 1000.0;

        let d0 = Instant::now();
        let def_res = run_static_defect_checks_with_warnings(&bundle, None, cfg).await;
        let def_ms = d0.elapsed().as_secs_f64() * 1000.0;

        let tot_ms = sa_ms + def_ms;

        let (sa_to, sa_unk, sa_err, sa_trunc, sa_to_notes, sa_err_str, sa_err_to) = match &sa_res {
            Ok((tiers, _)) => {
                let notes = collect_sa_timeout_notes(tiers, scrubber);
                let to = !notes.is_empty() || sa_results_hit_timeout(tiers);
                let trunc = tiers.iter().any(|r| r.truncated);
                (to, false, false, trunc, notes, None, false)
            }
            Err(e) => {
                let is_to = e.is_solver_unknown();
                (
                    is_to,
                    false,
                    !is_to,
                    false,
                    Vec::new(),
                    Some(scrubber.scrub(&e.to_string())),
                    is_to,
                )
            }
        };
        let (def_to, def_unk, def_err, def_warns_run, def_err_str, def_err_to) = match &def_res {
            Ok((_, warnings)) => {
                let ws: Vec<String> = warnings.iter().map(|w| scrubber.scrub(w)).collect();
                let has_to = ws.iter().any(|w| warning_is_timeout(w));
                let has_unk = !has_to && !ws.is_empty();
                (has_to, has_unk, false, ws, None, false)
            }
            Err(e) => {
                let is_to = e.is_solver_unknown();
                (
                    is_to,
                    false,
                    !is_to,
                    Vec::new(),
                    Some(scrubber.scrub(&e.to_string())),
                    is_to,
                )
            }
        };

        cross_run_agg.record_run(
            sa_to,
            sa_trunc,
            &sa_to_notes,
            sa_err_str.as_deref(),
            sa_err_to,
            &def_warns_run,
            def_err_str.as_deref(),
            def_err_to,
        );

        sa_counts.record(sa_to, sa_unk, sa_err);
        def_counts.record(def_to, def_unk, def_err);
        tot_counts.record(sa_to || def_to, sa_unk || def_unk, sa_err || def_err);

        sa_samples.push(sa_ms);
        def_samples.push(def_ms);
        tot_samples.push(tot_ms);

        let sig = (
            sa_res
                .as_ref()
                .map(|(t, _)| {
                    t.iter()
                        .filter(|r| r.sigma_kind == SigmaKind::Zero)
                        .map(|r| r.cubes.len())
                        .sum()
                })
                .unwrap_or(usize::MAX),
            sa_res
                .as_ref()
                .map(|(t, _)| {
                    t.iter()
                        .filter(|r| r.sigma_kind == SigmaKind::May)
                        .map(|r| r.cubes.len())
                        .sum()
                })
                .unwrap_or(usize::MAX),
            sa_res
                .as_ref()
                .map(|(t, _)| {
                    t.iter()
                        .filter(|r| r.sigma_kind == SigmaKind::Cond)
                        .map(|r| r.cubes.len())
                        .sum()
                })
                .unwrap_or(usize::MAX),
            def_res.as_ref().map(|(f, _)| f.len()).unwrap_or(usize::MAX),
            def_res.as_ref().map(|(_, w)| w.len()).unwrap_or(usize::MAX),
        );
        if let Some(prev) = ref_signature {
            if prev != sig {
                consistent_across_runs = false;
            }
        } else {
            ref_signature = Some(sig);
        }

        last_sa = sa_res;
        last_def = def_res;
    }

    let single_sample_violation =
        sa_samples.len() < min_runs || def_samples.len() < min_runs || tot_samples.len() < min_runs;
    let sa_timing = TimingStats::from_samples(sa_samples, sa_counts);
    let def_timing = TimingStats::from_samples(def_samples, def_counts);
    let tot_timing = TimingStats::from_samples(tot_samples, tot_counts);

    if total_samples >= 20
        && (sample_ord.is_multiple_of(10)
            || tot_timing.median_ms >= 500.0
            || sample_ord + 1 == total_samples)
    {
        eprintln!(
            "[dogwood-corpus] Stage 3 [{:>3}/{}] {} (route={}, prov={}, runs={}): sa={:.1}ms, def={:.1}ms, tot={:.1}ms (to={})",
            sample_ord + 1,
            total_samples,
            case.case_id,
            cand.route_key,
            provider_tier_label(feats.provider_tier),
            measured_runs,
            sa_timing.median_ms,
            def_timing.median_ms,
            tot_timing.median_ms,
            tot_timing.counts.timeout_count,
        );
    }

    let mut sa_ok = false;
    let mut sa_error: Option<String> = None;
    let mut zero_cubes = 0usize;
    let mut may_cubes = 0usize;
    let mut cond_cubes = 0usize;
    let mut zero_queries = 0usize;
    let mut may_queries = 0usize;
    let mut cond_queries = 0usize;
    let mut verified_irreducible_cubes = 0usize;
    let mut may_status_cubes = 0usize;
    let mut budget_capped_cubes = 0usize;
    let mut sa_truncated = false;
    let mut sa_all_minimal = false;
    let mut unbounded_envs = 0usize;
    let mut bounded_fallback_envs = 0usize;
    let mut missing_scope_envs = 0usize;
    let mut total_full_history_envs = 0usize;
    let mut zero_query_may_projected = false;
    let mut cold_start_proven_separated = false;
    let mut ceiling_exported = false;
    let mut ceiling_strict_valid = false;
    let mut ceiling_error: Option<String> = None;
    let mut case_cov_checks = 0usize;
    let mut case_cov_cond_temporal_checks = 0usize;
    let mut case_cov_misses = 0usize;
    let mut case_cov_miss_details = Vec::new();
    let mut executed_routes: BTreeMap<String, usize> = BTreeMap::new();

    match last_sa {
        Err(e) => {
            sa_error = Some(scrubber.scrub(&e.to_string()));
        }
        Ok((tiers, _trace)) => {
            sa_ok = true;
            let mut zero_by_env: BTreeMap<_, &AccessSummaryResult> = BTreeMap::new();
            let mut may_by_env: BTreeMap<_, &AccessSummaryResult> = BTreeMap::new();
            let mut cond_by_env: BTreeMap<_, &AccessSummaryResult> = BTreeMap::new();
            for r in &tiers {
                if r.sigma_kind != SigmaKind::Zero {
                    total_full_history_envs += 1;
                    match &r.proof_scope {
                        Some(scope) => {
                            if scope.is_unbounded_global_proof() {
                                unbounded_envs += 1;
                            } else if matches!(scope.tier_used, TierLevel::Tier3BoundedK(_))
                                || matches!(
                                    scope.bound_certificate,
                                    Some(BoundCertificate::BoundedFallback { max_history_k })
                                        if max_history_k > 0
                                )
                            {
                                bounded_fallback_envs += 1;
                            }
                            *executed_routes
                                .entry(canonical_route_from_scope(scope).to_string())
                                .or_insert(0) += 1;
                            if scope.provider_tier == ProviderModelTier::ExactKnown {
                                *executed_routes
                                    .entry("PureCompiledSmt".to_string())
                                    .or_insert(0) += 1;
                            }
                        }
                        None => {
                            missing_scope_envs += 1;
                        }
                    }
                }
                for c in &r.cubes {
                    match c.status {
                        CubeStatus::VerifiedIrreducible => verified_irreducible_cubes += 1,
                        CubeStatus::May => may_status_cubes += 1,
                        CubeStatus::BudgetCappedOverApprox => budget_capped_cubes += 1,
                    }
                }
                match r.sigma_kind {
                    SigmaKind::Zero => {
                        zero_cubes += r.cubes.len();
                        zero_queries += r.queries_used;
                        zero_by_env.insert(r.env.clone(), r);
                    }
                    SigmaKind::May => {
                        may_cubes += r.cubes.len();
                        may_queries += r.queries_used;
                        may_by_env.insert(r.env.clone(), r);
                    }
                    SigmaKind::Cond => {
                        cond_cubes += r.cubes.len();
                        cond_queries += r.queries_used;
                        cond_by_env.insert(r.env.clone(), r);
                    }
                }
            }
            sa_truncated = tiers.iter().any(|r| r.truncated);
            sa_all_minimal = tiers.iter().all(|r| r.global_minimality_certified);
            zero_query_may_projected = !sa_truncated && may_queries == 0 && !may_by_env.is_empty();

            for (ek, zr) in &zero_by_env {
                if let Some(mr) = may_by_env.get(ek)
                    && !zr.truncated
                    && zr.cubes.is_empty()
                    && mr.cubes.iter().any(|cube| {
                        cube.status == CubeStatus::VerifiedIrreducible
                            && cube
                                .witnesses
                                .iter()
                                .any(|w| w.status == WitnessStatus::VerifiedReplay)
                    })
                {
                    cold_start_proven_separated = true;
                }
            }

            let may_slice: Vec<AccessSummaryResult> =
                may_by_env.values().map(|r| (*r).clone()).collect();
            if let Ok((cedar_schema, _)) = CedarSchema::from_cedarschema_str(&case.schema_src) {
                match export_static_projection_ceiling_with_schema(&may_slice, &cedar_schema) {
                    Ok(ceil_src) => {
                        ceiling_exported = true;
                        match validate_cedar_ceiling_strict(&case.schema_src, &ceil_src) {
                            Ok(()) => ceiling_strict_valid = true,
                            Err(ve) => ceiling_error = Some(scrubber.scrub(&ve)),
                        }
                    }
                    Err(e) => ceiling_error = Some(scrubber.scrub(&e.to_string())),
                }
            }

            let (ck, ct, ms, mdet) =
                verify_stage3_full_sa_coverage_on_traces(case, &bundle, &tiers, cfg);
            case_cov_checks = ck;
            case_cov_cond_temporal_checks = ct;
            case_cov_misses = ms;
            case_cov_miss_details = mdet;
        }
    }

    let mut findings_kinds = Vec::new();
    let (defects_ok, defects_error, findings_json, last_run_warnings) = match last_def {
        Ok((findings, warnings)) => {
            let fjson: Vec<JsonValue> = findings
                .into_iter()
                .map(|f| {
                    let k = format!("{:?}", f.kind);
                    findings_kinds.push(k.clone());
                    let verified_w = f
                        .witnesses
                        .iter()
                        .filter(|w| w.status == WitnessStatus::VerifiedReplay)
                        .count();
                    let scope_unb = f
                        .proof_scope
                        .as_ref()
                        .is_some_and(ProofScope::is_unbounded_global_proof);
                    json!({
                        "kind": k,
                        "severity": format!("{:?}", f.severity),
                        "is_actionable_high_or_medium": matches!(f.severity, Severity::High | Severity::Medium),
                        "policy_id": f.policy_id,
                        "leaf_id": f.leaf_id,
                        "message": scrubber.scrub(&f.message),
                        "witness_count": f.witnesses.len(),
                        "verified_replay_witness_count": verified_w,
                        "proof_scope_unbounded": scope_unb,
                    })
                })
                .collect();
            let ws: Vec<String> = warnings.into_iter().map(|w| scrubber.scrub(&w)).collect();
            (true, None, fjson, ws)
        }
        Err(e) => (
            false,
            Some(scrubber.scrub(&e.to_string())),
            Vec::new(),
            Vec::new(),
        ),
    };

    Stage3CaseExec {
        sample_ord,
        case_idx: cand.case_idx,
        cand: cand.clone(),
        consistent_across_runs,
        single_sample_violation,
        sa_timing,
        def_timing,
        tot_timing,
        sa_ok,
        sa_error,
        zero_cubes,
        may_cubes,
        cond_cubes,
        zero_queries,
        may_queries,
        cond_queries,
        verified_irreducible_cubes,
        may_status_cubes,
        budget_capped_cubes,
        sa_truncated,
        sa_all_minimal,
        unbounded_envs,
        bounded_fallback_envs,
        missing_scope_envs,
        total_full_history_envs,
        zero_query_may_projected,
        cold_start_proven_separated,
        ceiling_exported,
        ceiling_strict_valid,
        ceiling_error,
        case_cov_checks,
        case_cov_cond_temporal_checks,
        case_cov_misses,
        case_cov_miss_details,
        executed_routes,
        defects_ok,
        defects_error,
        findings_json,
        findings_kinds,
        last_run_warnings,
        cross_run_agg,
    }
}

#[allow(clippy::too_many_arguments)]
async fn run_stage3_for_samples(
    cases: &[OfficialCase],
    stage1: &Stage1Output,
    samples: &[SamplingCandidate],
    cfg: &AnalysisConfig,
    scrubber: &PathScrubber,
    min_runs: usize,
    fast_runs: usize,
    stage3_workers: usize,
) -> Stage3Output {
    let t0 = Instant::now();
    let stage3_budget = AccessSummaryBudget {
        max_dims: STAGE3_SA_MAX_DIMS,
        max_queries: STAGE3_SA_MAX_QUERIES,
        enable_core_guided_refine: true,
        enable_zero_query_may_projection: true,
        ..AccessSummaryBudget::default()
    };

    // Order work longest-job-first using Stage 1 measured latency so slow policies never form a
    // trailing serial tail; results are sorted back into deterministic sample_ord order afterward.
    let mut work_order: Vec<usize> = (0..samples.len()).collect();
    work_order.sort_by(|&a, &b| {
        let ma = stage1
            .bundle_elapsed_ms
            .get(&cases[samples[a].case_idx].bundle_hash)
            .copied()
            .unwrap_or(0.0);
        let mb = stage1
            .bundle_elapsed_ms
            .get(&cases[samples[b].case_idx].bundle_hash)
            .copied()
            .unwrap_or(0.0);
        mb.total_cmp(&ma).then_with(|| a.cmp(&b))
    });

    let workers = stage3_workers.clamp(1, 8).min(samples.len().max(1));
    let mut exec_results: Vec<Stage3CaseExec> = if workers <= 1 {
        let mut out = Vec::with_capacity(samples.len());
        for &ord in &work_order {
            let cand = &samples[ord];
            let case = &cases[cand.case_idx];
            let rec = &stage1.records[cand.case_idx];
            let bundle = Arc::clone(
                stage1
                    .compiled_bundles
                    .get(&case.bundle_hash)
                    .expect("compiled bundle"),
            );
            out.push(
                eval_single_stage3_sample(
                    ord,
                    samples.len(),
                    cand,
                    case,
                    rec,
                    bundle,
                    &stage3_budget,
                    cfg,
                    scrubber,
                    min_runs,
                    fast_runs,
                )
                .await,
            );
        }
        out
    } else {
        let next_idx = AtomicUsize::new(0);
        let work_ref = &work_order;
        let next_ref = &next_idx;
        let budget_ref = &stage3_budget;
        std::thread::scope(|scope| {
            let handles: Vec<_> = (0..workers)
                .map(|_| {
                    scope.spawn(move || {
                        let rt = tokio::runtime::Builder::new_current_thread()
                            .enable_all()
                            .build()
                            .expect("stage3 worker tokio runtime");
                        rt.block_on(async move {
                            let mut local = Vec::new();
                            loop {
                                let pos = next_ref.fetch_add(1, Ordering::Relaxed);
                                if pos >= work_ref.len() {
                                    break;
                                }
                                let ord = work_ref[pos];
                                let cand = &samples[ord];
                                let case = &cases[cand.case_idx];
                                let rec = &stage1.records[cand.case_idx];
                                let bundle = Arc::clone(
                                    stage1
                                        .compiled_bundles
                                        .get(&case.bundle_hash)
                                        .expect("compiled bundle"),
                                );
                                local.push(
                                    eval_single_stage3_sample(
                                        ord,
                                        samples.len(),
                                        cand,
                                        case,
                                        rec,
                                        bundle,
                                        budget_ref,
                                        cfg,
                                        scrubber,
                                        min_runs,
                                        fast_runs,
                                    )
                                    .await,
                                );
                            }
                            local
                        })
                    })
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|h| h.join().expect("stage3 worker panicked"))
                .collect()
        })
    };
    exec_results.sort_by_key(|e| e.sample_ord);

    let mut overall = SliceStatsAcc::default();
    let mut by_group: BTreeMap<String, SliceStatsAcc> = BTreeMap::new();
    for g in CorpusGroup::ALL {
        by_group.insert(g.as_str().to_string(), SliceStatsAcc::default());
    }
    let mut by_slice: BTreeMap<String, SliceStatsAcc> = BTreeMap::from([
        ("provider_cases".to_string(), SliceStatsAcc::default()),
        (
            "cross_event_binding_cases".to_string(),
            SliceStatsAcc::default(),
        ),
        (
            "nested_temporal_cases".to_string(),
            SliceStatsAcc::default(),
        ),
        ("multi_rule_cases".to_string(), SliceStatsAcc::default()),
    ]);
    let mut by_route: BTreeMap<String, SliceStatsAcc> = BTreeMap::new();
    let mut executed_proof_scope_routes = init_canonical_route_map();
    let mut defects_by_kind: BTreeMap<String, usize> = BTreeMap::new();

    let mut rows = Vec::with_capacity(exec_results.len());
    let mut single_sample_timing_items = 0usize;
    let mut sa_full_coverage_checks = 0usize;
    let mut sa_full_cond_temporal_checks = 0usize;
    let mut sa_full_coverage_misses = 0usize;
    let mut sa_full_coverage_miss_details = Vec::new();
    let mut verdict_inconsistency_count = 0usize;

    let completed_checks = vec![
        "temporal_guard_degeneracy",
        "unconditional_permit_bypass",
        "shadowed_forbid",
        "transition_inherited_role",
    ];

    for ex in exec_results {
        let case = &cases[ex.case_idx];
        let rec = &stage1.records[ex.case_idx];
        let cert = rec.cert.as_ref().expect("compiled cert");
        let feats = rec.features.as_ref().expect("compiled features");
        let cand = &ex.cand;

        if !ex.consistent_across_runs {
            verdict_inconsistency_count += 1;
        }
        if ex.single_sample_violation {
            single_sample_timing_items += 1;
        }
        for (rk, cnt) in &ex.executed_routes {
            *executed_proof_scope_routes.entry(rk.clone()).or_insert(0) += cnt;
        }
        for fk in &ex.findings_kinds {
            *defects_by_kind.entry(fk.clone()).or_insert(0) += 1;
        }
        sa_full_coverage_checks += ex.case_cov_checks;
        sa_full_cond_temporal_checks += ex.case_cov_cond_temporal_checks;
        sa_full_coverage_misses += ex.case_cov_misses;
        sa_full_coverage_miss_details.extend(ex.case_cov_miss_details);

        let any_unbounded = ex.unbounded_envs > 0;
        let all_unbounded =
            ex.total_full_history_envs > 0 && ex.unbounded_envs == ex.total_full_history_envs;
        let any_bounded_fb = ex.bounded_fallback_envs > 0;
        let warnings_union = ex.cross_run_agg.warnings_union();
        let timeout_warning_count_union = ex.cross_run_agg.timeout_warning_count_union();
        let bounded_warning_count_union = ex.cross_run_agg.bounded_warning_count_union();
        let (has_timeout, has_unresolved) = ex.cross_run_agg.classify_case(
            ex.tot_timing.counts.timeout_count,
            ex.sa_ok,
            ex.defects_ok,
        );

        let update_acc = |acc: &mut SliceStatsAcc| {
            acc.count += 1;
            if ex.sa_ok {
                acc.sa_succeeded += 1;
                if !ex.sa_truncated && !ex.cross_run_agg.any_run_sa_truncated {
                    acc.sa_untruncated += 1;
                }
                if ex.sa_all_minimal {
                    acc.sa_all_minimal += 1;
                }
                if any_unbounded {
                    acc.sa_any_unbounded_proof += 1;
                }
                if all_unbounded {
                    acc.sa_all_envs_unbounded_proof += 1;
                }
                if any_bounded_fb {
                    acc.sa_any_bounded_fallback += 1;
                }
                if ex.zero_query_may_projected {
                    acc.sa_may_zero_query_projected += 1;
                }
                if ex.cold_start_proven_separated {
                    acc.cold_start_proven_separated += 1;
                }
                if ex.ceiling_strict_valid {
                    acc.ceiling_strict_valid += 1;
                }
            }
            if ex.defects_ok {
                acc.defects_succeeded += 1;
            }
            if !ex.findings_json.is_empty() {
                acc.policies_with_defects += 1;
                acc.total_defect_findings += ex.findings_json.len();
            }
            if has_unresolved {
                acc.policies_with_unresolved_warnings += 1;
                acc.total_unresolved_warnings += warnings_union.len();
            }
            if has_timeout {
                acc.policies_with_timeout += 1;
            }
            acc.sa_medians_ms.push(ex.sa_timing.median_ms);
            acc.defects_medians_ms.push(ex.def_timing.median_ms);
            acc.total_medians_ms.push(ex.tot_timing.median_ms);
        };

        update_acc(&mut overall);
        update_acc(by_group.get_mut(case.group.as_str()).expect("group"));
        update_acc(by_route.entry(cand.route_key.clone()).or_default());
        if cand.has_providers {
            update_acc(by_slice.get_mut("provider_cases").unwrap());
        }
        if cand.has_cross_event_binding {
            update_acc(by_slice.get_mut("cross_event_binding_cases").unwrap());
        }
        if cand.has_nested_temporal {
            update_acc(by_slice.get_mut("nested_temporal_cases").unwrap());
        }
        if cand.is_multi_rule {
            update_acc(by_slice.get_mut("multi_rule_cases").unwrap());
        }

        let mut slices_membership = Vec::new();
        if cand.has_providers {
            slices_membership.push("provider_cases");
        }
        if cand.has_cross_event_binding {
            slices_membership.push("cross_event_binding_cases");
        }
        if cand.has_nested_temporal {
            slices_membership.push("nested_temporal_cases");
        }
        if cand.is_multi_rule {
            slices_membership.push("multi_rule_cases");
        }

        rows.push(json!({
            "sample_index": ex.sample_ord,
            "case_id": case.case_id,
            "group": case.group.as_str(),
            "rule_count": feats.rule_count,
            "temporal_leaf_count": feats.temporal_leaf_count,
            "max_temporal_depth": feats.max_temporal_depth,
            "provider_field_count": feats.provider_field_count,
            "env_count": feats.env_count,
            "tier": tier_name(cert.tier),
            "fragment": fragment_name(cert.fragment.as_ref()),
            "bound_certificate": bound_cert_name(cert.bound_certificate.as_ref()),
            "canonical_route": cand.route_key,
            "provider_tier": provider_tier_label(feats.provider_tier),
            "primary_operator": feats.primary_operator,
            "operator_tags": feats.operator_tags.iter().cloned().collect::<Vec<_>>(),
            "slices": slices_membership,
            "sa": {
                "ok": ex.sa_ok,
                "error": ex.sa_error,
                "sigma_zero_cubes": ex.zero_cubes,
                "sigma_may_cubes": ex.may_cubes,
                "sigma_cond_cubes": ex.cond_cubes,
                "sigma_zero_queries": ex.zero_queries,
                "sigma_may_queries": ex.may_queries,
                "sigma_cond_queries": ex.cond_queries,
                "verified_irreducible_cubes": ex.verified_irreducible_cubes,
                "may_cubes": ex.may_status_cubes,
                "budget_capped_cubes": ex.budget_capped_cubes,
                "truncated": ex.sa_truncated,
                "any_run_truncated": ex.cross_run_agg.any_run_sa_truncated,
                "any_run_timeout": ex.cross_run_agg.any_run_sa_timeout,
                "all_minimal_certified": ex.sa_all_minimal,
                "full_history_unbounded_proof_envs": ex.unbounded_envs,
                "full_history_bounded_fallback_envs": ex.bounded_fallback_envs,
                "full_history_missing_scope_envs": ex.missing_scope_envs,
                "full_history_total_envs": ex.total_full_history_envs,
                "zero_query_may_projected": ex.zero_query_may_projected,
                "cold_start_proven_separated": ex.cold_start_proven_separated,
                "ceiling_exported": ex.ceiling_exported,
                "ceiling_strict_valid": ex.ceiling_strict_valid,
                "ceiling_error": ex.ceiling_error,
                "trace_coverage_checks": ex.case_cov_checks,
                "trace_coverage_misses": ex.case_cov_misses,
            },
            "defects": {
                "ok": ex.defects_ok,
                "error": ex.defects_error,
                "completed_checks": completed_checks,
                "finding_count": ex.findings_json.len(),
                "findings": ex.findings_json,
                "unresolved_warning_count": warnings_union.len(),
                "max_unresolved_warning_count_across_runs": ex.cross_run_agg.max_unresolved_warning_count_across_runs,
                "timeout_warning_count": timeout_warning_count_union,
                "max_timeout_warning_count_across_runs": ex.cross_run_agg.max_timeout_warning_count_across_runs,
                "bounded_inconclusive_warning_count": bounded_warning_count_union,
                "last_run_warning_count": ex.last_run_warnings.len(),
                "warnings": warnings_union,
                "warnings_union_across_runs": warnings_union,
                "last_run_warnings": ex.last_run_warnings,
            },
            "timing": {
                "warmup_runs": WARMUP_RUNS,
                "measured_runs": ex.tot_timing.samples_ms.len(),
                "consistent_across_runs": ex.consistent_across_runs,
                "sa": ex.sa_timing.to_json(),
                "defects": ex.def_timing.to_json(),
                "total": ex.tot_timing.to_json(),
            },
        }));
    }

    // Enforce cross-run consistency invariant across overall, every group, every slice, and every route.
    assert!(
        overall.policies_with_unresolved_warnings >= overall.policies_with_timeout,
        "overall invariant violated: policies_with_unresolved_warnings ({}) < policies_with_timeout ({})",
        overall.policies_with_unresolved_warnings,
        overall.policies_with_timeout
    );
    for (label, acc) in by_group
        .iter()
        .chain(by_slice.iter())
        .chain(by_route.iter())
    {
        assert!(
            acc.policies_with_unresolved_warnings >= acc.policies_with_timeout,
            "stratum `{label}` invariant violated: policies_with_unresolved_warnings ({}) < policies_with_timeout ({})",
            acc.policies_with_unresolved_warnings,
            acc.policies_with_timeout
        );
    }

    let by_group_json: BTreeMap<String, JsonValue> = by_group
        .into_iter()
        .map(|(k, v)| (k, v.to_json()))
        .collect();
    let by_slice_json: BTreeMap<String, JsonValue> = by_slice
        .into_iter()
        .map(|(k, v)| (k, v.to_json()))
        .collect();
    let by_route_json: BTreeMap<String, JsonValue> = by_route
        .into_iter()
        .map(|(k, v)| (k, v.to_json()))
        .collect();

    let stage3_config_json = json!({
        "stage3_workers": workers,
        "default_stage3_workers": 1,
        "warmup_runs": WARMUP_RUNS,
        "min_measured_runs": min_runs,
        "fast_measured_runs": fast_runs,
        "fast_case_threshold_ms": FAST_CASE_THRESHOLD_MS,
        "single_query_solver_timeout_ms": SINGLE_QUERY_SOLVER_TIMEOUT_MS,
        "library_default_solver_timeout_ms": AnalysisConfig::default().solver_timeout_ms,
        "stage3_sa_budget": {
            "max_dims": STAGE3_SA_MAX_DIMS,
            "max_queries": STAGE3_SA_MAX_QUERIES,
        },
    });

    let summary_json = json!({
        "config": stage3_config_json,
        "sampling": {
            "seed": format!("0x{STRATIFIED_SAMPLE_SEED:016x}"),
            "target_sample_size": samples.len(),
            "actual_sample_size": rows.len(),
            "warmup_runs": WARMUP_RUNS,
            "min_measured_runs": min_runs,
            "fast_measured_runs": fast_runs,
            "fast_case_threshold_ms": FAST_CASE_THRESHOLD_MS,
            "single_query_solver_timeout_ms": SINGLE_QUERY_SOLVER_TIMEOUT_MS,
            "library_default_solver_timeout_ms": AnalysisConfig::default().solver_timeout_ms,
            "stage3_workers": workers,
            "stage3_workers_used": workers,
            "stage3_sa_budget": {
                "max_dims": STAGE3_SA_MAX_DIMS,
                "max_queries": STAGE3_SA_MAX_QUERIES,
            },
            "single_sample_timing_items": single_sample_timing_items,
            "verdict_inconsistency_count": verdict_inconsistency_count,
        },
        "overall": overall.to_json(),
        "by_group": by_group_json,
        "by_slice": by_slice_json,
        "by_route": by_route_json,
        "executed_proof_scope_route_hits_stage3": executed_proof_scope_routes,
        "defects_by_kind": defects_by_kind,
        "sa_full_3tier_trace_coverage": {
            "checks_total": sa_full_coverage_checks,
            "cond_temporal_checks": sa_full_cond_temporal_checks,
            "sa_coverage_misses": sa_full_coverage_misses,
            "miss_details": sa_full_coverage_miss_details,
        },
        "timing_ms": {
            "stage3_wall_ms": round3(t0.elapsed().as_secs_f64() * 1000.0),
        },
        "cases": rows,
    });

    Stage3Output {
        sample_count: rows.len(),
        single_sample_timing_items,
        sa_full_coverage_checks,
        sa_full_coverage_misses,
        summary_json,
    }
}

// ---------------------------------------------------------------------------
// Section 8: Fast Normal Unit Tests (Non-#[ignore], Always Run in `cargo test`)
// ---------------------------------------------------------------------------

#[test]
fn dogwood_corpus_discovery_dedup_and_tutorial_overlap_audit() {
    let layout = resolve_dogwood_layout();
    let scrubber = PathScrubber::new(&layout);
    let cases = load_official_corpus(&layout);
    let audit = audit_dedup_and_tutorial_overlap(&cases);

    assert_eq!(
        audit.total_directories, 700,
        "expected 700 official corpus dirs"
    );
    assert_eq!(
        cases
            .iter()
            .filter(|c| c.group == CorpusGroup::TemporalOnly)
            .count(),
        578
    );
    assert_eq!(
        cases
            .iter()
            .filter(|c| c.group == CorpusGroup::Mixed)
            .count(),
        28
    );
    assert_eq!(
        cases
            .iter()
            .filter(|c| c.group == CorpusGroup::ProviderOnly)
            .count(),
        94
    );
    assert_eq!(audit.total_traces, 1_184, "expected 1,184 paired traces");
    assert_eq!(
        audit.total_expected_verdicts, 3_972,
        "expected 3,972 official expected verdicts"
    );
    assert_eq!(
        audit.tutorial_entries_checked, 43,
        "expected 43 tutorial/blog fixtures in external_aws_agentcore"
    );
    assert_eq!(
        audit.json["overlap_with_43_tutorial_corpus_count"].as_u64(),
        Some(0),
        "expected 0 literal whitespace-normalized overlaps"
    );
    assert_eq!(
        audit.json["overlap_with_43_tutorial_corpus_comment_stripped_count"].as_u64(),
        Some(0),
        "expected 0 comment-stripped overlaps"
    );
    assert_eq!(
        audit.json["overlap_with_43_tutorial_corpus_annotation_stripped_count"].as_u64(),
        Some(3),
        "expected 3 annotation-stripped rule-body overlaps with external tutorial corpus"
    );
    assert_eq!(
        audit.json["distinct_from_43_tutorial_official_directories_count"].as_u64(),
        Some(697),
        "expected 697 official directories strictly distinct after stripping annotations"
    );
    let ann_entries = audit.json["overlap_entries_annotation_stripped"]
        .as_array()
        .expect("overlap_entries_annotation_stripped array");
    assert_eq!(ann_entries.len(), 3);
    let mapped_pairs: BTreeSet<(String, String)> = ann_entries
        .iter()
        .map(|item| {
            (
                item["tutorial_id"].as_str().unwrap_or("").to_string(),
                item["official_corpus_dir"]
                    .as_str()
                    .unwrap_or("")
                    .to_string(),
            )
        })
        .collect();
    let expected_pairs: BTreeSet<(String, String)> = BTreeSet::from([
        (
            "dw_02_access_not_revoked_since_grant".to_string(),
            "temporal_only/0156_without_since_access_control".to_string(),
        ),
        (
            "dw_03_read_prev_compute_open_session".to_string(),
            "temporal_only/0462_previous_and_without_since_top_level".to_string(),
        ),
        (
            "dw_04_read_heartbeat_since_login_30s".to_string(),
            "temporal_only/0184_since_window_anchor_too_old".to_string(),
        ),
    ]);
    assert_eq!(
        mapped_pairs, expected_pairs,
        "annotation-stripped overlap mapping must match exact upstream tutorial <-> regression pairs"
    );

    let meta = capture_metadata(&layout, &scrubber);
    let commit = meta["dogwood_corpus_commit"].as_str().unwrap_or("");
    assert_eq!(
        commit.len(),
        40,
        "expected 40-char git SHA for dogwood_corpus_commit, got `{commit}`"
    );
    let serialized = serde_json::to_string_pretty(&json!({
        "metadata": meta,
        "dedup_and_overlap": audit.json,
    }))
    .expect("serialize audit");
    assert_no_local_path_leak(&serialized);
}

#[test]
fn dogwood_corpus_stratified_sampler_deterministic_and_covers_slices() {
    let layout = resolve_dogwood_layout();
    let cases = load_official_corpus(&layout);
    let cfg = eval_config();

    // Sample a fast deterministic subset of 30 real directories spanning all three groups
    // so this Debug-mode unit test validates compilation, feature extraction, and sampler
    // determinism in a few seconds.
    let mut selected_cases = Vec::new();
    for (group, take_n) in [
        (CorpusGroup::TemporalOnly, 12usize),
        (CorpusGroup::Mixed, 10usize),
        (CorpusGroup::ProviderOnly, 8usize),
    ] {
        let group_cases: Vec<&OfficialCase> = cases.iter().filter(|c| c.group == group).collect();
        let step = (group_cases.len() / take_n).max(1);
        for c in group_cases.into_iter().step_by(step).take(take_n) {
            selected_cases.push(c.clone());
        }
    }

    let mut records = Vec::new();
    for (idx, c) in selected_cases.iter().enumerate() {
        match compile_official_case(c, &cfg) {
            Ok(bundle) => {
                let cert = classify_bundle(&bundle, &cfg).expect("classify");
                let feats = extract_structural_features(&bundle, &cfg);
                let route = canonical_route_from_cert(&cert).to_string();
                records.push(Stage1CaseRecord {
                    case_idx: idx,
                    compiled: true,
                    compile_error: None,
                    unsupported_category: None,
                    cert: Some(cert),
                    features: Some(feats),
                    canonical_route: Some(route),
                });
            }
            Err(e) => {
                records.push(Stage1CaseRecord {
                    case_idx: idx,
                    compiled: false,
                    compile_error: Some(e),
                    unsupported_category: Some("compile_failed".into()),
                    cert: None,
                    features: None,
                    canonical_route: None,
                });
            }
        }
    }

    let cands = build_unique_sampling_candidates(&selected_cases, &records);
    assert!(
        cands.len() >= 15,
        "expected >= 15 compiled unique candidates in unit subset, got {}",
        cands.len()
    );
    let sample_a = stratified_sample_unique_policies(&cands, 12, STRATIFIED_SAMPLE_SEED);
    let sample_b = stratified_sample_unique_policies(&cands, 12, STRATIFIED_SAMPLE_SEED);
    assert_eq!(sample_a.len(), 12);
    let ids_a: Vec<&str> = sample_a.iter().map(|s| s.case_id.as_str()).collect();
    let ids_b: Vec<&str> = sample_b.iter().map(|s| s.case_id.as_str()).collect();
    assert_eq!(ids_a, ids_b, "stratified sampler must be deterministic");

    let unique_hashes: BTreeSet<&str> = sample_a
        .iter()
        .map(|s| s.norm_ws_policy_hash.as_str())
        .collect();
    assert_eq!(
        unique_hashes.len(),
        sample_a.len(),
        "stratified sample must contain strictly unique normalized policies"
    );
    assert!(
        sample_a
            .iter()
            .any(|s| s.group == CorpusGroup::TemporalOnly)
    );
    assert!(sample_a.iter().any(|s| s.group == CorpusGroup::Mixed));
    assert!(
        sample_a
            .iter()
            .any(|s| s.group == CorpusGroup::ProviderOnly)
    );
    assert!(sample_a.iter().any(|s| s.has_providers));
}

#[test]
fn dogwood_corpus_stage3_default_single_thread_and_cross_run_warning_aggregation() {
    assert_eq!(
        resolve_stage3_workers_from(None),
        1,
        "Stage 3 must default to single-threaded exclusive execution (workers=1)"
    );
    assert_eq!(resolve_stage3_workers_from(Some("")), 1);
    assert_eq!(resolve_stage3_workers_from(Some("0")), 1);
    assert_eq!(resolve_stage3_workers_from(Some("1")), 1);
    assert_eq!(resolve_stage3_workers_from(Some("4")), 4);

    // Simulate Run 1 hitting a solver timeout + bounded warning, followed by Runs 2..5 succeeding cleanly.
    // The cross-run aggregator must preserve Run 1's warnings and keep unresolved >= timeout consistent.
    let mut agg = CrossRunOutcomeAgg::default();
    agg.record_run(
        true,
        true,
        &["SA timeout [(U, A, R)]: solver timeout; retained as sound over-approximation".to_string()],
        None,
        false,
        &[
            "Inconclusive defect check [UnsatisfiableTemporalGuard]: bounded proof only (Tier3BoundedK(8))".to_string(),
            "Inconclusive defect check [ShadowedForbid]: solver timeout (--tlimit-per=12000)".to_string(),
        ],
        None,
        false,
    );
    for _ in 0..4 {
        agg.record_run(false, false, &[], None, false, &[], None, false);
    }

    let union = agg.warnings_union();
    assert_eq!(
        union.len(),
        3,
        "deduplicated union across runs must retain all 3 warnings"
    );
    assert_eq!(agg.max_unresolved_warning_count_across_runs, 3);
    assert_eq!(agg.max_timeout_warning_count_across_runs, 2);
    assert_eq!(agg.timeout_warning_count_union(), 2);
    assert_eq!(agg.bounded_warning_count_union(), 1);
    assert!(agg.any_run_sa_truncated);
    assert!(agg.any_run_sa_timeout);

    // Even when the last run returned Ok with 0 warnings, classification must mark both timeout and unresolved.
    let (has_timeout, has_unresolved) = agg.classify_case(1, true, true);
    assert!(has_timeout);
    assert!(has_unresolved);

    // Verify clean-only policy stays non-timeout / non-unresolved.
    let mut clean_agg = CrossRunOutcomeAgg::default();
    for _ in 0..5 {
        clean_agg.record_run(false, false, &[], None, false, &[], None, false);
    }
    assert_eq!(clean_agg.classify_case(0, true, true), (false, false));
}

#[test]
fn dogwood_corpus_end_to_end_smoke_stages_1_2_3() {
    let layout = resolve_dogwood_layout();
    let scrubber = PathScrubber::new(&layout);
    let all_cases = load_official_corpus(&layout);
    let cfg = eval_config();

    let default_ids = [
        "temporal_only/0018_permit_when_unless",
        "mixed/0001_cedar_and_temporal_formerly",
        "mixed/0004_cedar_when_guardrail_basic",
        "provider_only/0001_regex_matches_uppercase",
    ];
    let pick_ids: Vec<String> = match std::env::var("DOGWOOD_SMOKE_CASE_IDS") {
        Ok(raw) if !raw.trim().is_empty() => raw
            .split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect(),
        _ => default_ids.iter().map(|s| (*s).to_string()).collect(),
    };
    let smoke_runs = std::env::var("DOGWOOD_SMOKE_RUNS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .map(|n| n.max(1))
        .unwrap_or(2);
    let smoke_cases: Vec<OfficialCase> = pick_ids
        .iter()
        .map(|id| {
            all_cases
                .iter()
                .find(|c| c.case_id == *id)
                .unwrap_or_else(|| panic!("expected representative case `{id}` in Dogwood corpus"))
                .clone()
        })
        .collect();

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("tokio runtime");

    rt.block_on(async {
        let s1 = run_stage1_for_cases(&smoke_cases, &cfg, &scrubber, 1).await;
        assert_eq!(
            s1.records.iter().filter(|r| r.compiled).count(),
            smoke_cases.len(),
            "all representative smoke cases must compile"
        );

        let s2 = run_stage2_for_cases(&smoke_cases, &s1, &cfg, &scrubber);
        assert_eq!(
            s2.expected_verdicts_matched, s2.expected_verdicts_total,
            "all native verdicts in smoke subset must match official expected_*.out"
        );
        assert_eq!(s2.ceiling_soundness_mismatches, 0);
        assert_eq!(s2.sa_may_coverage_misses, 0);

        let cands = build_unique_sampling_candidates(&smoke_cases, &s1.records);
        let s3 = run_stage3_for_samples(
            &smoke_cases,
            &s1,
            &cands,
            &cfg,
            &scrubber,
            smoke_runs,
            smoke_runs,
            1,
        )
        .await;
        assert_eq!(s3.sample_count, smoke_cases.len());
        assert_eq!(s3.sa_full_coverage_misses, 0);
        assert_eq!(
            s3.summary_json["config"]["stage3_workers"].as_u64(),
            Some(1),
            "Stage 3 config must record stage3_workers=1"
        );

        let doc = json!({
            "metadata": capture_metadata(&layout, &scrubber),
            "stage1": s1.summary_json,
            "stage2": s2.summary_json,
            "stage3": s3.summary_json,
        });
        let text = serde_json::to_string_pretty(&doc).expect("serialize smoke doc");
        assert_no_local_path_leak(&text);
        if let Some(out_path) = std::env::var_os("DOGWOOD_SMOKE_OUT").filter(|v| !v.is_empty()) {
            fs::write(out_path, format!("{text}\n")).expect("write smoke output");
        }
    });
}

// ---------------------------------------------------------------------------
// Section 9: Release-Grade Full 3-Stage Evaluation & JSON Export Entrypoint
// ---------------------------------------------------------------------------

#[test]
#[ignore]
fn eval_dogwood_official_corpus_and_export_json() {
    let wall_t0 = Instant::now();
    let layout = resolve_dogwood_layout();
    let scrubber = PathScrubber::new(&layout);
    let cfg = eval_config();

    let cases = load_official_corpus(&layout);
    let dedup_audit = audit_dedup_and_tutorial_overlap(&cases);
    assert_eq!(dedup_audit.total_directories, 700);
    assert_eq!(dedup_audit.total_traces, 1_184);
    assert_eq!(dedup_audit.total_expected_verdicts, 3_972);

    let stage1_workers = std::env::var("DOGWOOD_STAGE1_WORKERS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(|n| n.get().clamp(1, 10))
                .unwrap_or(4)
        });

    let stage3_workers = resolve_stage3_workers();

    let rt = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .expect("tokio runtime");

    let (stage1, stage2, stage3) = rt.block_on(async {
        eprintln!(
            "[dogwood-corpus] Stage 1: compiling, classifying, and exporting ceilings across 700 Dogwood official directories (workers={stage1_workers})..."
        );
        let s1 = run_stage1_for_cases(&cases, &cfg, &scrubber, stage1_workers).await;
        eprintln!(
            "[dogwood-corpus] Stage 1 complete in {:.1}s: compiled={}/{}, ceiling_strict_valid={}, routes={}, unsupported={}",
            s1.summary_json["timing_ms"]["stage1_total_wall_ms"]
                .as_f64()
                .unwrap_or(0.0)
                / 1000.0,
            s1.summary_json["compiled_directories"].as_u64().unwrap_or(0),
            cases.len(),
            s1.summary_json["ceiling_export"]["strict_valid_directories"]
                .as_u64()
                .unwrap_or(0),
            s1.summary_json["route_distribution_static_classifier"],
            s1.summary_json["unsupported_reason_breakdown"],
        );

        eprintln!(
            "[dogwood-corpus] Stage 2: replaying all 1,184 paired traces (3,972 expected verdicts) + ceiling soundness/filter + SA coverage..."
        );
        let s2 = run_stage2_for_cases(&cases, &s1, &cfg, &scrubber);
        eprintln!(
            "[dogwood-corpus] Stage 2 complete in {:.1}s: native_agreement={}/{}, ceiling_mismatches={}, sa_may_misses={}",
            s2.summary_json["timing_ms"]["stage2_wall_ms"]
                .as_f64()
                .unwrap_or(0.0)
                / 1000.0,
            s2.expected_verdicts_matched,
            s2.expected_verdicts_total,
            s2.ceiling_soundness_mismatches,
            s2.sa_may_coverage_misses,
        );

        let candidates = build_unique_sampling_candidates(&cases, &s1.records);
        let sampled = stratified_sample_unique_policies(
            &candidates,
            STRATIFIED_TARGET_SIZE,
            STRATIFIED_SAMPLE_SEED,
        );
        eprintln!(
            "[dogwood-corpus] Stage 3: running full SA + defects(with_warnings) + multi-sample timing (1 warmup + >={MIN_MEASURED_RUNS}/{FAST_MEASURED_RUNS} runs, workers={stage3_workers}) on {} stratified unique policies...",
            sampled.len()
        );
        let s3 = run_stage3_for_samples(
            &cases,
            &s1,
            &sampled,
            &cfg,
            &scrubber,
            MIN_MEASURED_RUNS,
            FAST_MEASURED_RUNS,
            stage3_workers,
        )
        .await;
        eprintln!(
            "[dogwood-corpus] Stage 3 complete in {:.1}s: samples={}, sa_3tier_misses={}, single_sample_items={}",
            s3.summary_json["timing_ms"]["stage3_wall_ms"]
                .as_f64()
                .unwrap_or(0.0)
                / 1000.0,
            s3.sample_count,
            s3.sa_full_coverage_misses,
            s3.single_sample_timing_items,
        );
        (s1, s2, s3)
    });

    let total_wall_ms = wall_t0.elapsed().as_secs_f64() * 1000.0;
    let total_sa_coverage_misses = stage2.sa_may_coverage_misses + stage3.sa_full_coverage_misses;

    let report = json!({
        "schema_version": "1.0.0",
        "benchmark": "dogwood_1_2_0_official_regression_corpus",
        "metadata": capture_metadata(&layout, &scrubber),
        "dedup_and_overlap": dedup_audit.json,
        "stage1_full_700_support_and_routing": stage1.summary_json,
        "stage2_full_1184_traces_verification": stage2.summary_json,
        "stage3_stratified_120_full_analysis": stage3.summary_json,
        "totals": {
            "total_directories": dedup_audit.total_directories,
            "total_paired_traces": stage2.traces_total,
            "total_expected_verdicts": stage2.expected_verdicts_total,
            "native_expected_verdicts_matched": stage2.expected_verdicts_matched,
            "ceiling_soundness_mismatches": stage2.ceiling_soundness_mismatches,
            "sa_coverage_misses": total_sa_coverage_misses,
            "stage3_sa_3tier_coverage_checks": stage3.sa_full_coverage_checks,
            "stage3_sample_count": stage3.sample_count,
            "stage3_single_sample_timing_items": stage3.single_sample_timing_items,
            "total_wall_ms": round3(total_wall_ms),
            "total_wall_secs": round3(total_wall_ms / 1000.0),
        },
    });

    let out_path = resolve_export_path();
    let json_text = serde_json::to_string_pretty(&report).expect("serialize dogwood-corpus JSON");
    assert_no_local_path_leak(&json_text);

    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("create export parent dir");
    }
    fs::write(&out_path, format!("{json_text}\n")).expect("write dogwood-corpus JSON");
    eprintln!(
        "[dogwood-corpus] Exported report ({} bytes) in {:.1}s total wall-clock.",
        json_text.len(),
        total_wall_ms / 1000.0
    );

    assert_eq!(
        stage2.expected_verdicts_matched, stage2.expected_verdicts_total,
        "Native Dogwood replay must match 100% of official expected verdicts"
    );
    assert_eq!(
        stage2.ceiling_soundness_mismatches, 0,
        "Cedar ceiling one-way soundness must have 0 mismatches"
    );
    assert_eq!(
        total_sa_coverage_misses, 0,
        "SA summary coverage soundness must have 0 misses"
    );
    assert_eq!(
        stage3.sample_count, STRATIFIED_TARGET_SIZE,
        "Stage 3 must evaluate exact 120 stratified unique policies"
    );
    assert_eq!(
        stage3.single_sample_timing_items, 0,
        "Zero single-sample timing items allowed in Stage 3"
    );
}
