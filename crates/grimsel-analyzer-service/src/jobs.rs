//! Bounded asynchronous job queue, `cvc5` concurrency pool, caching, and direct library execution.

use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, RwLock};
use std::time::{Duration, Instant};

use dogwood_language::{IdSource, ParsedPolicySet, PolicySchema, ServiceSchema};
use grimsel_analyzer::perimeter::{
    BundleDocumentSpan, BundlePolicyDocument, BundleRuntimeControls, PerimeterConfig,
    RegistryConsistencyConfig, annotate_findings_with_document_spans,
    annotate_perimeter_report_with_document_spans, canonical_bundle_inputs_digest,
    canonicalize_effective_roles, check_data_perimeter_with_cached_private_plane,
    check_policy_bindings_consistency_findings, check_policy_bindings_consistency_into_perimeter,
    evaluate_private_plane_consistency, run_static_defect_checks_with_warnings,
};
use grimsel_analyzer::presets::{
    cedar_schemas_equivalent, check_bundle_schema_compatibility, event_schemas_equivalent,
    get_preset, grimsel_schema_snapshot, is_grimsel_action_schema,
};
use grimsel_analyzer::report::{
    AnalyzeReport, ComparisonReport, DefectFinding, PerimeterReport, SourceLineIndex, SourceSpan,
    ValidateReport, map_validation_entry_error, outcome_greenlight_verdict,
    validation_error_finding,
};
use grimsel_analyzer::sa::{
    AccessSummaryBudget, CeilingExportOptions, SigmaKind, export_ceiling_with_options,
    summarize_access, summarize_all_tiers,
};
use grimsel_symcc::{
    AnalysisConfig, CheckOutcome, CompiledDogwoodBundle, DeploymentSchedule, EngineMode,
    Error as SymccError, GreenlightVerdict, check_always_allows, check_always_denies,
    check_disjoint, check_equivalent, check_implies, check_never_errors,
    detect_policy_spelling_sensitivity,
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use tokio::sync::{OwnedSemaphorePermit, Semaphore, broadcast, watch};
use tokio::task::AbortHandle;
use tokio_util::sync::CancellationToken;

use crate::error::{ApiError, error_code, map_symcc_error};
use crate::grimsel_client::{GrimselClient, GrimselVerificationBundle};
use crate::store::{AnalyzerStore, CachedJobOutput, now_unix_ns, now_unix_secs};

const MAX_RETAINED_JOBS: usize = 1024;
const EVENT_CHANNEL_CAPACITY: usize = 64;
const CANCEL_WAIT_TIMEOUT: Duration = Duration::from_secs(5);

/// Supported asynchronous static analysis job kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum JobKind {
    /// Strict validation and 6-class Dogwood static defect checks.
    Validate,
    /// Stratified abstraction (`Sigma_zero`/`Sigma_may`/`Sigma_cond`), optional ceiling export and perimeter.
    Analyze,
    /// 4D Agentic Data Perimeter verification.
    Perimeter,
    /// Refinement check verifying new policy grants no new access over existing policy (`check_implies`).
    CheckNoNewAccess,
    /// Authorization equivalence check (`check_equivalent`).
    CheckEquivalent,
    /// Disjointness check between policy and forbidden access specification (`check_disjoint`, cold start only).
    CheckDisjoint,
    /// Composite health checks (`check_never_errors`, `check_always_allows`, `check_always_denies`).
    HealthChecks,
}

/// Lifecycle state of an asynchronous analysis job.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum JobStatus {
    /// Accepted and waiting for an available solver concurrency slot.
    Queued,
    /// Actively executing against the Rust analyzer library and `cvc5`.
    Running,
    /// Completed successfully with a `result` payload.
    Succeeded,
    /// Terminated with an error payload.
    Failed,
    /// Cancelled via `DELETE /v1/analyzer/jobs/{job_id}`.
    Cancelled,
}

impl JobStatus {
    /// Returns `true` when the job has reached a final state (`succeeded`, `failed`, or `cancelled`).
    pub const fn is_terminal(self) -> bool {
        matches!(self, Self::Succeeded | Self::Failed | Self::Cancelled)
    }
}

/// Summary tier selection for `kind = "analyze"`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SummaryModeOption {
    /// Empty-history exposure (`Sigma_zero`).
    Zero,
    /// Existential-history static exposure (`Sigma_may`).
    May,
    /// Full 5-axis conditional exposure (`Sigma_cond`).
    Cond,
    /// All three tiers (`Sigma_zero`, `Sigma_may`, `Sigma_cond`).
    #[default]
    All,
}

/// Deployment schedule selection for dual-policy comparison jobs.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum UpdateModeOption {
    /// Cold-start independent history comparison.
    #[default]
    Cold,
    /// Live hot-swap transition at `switch_at`.
    Live,
}

/// Optional execution tuning parameters nested under `SubmitJobRequest::options`.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct JobOptions {
    /// Built-in perimeter preset identifier (e.g. `"grimsel-standard"`).
    #[serde(alias = "perimeter_preset")]
    pub preset_id: Option<String>,
    /// Explicit custom 4D [`PerimeterConfig`] overriding `preset_id`.
    #[serde(alias = "perimeter_config")]
    pub perimeter: Option<PerimeterConfig>,
    /// Summary tier mode for `analyze` jobs.
    pub summary_mode: Option<SummaryModeOption>,
    /// Export a standard Cedar `permit` ceiling document from `Sigma_may` / summary results.
    pub export_ceiling: bool,
    /// Export a static over-approximation Cedar `permit` ceiling projecting away temporal clauses.
    pub export_static_ceiling: bool,
    /// Optional explicit temporal engine mode (`partitioned` or `global`; defaults to `partitioned` for Grimsel schemas/bundles).
    pub engine_mode: Option<EngineMode>,
    /// Deployment schedule mode (`cold` or `live`) for comparison jobs.
    pub update_mode: Option<UpdateModeOption>,
    /// Hot-swap step index when `update_mode == live`.
    pub switch_at: usize,
    /// Per-query `cvc5` timeout in milliseconds.
    pub timeout_ms: Option<u64>,
    /// Maximum stratified abstraction query budget.
    pub max_queries: Option<usize>,
    /// Maximum stratified abstraction dimensions.
    pub max_dims: Option<usize>,
    /// Tier-3 bounded history depth `K`.
    #[serde(alias = "max_history_k")]
    pub history_k: Option<usize>,
    /// Accept bounded BMC proof results without failing gate checks.
    pub allow_bounded_bmc: bool,
    /// Skip reading from the short-term input-hash result cache.
    pub bypass_cache: bool,
}

/// Request body for `POST /v1/analyzer/jobs`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SubmitJobRequest {
    /// Analysis job kind.
    pub kind: JobKind,
    /// Target Dogwood policy source (fetched from `--grimsel-url` `GET /v1/policies` if omitted and configured).
    #[serde(default)]
    pub policy: Option<String>,
    /// Baseline/RHS policy source for `check_no_new_access` or `check_equivalent`.
    #[serde(default)]
    pub existing_policy: Option<String>,
    /// Explicit forbidden-access specification policy required for `check_disjoint`.
    #[serde(default)]
    pub access_policy: Option<String>,
    /// Optional Cedar action schema (`.cedarschema`); fetched from `--grimsel-url` or embedded snapshot when omitted.
    #[serde(default)]
    pub schema: Option<String>,
    /// Optional Dogwood event schema (`.dwschema`); fetched from `--grimsel-url` or embedded snapshot when omitted.
    #[serde(default)]
    pub event_schema: Option<String>,
    /// Optional Security Model Bundle schema version tag (must match supported schema version when provided).
    #[serde(default)]
    pub schema_version: Option<String>,
    /// Optional Security Model Bundle digest (`model_hash`) bound to this analysis request for deterministic caching.
    #[serde(default)]
    pub model_hash: Option<String>,
    /// Optional World Registry snapshot for Policy-Registry consistency checks and canonical bundle equality.
    #[serde(default)]
    pub registry: Option<RegistryConsistencyConfig>,
    /// Optional pre-expanded transitive role map (`role -> effective roles`) for canonical bundle equality.
    #[serde(default)]
    pub effective_roles: Option<BTreeMap<String, Vec<String>>>,
    /// Optional typed runtime controls for validation and canonical bundle equality.
    #[serde(default)]
    pub runtime_controls: Option<BundleRuntimeControls>,
    /// Optional policy document metadata list for PolicyBindings checks and canonical bundle equality.
    #[serde(default)]
    pub documents: Option<Vec<BundlePolicyDocument>>,
    /// Optional policy document line-span mappings for universal span attribution and canonical bundle equality.
    #[serde(default)]
    pub document_spans: Option<Vec<BundleDocumentSpan>>,
    /// Top-level alias for `options.preset_id`.
    #[serde(default)]
    pub perimeter_preset: Option<String>,
    /// Top-level alias for `options.perimeter`.
    #[serde(default)]
    pub perimeter_config: Option<PerimeterConfig>,
    /// Optional execution options.
    #[serde(default)]
    pub options: Option<JobOptions>,
}

/// Response body for `POST /v1/analyzer/jobs` (`202 Accepted`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubmitJobResponse {
    /// Unique identifier for polling, SSE streaming, or cancellation.
    pub job_id: String,
    /// Initial job status (`"queued"`).
    pub status: JobStatus,
    /// Creation timestamp in Unix nanoseconds.
    pub created_at_ns: u64,
}

/// Structured stage progress metadata reported during job execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct JobProgress {
    /// Machine-readable execution stage label.
    #[serde(alias = "phase")]
    pub stage: String,
    /// Coarse completion percentage (`0..=100`).
    pub percent: u8,
    /// Human-readable stage description.
    pub message: String,
}

/// Response body for `GET /v1/analyzer/jobs/{job_id}` and terminal SSE `event: done`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JobStateResponse {
    /// Unique job identifier.
    pub job_id: String,
    /// Job kind.
    pub kind: JobKind,
    /// Current lifecycle status.
    pub status: JobStatus,
    /// Latest progress stage.
    pub progress: JobProgress,
    /// Elapsed wall-clock time in milliseconds.
    pub elapsed_ms: u64,
    /// Creation timestamp in Unix nanoseconds.
    pub created_at_ns: u64,
    /// Completion timestamp in Unix nanoseconds when terminal.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub finished_at_ns: Option<u64>,
    /// Security Model Bundle digest verified by this job when available.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model_hash: Option<String>,
    /// Analysis report JSON when `status == succeeded`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub result: Option<serde_json::Value>,
    /// Exported Cedar ceiling policy document when requested on `analyze`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ceiling_cedar: Option<String>,
    /// Exported static over-approximation Cedar ceiling policy document when `export_static_ceiling` is requested on `analyze`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub static_ceiling_cedar: Option<String>,
    /// Explicit CI/UI gate verdict computed without mutating `ProofScope`, `passed`, or `clean`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gate_passed: Option<bool>,
    /// Whether bounded BMC proofs were accepted when computing `gate_passed`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allow_bounded_bmc: Option<bool>,
    /// Effective deployment schedule (`"cold"` or `"live"`) for comparison jobs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub effective_schedule: Option<String>,
    /// Optional job-level warnings (e.g., `check_disjoint` cold-start normalization).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
    /// Human-readable error summary when `status == failed` or `status == cancelled`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    /// Full structured API error envelope when `status == failed` or `status == cancelled`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub error_detail: Option<ApiError>,
}

/// Response body for `DELETE /v1/analyzer/jobs/{job_id}`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CancelJobResponse {
    /// Cancelled (or already terminal) job identifier.
    pub job_id: String,
    /// Resulting job status (`"cancelled"` when cancelled).
    pub status: JobStatus,
}

/// Payload emitted on SSE `event: progress`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JobProgressPayload {
    /// Job identifier.
    pub job_id: String,
    /// Job kind.
    pub kind: JobKind,
    /// Current non-terminal job status.
    pub status: JobStatus,
    /// Current progress details.
    pub progress: JobProgress,
    /// Elapsed milliseconds since job creation.
    pub elapsed_ms: u64,
}

/// Broadcast message delivered to SSE stream subscribers.
#[derive(Debug, Clone)]
pub enum JobStreamMessage {
    /// Intermediate execution phase progress update.
    Progress(JobProgressPayload),
    /// Terminal job snapshot (`succeeded`, `failed`, or `cancelled`).
    Done(Box<JobStateResponse>),
}

/// Initial state returned when subscribing to `GET /v1/analyzer/jobs/{job_id}/stream`.
pub enum JobSubscription {
    /// Job already finished before the SSE client connected.
    AlreadyTerminal(Box<JobStateResponse>),
    /// Job is active or queued; emit `initial` progress then consume `rx` until `Done`.
    Live {
        /// Immediate snapshot of current progress.
        initial: JobProgressPayload,
        /// Broadcast receiver for subsequent progress and terminal `done` events.
        rx: broadcast::Receiver<JobStreamMessage>,
    },
}

/// Single check entry inside [`HealthChecksReport`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HealthCheckEntry {
    /// Raw symbolic check outcome (`proved`, `counterexample`, `symbolic-sat`, `unknown`).
    pub outcome: CheckOutcome,
    /// AWS Greenlight 6-state verification verdict.
    pub verdict: GreenlightVerdict,
}

/// Composite result payload for `kind = "health_checks"`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HealthChecksReport {
    /// Result of `grimsel_symcc::check_never_errors`.
    pub never_errors: HealthCheckEntry,
    /// Result of `grimsel_symcc::check_always_allows`.
    pub always_allows: HealthCheckEntry,
    /// Result of `grimsel_symcc::check_always_denies`.
    pub always_denies: HealthCheckEntry,
}

/// Request body for `POST /v1/analyzer/explain`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExplainRequest {
    /// Dogwood policy source text to informalize.
    pub policy: String,
    /// Optional Cedar action schema used to drop single-namespace prefixes.
    #[serde(default)]
    pub schema: Option<String>,
    /// Optional Dogwood event schema used for pin preamble phrasing.
    #[serde(default)]
    pub event_schema: Option<String>,
}

/// Informalized semi-English explanation for a single policy rule.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExplainedRule {
    /// Rule identifier (`@id` value when present, otherwise positional `policy{idx}`).
    pub policy_id: String,
    /// Source line/column span of the rule within the submitted policy text.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
    /// Deterministic semi-English explanation produced by `dogwood_language::informalize`.
    pub explanation: String,
}

/// Response body for `POST /v1/analyzer/explain`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExplainResponse {
    /// Optional event-schema pin preamble when temporal clauses are present.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub preamble: Option<String>,
    /// Per-rule explanations in source order.
    pub rules: Vec<ExplainedRule>,
}

/// Synchronously informalizes a Dogwood policy into structured semi-English rule explanations.
pub fn explain_policy(req: &ExplainRequest) -> Result<ExplainResponse, ApiError> {
    if req.policy.trim().is_empty() {
        return Err(ApiError::new(
            error_code::INVALID_REQUEST,
            "`policy` must not be empty",
        ));
    }
    let (default_action_schema, default_event_schema) = grimsel_schema_snapshot();
    let action_schema_src = req.schema.as_deref().unwrap_or(default_action_schema);
    let event_schema_src = req.event_schema.as_deref().unwrap_or(default_event_schema);

    let policy_schema = PolicySchema::from_cedarschema_str(action_schema_src).map_err(|err| {
        ApiError::new(
            error_code::POLICY_COMPILE_ERROR,
            format!("invalid action schema: {err}"),
        )
    })?;
    let service_schema = ServiceSchema::builder()
        .event_schema_str(event_schema_src)
        .build()
        .map_err(|err| {
            ApiError::new(
                error_code::POLICY_COMPILE_ERROR,
                format!("invalid event schema: {err}"),
            )
        })?;

    let parsed = ParsedPolicySet::parse(&req.policy, &service_schema).map_err(|err| {
        ApiError::new(
            error_code::POLICY_COMPILE_ERROR,
            format!("failed to parse policy: {err}"),
        )
    })?;
    let parsed = match parsed.with_ids(IdSource::Annotation) {
        Ok(with_ids) => with_ids,
        Err(_) => ParsedPolicySet::parse(&req.policy, &service_schema).map_err(|err| {
            ApiError::new(
                error_code::POLICY_COMPILE_ERROR,
                format!("failed to parse policy: {err}"),
            )
        })?,
    };

    let line_index = SourceLineIndex::new(&req.policy);
    let informal = parsed.informalize(Some(&policy_schema));
    let preamble = informal.preamble.map(|phrase| phrase.to_text());

    let mut rules = Vec::with_capacity(informal.rules.len());
    for (idx, (policy, phrase)) in parsed.policies().zip(informal.rules).enumerate() {
        let explanation = phrase.to_text();
        let policy_id = policy
            .policy_id()
            .map(str::to_string)
            .unwrap_or_else(|| extract_inline_id_or_positional(idx, &explanation));
        let span = phrase
            .span
            .and_then(|(start, end)| line_index.span_for_byte_range(start, end));
        rules.push(ExplainedRule {
            policy_id,
            span,
            explanation,
        });
    }

    Ok(ExplainResponse { preamble, rules })
}

fn extract_inline_id_or_positional(idx: usize, explanation: &str) -> String {
    if let Some(first_line) = explanation.lines().next()
        && let Some(inner) = first_line
            .strip_prefix("@id(\"")
            .and_then(|rest| rest.strip_suffix("\")"))
        && !inner.is_empty()
    {
        return inner.to_string();
    }
    format!("policy{idx}")
}

fn lock_mutex<T>(mutex: &Mutex<T>) -> std::sync::MutexGuard<'_, T> {
    match mutex.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    }
}

fn read_rwlock<T>(lock: &RwLock<T>) -> std::sync::RwLockReadGuard<'_, T> {
    match lock.read() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    }
}

fn write_rwlock<T>(lock: &RwLock<T>) -> std::sync::RwLockWriteGuard<'_, T> {
    match lock.write() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    }
}

struct QueuedGuard {
    counter: Arc<AtomicUsize>,
    armed: bool,
}

impl QueuedGuard {
    fn new(counter: Arc<AtomicUsize>) -> Self {
        Self {
            counter,
            armed: true,
        }
    }

    fn disarm(&mut self) {
        if self.armed {
            self.armed = false;
            self.counter.fetch_sub(1, Ordering::AcqRel);
        }
    }
}

impl Drop for QueuedGuard {
    fn drop(&mut self) {
        self.disarm();
    }
}

struct ActiveGuard {
    counter: Arc<AtomicUsize>,
}

impl Drop for ActiveGuard {
    fn drop(&mut self) {
        self.counter.fetch_sub(1, Ordering::AcqRel);
    }
}

enum SlotReservation {
    PreAcquired {
        permit: OwnedSemaphorePermit,
        active_guard: ActiveGuard,
    },
    Queued {
        queued_guard: QueuedGuard,
    },
}

struct JobState {
    kind: JobKind,
    status: JobStatus,
    progress: JobProgress,
    created_at_ns: u64,
    started_at: Instant,
    finished_at_ns: Option<u64>,
    final_elapsed_ms: Option<u64>,
    model_hash: Option<String>,
    result: Option<serde_json::Value>,
    ceiling_cedar: Option<String>,
    static_ceiling_cedar: Option<String>,
    gate_passed: Option<bool>,
    allow_bounded_bmc: Option<bool>,
    effective_schedule: Option<String>,
    warnings: Vec<String>,
    error: Option<ApiError>,
}

impl JobState {
    fn elapsed_ms(&self) -> u64 {
        self.final_elapsed_ms.unwrap_or_else(|| {
            u64::try_from(self.started_at.elapsed().as_millis()).unwrap_or(u64::MAX)
        })
    }

    fn snapshot(&self, job_id: &str) -> JobStateResponse {
        JobStateResponse {
            job_id: job_id.to_string(),
            kind: self.kind,
            status: self.status,
            progress: self.progress.clone(),
            elapsed_ms: self.elapsed_ms(),
            created_at_ns: self.created_at_ns,
            finished_at_ns: self.finished_at_ns,
            model_hash: self.model_hash.clone(),
            result: self.result.clone(),
            ceiling_cedar: self.ceiling_cedar.clone(),
            static_ceiling_cedar: self.static_ceiling_cedar.clone(),
            gate_passed: self.gate_passed,
            allow_bounded_bmc: self.allow_bounded_bmc,
            effective_schedule: self.effective_schedule.clone(),
            warnings: self.warnings.clone(),
            error: self.error.as_ref().map(|e| e.error.message.clone()),
            error_detail: self.error.clone(),
        }
    }
}

struct JobEntry {
    job_id: String,
    state: Mutex<JobState>,
    cancel: CancellationToken,
    abort_handle: Mutex<Option<AbortHandle>>,
    events_tx: broadcast::Sender<JobStreamMessage>,
    done_tx: watch::Sender<bool>,
    done_rx: watch::Receiver<bool>,
}

impl JobEntry {
    fn new(job_id: String, kind: JobKind, created_at_ns: u64) -> Self {
        let (events_tx, _) = broadcast::channel(EVENT_CHANNEL_CAPACITY);
        let (done_tx, done_rx) = watch::channel(false);
        let state = JobState {
            kind,
            status: JobStatus::Queued,
            progress: JobProgress {
                stage: "queued".to_string(),
                percent: 0,
                message: "waiting for available solver slot".to_string(),
            },
            created_at_ns,
            started_at: Instant::now(),
            finished_at_ns: None,
            final_elapsed_ms: None,
            model_hash: None,
            result: None,
            ceiling_cedar: None,
            static_ceiling_cedar: None,
            gate_passed: None,
            allow_bounded_bmc: None,
            effective_schedule: None,
            warnings: Vec::new(),
            error: None,
        };
        Self {
            job_id,
            state: Mutex::new(state),
            cancel: CancellationToken::new(),
            abort_handle: Mutex::new(None),
            events_tx,
            done_tx,
            done_rx,
        }
    }

    fn set_abort_handle(&self, handle: AbortHandle) {
        let mut guard = lock_mutex(&self.abort_handle);
        *guard = Some(handle);
    }

    fn abort_worker(&self) {
        let guard = lock_mutex(&self.abort_handle);
        if let Some(handle) = guard.as_ref() {
            handle.abort();
        }
    }

    fn mark_worker_exited(&self) {
        let _ = self.done_tx.send(true);
    }

    fn snapshot(&self) -> JobStateResponse {
        let guard = lock_mutex(&self.state);
        guard.snapshot(&self.job_id)
    }

    fn subscribe(&self) -> JobSubscription {
        let guard = lock_mutex(&self.state);
        let snap = guard.snapshot(&self.job_id);
        if snap.status.is_terminal() {
            return JobSubscription::AlreadyTerminal(Box::new(snap));
        }
        let rx = self.events_tx.subscribe();
        let initial = JobProgressPayload {
            job_id: snap.job_id,
            kind: snap.kind,
            status: snap.status,
            progress: snap.progress,
            elapsed_ms: snap.elapsed_ms,
        };
        JobSubscription::Live { initial, rx }
    }

    fn update_progress(&self, status: JobStatus, stage: &str, percent: u8, message: &str) {
        let mut guard = lock_mutex(&self.state);
        if guard.status.is_terminal() || self.cancel.is_cancelled() {
            return;
        }
        guard.status = status;
        guard.progress = JobProgress {
            stage: stage.to_string(),
            percent,
            message: message.to_string(),
        };
        let payload = JobProgressPayload {
            job_id: self.job_id.clone(),
            kind: guard.kind,
            status: guard.status,
            progress: guard.progress.clone(),
            elapsed_ms: guard.elapsed_ms(),
        };
        let _ = self.events_tx.send(JobStreamMessage::Progress(payload));
    }

    /// Atomically transitions the job to `Succeeded` only if it is non-terminal AND uncancelled.
    /// Returns `true` if `Succeeded` was committed, `false` if already terminal or cancelled.
    fn finish_succeeded(&self, output: JobOutput, cached: bool) -> bool {
        let mut guard = lock_mutex(&self.state);
        if guard.status.is_terminal() || self.cancel.is_cancelled() {
            return false;
        }
        let elapsed = guard.elapsed_ms();
        guard.status = JobStatus::Succeeded;
        guard.progress = JobProgress {
            stage: if cached {
                "completed_cached".to_string()
            } else {
                "completed".to_string()
            },
            percent: 100,
            message: if cached {
                "served from short-term result cache".to_string()
            } else {
                "analysis completed".to_string()
            },
        };
        guard.finished_at_ns = Some(now_unix_ns());
        guard.final_elapsed_ms = Some(elapsed);
        guard.model_hash = output.model_hash;
        guard.result = Some(output.result);
        guard.ceiling_cedar = output.ceiling_cedar;
        guard.static_ceiling_cedar = output.static_ceiling_cedar;
        guard.gate_passed = output.gate_passed;
        guard.allow_bounded_bmc = output.allow_bounded_bmc;
        guard.effective_schedule = output.effective_schedule;
        guard.warnings = output.warnings;
        guard.error = None;
        let snapshot = guard.snapshot(&self.job_id);
        let _ = self
            .events_tx
            .send(JobStreamMessage::Done(Box::new(snapshot)));
        true
    }

    /// Atomically transitions the job to `Failed` only if it is non-terminal AND uncancelled.
    fn finish_failed(&self, err: ApiError) -> bool {
        let mut guard = lock_mutex(&self.state);
        if guard.status.is_terminal() || self.cancel.is_cancelled() {
            return false;
        }
        let elapsed = guard.elapsed_ms();
        guard.status = JobStatus::Failed;
        guard.progress = JobProgress {
            stage: "failed".to_string(),
            percent: 100,
            message: err.error.message.clone(),
        };
        guard.finished_at_ns = Some(now_unix_ns());
        guard.final_elapsed_ms = Some(elapsed);
        guard.error = Some(err);
        let snapshot = guard.snapshot(&self.job_id);
        let _ = self
            .events_tx
            .send(JobStreamMessage::Done(Box::new(snapshot)));
        true
    }

    fn finish_cancelled(&self) {
        let mut guard = lock_mutex(&self.state);
        if guard.status.is_terminal() {
            return;
        }
        let elapsed = guard.elapsed_ms();
        guard.status = JobStatus::Cancelled;
        guard.progress = JobProgress {
            stage: "cancelled".to_string(),
            percent: 100,
            message: "job cancelled by request".to_string(),
        };
        guard.finished_at_ns = Some(now_unix_ns());
        guard.final_elapsed_ms = Some(elapsed);
        guard.error = Some(ApiError::new(
            error_code::JOB_CANCELLED,
            "analysis job was cancelled",
        ));
        let snapshot = guard.snapshot(&self.job_id);
        let _ = self
            .events_tx
            .send(JobStreamMessage::Done(Box::new(snapshot)));
    }
}

struct ResolvedJobInput {
    kind: JobKind,
    model_hash: Option<String>,
    verification_declined: bool,
    verification_decline_reasons: Vec<String>,
    policy: String,
    secondary_policy: Option<String>,
    action_schema: String,
    event_schema: String,
    perimeter: Option<PerimeterConfig>,
    bundle_documents: Vec<BundlePolicyDocument>,
    bundle_document_spans: Vec<BundleDocumentSpan>,
    options: JobOptions,
    effective_update_mode: UpdateModeOption,
    effective_schedule: Option<String>,
    job_warnings: Vec<String>,
    analysis_config: AnalysisConfig,
    cache_key: String,
}

#[derive(Serialize)]
struct CacheKeyInput<'a> {
    version: &'static str,
    kind: JobKind,
    model_hash: Option<&'a str>,
    verification_declined: bool,
    policy: &'a str,
    secondary_policy: Option<&'a str>,
    action_schema: &'a str,
    event_schema: &'a str,
    perimeter: Option<&'a PerimeterConfig>,
    effective_registry: Option<&'a RegistryConsistencyConfig>,
    effective_roles: &'a BTreeMap<String, Vec<String>>,
    runtime_controls: Option<&'a BundleRuntimeControls>,
    bundle_documents: &'a [BundlePolicyDocument],
    bundle_document_spans: &'a [BundleDocumentSpan],
    engine_mode: EngineMode,
    summary_mode: SummaryModeOption,
    export_ceiling: bool,
    export_static_ceiling: bool,
    update_mode: UpdateModeOption,
    switch_at: usize,
    timeout_ms: u64,
    max_queries: Option<usize>,
    max_dims: Option<usize>,
    history_k: usize,
    allow_bounded_bmc: bool,
}

struct JobOutput {
    model_hash: Option<String>,
    result: serde_json::Value,
    ceiling_cedar: Option<String>,
    static_ceiling_cedar: Option<String>,
    gate_passed: Option<bool>,
    allow_bounded_bmc: Option<bool>,
    effective_schedule: Option<String>,
    warnings: Vec<String>,
}

/// Configuration subset needed by [`JobManager`].
#[derive(Debug, Clone)]
pub struct JobManagerConfig {
    /// Maximum concurrent `cvc5`-backed analysis jobs.
    pub max_concurrency: usize,
    /// Maximum queued jobs awaiting a concurrency permit before returning HTTP 429.
    pub max_queued_jobs: usize,
    /// Default per-query solver timeout in milliseconds.
    pub default_timeout_ms: u64,
    /// Optional default temporal engine mode when not specified in `JobOptions`.
    pub default_engine_mode: Option<EngineMode>,
    /// Optional explicit `cvc5` executable path.
    pub cvc5_path: Option<std::path::PathBuf>,
    /// Short-term input-hash result cache TTL in seconds.
    pub cache_ttl_secs: u64,
}

/// Coordinates bounded job execution, cancellation, SSE updates, caching, and findings syncing.
pub struct JobManager {
    config: JobManagerConfig,
    semaphore: Arc<Semaphore>,
    active_jobs: Arc<AtomicUsize>,
    queued_jobs: Arc<AtomicUsize>,
    jobs: RwLock<HashMap<String, Arc<JobEntry>>>,
    store: AnalyzerStore,
    grimsel_client: Option<GrimselClient>,
}

impl JobManager {
    /// Creates a new [`JobManager`] backed by `store` and optional `grimsel_client`.
    pub fn new(
        config: JobManagerConfig,
        store: AnalyzerStore,
        grimsel_client: Option<GrimselClient>,
    ) -> Self {
        let max_concurrency = config.max_concurrency.max(1);
        Self {
            semaphore: Arc::new(Semaphore::new(max_concurrency)),
            active_jobs: Arc::new(AtomicUsize::new(0)),
            queued_jobs: Arc::new(AtomicUsize::new(0)),
            jobs: RwLock::new(HashMap::new()),
            store,
            grimsel_client,
            config: JobManagerConfig {
                max_concurrency,
                ..config
            },
        }
    }

    /// Returns the number of currently executing jobs holding a solver concurrency slot.
    pub fn active_jobs(&self) -> usize {
        self.active_jobs.load(Ordering::Acquire)
    }

    /// Returns the number of queued jobs waiting for a concurrency slot.
    pub fn queued_jobs(&self) -> usize {
        self.queued_jobs.load(Ordering::Acquire)
    }

    /// Returns the configured maximum solver concurrency.
    pub fn max_concurrency(&self) -> usize {
        self.config.max_concurrency
    }

    /// Returns a snapshot of `job_id`, or `None` if unknown.
    pub fn get_job(&self, job_id: &str) -> Option<JobStateResponse> {
        let entry = read_rwlock(&self.jobs).get(job_id).cloned()?;
        Some(entry.snapshot())
    }

    /// Subscribes to progress and terminal completion events for `job_id`.
    pub fn subscribe_job(&self, job_id: &str) -> Option<JobSubscription> {
        let entry = read_rwlock(&self.jobs).get(job_id).cloned()?;
        Some(entry.subscribe())
    }

    /// Cancels a queued or running job, aborts its worker handle, awaits bounded cleanup & permit
    /// release, and returns `CLEANUP_TIMEOUT` (HTTP 504) if cleanup does not finish in time.
    pub async fn cancel_job(&self, job_id: &str) -> Result<CancelJobResponse, ApiError> {
        let entry = read_rwlock(&self.jobs)
            .get(job_id)
            .cloned()
            .ok_or_else(|| {
                ApiError::new(error_code::NOT_FOUND, format!("job `{job_id}` not found"))
            })?;

        let current = entry.snapshot();
        if current.status.is_terminal() && *entry.done_rx.borrow() {
            return Ok(CancelJobResponse {
                job_id: current.job_id,
                status: current.status,
            });
        }

        let mut done_rx = entry.done_rx.clone();
        entry.cancel.cancel();
        entry.abort_worker();

        match tokio::time::timeout(CANCEL_WAIT_TIMEOUT, done_rx.wait_for(|done| *done)).await {
            Ok(Ok(_)) => {
                let final_snap = entry.snapshot();
                Ok(CancelJobResponse {
                    job_id: final_snap.job_id,
                    status: final_snap.status,
                })
            }
            Ok(Err(_)) => {
                let final_snap = entry.snapshot();
                if final_snap.status.is_terminal() {
                    Ok(CancelJobResponse {
                        job_id: final_snap.job_id,
                        status: final_snap.status,
                    })
                } else {
                    Err(ApiError::new(
                        error_code::CLEANUP_TIMEOUT,
                        format!(
                            "cancellation cleanup channel closed before job `{job_id}` reached terminal state"
                        ),
                    ))
                }
            }
            Err(_) => Err(ApiError::with_details(
                error_code::CLEANUP_TIMEOUT,
                format!(
                    "cancellation cleanup for job `{job_id}` timed out after {}ms; worker termination is still in progress",
                    CANCEL_WAIT_TIMEOUT.as_millis()
                ),
                serde_json::json!({
                    "job_id": job_id,
                    "timeout_ms": u64::try_from(CANCEL_WAIT_TIMEOUT.as_millis()).unwrap_or(u64::MAX),
                }),
            )),
        }
    }

    /// Cancels all active and queued jobs during graceful service shutdown.
    pub async fn cancel_all(&self) {
        let entries: Vec<Arc<JobEntry>> = read_rwlock(&self.jobs).values().cloned().collect();
        for entry in &entries {
            entry.cancel.cancel();
            entry.abort_worker();
        }
        for entry in entries {
            let mut done_rx = entry.done_rx.clone();
            let _ = tokio::time::timeout(CANCEL_WAIT_TIMEOUT, done_rx.wait_for(|done| *done)).await;
        }
    }

    /// Validates inputs, enforces queue limits, schedules execution, and returns `202` metadata.
    pub async fn submit_job(&self, req: SubmitJobRequest) -> Result<SubmitJobResponse, ApiError> {
        let resolved = self.resolve_and_validate_request(req).await?;
        let reservation = self.reserve_slot()?;

        let job_id = format!("job_{}", uuid::Uuid::new_v4().simple());
        let created_at_ns = now_unix_ns();
        let entry = Arc::new(JobEntry::new(job_id.clone(), resolved.kind, created_at_ns));

        let ctx = JobExecContext {
            semaphore: Arc::clone(&self.semaphore),
            active_jobs: Arc::clone(&self.active_jobs),
            store: self.store.clone(),
            cache_ttl_secs: self.config.cache_ttl_secs,
        };

        let task_entry = Arc::clone(&entry);
        let handle = tokio::spawn(async move {
            run_job_task(task_entry, resolved, reservation, ctx).await;
        });
        entry.set_abort_handle(handle.abort_handle());

        {
            let mut map = write_rwlock(&self.jobs);
            if map.len() >= MAX_RETAINED_JOBS {
                prune_terminal_jobs(&mut map);
            }
            map.insert(job_id.clone(), Arc::clone(&entry));
        }

        Ok(SubmitJobResponse {
            job_id,
            status: JobStatus::Queued,
            created_at_ns,
        })
    }

    fn reserve_slot(&self) -> Result<SlotReservation, ApiError> {
        if let Ok(permit) = Arc::clone(&self.semaphore).try_acquire_owned() {
            self.active_jobs.fetch_add(1, Ordering::AcqRel);
            return Ok(SlotReservation::PreAcquired {
                permit,
                active_guard: ActiveGuard {
                    counter: Arc::clone(&self.active_jobs),
                },
            });
        }

        let max_queued = self.config.max_queued_jobs;
        loop {
            let current = self.queued_jobs.load(Ordering::Acquire);
            if current >= max_queued {
                return Err(ApiError::with_details(
                    error_code::QUEUE_FULL,
                    format!("job queue is full (queued={current}, max_queued_jobs={max_queued})"),
                    serde_json::json!({
                        "queued_jobs": current,
                        "max_queued_jobs": max_queued,
                    }),
                ));
            }
            if self
                .queued_jobs
                .compare_exchange(current, current + 1, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return Ok(SlotReservation::Queued {
                    queued_guard: QueuedGuard::new(Arc::clone(&self.queued_jobs)),
                });
            }
        }
    }

    async fn resolve_and_validate_request(
        &self,
        req: SubmitJobRequest,
    ) -> Result<ResolvedJobInput, ApiError> {
        let mut options = req.options.unwrap_or_default();
        if options.preset_id.is_none() {
            options.preset_id = req.perimeter_preset;
        }
        if options.perimeter.is_none() {
            options.perimeter = req.perimeter_config;
        }

        // Eagerly validate preset_id whenever supplied.
        let resolved_preset = match options.preset_id.as_deref() {
            Some(id) => {
                let preset = get_preset(id).ok_or_else(|| {
                    ApiError::new(
                        error_code::INVALID_REQUEST,
                        format!("unknown perimeter preset `{id}`"),
                    )
                })?;
                Some(preset.config)
            }
            None => None,
        };

        let summary_mode = options.summary_mode.unwrap_or_default();
        let update_mode = options.update_mode.unwrap_or_default();

        if req.kind == JobKind::Analyze
            && summary_mode == SummaryModeOption::Zero
            && (options.export_ceiling || options.export_static_ceiling)
        {
            return Err(ApiError::new(
                error_code::INVALID_REQUEST,
                "`summary_mode = \"zero\"` cannot be combined with `export_ceiling` or `export_static_ceiling`",
            ));
        }

        // `check_disjoint` schedule reconciliation contract:
        // Disjointness verifies that the target policy never grants any access matched by the
        // forbidden-access specification (`access_policy`), which is NOT a pre-switch production
        // policy. Therefore `check_disjoint` ALWAYS executes under `DeploymentSchedule::ColdStart`.
        // Because Grimsel's default UI submission sends `options.update_mode = "live"` even when the
        // update-mode selector is hidden for `check_disjoint`, we normalize `live` -> `cold` rather
        // than failing the request, expose `effective_schedule = "cold"`, and attach an explicit
        // warning on `JobStateResponse`.
        let mut job_warnings = Vec::new();
        let effective_update_mode = if req.kind == JobKind::CheckDisjoint {
            if update_mode == UpdateModeOption::Live {
                job_warnings.push(
                    "`check_disjoint` always executes under cold-start semantics; normalized requested `update_mode = \"live\"` to `cold` (ignoring `switch_at`)"
                        .to_string(),
                );
            }
            UpdateModeOption::Cold
        } else {
            update_mode
        };
        let effective_schedule = match req.kind {
            JobKind::CheckNoNewAccess | JobKind::CheckEquivalent => {
                Some(match effective_update_mode {
                    UpdateModeOption::Cold => "cold".to_string(),
                    UpdateModeOption::Live => "live".to_string(),
                })
            }
            JobKind::CheckDisjoint => Some("cold".to_string()),
            JobKind::Validate | JobKind::Analyze | JobKind::Perimeter | JobKind::HealthChecks => {
                None
            }
        };

        if options.timeout_ms == Some(0) {
            return Err(ApiError::new(
                error_code::INVALID_REQUEST,
                "`timeout_ms` must be >= 1",
            ));
        }

        if req.kind == JobKind::Validate && options.preset_id.is_some() {
            job_warnings.push(
                "4D perimeter presets are not proven by `kind = \"validate\"` (which only runs static defect and registry/quota/isolation checks); submit a `perimeter` or `analyze` job to enforce 4D perimeter rules."
                    .to_string(),
            );
        }

        let mut perimeter = match options.perimeter.clone() {
            Some(explicit) => Some(explicit),
            None => match resolved_preset {
                Some(preset_cfg) => Some(preset_cfg),
                None if req.kind == JobKind::Perimeter => {
                    let default_preset = get_preset("grimsel-standard").ok_or_else(|| {
                        ApiError::new(
                            error_code::INTERNAL_ERROR,
                            "built-in default preset `grimsel-standard` is missing",
                        )
                    })?;
                    Some(default_preset.config)
                }
                None => None,
            },
        };

        let caller_model_hash = req
            .model_hash
            .as_deref()
            .map(str::trim)
            .filter(|h| !h.is_empty())
            .map(str::to_string);
        let caller_registry_missing = req.registry.is_none()
            && options
                .perimeter
                .as_ref()
                .is_none_or(|p| p.registry.is_none());
        let needs_bundle_fetch = self.grimsel_client.is_some()
            && (req.policy.is_none()
                || req.schema.is_none()
                || req.event_schema.is_none()
                || caller_model_hash.is_some()
                || req.runtime_controls.is_some()
                || req.effective_roles.is_some()
                || req.document_spans.is_some()
                || req.documents.is_some()
                || (caller_registry_missing
                    && matches!(
                        req.kind,
                        JobKind::Validate | JobKind::Perimeter | JobKind::Analyze
                    ))
                || (req.kind == JobKind::CheckNoNewAccess && req.existing_policy.is_none()));
        let fetched_bundle: Option<GrimselVerificationBundle> = if needs_bundle_fetch {
            match &self.grimsel_client {
                Some(client) => match client.fetch_verification_bundle().await {
                    Ok(bundle) => Some(bundle),
                    Err(err) => {
                        let warning = if err.contains("HTTP 403") {
                            format!(
                                "GET /v1/verification/bundle returned HTTP 403 Forbidden ({err}); `/v1/verification/bundle` requires a Grimsel Admin Key (`--grimsel-key` / `GRIMSEL_ADMIN_KEY`), not an Agent Key. Falling back to legacy `/v1/schema` & `/v1/policies` or embedded snapshot without World Registry checks or verified `model_hash`."
                            )
                        } else {
                            format!(
                                "GET /v1/verification/bundle failed ({err}); falling back to legacy /v1/schema & /v1/policies or embedded snapshot"
                            )
                        };
                        eprintln!("grimsel-analyzer-service: {warning}");
                        job_warnings.push(warning);
                        None
                    }
                },
                None => None,
            }
        } else {
            None
        };

        // Unified schema compatibility and typed runtime controls check across every job kind.
        let mut verification_decline_reasons: Vec<String> = Vec::new();
        if let Some(msg) = fetched_bundle
            .as_ref()
            .and_then(|b| b.schema_compatibility().error_message().map(str::to_string))
        {
            job_warnings.push(msg.clone());
            verification_decline_reasons.push(msg);
        }
        if let Some(msg) = check_bundle_schema_compatibility(req.schema_version.as_deref())
            .error_message()
            .map(str::to_string)
            && !verification_decline_reasons
                .iter()
                .any(|existing| existing == &msg)
        {
            job_warnings.push(msg.clone());
            verification_decline_reasons.push(msg);
        }

        let (action_schema, event_schema) = match fetched_bundle.as_ref() {
            Some(bundle) => {
                let (_, snap_event) = grimsel_schema_snapshot();
                let resolved_action = req
                    .schema
                    .clone()
                    .unwrap_or_else(|| bundle.schema_cedar.clone());
                let resolved_event = req
                    .event_schema
                    .clone()
                    .or_else(|| bundle.event_schema.clone())
                    .unwrap_or_else(|| snap_event.to_string());
                (resolved_action, resolved_event)
            }
            None => {
                self.resolve_schemas(req.schema.clone(), req.event_schema.clone())
                    .await
            }
        };

        let policy = self
            .resolve_primary_policy(req.policy.clone(), fetched_bundle.as_ref())
            .await?;
        let secondary_policy = self
            .resolve_secondary_policy(
                req.kind,
                req.existing_policy.clone(),
                req.access_policy.clone(),
                fetched_bundle.as_ref(),
            )
            .await?;

        // Resolve canonical bundle components with consistent precedence across both
        // `bundle_matches_caller` and execution:
        // - `registry`: `req.registry` > `perimeter.registry` > `bundle.registry`
        // - `effective_roles`: `req.effective_roles` > `req.registry.effective_roles` >
        //   `perimeter.registry.effective_roles` > `bundle.effective_roles`
        // - `runtime_controls`: `req.runtime_controls` > `bundle.runtime_controls`
        // - `documents` / `document_spans`: explicit request fields > bundle fields (when source matches)
        let effective_registry_base: Option<RegistryConsistencyConfig> = req
            .registry
            .clone()
            .or_else(|| perimeter.as_ref().and_then(|p| p.registry.clone()))
            .or_else(|| fetched_bundle.as_ref().and_then(|b| b.registry.clone()));

        let effective_roles: BTreeMap<String, Vec<String>> =
            if let Some(er) = req.effective_roles.clone() {
                er
            } else if let Some(r) = req
                .registry
                .as_ref()
                .filter(|r| !r.effective_roles.is_empty())
            {
                r.effective_roles.clone()
            } else if let Some(r) = perimeter
                .as_ref()
                .and_then(|p| p.registry.as_ref())
                .filter(|r| !r.effective_roles.is_empty())
            {
                r.effective_roles.clone()
            } else {
                fetched_bundle
                    .as_ref()
                    .map(|b| b.effective_roles.clone())
                    .unwrap_or_default()
            };

        let effective_runtime_controls: Option<BundleRuntimeControls> =
            req.runtime_controls.clone().or_else(|| {
                fetched_bundle
                    .as_ref()
                    .and_then(|b| b.runtime_controls.clone())
            });
        if let Some(controls) = effective_runtime_controls.as_ref()
            && let Err(ctrl_err) = controls.validate()
        {
            let msg = format!(
                "Invalid verification bundle runtime_controls ({ctrl_err}); verified status is declined."
            );
            job_warnings.push(msg.clone());
            verification_decline_reasons.push(msg);
        }

        let effective_registry_for_exec: Option<RegistryConsistencyConfig> = {
            let mut reg = effective_registry_base.clone();
            if !effective_roles.is_empty() {
                let target = reg.get_or_insert_with(RegistryConsistencyConfig::default);
                target.effective_roles = effective_roles.clone();
            }
            reg
        };
        if let Some(reg) = effective_registry_for_exec.clone() {
            match perimeter.as_mut() {
                Some(p) => {
                    p.registry = Some(reg);
                }
                None if matches!(req.kind, JobKind::Validate | JobKind::Analyze) => {
                    perimeter = Some(PerimeterConfig {
                        registry: Some(reg),
                        ..PerimeterConfig::default()
                    });
                }
                None => {}
            }
        }

        let using_bundle_source = fetched_bundle
            .as_ref()
            .is_some_and(|b| b.assembled_source == policy);
        let bundle_documents = match req.documents.clone() {
            Some(docs) => docs,
            None if using_bundle_source => fetched_bundle
                .as_ref()
                .map(|b| b.documents.clone())
                .unwrap_or_default(),
            None => Vec::new(),
        };
        let bundle_document_spans = match req.document_spans.clone() {
            Some(spans) => spans,
            None if using_bundle_source => fetched_bundle
                .as_ref()
                .map(|b| b.document_spans.clone())
                .unwrap_or_default(),
            None => Vec::new(),
        };

        let resolved_schema_version = req
            .schema_version
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .or_else(|| {
                fetched_bundle
                    .as_ref()
                    .and_then(|b| b.schema_version.as_deref())
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
            });

        // Verify caller inputs against the fetched Security Model Bundle using complete canonical
        // typed equality AND full canonical SHA-256 digest comparison covering EVERY registry and
        // bundle field (including `endpoint`, `require_delegation`, `shared`, `write_methods`,
        // `read_methods`, `enum_values`, `max_enum_size`, `max_bits`, `roles`, `effective_roles`,
        // `runtime_controls`, `documents`, and `document_spans`).
        let mut canonical_mismatches: Vec<&'static str> = Vec::new();
        let bundle_matches_caller = fetched_bundle.as_ref().is_some_and(|bundle| {
            let policy_ok = policy == bundle.assembled_source;
            if !policy_ok {
                canonical_mismatches.push("policy (proof-relevant)");
            }
            let existing_ok = req
                .existing_policy
                .as_deref()
                .is_none_or(|p| p == bundle.assembled_source);
            if !existing_ok {
                canonical_mismatches.push("existing_policy (proof-relevant)");
            }
            let access_ok = req.access_policy.is_none();
            if !access_ok {
                canonical_mismatches.push("access_policy (proof-relevant)");
            }
            let schema_ok = cedar_schemas_equivalent(&action_schema, &bundle.schema_cedar);
            if !schema_ok {
                canonical_mismatches.push("schema_cedar (proof-relevant)");
            }
            let event_schema_ok = match bundle.event_schema.as_deref() {
                Some(bes) => event_schemas_equivalent(&event_schema, bes),
                None => {
                    let (_, snap_event) = grimsel_schema_snapshot();
                    event_schemas_equivalent(&event_schema, snap_event)
                }
            };
            if !event_schema_ok {
                canonical_mismatches.push("event_schema (proof-relevant)");
            }
            let schema_version_ok = req
                .schema_version
                .as_deref()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .is_none_or(|v| bundle.schema_version.as_deref().map(str::trim) == Some(v));
            if !schema_version_ok {
                canonical_mismatches.push("schema_version (proof-relevant)");
            }
            let canon_req_reg = effective_registry_base
                .as_ref()
                .map(|r| r.without_effective_roles().canonicalized());
            let canon_bundle_reg = bundle
                .registry
                .as_ref()
                .map(|r| r.without_effective_roles().canonicalized());
            let registry_ok = canon_req_reg == canon_bundle_reg
                && canon_req_reg
                    .as_ref()
                    .map(RegistryConsistencyConfig::canonical_digest)
                    == canon_bundle_reg
                        .as_ref()
                        .map(RegistryConsistencyConfig::canonical_digest);
            if !registry_ok {
                canonical_mismatches.push(
                    "registry (canonical RegistryConfig including agent endpoints/delegation and resource settings)",
                );
            }
            let effective_roles_ok = canonicalize_effective_roles(&effective_roles)
                == canonicalize_effective_roles(&bundle.effective_roles);
            if !effective_roles_ok {
                canonical_mismatches.push("effective_roles (proof-relevant)");
            }
            let canon_req_ctrl = effective_runtime_controls
                .as_ref()
                .map(BundleRuntimeControls::canonicalized);
            let canon_bundle_ctrl = bundle
                .runtime_controls
                .as_ref()
                .map(BundleRuntimeControls::canonicalized);
            let controls_ok = canon_req_ctrl == canon_bundle_ctrl
                && canon_req_ctrl
                    .as_ref()
                    .map(BundleRuntimeControls::canonical_hash)
                    == canon_bundle_ctrl
                        .as_ref()
                        .map(BundleRuntimeControls::canonical_hash);
            if !controls_ok {
                canonical_mismatches
                    .push("runtime_controls (proof-relevant thresholds & retained metadata)");
            }
            let documents_ok = bundle_documents == bundle.documents;
            if !documents_ok {
                canonical_mismatches.push("documents (proof-relevant bindings & metadata)");
            }
            let document_spans_ok = bundle_document_spans == bundle.document_spans;
            if !document_spans_ok {
                canonical_mismatches.push("document_spans (retained attribution metadata)");
            }
            let req_digest = canonical_bundle_inputs_digest(
                resolved_schema_version,
                &policy,
                &action_schema,
                &event_schema,
                effective_registry_base.as_ref(),
                &effective_roles,
                effective_runtime_controls.as_ref(),
                &bundle_documents,
                &bundle_document_spans,
            );
            let digest_ok = req_digest == bundle.canonical_inputs_digest();
            if !digest_ok && canonical_mismatches.is_empty() {
                canonical_mismatches.push("canonical_bundle_digest");
            }
            policy_ok
                && existing_ok
                && access_ok
                && schema_ok
                && event_schema_ok
                && schema_version_ok
                && registry_ok
                && effective_roles_ok
                && controls_ok
                && documents_ok
                && document_spans_ok
                && digest_ok
        });

        let verification_declined = !verification_decline_reasons.is_empty();

        // Never trust unverified caller-supplied `model_hash` without verifying against the live
        // compatible Grimsel verification bundle.
        let model_hash = if verification_declined {
            if let Some(caller_hash) = caller_model_hash {
                job_warnings.push(format!(
                    "Declining caller-supplied model_hash `{caller_hash}` because bundle compatibility/validation failed."
                ));
            }
            None
        } else {
            match (
                caller_model_hash,
                fetched_bundle.as_ref(),
                bundle_matches_caller,
            ) {
                (Some(caller_hash), Some(bundle), true) if caller_hash == bundle.model_hash => {
                    Some(bundle.model_hash.clone())
                }
                (Some(caller_hash), Some(bundle), true) => {
                    job_warnings.push(format!(
                        "Caller-supplied model_hash `{caller_hash}` does not match verified Grimsel bundle model_hash `{}`; using verified bundle model_hash.",
                        bundle.model_hash
                    ));
                    Some(bundle.model_hash.clone())
                }
                (Some(caller_hash), Some(_), false) => {
                    job_warnings.push(format!(
                        "Ignoring caller-supplied model_hash `{caller_hash}` because request inputs differ from the fetched Grimsel verification bundle in: {}.",
                        canonical_mismatches.join(", ")
                    ));
                    None
                }
                (Some(caller_hash), None, _) => {
                    job_warnings.push(format!(
                        "Ignoring unverified caller-supplied model_hash `{caller_hash}` because no Grimsel verification bundle could be verified against the live server."
                    ));
                    None
                }
                (None, Some(bundle), true) => Some(bundle.model_hash.clone()),
                (None, Some(_), false) => {
                    if !canonical_mismatches.is_empty()
                        && (req.registry.is_some()
                            || req.effective_roles.is_some()
                            || req.runtime_controls.is_some()
                            || req.document_spans.is_some()
                            || req.documents.is_some())
                    {
                        job_warnings.push(format!(
                            "Not inheriting live Grimsel bundle model_hash because request inputs differ from the fetched bundle in: {}.",
                            canonical_mismatches.join(", ")
                        ));
                    }
                    None
                }
                (None, None, _) => None,
            }
        };

        let effective_engine_mode = options
            .engine_mode
            .or(self.config.default_engine_mode)
            .unwrap_or_else(|| {
                if self.grimsel_client.is_some()
                    || fetched_bundle.is_some()
                    || is_grimsel_action_schema(&action_schema)
                {
                    EngineMode::Partitioned
                } else {
                    EngineMode::Global
                }
            });

        let mut analysis_config = AnalysisConfig {
            engine_mode: effective_engine_mode,
            solver_timeout_ms: options.timeout_ms.unwrap_or(self.config.default_timeout_ms),
            ..AnalysisConfig::default()
        };
        if let Some(k) = options.history_k {
            analysis_config.max_history_k = k;
        }
        if let Some(path) = &self.config.cvc5_path {
            analysis_config.cvc5_path = Some(path.clone());
        }
        analysis_config
            .validate()
            .map_err(|err| map_symcc_error(&err))?;

        let effective_switch_at = if effective_update_mode == UpdateModeOption::Live {
            options.switch_at
        } else {
            0
        };
        let canon_cache_registry = effective_registry_base
            .as_ref()
            .map(|r| r.without_effective_roles().canonicalized());
        let canon_cache_effective_roles = canonicalize_effective_roles(&effective_roles);
        let canon_cache_controls = effective_runtime_controls
            .as_ref()
            .map(BundleRuntimeControls::canonicalized);
        let key_input = CacheKeyInput {
            version: "v6",
            kind: req.kind,
            model_hash: model_hash.as_deref(),
            verification_declined,
            policy: &policy,
            secondary_policy: secondary_policy.as_deref(),
            action_schema: &action_schema,
            event_schema: &event_schema,
            perimeter: perimeter.as_ref(),
            effective_registry: canon_cache_registry.as_ref(),
            effective_roles: &canon_cache_effective_roles,
            runtime_controls: canon_cache_controls.as_ref(),
            bundle_documents: &bundle_documents,
            bundle_document_spans: &bundle_document_spans,
            engine_mode: analysis_config.engine_mode,
            summary_mode,
            export_ceiling: options.export_ceiling,
            export_static_ceiling: options.export_static_ceiling,
            update_mode: effective_update_mode,
            switch_at: effective_switch_at,
            timeout_ms: analysis_config.solver_timeout_ms,
            max_queries: options.max_queries,
            max_dims: options.max_dims,
            history_k: analysis_config.max_history_k,
            allow_bounded_bmc: options.allow_bounded_bmc,
        };
        let key_bytes = serde_json::to_vec(&key_input).map_err(|err| {
            ApiError::new(
                error_code::INTERNAL_ERROR,
                format!("failed to encode cache key: {err}"),
            )
        })?;
        let cache_key = hex::encode(Sha256::digest(&key_bytes));

        Ok(ResolvedJobInput {
            kind: req.kind,
            model_hash,
            verification_declined,
            verification_decline_reasons,
            policy,
            secondary_policy,
            action_schema,
            event_schema,
            perimeter,
            bundle_documents,
            bundle_document_spans,
            options,
            effective_update_mode,
            effective_schedule,
            job_warnings,
            analysis_config,
            cache_key,
        })
    }

    /// Resolves omitted action/event schemas for `POST /v1/analyzer/explain` using `--grimsel-url`
    /// when configured, falling back to the embedded Grimsel schema snapshot.
    pub async fn resolve_explain_schemas(
        &self,
        schema: Option<String>,
        event_schema: Option<String>,
    ) -> (String, String) {
        self.resolve_schemas(schema, event_schema).await
    }

    async fn resolve_schemas(
        &self,
        schema: Option<String>,
        event_schema: Option<String>,
    ) -> (String, String) {
        if let (Some(action), Some(event)) = (schema.as_ref(), event_schema.as_ref()) {
            return (action.clone(), event.clone());
        }
        let fetched = match &self.grimsel_client {
            Some(client) => match client.fetch_schema().await {
                Ok(payload) => Some(payload),
                Err(err) => {
                    eprintln!(
                        "grimsel-analyzer-service: grimsel schema fetch failed ({err}); falling back to embedded snapshot"
                    );
                    None
                }
            },
            None => None,
        };
        let (snap_action, snap_event) = grimsel_schema_snapshot();
        let resolved_action = schema
            .or_else(|| fetched.as_ref().map(|p| p.action_schema.clone()))
            .unwrap_or_else(|| snap_action.to_string());
        let resolved_event = event_schema
            .or_else(|| fetched.map(|p| p.event_schema))
            .unwrap_or_else(|| snap_event.to_string());
        (resolved_action, resolved_event)
    }

    async fn resolve_primary_policy(
        &self,
        policy: Option<String>,
        bundle: Option<&GrimselVerificationBundle>,
    ) -> Result<String, ApiError> {
        match policy {
            Some(src) if !src.trim().is_empty() => Ok(src),
            Some(_) => Err(ApiError::new(
                error_code::INVALID_REQUEST,
                "`policy` must not be empty",
            )),
            None => {
                if let Some(b) = bundle
                    && !b.assembled_source.trim().is_empty()
                {
                    return Ok(b.assembled_source.clone());
                }
                match &self.grimsel_client {
                    Some(client) => client.fetch_active_policy().await.map_err(|err| {
                        ApiError::new(
                            error_code::INVALID_REQUEST,
                            format!(
                                "missing `policy` and failed to fetch active policy from Grimsel: {err}"
                            ),
                        )
                    }),
                    None => Err(ApiError::new(
                        error_code::INVALID_REQUEST,
                        "missing required field `policy`",
                    )),
                }
            }
        }
    }

    async fn resolve_secondary_policy(
        &self,
        kind: JobKind,
        existing_policy: Option<String>,
        access_policy: Option<String>,
        bundle: Option<&GrimselVerificationBundle>,
    ) -> Result<Option<String>, ApiError> {
        match kind {
            JobKind::CheckNoNewAccess => match existing_policy {
                Some(src) if !src.trim().is_empty() => Ok(Some(src)),
                Some(_) => Err(ApiError::new(
                    error_code::INVALID_REQUEST,
                    "`existing_policy` must not be empty",
                )),
                None => {
                    if let Some(b) = bundle
                        && !b.assembled_source.trim().is_empty()
                    {
                        return Ok(Some(b.assembled_source.clone()));
                    }
                    match &self.grimsel_client {
                        Some(client) => client
                            .fetch_active_policy()
                            .await
                            .map(Some)
                            .map_err(|err| {
                                ApiError::new(
                                    error_code::INVALID_REQUEST,
                                    format!(
                                        "missing `existing_policy` and failed to fetch active policy from Grimsel: {err}"
                                    ),
                                )
                            }),
                        None => Err(ApiError::new(
                            error_code::INVALID_REQUEST,
                            "missing required field `existing_policy` for `check_no_new_access`",
                        )),
                    }
                }
            },
            JobKind::CheckEquivalent => match existing_policy {
                Some(src) if !src.trim().is_empty() => Ok(Some(src)),
                _ => Err(ApiError::new(
                    error_code::INVALID_REQUEST,
                    "missing required field `existing_policy` for `check_equivalent`",
                )),
            },
            JobKind::CheckDisjoint => match access_policy {
                Some(src) if !src.trim().is_empty() => Ok(Some(src)),
                Some(_) => Err(ApiError::new(
                    error_code::INVALID_REQUEST,
                    "`access_policy` must not be empty for `check_disjoint`",
                )),
                None => Err(ApiError::new(
                    error_code::INVALID_REQUEST,
                    "missing required field `access_policy` for `check_disjoint`",
                )),
            },
            JobKind::Validate | JobKind::Analyze | JobKind::Perimeter | JobKind::HealthChecks => {
                Ok(None)
            }
        }
    }
}

fn prune_terminal_jobs(jobs: &mut HashMap<String, Arc<JobEntry>>) {
    let mut terminal: Vec<(u64, String)> = jobs
        .iter()
        .filter_map(|(id, entry)| {
            let snap = entry.snapshot();
            snap.status
                .is_terminal()
                .then_some((snap.created_at_ns, id.clone()))
        })
        .collect();
    terminal.sort_by_key(|(ts, _)| *ts);
    let target_remove = (jobs.len() / 4).max(1);
    for (_, id) in terminal.into_iter().take(target_remove) {
        jobs.remove(&id);
    }
}

struct JobExecContext {
    semaphore: Arc<Semaphore>,
    active_jobs: Arc<AtomicUsize>,
    store: AnalyzerStore,
    cache_ttl_secs: u64,
}

struct TaskExitGuard {
    entry: Arc<JobEntry>,
}

impl Drop for TaskExitGuard {
    fn drop(&mut self) {
        // Runs strictly AFTER `run_job_task_inner` has returned or been dropped on abort,
        // ensuring all `cvc5` child processes, semaphore permits, and active/queued counters
        // have been released before transitioning state (if still non-terminal) and notifying `done_tx`.
        if self.entry.cancel.is_cancelled() {
            self.entry.finish_cancelled();
        } else {
            let _ = self.entry.finish_failed(ApiError::new(
                error_code::INTERNAL_ERROR,
                "analysis worker exited before recording a terminal state",
            ));
        }
        self.entry.mark_worker_exited();
    }
}

struct GateMetadata {
    gate_passed: Option<bool>,
    allow_bounded_bmc: Option<bool>,
}

enum CachedSyncError {
    /// Cached envelope decoded cleanly, but the inner report JSON is malformed for this `JobKind`.
    CorruptReport(String),
    /// Underlying `redb` persistence I/O failed.
    Storage(String),
}

fn attach_job_warnings(warnings: &mut Vec<String>, extra: &[String]) {
    for w in extra {
        if !warnings.contains(w) {
            warnings.push(w.clone());
        }
    }
}

async fn run_job_task(
    entry: Arc<JobEntry>,
    input: ResolvedJobInput,
    reservation: SlotReservation,
    ctx: JobExecContext,
) {
    // Declare `_exit_guard` BEFORE awaiting `run_job_task_inner` so Rust drops the inner future
    // (owning `reservation`, `permit`, `active_guard`, `queued_guard`, and any `cvc5` `Child`)
    // BEFORE `_exit_guard`'s `Drop` signals `done_tx`.
    let _exit_guard = TaskExitGuard {
        entry: Arc::clone(&entry),
    };
    run_job_task_inner(&entry, input, reservation, ctx).await;
}

async fn run_job_task_inner(
    entry: &JobEntry,
    input: ResolvedJobInput,
    reservation: SlotReservation,
    ctx: JobExecContext,
) {
    let JobExecContext {
        semaphore,
        active_jobs,
        store,
        cache_ttl_secs,
    } = ctx;
    let cancel = entry.cancel.clone();

    let (permit, active_guard) = match reservation {
        SlotReservation::PreAcquired {
            permit,
            active_guard,
        } => {
            if cancel.is_cancelled() {
                drop(permit);
                drop(active_guard);
                return;
            }
            (permit, active_guard)
        }
        SlotReservation::Queued { mut queued_guard } => {
            let acquired = tokio::select! {
                biased;
                () = cancel.cancelled() => {
                    drop(queued_guard);
                    return;
                }
                res = semaphore.acquire_owned() => res,
            };
            let permit = match acquired {
                Ok(p) => p,
                Err(_) => {
                    drop(queued_guard);
                    let _ = entry.finish_failed(ApiError::new(
                        error_code::INTERNAL_ERROR,
                        "solver concurrency semaphore closed unexpectedly",
                    ));
                    return;
                }
            };
            queued_guard.disarm();
            active_jobs.fetch_add(1, Ordering::AcqRel);
            let active_guard = ActiveGuard {
                counter: active_jobs,
            };
            if cancel.is_cancelled() {
                drop(permit);
                drop(active_guard);
                return;
            }
            (permit, active_guard)
        }
    };

    entry.update_progress(
        JobStatus::Running,
        "starting",
        5,
        "acquired solver concurrency slot",
    );

    if !input.options.bypass_cache {
        if cancel.is_cancelled() {
            drop(permit);
            drop(active_guard);
            return;
        }
        let cache_lookup = tokio::select! {
            biased;
            () = cancel.cancelled() => {
                drop(permit);
                drop(active_guard);
                return;
            }
            res = lookup_cache_checked(&store, &input.cache_key, cache_ttl_secs) => res,
        };
        let maybe_cached = match cache_lookup {
            Ok(val) => val,
            Err(storage_err) => {
                drop(permit);
                drop(active_guard);
                let _ = entry.finish_failed(ApiError::new(
                    error_code::STORAGE_ERROR,
                    format!("cache lookup failed: {storage_err}"),
                ));
                return;
            }
        };
        if let Some(cached) = maybe_cached {
            if cancel.is_cancelled() {
                drop(permit);
                drop(active_guard);
                return;
            }
            let sync_res = tokio::select! {
                biased;
                () = cancel.cancelled() => {
                    drop(permit);
                    drop(active_guard);
                    return;
                }
                res = sync_cached_output_findings(
                    input.kind,
                    &cached.result,
                    input.options.allow_bounded_bmc,
                    &store,
                    &cancel,
                ) => res,
            };
            match sync_res {
                Ok(Some(computed_gate)) => {
                    if cancel.is_cancelled() {
                        drop(permit);
                        drop(active_guard);
                        return;
                    }
                    let mut warnings = cached.warnings;
                    attach_job_warnings(&mut warnings, &input.job_warnings);
                    let output = JobOutput {
                        model_hash: if input.verification_declined {
                            None
                        } else {
                            input.model_hash.clone().or(cached.model_hash)
                        },
                        result: cached.result,
                        ceiling_cedar: cached.ceiling_cedar,
                        static_ceiling_cedar: cached.static_ceiling_cedar,
                        gate_passed: if input.verification_declined {
                            Some(false)
                        } else {
                            cached.gate_passed.or(computed_gate.gate_passed)
                        },
                        allow_bounded_bmc: cached
                            .allow_bounded_bmc
                            .or(computed_gate.allow_bounded_bmc),
                        effective_schedule: input
                            .effective_schedule
                            .clone()
                            .or(cached.effective_schedule),
                        warnings,
                    };
                    drop(permit);
                    drop(active_guard);
                    let _ = entry.finish_succeeded(output, true);
                    return;
                }
                Ok(None) => {
                    // Cancelled before persisting findings.
                    drop(permit);
                    drop(active_guard);
                    return;
                }
                Err(CachedSyncError::CorruptReport(reason)) => {
                    // Cached envelope decoded, but inner report JSON is malformed for this job kind.
                    // Invalidate the corrupt key and recompute fresh instead of failing or serving garbage.
                    eprintln!(
                        "grimsel-analyzer-service: invalidating corrupt cached report ({reason})"
                    );
                    if cancel.is_cancelled() {
                        drop(permit);
                        drop(active_guard);
                        return;
                    }
                    let inv_res = tokio::select! {
                        biased;
                        () = cancel.cancelled() => {
                            drop(permit);
                            drop(active_guard);
                            return;
                        }
                        res = invalidate_cache_entry_async(&store, &input.cache_key) => res,
                    };
                    if let Err(storage_err) = inv_res {
                        drop(permit);
                        drop(active_guard);
                        let _ = entry.finish_failed(ApiError::new(
                            error_code::STORAGE_ERROR,
                            format!("failed to invalidate corrupt cache entry: {storage_err}"),
                        ));
                        return;
                    }
                }
                Err(CachedSyncError::Storage(storage_err)) => {
                    drop(permit);
                    drop(active_guard);
                    let _ = entry.finish_failed(ApiError::new(
                        error_code::STORAGE_ERROR,
                        format!("failed to persist findings on cache hit: {storage_err}"),
                    ));
                    return;
                }
            }
        }
    }

    if cancel.is_cancelled() {
        drop(permit);
        drop(active_guard);
        return;
    }

    let exec_result = tokio::select! {
        biased;
        () = cancel.cancelled() => None,
        outcome = Box::pin(execute_job(entry, &input, &store, &cancel)) => Some(outcome),
    };

    // Release solver slot and active counter BEFORE cache write & completion signalling so
    // callers observing `DELETE` or terminal `event: done` see the slot immediately available.
    drop(permit);
    drop(active_guard);

    match exec_result {
        None => {
            // `TaskExitGuard` marks `Cancelled` and notifies `done_tx`.
        }
        Some(Ok(mut output)) => {
            if cancel.is_cancelled() {
                return;
            }
            let cached = CachedJobOutput {
                stored_at_secs: now_unix_secs(),
                model_hash: output.model_hash.clone(),
                result: output.result.clone(),
                ceiling_cedar: output.ceiling_cedar.clone(),
                static_ceiling_cedar: output.static_ceiling_cedar.clone(),
                gate_passed: output.gate_passed,
                allow_bounded_bmc: output.allow_bounded_bmc,
                effective_schedule: output.effective_schedule.clone(),
                warnings: output.warnings.clone(),
            };
            let cache_write = tokio::select! {
                biased;
                () = cancel.cancelled() => return,
                res = store_cache_checked(&store, &input.cache_key, cached, cache_ttl_secs, &cancel) => res,
            };
            match cache_write {
                Ok(true) => {
                    attach_job_warnings(&mut output.warnings, &input.job_warnings);
                    let _ = entry.finish_succeeded(output, false);
                }
                Ok(false) => {
                    // Cancelled right before cache write; `TaskExitGuard` marks `Cancelled`.
                }
                Err(storage_err) => {
                    let _ = entry.finish_failed(ApiError::new(
                        error_code::STORAGE_ERROR,
                        format!("failed to write result cache: {storage_err}"),
                    ));
                }
            }
        }
        Some(Err(err)) => {
            let _ = entry.finish_failed(err);
        }
    }
}

async fn lookup_cache_checked(
    store: &AnalyzerStore,
    cache_key: &str,
    ttl_secs: u64,
) -> Result<Option<CachedJobOutput>, String> {
    let store = store.clone();
    let key = cache_key.to_string();
    tokio::task::spawn_blocking(move || store.get_cached_result(&key, ttl_secs))
        .await
        .map_err(|err| format!("cache lookup task join error: {err}"))?
}

async fn invalidate_cache_entry_async(
    store: &AnalyzerStore,
    cache_key: &str,
) -> Result<bool, String> {
    let store = store.clone();
    let key = cache_key.to_string();
    tokio::task::spawn_blocking(move || store.invalidate_cache_entry(&key))
        .await
        .map_err(|err| format!("cache invalidate task join error: {err}"))?
}

async fn store_cache_checked(
    store: &AnalyzerStore,
    cache_key: &str,
    entry: CachedJobOutput,
    ttl_secs: u64,
    cancel: &CancellationToken,
) -> Result<bool, String> {
    if cancel.is_cancelled() {
        return Ok(false);
    }
    let store = store.clone();
    let key = cache_key.to_string();
    let cancel = cancel.clone();
    tokio::task::spawn_blocking(move || {
        if cancel.is_cancelled() {
            return Ok(false);
        }
        store.cache_put(&key, &entry, ttl_secs)?;
        Ok(true)
    })
    .await
    .map_err(|err| format!("cache write task join error: {err}"))?
}

async fn sync_cached_output_findings(
    kind: JobKind,
    result: &serde_json::Value,
    allow_bounded_bmc: bool,
    store: &AnalyzerStore,
    cancel: &CancellationToken,
) -> Result<Option<GateMetadata>, CachedSyncError> {
    match kind {
        JobKind::Validate => {
            let report = serde_json::from_value::<ValidateReport>(result.clone())
                .map_err(|err| CachedSyncError::CorruptReport(err.to_string()))?;
            let persisted = sync_defect_findings_async(store, report.findings, cancel)
                .await
                .map_err(CachedSyncError::Storage)?;
            if !persisted {
                return Ok(None);
            }
            Ok(Some(GateMetadata {
                gate_passed: None,
                allow_bounded_bmc: None,
            }))
        }
        JobKind::Perimeter => {
            let report = serde_json::from_value::<PerimeterReport>(result.clone())
                .map_err(|err| CachedSyncError::CorruptReport(err.to_string()))?;
            let gate_passed = Some(if allow_bounded_bmc {
                report.all_proved_allowing_bounded()
            } else {
                report.clean
            });
            let persisted = sync_perimeter_violations_async(store, report.violations, cancel)
                .await
                .map_err(CachedSyncError::Storage)?;
            if !persisted {
                return Ok(None);
            }
            Ok(Some(GateMetadata {
                gate_passed,
                allow_bounded_bmc: Some(allow_bounded_bmc),
            }))
        }
        JobKind::Analyze => {
            let report = serde_json::from_value::<AnalyzeReport>(result.clone())
                .map_err(|err| CachedSyncError::CorruptReport(err.to_string()))?;
            let gate_passed = report.perimeter.as_ref().map(|p| {
                if allow_bounded_bmc {
                    p.all_proved_allowing_bounded()
                } else {
                    p.clean
                }
            });
            let has_perimeter = report.perimeter.is_some();
            if let Some(perimeter) = report.perimeter {
                let persisted =
                    sync_perimeter_violations_async(store, perimeter.violations, cancel)
                        .await
                        .map_err(CachedSyncError::Storage)?;
                if !persisted {
                    return Ok(None);
                }
            }
            Ok(Some(GateMetadata {
                gate_passed,
                allow_bounded_bmc: has_perimeter.then_some(allow_bounded_bmc),
            }))
        }
        JobKind::CheckNoNewAccess | JobKind::CheckEquivalent | JobKind::CheckDisjoint => {
            let report = serde_json::from_value::<ComparisonReport>(result.clone())
                .map_err(|err| CachedSyncError::CorruptReport(err.to_string()))?;
            let gate_passed = Some(if allow_bounded_bmc {
                report.passed || report.all_proved_allowing_bounded()
            } else {
                report.passed
            });
            Ok(Some(GateMetadata {
                gate_passed,
                allow_bounded_bmc: Some(allow_bounded_bmc),
            }))
        }
        JobKind::HealthChecks => {
            let _ = serde_json::from_value::<HealthChecksReport>(result.clone())
                .map_err(|err| CachedSyncError::CorruptReport(err.to_string()))?;
            Ok(Some(GateMetadata {
                gate_passed: None,
                allow_bounded_bmc: None,
            }))
        }
    }
}

async fn sync_defect_findings_async(
    store: &AnalyzerStore,
    findings: Vec<DefectFinding>,
    cancel: &CancellationToken,
) -> Result<bool, String> {
    if cancel.is_cancelled() {
        return Ok(false);
    }
    if findings.is_empty() {
        return Ok(true);
    }
    let store = store.clone();
    let cancel = cancel.clone();
    tokio::task::spawn_blocking(move || {
        if cancel.is_cancelled() {
            return Ok(false);
        }
        store.sync_defect_findings(&findings)?;
        Ok(true)
    })
    .await
    .map_err(|err| format!("findings sync task join error: {err}"))?
}

async fn sync_perimeter_violations_async(
    store: &AnalyzerStore,
    violations: Vec<grimsel_analyzer::report::PerimeterViolation>,
    cancel: &CancellationToken,
) -> Result<bool, String> {
    if cancel.is_cancelled() {
        return Ok(false);
    }
    if violations.is_empty() {
        return Ok(true);
    }
    let store = store.clone();
    let cancel = cancel.clone();
    tokio::task::spawn_blocking(move || {
        if cancel.is_cancelled() {
            return Ok(false);
        }
        store.sync_perimeter_violations(&violations)?;
        Ok(true)
    })
    .await
    .map_err(|err| format!("perimeter findings sync task join error: {err}"))?
}

fn build_schemas(
    action_schema_src: &str,
    event_schema_src: &str,
) -> Result<(ServiceSchema, PolicySchema), ApiError> {
    let policy_schema = PolicySchema::from_cedarschema_str(action_schema_src).map_err(|err| {
        ApiError::new(
            error_code::POLICY_COMPILE_ERROR,
            format!("invalid action schema: {err}"),
        )
    })?;
    let service_schema = ServiceSchema::builder()
        .event_schema_str(event_schema_src)
        .build()
        .map_err(|err| {
            ApiError::new(
                error_code::POLICY_COMPILE_ERROR,
                format!("invalid event schema: {err}"),
            )
        })?;
    Ok((service_schema, policy_schema))
}

async fn compile_bundle_blocking(
    policy_src: String,
    service_schema: ServiceSchema,
    policy_schema: PolicySchema,
    cfg: AnalysisConfig,
) -> Result<CompiledDogwoodBundle, SymccError> {
    tokio::task::spawn_blocking(move || {
        CompiledDogwoodBundle::from_source(&policy_src, &service_schema, &policy_schema, &cfg)
    })
    .await
    .map_err(|err| SymccError::Serialization(format!("bundle compilation join error: {err}")))?
}

fn map_validate_entry_error(err: SymccError) -> Result<ValidateReport, ApiError> {
    map_validation_entry_error(err).map_err(|other| map_symcc_error(&other))
}

fn build_schedule(input: &ResolvedJobInput) -> DeploymentSchedule {
    match input.effective_update_mode {
        UpdateModeOption::Cold => DeploymentSchedule::ColdStart,
        UpdateModeOption::Live => DeploymentSchedule::LiveUpdate {
            switch_at: input.options.switch_at,
        },
    }
}

async fn execute_job(
    entry: &JobEntry,
    input: &ResolvedJobInput,
    store: &AnalyzerStore,
    cancel: &CancellationToken,
) -> Result<JobOutput, ApiError> {
    entry.update_progress(
        JobStatus::Running,
        "compiling",
        15,
        "compiling schemas and Dogwood policy bundle",
    );
    let (service_schema, policy_schema) = build_schemas(&input.action_schema, &input.event_schema)?;

    match input.kind {
        JobKind::Validate => {
            execute_validate(entry, input, service_schema, policy_schema, store, cancel).await
        }
        JobKind::Analyze => {
            execute_analyze(entry, input, service_schema, policy_schema, store, cancel).await
        }
        JobKind::Perimeter => {
            execute_perimeter(entry, input, service_schema, policy_schema, store, cancel).await
        }
        JobKind::CheckNoNewAccess => {
            execute_check_no_new_access(entry, input, service_schema, policy_schema).await
        }
        JobKind::CheckEquivalent => {
            execute_check_equivalent(entry, input, service_schema, policy_schema).await
        }
        JobKind::CheckDisjoint => {
            execute_check_disjoint(entry, input, service_schema, policy_schema).await
        }
        JobKind::HealthChecks => {
            execute_health_checks(entry, input, service_schema, policy_schema).await
        }
    }
}

async fn execute_validate(
    entry: &JobEntry,
    input: &ResolvedJobInput,
    service_schema: ServiceSchema,
    policy_schema: PolicySchema,
    store: &AnalyzerStore,
    cancel: &CancellationToken,
) -> Result<JobOutput, ApiError> {
    let bundle = match compile_bundle_blocking(
        input.policy.clone(),
        service_schema,
        policy_schema,
        input.analysis_config.clone(),
    )
    .await
    {
        Ok(bundle) => bundle,
        Err(err) => {
            let mut report = map_validate_entry_error(err)?;
            if input.verification_declined {
                for reason in &input.verification_decline_reasons {
                    report.findings.push(validation_error_finding(
                        "bundle_compatibility",
                        None,
                        reason.clone(),
                    ));
                    report.warnings.push(reason.clone());
                }
                report.clean = false;
            }
            let persisted = sync_defect_findings_async(store, report.findings.clone(), cancel)
                .await
                .map_err(|e| ApiError::new(error_code::STORAGE_ERROR, e))?;
            if !persisted || cancel.is_cancelled() {
                return Err(ApiError::new(
                    error_code::JOB_CANCELLED,
                    "analysis job was cancelled",
                ));
            }
            let result = serde_json::to_value(&report).map_err(|e| {
                ApiError::new(
                    error_code::INTERNAL_ERROR,
                    format!("failed to serialize validate report: {e}"),
                )
            })?;
            return Ok(JobOutput {
                model_hash: input.model_hash.clone(),
                result,
                ceiling_cedar: None,
                static_ceiling_cedar: None,
                gate_passed: input.verification_declined.then_some(false),
                allow_bounded_bmc: None,
                effective_schedule: None,
                warnings: Vec::new(),
            });
        }
    };

    entry.update_progress(
        JobStatus::Running,
        "static_defect_checks",
        45,
        "running 6-class Dogwood static defect checks",
    );
    let (mut findings, defect_warnings) = Box::pin(run_static_defect_checks_with_warnings(
        &bundle,
        input.perimeter.as_ref(),
        &input.analysis_config,
    ))
    .await
    .map_err(|err| map_symcc_error(&err))?;

    if !input.bundle_documents.is_empty()
        && let Some(reg) = input.perimeter.as_ref().and_then(|p| p.registry.as_ref())
    {
        findings.extend(check_policy_bindings_consistency_findings(
            &input.bundle_documents,
            &input.bundle_document_spans,
            reg,
        ));
    }
    if !input.bundle_document_spans.is_empty() {
        annotate_findings_with_document_spans(&mut findings, &input.bundle_document_spans);
    }

    let mut warnings = bundle.validation_warnings().to_vec();
    warnings.extend(defect_warnings);
    if input.verification_declined {
        for reason in &input.verification_decline_reasons {
            findings.push(validation_error_finding(
                "bundle_compatibility",
                None,
                reason.clone(),
            ));
            warnings.push(reason.clone());
        }
    }
    let report = ValidateReport::from_findings(findings, warnings);

    if cancel.is_cancelled() {
        return Err(ApiError::new(
            error_code::JOB_CANCELLED,
            "analysis job was cancelled",
        ));
    }

    entry.update_progress(
        JobStatus::Running,
        "persisting_findings",
        90,
        "syncing findings into persistent store",
    );
    let persisted = sync_defect_findings_async(store, report.findings.clone(), cancel)
        .await
        .map_err(|err| ApiError::new(error_code::STORAGE_ERROR, err))?;
    if !persisted || cancel.is_cancelled() {
        return Err(ApiError::new(
            error_code::JOB_CANCELLED,
            "analysis job was cancelled",
        ));
    }

    let result = serde_json::to_value(&report).map_err(|err| {
        ApiError::new(
            error_code::INTERNAL_ERROR,
            format!("failed to serialize validate report: {err}"),
        )
    })?;
    Ok(JobOutput {
        model_hash: input.model_hash.clone(),
        result,
        ceiling_cedar: None,
        static_ceiling_cedar: None,
        gate_passed: input.verification_declined.then_some(false),
        allow_bounded_bmc: None,
        effective_schedule: None,
        warnings: Vec::new(),
    })
}

async fn execute_analyze(
    entry: &JobEntry,
    input: &ResolvedJobInput,
    service_schema: ServiceSchema,
    policy_schema: PolicySchema,
    store: &AnalyzerStore,
    cancel: &CancellationToken,
) -> Result<JobOutput, ApiError> {
    let bundle = compile_bundle_blocking(
        input.policy.clone(),
        service_schema,
        policy_schema,
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;

    let mut budget = AccessSummaryBudget::default();
    if let Some(max_queries) = input.options.max_queries {
        budget.max_queries = max_queries;
    }
    if let Some(max_dims) = input.options.max_dims {
        budget.max_dims = max_dims;
    }

    let summary_mode = input.options.summary_mode.unwrap_or_default();
    entry.update_progress(
        JobStatus::Running,
        "stratified_abstraction",
        30,
        "computing temporal stratified abstraction summaries",
    );
    let summaries = match summary_mode {
        SummaryModeOption::All => {
            Box::pin(summarize_all_tiers(
                &bundle,
                &budget,
                &input.analysis_config,
            ))
            .await
        }
        SummaryModeOption::Zero => {
            Box::pin(summarize_access(
                &bundle,
                SigmaKind::Zero,
                &budget,
                &input.analysis_config,
            ))
            .await
        }
        SummaryModeOption::May => {
            Box::pin(summarize_access(
                &bundle,
                SigmaKind::May,
                &budget,
                &input.analysis_config,
            ))
            .await
        }
        SummaryModeOption::Cond => {
            Box::pin(summarize_access(
                &bundle,
                SigmaKind::Cond,
                &budget,
                &input.analysis_config,
            ))
            .await
        }
    }
    .map_err(|err| map_symcc_error(&err))?;

    let exact_ceiling = if input.options.export_ceiling {
        entry.update_progress(
            JobStatus::Running,
            "export_ceiling",
            62,
            "exporting Cedar ceiling policy",
        );
        let target: Vec<_> = if summary_mode == SummaryModeOption::All {
            summaries
                .iter()
                .filter(|s| s.sigma_kind == SigmaKind::May)
                .cloned()
                .collect()
        } else {
            summaries.clone()
        };
        let text = export_ceiling_with_options(
            &target,
            Some(bundle.augmented_schema()),
            CeilingExportOptions {
                project_temporal: false,
                allow_single_parent_axioms: false,
                require_partial_store_soundness: false,
            },
        )
        .map_err(|err| map_symcc_error(&err))?;
        Some(text)
    } else {
        None
    };

    let static_ceiling_cedar = if input.options.export_static_ceiling {
        entry.update_progress(
            JobStatus::Running,
            "export_static_ceiling",
            68,
            "exporting static over-approximation Cedar ceiling",
        );
        let target: Vec<_> = if summary_mode == SummaryModeOption::All {
            summaries
                .iter()
                .filter(|s| s.sigma_kind == SigmaKind::Cond)
                .cloned()
                .collect()
        } else {
            summaries.clone()
        };
        let text = export_ceiling_with_options(
            &target,
            Some(bundle.augmented_schema()),
            CeilingExportOptions {
                project_temporal: true,
                allow_single_parent_axioms: false,
                require_partial_store_soundness: false,
            },
        )
        .map_err(|err| map_symcc_error(&err))?;
        Some(text)
    } else {
        None
    };

    // Preserve backward compatibility for clients reading `ceiling_cedar` when only
    // `export_static_ceiling` is requested, while also exposing both independently when both flags
    // are enabled.
    let ceiling_cedar = exact_ceiling.or_else(|| static_ceiling_cedar.clone());

    let perimeter = match input.perimeter.as_ref() {
        Some(perim_cfg) => {
            entry.update_progress(
                JobStatus::Running,
                "data_perimeter",
                78,
                "checking 4D Agentic Data Perimeter",
            );
            let cached_private_plane = if perim_cfg.static_exemptions.is_empty()
                && perim_cfg
                    .registry
                    .as_ref()
                    .is_some_and(RegistryConsistencyConfig::has_private_plane_declarations)
            {
                let reg = perim_cfg.registry.as_ref().expect("checked is_some");
                Some(
                    Box::pin(evaluate_private_plane_consistency(
                        &bundle,
                        reg,
                        &input.analysis_config,
                    ))
                    .await
                    .map_err(|err| map_symcc_error(&err))?,
                )
            } else {
                None
            };
            let mut report = Box::pin(check_data_perimeter_with_cached_private_plane(
                &bundle,
                perim_cfg,
                &input.analysis_config,
                cached_private_plane.as_ref(),
            ))
            .await
            .map_err(|err| map_symcc_error(&err))?;
            if !input.bundle_documents.is_empty()
                && let Some(reg) = perim_cfg.registry.as_ref()
            {
                check_policy_bindings_consistency_into_perimeter(
                    &input.bundle_documents,
                    &input.bundle_document_spans,
                    reg,
                    &input.analysis_config,
                    &mut report,
                );
            }
            if !input.bundle_document_spans.is_empty() {
                annotate_perimeter_report_with_document_spans(
                    &mut report,
                    &input.bundle_document_spans,
                );
            }
            if input.verification_declined {
                report.clean = false;
                report
                    .warnings
                    .extend(input.verification_decline_reasons.iter().cloned());
            }
            if cancel.is_cancelled() {
                return Err(ApiError::new(
                    error_code::JOB_CANCELLED,
                    "analysis job was cancelled",
                ));
            }
            let persisted =
                sync_perimeter_violations_async(store, report.violations.clone(), cancel)
                    .await
                    .map_err(|err| ApiError::new(error_code::STORAGE_ERROR, err))?;
            if !persisted || cancel.is_cancelled() {
                return Err(ApiError::new(
                    error_code::JOB_CANCELLED,
                    "analysis job was cancelled",
                ));
            }
            Some(report)
        }
        None => None,
    };

    let gate_passed = if input.verification_declined {
        Some(false)
    } else {
        perimeter.as_ref().map(|p| {
            if input.options.allow_bounded_bmc {
                p.all_proved_allowing_bounded()
            } else {
                p.clean
            }
        })
    };
    let allow_bounded_bmc = perimeter.as_ref().map(|_| input.options.allow_bounded_bmc);

    let mut warnings = bundle.validation_warnings().to_vec();
    for summary in &summaries {
        if summary.truncated {
            warnings.push(format!(
                "summary truncated for {} @ {} (dims={}, queries_used={})",
                summary.sigma_kind,
                summary.env,
                summary.dimensions.len(),
                summary.queries_used,
            ));
        }
    }
    if let Some(ref perim) = perimeter {
        warnings.extend(perim.warnings.iter().cloned());
    }

    let report = AnalyzeReport {
        summaries,
        perimeter,
        warnings,
    };
    let result = serde_json::to_value(&report).map_err(|err| {
        ApiError::new(
            error_code::INTERNAL_ERROR,
            format!("failed to serialize analyze report: {err}"),
        )
    })?;
    Ok(JobOutput {
        model_hash: input.model_hash.clone(),
        result,
        ceiling_cedar,
        static_ceiling_cedar,
        gate_passed,
        allow_bounded_bmc,
        effective_schedule: None,
        warnings: Vec::new(),
    })
}

async fn execute_perimeter(
    entry: &JobEntry,
    input: &ResolvedJobInput,
    service_schema: ServiceSchema,
    policy_schema: PolicySchema,
    store: &AnalyzerStore,
    cancel: &CancellationToken,
) -> Result<JobOutput, ApiError> {
    let perim_cfg = input.perimeter.as_ref().ok_or_else(|| {
        ApiError::new(
            error_code::INTERNAL_ERROR,
            "missing resolved perimeter configuration",
        )
    })?;
    let bundle = compile_bundle_blocking(
        input.policy.clone(),
        service_schema,
        policy_schema,
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;

    entry.update_progress(
        JobStatus::Running,
        "data_perimeter",
        40,
        "verifying 4D Agentic Data Perimeter",
    );
    let mut report = Box::pin(check_data_perimeter_with_cached_private_plane(
        &bundle,
        perim_cfg,
        &input.analysis_config,
        None,
    ))
    .await
    .map_err(|err| map_symcc_error(&err))?;
    if !input.bundle_documents.is_empty()
        && let Some(reg) = perim_cfg.registry.as_ref()
    {
        check_policy_bindings_consistency_into_perimeter(
            &input.bundle_documents,
            &input.bundle_document_spans,
            reg,
            &input.analysis_config,
            &mut report,
        );
    }
    if !input.bundle_document_spans.is_empty() {
        annotate_perimeter_report_with_document_spans(&mut report, &input.bundle_document_spans);
    }
    if input.verification_declined {
        report.clean = false;
        report
            .warnings
            .extend(input.verification_decline_reasons.iter().cloned());
    }

    if cancel.is_cancelled() {
        return Err(ApiError::new(
            error_code::JOB_CANCELLED,
            "analysis job was cancelled",
        ));
    }

    entry.update_progress(
        JobStatus::Running,
        "persisting_findings",
        90,
        "syncing perimeter violations into persistent store",
    );
    let persisted = sync_perimeter_violations_async(store, report.violations.clone(), cancel)
        .await
        .map_err(|err| ApiError::new(error_code::STORAGE_ERROR, err))?;
    if !persisted || cancel.is_cancelled() {
        return Err(ApiError::new(
            error_code::JOB_CANCELLED,
            "analysis job was cancelled",
        ));
    }

    let gate_passed = Some(if input.verification_declined {
        false
    } else if input.options.allow_bounded_bmc {
        report.all_proved_allowing_bounded()
    } else {
        report.clean
    });
    let result = serde_json::to_value(&report).map_err(|err| {
        ApiError::new(
            error_code::INTERNAL_ERROR,
            format!("failed to serialize perimeter report: {err}"),
        )
    })?;
    Ok(JobOutput {
        model_hash: input.model_hash.clone(),
        result,
        ceiling_cedar: None,
        static_ceiling_cedar: None,
        gate_passed,
        allow_bounded_bmc: Some(input.options.allow_bounded_bmc),
        effective_schedule: None,
        warnings: Vec::new(),
    })
}

async fn execute_check_no_new_access(
    entry: &JobEntry,
    input: &ResolvedJobInput,
    service_schema: ServiceSchema,
    policy_schema: PolicySchema,
) -> Result<JobOutput, ApiError> {
    let existing_src = input.secondary_policy.clone().ok_or_else(|| {
        ApiError::new(
            error_code::INVALID_REQUEST,
            "missing required `existing_policy` for `check_no_new_access`",
        )
    })?;
    let new_bundle = compile_bundle_blocking(
        input.policy.clone(),
        service_schema.clone(),
        policy_schema.clone(),
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;
    let existing_bundle = compile_bundle_blocking(
        existing_src,
        service_schema,
        policy_schema,
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;

    let schedule = build_schedule(input);
    entry.update_progress(
        JobStatus::Running,
        "check_implies",
        40,
        "verifying new policy grants no new access over existing policy",
    );
    let mut report = Box::pin(check_implies(
        &new_bundle,
        &existing_bundle,
        schedule,
        &input.analysis_config,
    ))
    .await
    .map_err(|err| map_symcc_error(&err))?;

    if input.verification_declined {
        report.passed = false;
        report.inconclusive = true;
    }
    let gate_passed = Some(if input.verification_declined {
        false
    } else if input.options.allow_bounded_bmc {
        report.passed || report.all_proved_allowing_bounded()
    } else {
        report.passed
    });
    let result = serde_json::to_value(&report).map_err(|err| {
        ApiError::new(
            error_code::INTERNAL_ERROR,
            format!("failed to serialize comparison report: {err}"),
        )
    })?;
    Ok(JobOutput {
        model_hash: input.model_hash.clone(),
        result,
        ceiling_cedar: None,
        static_ceiling_cedar: None,
        gate_passed,
        allow_bounded_bmc: Some(input.options.allow_bounded_bmc),
        effective_schedule: input.effective_schedule.clone(),
        warnings: Vec::new(),
    })
}

async fn execute_check_equivalent(
    entry: &JobEntry,
    input: &ResolvedJobInput,
    service_schema: ServiceSchema,
    policy_schema: PolicySchema,
) -> Result<JobOutput, ApiError> {
    let right_src = input.secondary_policy.clone().ok_or_else(|| {
        ApiError::new(
            error_code::INVALID_REQUEST,
            "missing required `existing_policy` for `check_equivalent`",
        )
    })?;
    let left_bundle = compile_bundle_blocking(
        input.policy.clone(),
        service_schema.clone(),
        policy_schema.clone(),
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;
    let right_bundle = compile_bundle_blocking(
        right_src,
        service_schema,
        policy_schema,
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;

    let schedule = build_schedule(input);
    entry.update_progress(
        JobStatus::Running,
        "check_equivalent",
        40,
        "verifying authorization equivalence across request environments",
    );
    let mut report = Box::pin(check_equivalent(
        &left_bundle,
        &right_bundle,
        schedule,
        &input.analysis_config,
    ))
    .await
    .map_err(|err| map_symcc_error(&err))?;

    if input.verification_declined {
        report.passed = false;
        report.inconclusive = true;
    }
    let gate_passed = Some(if input.verification_declined {
        false
    } else if input.options.allow_bounded_bmc {
        report.passed || report.all_proved_allowing_bounded()
    } else {
        report.passed
    });
    let result = serde_json::to_value(&report).map_err(|err| {
        ApiError::new(
            error_code::INTERNAL_ERROR,
            format!("failed to serialize comparison report: {err}"),
        )
    })?;
    Ok(JobOutput {
        model_hash: input.model_hash.clone(),
        result,
        ceiling_cedar: None,
        static_ceiling_cedar: None,
        gate_passed,
        allow_bounded_bmc: Some(input.options.allow_bounded_bmc),
        effective_schedule: input.effective_schedule.clone(),
        warnings: Vec::new(),
    })
}

async fn execute_check_disjoint(
    entry: &JobEntry,
    input: &ResolvedJobInput,
    service_schema: ServiceSchema,
    policy_schema: PolicySchema,
) -> Result<JobOutput, ApiError> {
    let access_src = input.secondary_policy.clone().ok_or_else(|| {
        ApiError::new(
            error_code::INVALID_REQUEST,
            "missing required `access_policy` for `check_disjoint`",
        )
    })?;
    let policy_bundle = compile_bundle_blocking(
        input.policy.clone(),
        service_schema.clone(),
        policy_schema.clone(),
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;
    let access_bundle = compile_bundle_blocking(
        access_src,
        service_schema,
        policy_schema,
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;

    entry.update_progress(
        JobStatus::Running,
        "check_disjoint",
        40,
        "verifying policy and target access specification are disjoint",
    );
    // `check_disjoint` always executes under `ColdStart` — never treating `access_policy`
    // as a pre-switch production policy even if the caller submitted `update_mode = "live"`.
    let mut report = Box::pin(check_disjoint(
        &policy_bundle,
        &access_bundle,
        DeploymentSchedule::ColdStart,
        &input.analysis_config,
    ))
    .await
    .map_err(|err| map_symcc_error(&err))?;

    if input.verification_declined {
        report.passed = false;
        report.inconclusive = true;
    }
    let gate_passed = Some(if input.verification_declined {
        false
    } else if input.options.allow_bounded_bmc {
        report.passed || report.all_proved_allowing_bounded()
    } else {
        report.passed
    });
    let result = serde_json::to_value(&report).map_err(|err| {
        ApiError::new(
            error_code::INTERNAL_ERROR,
            format!("failed to serialize comparison report: {err}"),
        )
    })?;
    Ok(JobOutput {
        model_hash: input.model_hash.clone(),
        result,
        ceiling_cedar: None,
        static_ceiling_cedar: None,
        gate_passed,
        allow_bounded_bmc: Some(input.options.allow_bounded_bmc),
        effective_schedule: Some("cold".to_string()),
        warnings: Vec::new(),
    })
}

async fn execute_health_checks(
    entry: &JobEntry,
    input: &ResolvedJobInput,
    service_schema: ServiceSchema,
    policy_schema: PolicySchema,
) -> Result<JobOutput, ApiError> {
    let bundle = compile_bundle_blocking(
        input.policy.clone(),
        service_schema,
        policy_schema,
        input.analysis_config.clone(),
    )
    .await
    .map_err(|err| map_symcc_error(&err))?;

    let spelling_sensitive = detect_policy_spelling_sensitivity(&bundle);

    entry.update_progress(
        JobStatus::Running,
        "check_never_errors",
        30,
        "checking that policy never produces runtime evaluation errors",
    );
    let never_errors_outcome = Box::pin(check_never_errors(&bundle, &input.analysis_config))
        .await
        .map_err(|err| map_symcc_error(&err))?;
    let never_errors_verdict =
        outcome_greenlight_verdict(&never_errors_outcome, false, spelling_sensitive);

    entry.update_progress(
        JobStatus::Running,
        "check_always_allows",
        60,
        "checking whether policy always allows",
    );
    let always_allows_outcome = Box::pin(check_always_allows(&bundle, &input.analysis_config))
        .await
        .map_err(|err| map_symcc_error(&err))?;
    let always_allows_verdict =
        outcome_greenlight_verdict(&always_allows_outcome, false, spelling_sensitive);

    entry.update_progress(
        JobStatus::Running,
        "check_always_denies",
        85,
        "checking whether policy always denies",
    );
    let always_denies_outcome = Box::pin(check_always_denies(&bundle, &input.analysis_config))
        .await
        .map_err(|err| map_symcc_error(&err))?;
    let always_denies_verdict =
        outcome_greenlight_verdict(&always_denies_outcome, false, spelling_sensitive);

    let report = HealthChecksReport {
        never_errors: HealthCheckEntry {
            outcome: never_errors_outcome,
            verdict: never_errors_verdict,
        },
        always_allows: HealthCheckEntry {
            outcome: always_allows_outcome,
            verdict: always_allows_verdict,
        },
        always_denies: HealthCheckEntry {
            outcome: always_denies_outcome,
            verdict: always_denies_verdict,
        },
    };
    let result = serde_json::to_value(&report).map_err(|err| {
        ApiError::new(
            error_code::INTERNAL_ERROR,
            format!("failed to serialize health checks report: {err}"),
        )
    })?;
    Ok(JobOutput {
        model_hash: input.model_hash.clone(),
        result,
        ceiling_cedar: None,
        static_ceiling_cedar: None,
        gate_passed: input.verification_declined.then_some(false),
        allow_bounded_bmc: None,
        effective_schedule: None,
        warnings: Vec::new(),
    })
}
