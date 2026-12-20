//! Persistent `redb`-backed storage for finding lifecycle records and short-term job caches.

use std::fmt;
use std::path::Path;
use std::str::FromStr;
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use grimsel_analyzer::compute_perimeter_violation_hash;
use grimsel_analyzer::report::{
    DefectFinding, PerimeterDimension, PerimeterViolation, Severity, SourceSpan,
};
use grimsel_symcc::{CheckOutcome, RequestEnvSummary};
use redb::{
    Database, Durability, ReadableDatabase as _, ReadableTable as _, ReadableTableMetadata as _,
    TableDefinition, TableError,
};
use serde::{Deserialize, Serialize};

const FINDINGS_TABLE: TableDefinition<&str, &[u8]> = TableDefinition::new("analyzer_findings_v1");
const CACHE_TABLE: TableDefinition<&str, &[u8]> = TableDefinition::new("analyzer_result_cache_v1");
const CACHE_PRUNE_THRESHOLD: u64 = 256;

/// Returns the current wall-clock timestamp in Unix nanoseconds.
pub(crate) fn now_unix_ns() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |dur| u64::try_from(dur.as_nanos()).unwrap_or(u64::MAX))
}

/// Returns the current wall-clock timestamp in Unix seconds.
pub(crate) fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |dur| dur.as_secs())
}

/// Lifecycle state of a persisted finding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum FindingStatus {
    /// Newly discovered or unresolved finding.
    Active,
    /// Finding archived after remediation or policy change.
    Archived,
    /// Finding explicitly suppressed by an operator with justification.
    Suppressed,
}

impl fmt::Display for FindingStatus {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Active => f.write_str("active"),
            Self::Archived => f.write_str("archived"),
            Self::Suppressed => f.write_str("suppressed"),
        }
    }
}

impl FromStr for FindingStatus {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s.trim().to_ascii_lowercase().as_str() {
            "active" => Ok(Self::Active),
            "archived" => Ok(Self::Archived),
            "suppressed" => Ok(Self::Suppressed),
            other => Err(format!(
                "invalid status `{other}`; expected `active`, `archived`, or `suppressed`"
            )),
        }
    }
}

/// Parses a severity query string (`high` | `medium` | `info`) case-insensitively.
pub fn parse_severity_filter(raw: &str) -> Result<Severity, String> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "high" => Ok(Severity::High),
        "medium" => Ok(Severity::Medium),
        "info" => Ok(Severity::Info),
        other => Err(format!(
            "invalid severity `{other}`; expected `high`, `medium`, or `info`"
        )),
    }
}

/// Persisted finding record managed through `/v1/analyzer/findings`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FindingRecord {
    /// Stable deterministic hash identifying this finding across scans.
    pub finding_hash: String,
    /// Origin scan category (`"validate"` or `"perimeter"`).
    pub source: String,
    /// Finding kind name (e.g. `"UnconditionalPermitBypassingTemporalGuard"` or `"PerimeterViolation:flow"`).
    pub kind: String,
    /// Severity level (`high`, `medium`, `info`).
    pub severity: Severity,
    /// Operator-managed lifecycle status (`active`, `archived`, `suppressed`).
    pub status: FindingStatus,
    /// Optional originating policy identifier.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub policy_id: Option<String>,
    /// Optional originating temporal leaf identifier.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub leaf_id: Option<String>,
    /// Optional perimeter dimension for perimeter violations.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dimension: Option<PerimeterDimension>,
    /// Optional fine-grained check identifier for perimeter violations.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub check_id: Option<String>,
    /// Affected `RequestEnv` summaries.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub envs: Vec<RequestEnvSummary>,
    /// Human-readable description of the finding.
    pub message: String,
    /// Optional source line/column span inside the `.dw` policy.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
    /// Optional operator justification recorded via `PATCH`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// Optional operator identifier recorded via `PATCH`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub operator: Option<String>,
    /// First-seen timestamp in Unix nanoseconds.
    pub first_seen_ns: u64,
    /// Most recent scan timestamp in Unix nanoseconds.
    pub last_seen_ns: u64,
    /// Most recent status update timestamp in Unix nanoseconds.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub updated_at_ns: Option<u64>,
    /// Structured finding payload aligned with the Grimsel `StoredFinding.finding` wire type.
    #[serde(alias = "finding_json", alias = "payload")]
    pub finding: serde_json::Value,
}

/// Alias matching the persisted finding wire naming convention.
pub type PersistedFinding = FindingRecord;

/// Query filters for `GET /v1/analyzer/findings`.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct FindingsQuery {
    /// Optional status filter (`active` | `archived` | `suppressed`).
    pub status: Option<String>,
    /// Optional severity filter (`high` | `medium` | `info`).
    pub severity: Option<String>,
    /// Optional finding kind filter.
    pub kind: Option<String>,
}

/// Validated filter specification applied when listing findings.
#[derive(Debug, Clone, Default)]
pub struct FindingsFilter {
    /// Optional parsed status filter.
    pub status: Option<FindingStatus>,
    /// Optional parsed severity filter.
    pub severity: Option<Severity>,
    /// Optional finding kind filter.
    pub kind: Option<String>,
}

impl FindingsFilter {
    /// Validates and constructs a [`FindingsFilter`] from raw HTTP query parameters.
    pub fn from_query(query: FindingsQuery) -> Result<Self, String> {
        let status = match query.status.as_deref().map(str::trim) {
            None | Some("") => None,
            Some(raw) => Some(FindingStatus::from_str(raw)?),
        };
        let severity = match query.severity.as_deref().map(str::trim) {
            None | Some("") => None,
            Some(raw) => Some(parse_severity_filter(raw)?),
        };
        let kind = query
            .kind
            .map(|k| k.trim().to_string())
            .filter(|k| !k.is_empty());
        Ok(Self {
            status,
            severity,
            kind,
        })
    }

    fn matches(&self, record: &FindingRecord) -> bool {
        if self.status.is_some_and(|s| record.status != s) {
            return false;
        }
        if self.severity.is_some_and(|s| record.severity != s) {
            return false;
        }
        if let Some(kind) = &self.kind {
            let exact = record.kind.eq_ignore_ascii_case(kind);
            let perimeter_prefix = kind.eq_ignore_ascii_case("PerimeterViolation")
                && record.kind.starts_with("PerimeterViolation");
            if !exact && !perimeter_prefix {
                return false;
            }
        }
        true
    }
}

/// Response body for `GET /v1/analyzer/findings`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FindingsResponse {
    /// Matching finding records sorted by `last_seen_ns` descending.
    pub findings: Vec<FindingRecord>,
    /// Total number of matching findings returned.
    pub total: usize,
}

/// Request body for `PATCH /v1/analyzer/findings/{finding_hash}`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PatchFindingRequest {
    /// Target lifecycle status (`active`, `archived`, `suppressed`).
    pub status: FindingStatus,
    /// Optional operator justification.
    #[serde(default)]
    pub reason: Option<String>,
    /// Optional operator identifier.
    #[serde(default)]
    pub operator: Option<String>,
}

/// Cached output of a completed analysis job stored under its canonical SHA-256 input hash.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CachedJobOutput {
    /// Unix timestamp in seconds when the cache entry was written.
    pub stored_at_secs: u64,
    /// Optional Security Model Bundle digest associated with this cached verification result.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model_hash: Option<String>,
    /// Serialized job result report payload.
    pub result: serde_json::Value,
    /// Optional exported Cedar ceiling policy document.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ceiling_cedar: Option<String>,
    /// Optional exported static over-approximation Cedar ceiling policy document.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub static_ceiling_cedar: Option<String>,
    /// Optional explicit gate outcome computed with `allow_bounded_bmc`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub gate_passed: Option<bool>,
    /// Whether `allow_bounded_bmc` was enabled when evaluating `gate_passed`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allow_bounded_bmc: Option<bool>,
    /// Effective deployment schedule (`"cold"` or `"live"`) when applicable.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub effective_schedule: Option<String>,
    /// Optional job-level warnings preserved alongside the cached output.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<String>,
}

/// Computes a collision-resistant SHA-256 hash for a [`PerimeterViolation`],
/// delegating directly to [`grimsel_analyzer::compute_perimeter_violation_hash`].
pub fn compute_perimeter_finding_hash(violation: &PerimeterViolation) -> String {
    compute_perimeter_violation_hash(violation)
}

fn perimeter_violation_severity(outcome: &CheckOutcome) -> Severity {
    match outcome {
        CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. } => Severity::High,
        CheckOutcome::Unknown { .. } => Severity::Medium,
        CheckOutcome::Proved { .. } => Severity::Info,
    }
}

/// Thread-safe `redb` store backing Findings lifecycle persistence and short-term result caching.
#[derive(Clone)]
pub struct AnalyzerStore {
    db: Arc<Database>,
}

impl AnalyzerStore {
    /// Opens a persistent `redb` database at `db_path`, or an in-memory database when `None`.
    pub fn open(db_path: Option<&Path>) -> Result<Self, String> {
        let db = match db_path {
            Some(path) => {
                if let Some(parent) = path.parent()
                    && !parent.as_os_str().is_empty()
                {
                    std::fs::create_dir_all(parent).map_err(|err| {
                        format!(
                            "failed to create parent directory `{}`: {err}",
                            parent.display()
                        )
                    })?;
                }
                Database::create(path).map_err(|err| {
                    format!("failed to open redb database `{}`: {err}", path.display())
                })?
            }
            None => Database::builder()
                .create_with_backend(redb::backends::InMemoryBackend::new())
                .map_err(|err| format!("failed to create in-memory redb database: {err}"))?,
        };

        let mut init_txn = db
            .begin_write()
            .map_err(|err| format!("begin store init txn: {err}"))?;
        init_txn
            .set_durability(Durability::Immediate)
            .map_err(|err| format!("set store init durability: {err}"))?;
        {
            let _ = init_txn
                .open_table(FINDINGS_TABLE)
                .map_err(|err| format!("init findings table: {err}"))?;
            let _ = init_txn
                .open_table(CACHE_TABLE)
                .map_err(|err| format!("init cache table: {err}"))?;
        }
        init_txn
            .commit()
            .map_err(|err| format!("commit store init txn: {err}"))?;

        Ok(Self { db: Arc::new(db) })
    }

    /// Upserts static defect findings from a `validate` run, preserving operator-set status/reason/operator.
    pub fn sync_defect_findings(&self, findings: &[DefectFinding]) -> Result<(), String> {
        if findings.is_empty() {
            return Ok(());
        }
        let now_ns = now_unix_ns();
        let mut prepared = Vec::with_capacity(findings.len());
        for finding in findings {
            let mut normalized = finding.clone();
            if normalized.finding_hash.is_empty() {
                normalized.finding_hash = normalized.compute_hash();
            }
            let hash = normalized.finding_hash.clone();
            let finding_json = serde_json::to_value(&normalized)
                .map_err(|err| format!("serialize defect finding payload: {err}"))?;
            prepared.push((hash, normalized, finding_json));
        }

        let mut txn = self
            .db
            .begin_write()
            .map_err(|err| format!("begin findings upsert txn: {err}"))?;
        txn.set_durability(Durability::Immediate)
            .map_err(|err| format!("set findings upsert durability: {err}"))?;
        {
            let mut table = txn
                .open_table(FINDINGS_TABLE)
                .map_err(|err| format!("open findings table for upsert: {err}"))?;
            for (hash, finding, finding_json) in prepared {
                let existing_bytes = table
                    .get(hash.as_str())
                    .map_err(|err| format!("lookup finding `{hash}`: {err}"))?
                    .map(|guard| guard.value().to_vec());
                let record = match existing_bytes {
                    Some(bytes) => {
                        let mut existing: FindingRecord = serde_json::from_slice(&bytes)
                            .map_err(|err| format!("decode existing finding `{hash}`: {err}"))?;
                        existing.source = "validate".to_string();
                        existing.kind = finding.kind.to_string();
                        existing.severity = finding.severity;
                        existing.policy_id.clone_from(&finding.policy_id);
                        existing.leaf_id.clone_from(&finding.leaf_id);
                        existing.dimension = None;
                        existing.check_id = None;
                        existing.envs.clone_from(&finding.envs);
                        existing.message.clone_from(&finding.message);
                        existing.span = finding.span.clone();
                        existing.last_seen_ns = now_ns;
                        existing.finding = finding_json;
                        existing
                    }
                    None => FindingRecord {
                        finding_hash: hash.clone(),
                        source: "validate".to_string(),
                        kind: finding.kind.to_string(),
                        severity: finding.severity,
                        status: FindingStatus::Active,
                        policy_id: finding.policy_id,
                        leaf_id: finding.leaf_id,
                        dimension: None,
                        check_id: None,
                        envs: finding.envs,
                        message: finding.message,
                        span: finding.span,
                        reason: None,
                        operator: None,
                        first_seen_ns: now_ns,
                        last_seen_ns: now_ns,
                        updated_at_ns: None,
                        finding: finding_json,
                    },
                };
                let encoded = serde_json::to_vec(&record)
                    .map_err(|err| format!("encode finding `{hash}`: {err}"))?;
                table
                    .insert(hash.as_str(), encoded.as_slice())
                    .map_err(|err| format!("insert finding `{hash}`: {err}"))?;
            }
        }
        txn.commit()
            .map_err(|err| format!("commit findings upsert txn: {err}"))?;
        Ok(())
    }

    /// Upserts perimeter violations from a `perimeter` or `analyze` run, preserving operator-set status/reason/operator.
    pub fn sync_perimeter_violations(
        &self,
        violations: &[PerimeterViolation],
    ) -> Result<(), String> {
        if violations.is_empty() {
            return Ok(());
        }
        let now_ns = now_unix_ns();
        let mut prepared = Vec::with_capacity(violations.len());
        for violation in violations {
            let hash = compute_perimeter_finding_hash(violation);
            let kind = format!("PerimeterViolation:{}", violation.dimension);
            let severity = perimeter_violation_severity(&violation.outcome);
            let mut finding_json = serde_json::json!({
                "finding_hash": &hash,
                "kind": &kind,
                "severity": severity,
                "dimension": violation.dimension,
                "env": &violation.env,
                "envs": [&violation.env],
                "check_id": &violation.check_id,
                "message": &violation.message,
                "outcome": &violation.outcome,
            });
            if let Some(span) = &violation.span
                && let Some(obj) = finding_json.as_object_mut()
                && let Ok(span_val) = serde_json::to_value(span)
            {
                obj.insert("span".to_string(), span_val);
            }
            prepared.push((hash, kind, severity, violation, finding_json));
        }

        let mut txn = self
            .db
            .begin_write()
            .map_err(|err| format!("begin perimeter findings upsert txn: {err}"))?;
        txn.set_durability(Durability::Immediate)
            .map_err(|err| format!("set perimeter findings upsert durability: {err}"))?;
        {
            let mut table = txn
                .open_table(FINDINGS_TABLE)
                .map_err(|err| format!("open findings table for perimeter upsert: {err}"))?;
            for (hash, kind, severity, violation, finding_json) in prepared {
                let existing_bytes = table
                    .get(hash.as_str())
                    .map_err(|err| format!("lookup finding `{hash}`: {err}"))?
                    .map(|guard| guard.value().to_vec());
                let record = match existing_bytes {
                    Some(bytes) => {
                        let mut existing: FindingRecord = serde_json::from_slice(&bytes)
                            .map_err(|err| format!("decode existing finding `{hash}`: {err}"))?;
                        existing.source = "perimeter".to_string();
                        existing.kind = kind;
                        existing.severity = severity;
                        existing.policy_id = None;
                        existing.leaf_id = None;
                        existing.dimension = Some(violation.dimension);
                        existing.check_id.clone_from(&violation.check_id);
                        existing.envs = vec![violation.env.clone()];
                        existing.message.clone_from(&violation.message);
                        existing.span = None;
                        existing.last_seen_ns = now_ns;
                        existing.finding = finding_json;
                        existing
                    }
                    None => FindingRecord {
                        finding_hash: hash.clone(),
                        source: "perimeter".to_string(),
                        kind,
                        severity,
                        status: FindingStatus::Active,
                        policy_id: None,
                        leaf_id: None,
                        dimension: Some(violation.dimension),
                        check_id: violation.check_id.clone(),
                        envs: vec![violation.env.clone()],
                        message: violation.message.clone(),
                        span: None,
                        reason: None,
                        operator: None,
                        first_seen_ns: now_ns,
                        last_seen_ns: now_ns,
                        updated_at_ns: None,
                        finding: finding_json,
                    },
                };
                let encoded = serde_json::to_vec(&record)
                    .map_err(|err| format!("encode perimeter finding `{hash}`: {err}"))?;
                table
                    .insert(hash.as_str(), encoded.as_slice())
                    .map_err(|err| format!("insert perimeter finding `{hash}`: {err}"))?;
            }
        }
        txn.commit()
            .map_err(|err| format!("commit perimeter findings upsert txn: {err}"))?;
        Ok(())
    }

    /// Lists all persisted findings matching `filter`, ordered by `last_seen_ns` descending.
    pub fn list_findings(&self, filter: &FindingsFilter) -> Result<FindingsResponse, String> {
        let read_txn = self
            .db
            .begin_read()
            .map_err(|err| format!("begin findings read txn: {err}"))?;
        let table = match read_txn.open_table(FINDINGS_TABLE) {
            Ok(table) => table,
            Err(TableError::TableDoesNotExist(_)) => {
                return Ok(FindingsResponse {
                    findings: Vec::new(),
                    total: 0,
                });
            }
            Err(err) => return Err(format!("open findings table: {err}")),
        };
        let mut findings = Vec::new();
        for entry in table
            .iter()
            .map_err(|err| format!("iterate findings table: {err}"))?
        {
            let (_key, value) = entry.map_err(|err| format!("read findings entry: {err}"))?;
            let record: FindingRecord = serde_json::from_slice(value.value())
                .map_err(|err| format!("decode finding record: {err}"))?;
            if filter.matches(&record) {
                findings.push(record);
            }
        }
        findings.sort_by(|a, b| {
            b.last_seen_ns
                .cmp(&a.last_seen_ns)
                .then_with(|| a.finding_hash.cmp(&b.finding_hash))
        });
        let total = findings.len();
        Ok(FindingsResponse { findings, total })
    }

    /// Updates status, reason, and operator on an existing finding record, returning `Ok(None)` if absent.
    pub fn patch_finding(
        &self,
        finding_hash: &str,
        patch: PatchFindingRequest,
    ) -> Result<Option<FindingRecord>, String> {
        let now_ns = now_unix_ns();
        let mut txn = self
            .db
            .begin_write()
            .map_err(|err| format!("begin finding patch txn: {err}"))?;
        txn.set_durability(Durability::Immediate)
            .map_err(|err| format!("set finding patch durability: {err}"))?;
        let updated = {
            let mut table = txn
                .open_table(FINDINGS_TABLE)
                .map_err(|err| format!("open findings table for patch: {err}"))?;
            let existing_bytes = table
                .get(finding_hash)
                .map_err(|err| format!("lookup finding `{finding_hash}`: {err}"))?
                .map(|guard| guard.value().to_vec());
            let Some(bytes) = existing_bytes else {
                drop(table);
                drop(txn);
                return Ok(None);
            };
            let mut record: FindingRecord = serde_json::from_slice(&bytes)
                .map_err(|err| format!("decode finding `{finding_hash}`: {err}"))?;
            record.status = patch.status;
            record.reason = patch.reason;
            record.operator = patch.operator;
            record.updated_at_ns = Some(now_ns);
            let encoded = serde_json::to_vec(&record)
                .map_err(|err| format!("encode patched finding `{finding_hash}`: {err}"))?;
            table
                .insert(finding_hash, encoded.as_slice())
                .map_err(|err| format!("store patched finding `{finding_hash}`: {err}"))?;
            record
        };
        txn.commit()
            .map_err(|err| format!("commit finding patch txn: {err}"))?;
        Ok(Some(updated))
    }

    /// Explicitly deletes a cached job entry by key (e.g., when corrupt JSON is detected).
    /// Returns `Ok(true)` if an entry existed and was removed.
    pub fn invalidate_cache_entry(&self, key: &str) -> Result<bool, String> {
        let mut txn = self
            .db
            .begin_write()
            .map_err(|err| format!("begin cache invalidate txn: {err}"))?;
        txn.set_durability(Durability::Immediate)
            .map_err(|err| format!("set cache invalidate durability: {err}"))?;
        let removed = {
            let mut table = txn
                .open_table(CACHE_TABLE)
                .map_err(|err| format!("open cache table for invalidate: {err}"))?;
            table
                .remove(key)
                .map_err(|err| format!("remove cache key `{key}`: {err}"))?
                .is_some()
        };
        txn.commit()
            .map_err(|err| format!("commit cache invalidate txn: {err}"))?;
        Ok(removed)
    }

    /// Alias for [`Self::cache_get`], distinguishing corrupt cached JSON (invalidated as a miss)
    /// from underlying `redb` I/O failures (propagated as `Err`).
    pub fn get_cached_result(
        &self,
        key: &str,
        ttl_secs: u64,
    ) -> Result<Option<CachedJobOutput>, String> {
        self.cache_get(key, ttl_secs)
    }

    /// Looks up a cached job output by SHA-256 key, returning `Ok(None)` if missing, expired,
    /// or corrupt (after deleting the corrupt entry from `redb`), and `Err` on `redb` I/O failure.
    pub fn cache_get(&self, key: &str, ttl_secs: u64) -> Result<Option<CachedJobOutput>, String> {
        if ttl_secs == 0 {
            return Ok(None);
        }
        let raw_bytes = {
            let read_txn = self
                .db
                .begin_read()
                .map_err(|err| format!("begin cache read txn: {err}"))?;
            let table = match read_txn.open_table(CACHE_TABLE) {
                Ok(table) => table,
                Err(TableError::TableDoesNotExist(_)) => return Ok(None),
                Err(err) => return Err(format!("open cache table: {err}")),
            };
            table
                .get(key)
                .map_err(|err| format!("lookup cache key `{key}`: {err}"))?
                .map(|guard| guard.value().to_vec())
        };
        let Some(bytes) = raw_bytes else {
            return Ok(None);
        };
        let entry: CachedJobOutput = match serde_json::from_slice(&bytes) {
            Ok(entry) => entry,
            Err(_) => {
                // Corrupt cached JSON: explicitly delete the bad key and treat as a clean miss.
                // Any redb storage I/O failure during deletion propagates upward.
                self.invalidate_cache_entry(key)?;
                return Ok(None);
            }
        };
        if now_unix_secs().saturating_sub(entry.stored_at_secs) > ttl_secs {
            return Ok(None);
        }
        Ok(Some(entry))
    }

    /// Stores a completed job output in the short-term cache table and prunes expired entries when large.
    pub fn cache_put(
        &self,
        key: &str,
        entry: &CachedJobOutput,
        ttl_secs: u64,
    ) -> Result<(), String> {
        if ttl_secs == 0 {
            return Ok(());
        }
        let encoded = serde_json::to_vec(entry)
            .map_err(|err| format!("encode cache entry `{key}`: {err}"))?;
        let now_secs = now_unix_secs();
        let mut txn = self
            .db
            .begin_write()
            .map_err(|err| format!("begin cache write txn: {err}"))?;
        txn.set_durability(Durability::Immediate)
            .map_err(|err| format!("set cache write durability: {err}"))?;
        {
            let mut table = txn
                .open_table(CACHE_TABLE)
                .map_err(|err| format!("open cache table for write: {err}"))?;
            let table_len = table
                .len()
                .map_err(|err| format!("read cache table len: {err}"))?;
            if table_len >= CACHE_PRUNE_THRESHOLD {
                let mut expired_keys = Vec::new();
                for item in table
                    .iter()
                    .map_err(|err| format!("iterate cache table for prune: {err}"))?
                {
                    let (k, v) =
                        item.map_err(|err| format!("read cache entry during prune: {err}"))?;
                    let is_expired = match serde_json::from_slice::<CachedJobOutput>(v.value()) {
                        Ok(cached) => now_secs.saturating_sub(cached.stored_at_secs) > ttl_secs,
                        Err(_) => true,
                    };
                    if is_expired {
                        expired_keys.push(k.value().to_string());
                    }
                }
                for stale in &expired_keys {
                    table
                        .remove(stale.as_str())
                        .map_err(|err| format!("prune stale cache key `{stale}`: {err}"))?;
                }
            }
            table
                .insert(key, encoded.as_slice())
                .map_err(|err| format!("insert cache entry `{key}`: {err}"))?;
        }
        txn.commit()
            .map_err(|err| format!("commit cache write txn: {err}"))?;
        Ok(())
    }
}
