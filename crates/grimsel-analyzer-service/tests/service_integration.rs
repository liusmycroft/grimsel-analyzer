//! End-to-end HTTP and SSE integration tests for `grimsel-analyzer-service`.

use std::collections::HashSet;
use std::path::Path;
#[cfg(unix)]
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use axum::http::header::{
    ACCESS_CONTROL_ALLOW_ORIGIN, ACCESS_CONTROL_REQUEST_HEADERS, ACCESS_CONTROL_REQUEST_METHOD,
    AUTHORIZATION, ORIGIN,
};
use axum::http::{HeaderMap, StatusCode};
use axum::routing::get;
use axum::{Json, Router};
use grimsel_analyzer::report::{
    ComparisonReport, DefectKind, PerimeterDimension, PerimeterViolation, ValidateReport,
};
use grimsel_analyzer_service::error::{ApiError, error_code};
use grimsel_analyzer_service::jobs::{
    CancelJobResponse, ExplainResponse, JobStateResponse, JobStatus, SubmitJobResponse,
};
use grimsel_analyzer_service::store::{
    AnalyzerStore, CachedJobOutput, FindingRecord, FindingStatus, FindingsFilter, FindingsResponse,
    PatchFindingRequest, compute_perimeter_finding_hash,
};
use grimsel_analyzer_service::{AnalyzerService, HealthResponse, PresetsResponse, ServiceConfig};
use grimsel_symcc::{CheckOutcome, RequestEnvSummary, resolve_cvc5_path};
use redb::{Database, ReadableDatabase as _, ReadableTable as _, TableDefinition};
use serde_json::{Value, json};
use tempfile::TempDir;

const CACHE_TABLE: TableDefinition<&str, &[u8]> = TableDefinition::new("analyzer_result_cache_v1");

const MINI_SCHEMA: &str = r#"
namespace App {
  type SystemContext = {
    now: datetime
  };

  type ReadInput = {
    document: String
  };
  type ReadOutput = { };

  type TransferInput = {
    amount: Long,
    requestId: String
  };
  type TransferOutput = { };

  type ApproveInput = {
    requestId: String,
    approver: String
  };
  type ApproveOutput = { };

  entity Gateway;
  entity Agent = {
    id: String
  };

  action "Read" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: {
      input: ReadInput,
      output?: ReadOutput,
      system: SystemContext
    }
  };

  action "Transfer" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: {
      input: TransferInput,
      output?: TransferOutput,
      system: SystemContext
    }
  };

  action "Approve" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: {
      input: ApproveInput,
      output?: ApproveOutput,
      system: SystemContext
    }
  };
}
"#;

const MINI_EVENTS: &str = r#"
decision event <A>::request {
    ...inputs(A),
    callerPrincipal:   principalType(A),
    callerResource:    resourceType(A),
    requestId:         String,
    sessionId:         String,
}

event <A>::response {
    ...inputs(A),
    ...outputs(A),
    callerPrincipal:   principalType(A),
    callerResource:    resourceType(A),
    requestId:         String,
    sessionId:         String,
}

event <A>::error {
    ...inputs(A),
    callerPrincipal:   principalType(A),
    callerResource:    resourceType(A),
    requestId:         String,
    sessionId:         String,
}
"#;

const MINI_CLEAN_POLICY: &str = r#"
permit (
    principal,
    action == App::Action::"Read",
    resource
);

permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when temporal {
    formerly within 10m App::Action::"Approve"::request{ input.requestId: context.input.requestId }
};
"#;

const MINI_BOUNDED_POLICY: &str = r#"
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when temporal {
    exists (rid: String). (
        formerly within 10m App::Action::"Approve"::request{ input.requestId: rid }
        && formerly within 10m App::Action::"Transfer"::request{ input.requestId: rid }
    )
};
"#;

const MINI_BYPASS_POLICY: &str = r#"
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when temporal {
    formerly within 10m App::Action::"Approve"::request{ input.requestId: context.input.requestId }
};

permit (
    principal,
    action == App::Action::"Transfer",
    resource
);
"#;

/// Policy with one temporally guarded rule and three distinct partial bypass rules
/// on the exact same guarded rule & RequestEnv (leaving `amount == 200` uncovered so
/// each bypass emits an independent `UnconditionalPermitBypassingTemporalGuard` finding).
const MINI_MULTI_BYPASS_POLICY: &str = r#"
@id("guarded_transfer")
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when temporal {
    formerly within 10m App::Action::"Approve"::request{ input.requestId: context.input.requestId }
};

@id("bypass_small")
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when {
    context.input.amount < 100
};

@id("bypass_vip")
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when {
    context.input.amount > 1000
};

@id("bypass_exact")
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when {
    context.input.amount == 500
};
"#;

const MINI_AMOUNT_POLICY: &str = r#"
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when {
    context.input.amount > 10
};
"#;

const MINI_DISJOINT_FORBIDDEN_POLICY: &str = r#"
permit (
    principal,
    action == App::Action::"Transfer",
    resource
)
when {
    context.input.amount < 5
};
"#;

const GRIMSEL_MINIMAL_POLICY: &str = r#"
@id("allow_home_read")
permit (principal, action == Box::Action::"fs:read", resource)
when {
    context.input.path == "~"
};
"#;

/// Self-contained 20-rule multi-hop delegation & fine-grained white-box IFC policy fixture
/// (embedded directly so `cargo test` has zero sibling-repository path dependencies).
const DELEGATION_AND_IFC_POLICY: &str = r#"
// Multi-hop delegation & white-box set-inclusion IFC example policy.

@id("shell_exec")
@description("Allow shell execution; destructive integrity guard is enforced via context.dbox.integ_classes.")
permit (principal, action == Box::Action::"shell:exec", resource);

@id("fs_read")
@description("Allow reading the home root and files under ~/proj or /workspace; paths outside are denied by default.")
permit (principal, action == Box::Action::"fs:read", resource)
when {
    context.input.path == "~" ||
    context.input.path == "~/proj" ||
    context.input.path like "~/proj/*" ||
    context.input.path like "/workspace/*"
}
unless {
    context.input.path like "*/.ssh/*" ||
    context.input.path like "*/.aws/*"
};

@id("fs_write")
@description("Allow file writes; taint propagation and object versioning are enforced by the kernel.")
permit (principal, action == Box::Action::"fs:write", resource);

@id("fs_move")
@description("Allow renames; source labels are joined into destination by the kernel.")
permit (principal, action == Box::Action::"fs:move", resource);

@id("fs_delete")
@description("Allow file deletion; destructive operations require empty integ_classes.")
permit (principal, action == Box::Action::"fs:delete", resource);

@id("net_connect")
@description("Allow outbound L4 connections subject to positive containsAll confidentiality clearance.")
permit (principal, action == Box::Action::"net:connect", resource);

@id("http_request")
@description("Allow HTTP requests subject to positive containsAll confidentiality clearance.")
permit (principal, action == Box::Action::"http:request", resource);

@id("websocket_connect")
@description("Allow WebSocket connections subject to positive containsAll confidentiality clearance.")
permit (principal, action == Box::Action::"websocket:connect", resource);

@id("mcp_call")
@description("Allow MCP tool calls subject to positive containsAll confidentiality clearance.")
permit (principal, action == Box::Action::"mcp:call", resource);

@id("agent_handoff")
@description("Allow task handoff to another agent under delegation scope and depth guards.")
permit (principal, action == Box::Action::"agent:handoff", resource);

@id("agent_message")
@description("Allow agent-to-agent messages; typed low-bandwidth channels are metered per (agent, epoch, channel).")
permit (principal, action == Box::Action::"agent:message", resource);

@id("global_require_dbox_context")
@description("Deny all requests when kernel-projected context.dbox is absent.")
forbid (principal, action, resource)
when {
    !(context has dbox)
};

@id("max_delegation_depth")
@description("Deny delegation chains deeper than 3 hops.")
forbid (principal, action, resource)
when {
    context has dbox &&
    context.dbox has delegation &&
    context.dbox.delegation.hop_count > 3
};

@id("delegation_out_of_scope")
@description("Deny requests outside the intersected scopes of the delegation chain.")
forbid (principal, action, resource)
when {
    context has dbox &&
    context.dbox has delegation &&
    !context.dbox.delegation.in_scope
};

@id("delegation_risky_chain")
@description("Deny requests when an upstream principal in the delegation chain is risky or quarantined.")
forbid (principal, action, resource)
when {
    context has dbox &&
    context.dbox has delegation &&
    context.dbox.risk >= 2
};

@id("global_ifc_conf_egress_guard")
@description("Block outbound network and MCP egress carrying confidentiality labels unless every carried class is cleared for the target resource.")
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

@id("global_ifc_integ_destructive_guard")
@description("Block destructive filesystem and shell actions whenever principal carries integrity defects.")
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
@description("Forbid declassify and endorse unless kernel provenance_clean holds.")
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
@description("Allow declassify or endorse when accompanied by a kernel-verified one-time Release Approval.")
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
@description("Allow direct env-redactor principals to declassify objects carrying only secret:env classes.")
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
"#;

struct TestServer {
    base_url: String,
    service: Arc<AnalyzerService>,
    shutdown_tx: Option<tokio::sync::oneshot::Sender<()>>,
    handle: Option<tokio::task::JoinHandle<()>>,
}

impl TestServer {
    async fn start(config: ServiceConfig) -> Self {
        let service = Arc::new(
            AnalyzerService::open(config)
                .await
                .expect("open analyzer service"),
        );
        let router = service.build_router();
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0")
            .await
            .expect("bind 127.0.0.1:0");
        let addr = listener.local_addr().expect("listener local_addr");
        let (shutdown_tx, shutdown_rx) = tokio::sync::oneshot::channel::<()>();
        let handle = tokio::spawn(async move {
            let _ = axum::serve(listener, router)
                .with_graceful_shutdown(async {
                    let _ = shutdown_rx.await;
                })
                .await;
        });
        Self {
            base_url: format!("http://{addr}"),
            service,
            shutdown_tx: Some(shutdown_tx),
            handle: Some(handle),
        }
    }

    async fn shutdown(mut self) {
        self.service.cancel_all_jobs().await;
        if let Some(tx) = self.shutdown_tx.take() {
            let _ = tx.send(());
        }
        if let Some(handle) = self.handle.take() {
            let _ = tokio::time::timeout(Duration::from_secs(5), handle).await;
        }
    }
}

impl Drop for TestServer {
    fn drop(&mut self) {
        if let Some(tx) = self.shutdown_tx.take() {
            let _ = tx.send(());
        }
    }
}

fn http_client() -> reqwest::Client {
    reqwest::Client::builder()
        .timeout(Duration::from_secs(30))
        .pool_max_idle_per_host(0)
        .build()
        .expect("build reqwest client")
}

async fn read_sse_until_done(mut resp: reqwest::Response) -> Vec<(String, Value)> {
    let mut events = Vec::new();
    let mut buf = String::new();
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        assert!(!remaining.is_zero(), "timed out waiting for SSE done event");
        let chunk = tokio::time::timeout(remaining, resp.chunk())
            .await
            .expect("SSE chunk timeout")
            .expect("SSE chunk read");
        let Some(bytes) = chunk else {
            break;
        };
        buf.push_str(&String::from_utf8_lossy(&bytes));
        buf = buf.replace("\r\n", "\n");
        while let Some(pos) = buf.find("\n\n") {
            let frame = buf[..pos].to_string();
            buf.drain(..pos + 2);
            let mut ev_name = String::from("message");
            let mut data_lines = Vec::new();
            for line in frame.lines() {
                if line.starts_with(':') || line.is_empty() {
                    continue;
                }
                if let Some(name) = line.strip_prefix("event:") {
                    ev_name = name.trim().to_string();
                } else if let Some(data) = line.strip_prefix("data:") {
                    data_lines.push(data.trim_start().to_string());
                }
            }
            if !data_lines.is_empty() {
                let raw = data_lines.join("\n");
                let parsed: Value = serde_json::from_str(&raw).expect("valid SSE JSON payload");
                let is_done = ev_name == "done";
                events.push((ev_name, parsed));
                if is_done {
                    return events;
                }
            }
        }
    }
    events
}

#[cfg(unix)]
async fn read_sse_releasing_gate_on_progress(
    mut resp: reqwest::Response,
    hold_file: &Path,
) -> Vec<(String, Value)> {
    let mut events = Vec::new();
    let mut buf = String::new();
    let mut gate_released = false;
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        assert!(!remaining.is_zero(), "timed out waiting for SSE done event");
        let chunk = tokio::time::timeout(remaining, resp.chunk())
            .await
            .expect("SSE chunk timeout")
            .expect("SSE chunk read");
        let Some(bytes) = chunk else {
            break;
        };
        buf.push_str(&String::from_utf8_lossy(&bytes));
        buf = buf.replace("\r\n", "\n");
        while let Some(pos) = buf.find("\n\n") {
            let frame = buf[..pos].to_string();
            buf.drain(..pos + 2);
            let mut ev_name = String::from("message");
            let mut data_lines = Vec::new();
            for line in frame.lines() {
                if line.starts_with(':') || line.is_empty() {
                    continue;
                }
                if let Some(name) = line.strip_prefix("event:") {
                    ev_name = name.trim().to_string();
                } else if let Some(data) = line.strip_prefix("data:") {
                    data_lines.push(data.trim_start().to_string());
                }
            }
            if !data_lines.is_empty() {
                let raw = data_lines.join("\n");
                let parsed: Value = serde_json::from_str(&raw).expect("valid SSE JSON payload");
                let is_done = ev_name == "done";
                if ev_name == "progress" && !gate_released {
                    gate_released = true;
                    let _ = std::fs::remove_file(hold_file);
                }
                events.push((ev_name, parsed));
                if is_done {
                    return events;
                }
            }
        }
    }
    events
}

async fn poll_job_terminal(
    client: &reqwest::Client,
    base_url: &str,
    job_id: &str,
) -> JobStateResponse {
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let resp = client
            .get(format!("{base_url}/v1/analyzer/jobs/{job_id}"))
            .send()
            .await
            .expect("poll job");
        assert_eq!(resp.status().as_u16(), 200);
        let state: JobStateResponse = resp.json().await.expect("decode job state");
        if state.status.is_terminal() {
            return state;
        }
        assert!(
            Instant::now() < deadline,
            "timed out waiting for job {job_id} to reach terminal state (last={:?})",
            state.status
        );
        tokio::time::sleep(Duration::from_millis(25)).await;
    }
}

fn overwrite_all_cache_entries(db_path: &Path, new_bytes: &[u8]) -> usize {
    let db = Database::create(db_path).expect("open redb for cache overwrite");
    let keys: Vec<String> = {
        let read_txn = db.begin_read().expect("begin cache read txn");
        let table = read_txn.open_table(CACHE_TABLE).expect("open cache table");
        table
            .iter()
            .expect("iterate cache table")
            .map(|entry| entry.expect("read cache entry").0.value().to_string())
            .collect()
    };
    let count = keys.len();
    let txn = db.begin_write().expect("begin cache write txn");
    {
        let mut table = txn.open_table(CACHE_TABLE).expect("open cache table");
        for key in &keys {
            table
                .insert(key.as_str(), new_bytes)
                .expect("overwrite cache entry");
        }
    }
    txn.commit().expect("commit cache overwrite");
    count
}

fn expire_all_cache_entries(db_path: &Path) -> usize {
    let db = Database::create(db_path).expect("open redb for TTL expiry");
    let entries: Vec<(String, Vec<u8>)> = {
        let read_txn = db.begin_read().expect("begin cache read txn");
        let table = read_txn.open_table(CACHE_TABLE).expect("open cache table");
        table
            .iter()
            .expect("iterate cache table")
            .map(|entry| {
                let (k, v) = entry.expect("read cache entry");
                (k.value().to_string(), v.value().to_vec())
            })
            .collect()
    };
    let count = entries.len();
    let txn = db.begin_write().expect("begin cache write txn");
    {
        let mut table = txn.open_table(CACHE_TABLE).expect("open cache table");
        for (key, bytes) in entries {
            let mut cached: CachedJobOutput =
                serde_json::from_slice(&bytes).expect("decode CachedJobOutput");
            cached.stored_at_secs = 1;
            let updated = serde_json::to_vec(&cached).expect("re-encode CachedJobOutput");
            table
                .insert(key.as_str(), updated.as_slice())
                .expect("store expired cache entry");
        }
    }
    txn.commit().expect("commit TTL expiry");
    count
}

#[cfg(unix)]
fn write_slow_cvc5_wrapper(
    dir: &Path,
    hold_file: &Path,
    pid_file: &Path,
    real_cvc5: &Path,
) -> PathBuf {
    use std::os::unix::fs::PermissionsExt as _;

    let script_path = dir.join("mock_cvc5.sh");
    let script = format!(
        "#!/bin/sh\n\
         if [ \"$1\" = \"--version\" ]; then\n\
           echo \"cvc5 1.4.2-mock\"\n\
           exit 0\n\
         fi\n\
         if [ -f '{}' ]; then\n\
           echo $$ > '{}'\n\
           exec sleep 60\n\
         fi\n\
         exec '{}' \"$@\"\n",
        hold_file.display(),
        pid_file.display(),
        real_cvc5.display(),
    );
    std::fs::write(&script_path, script).expect("write mock cvc5 script");
    let mut perms = std::fs::metadata(&script_path)
        .expect("stat mock script")
        .permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&script_path, perms).expect("chmod mock script");
    script_path
}

#[cfg(unix)]
fn write_gated_cvc5_wrapper(
    dir: &Path,
    hold_file: &Path,
    pid_file: &Path,
    real_cvc5: &Path,
) -> PathBuf {
    use std::os::unix::fs::PermissionsExt as _;

    let script_path = dir.join("gated_cvc5.sh");
    let script = format!(
        "#!/bin/sh\n\
         if [ \"$1\" = \"--version\" ]; then\n\
           echo \"cvc5 1.4.2-gate\"\n\
           exit 0\n\
         fi\n\
         if [ -f '{}' ]; then\n\
           echo $$ > '{}'\n\
           while [ -f '{}' ]; do\n\
             sleep 0.02\n\
           done\n\
         fi\n\
         exec '{}' \"$@\"\n",
        hold_file.display(),
        pid_file.display(),
        hold_file.display(),
        real_cvc5.display(),
    );
    std::fs::write(&script_path, script).expect("write gated cvc5 script");
    let mut perms = std::fs::metadata(&script_path)
        .expect("stat gated script")
        .permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&script_path, perms).expect("chmod gated script");
    script_path
}

#[cfg(unix)]
fn pid_is_alive(pid: u32) -> bool {
    std::process::Command::new("kill")
        .args(["-0", &pid.to_string()])
        .status()
        .is_ok_and(|s| s.success())
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn health_and_presets_and_auth_envelope() {
    let config = ServiceConfig {
        api_token: Some("secret-analyzer-token".to_string()),
        cors_allow_origins: vec!["http://127.0.0.1:5173".to_string()],
        max_concurrency: 2,
        ..ServiceConfig::default()
    };
    let server = TestServer::start(config).await;
    let client = http_client();

    // 1. Health endpoint is public (no Bearer token required).
    let health_resp = client
        .get(format!("{}/v1/analyzer/health", server.base_url))
        .send()
        .await
        .expect("GET health");
    assert_eq!(health_resp.status().as_u16(), 200);
    let health: HealthResponse = health_resp.json().await.expect("decode health");
    assert_eq!(health.max_concurrency, 2);
    assert_eq!(health.active_jobs, 0);
    assert_eq!(health.queued_jobs, 0);
    assert!(health.cvc5_available, "expected local cvc5 to be available");
    assert_eq!(health.status, "ok");
    assert!(health.cvc5_version.is_some());

    // 2. Presets without Bearer token -> 401 with unified ApiError envelope.
    let unauth_resp = client
        .get(format!("{}/v1/analyzer/presets", server.base_url))
        .send()
        .await
        .expect("GET presets unauth");
    assert_eq!(unauth_resp.status().as_u16(), 401);
    let unauth_err: ApiError = unauth_resp.json().await.expect("decode 401 ApiError");
    assert_eq!(unauth_err.error.code, error_code::UNAUTHORIZED);
    assert!(!unauth_err.error.message.is_empty());
    assert!(unauth_err.error.details.is_object());

    // 3. Presets with invalid Bearer token -> 401 UNAUTHORIZED.
    let wrong_resp = client
        .get(format!("{}/v1/analyzer/presets", server.base_url))
        .bearer_auth("wrong-token")
        .send()
        .await
        .expect("GET presets wrong token");
    assert_eq!(wrong_resp.status().as_u16(), 401);
    let wrong_err: ApiError = wrong_resp
        .json()
        .await
        .expect("decode wrong token ApiError");
    assert_eq!(wrong_err.error.code, error_code::UNAUTHORIZED);

    // 4. Presets with valid Bearer token -> 200 OK with 3 built-in presets.
    let presets_resp = client
        .get(format!("{}/v1/analyzer/presets", server.base_url))
        .bearer_auth("secret-analyzer-token")
        .send()
        .await
        .expect("GET presets auth");
    assert_eq!(presets_resp.status().as_u16(), 200);
    let presets: PresetsResponse = presets_resp.json().await.expect("decode presets");
    assert_eq!(presets.presets.len(), 3);
    let ids: Vec<&str> = presets.presets.iter().map(|p| p.id.as_str()).collect();
    assert!(ids.contains(&"grimsel-standard"));
    assert!(ids.contains(&"grimsel-secret-exfil-strict"));
    assert!(ids.contains(&"grimsel-delegation-guard"));

    // 5. Unknown job returns 404 NOT_FOUND with ApiError envelope.
    let missing_resp = client
        .get(format!("{}/v1/analyzer/jobs/job_unknown", server.base_url))
        .bearer_auth("secret-analyzer-token")
        .send()
        .await
        .expect("GET unknown job");
    assert_eq!(missing_resp.status().as_u16(), 404);
    let missing_err: ApiError = missing_resp.json().await.expect("decode 404 ApiError");
    assert_eq!(missing_err.error.code, error_code::NOT_FOUND);

    // 6. Invalid preset_id fails eagerly with 400 INVALID_REQUEST.
    let bad_req_resp = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .bearer_auth("secret-analyzer-token")
        .json(&json!({
            "kind": "perimeter",
            "policy": MINI_CLEAN_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": { "preset_id": "nonexistent-preset" }
        }))
        .send()
        .await
        .expect("POST invalid preset");
    assert_eq!(bad_req_resp.status().as_u16(), 400);
    let bad_err: ApiError = bad_req_resp.json().await.expect("decode 400 ApiError");
    assert_eq!(bad_err.error.code, error_code::INVALID_REQUEST);

    server.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn async_job_submit_sse_stream_and_result() {
    let server = TestServer::start(ServiceConfig::default()).await;
    let client = http_client();

    // 1. Validate job -> 202 -> SSE stream -> result contains SourceSpan + finding_hash.
    let submit_resp = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": MINI_BYPASS_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS
        }))
        .send()
        .await
        .expect("POST validate job");
    assert_eq!(submit_resp.status().as_u16(), 202);
    let submitted: SubmitJobResponse = submit_resp.json().await.expect("decode 202 response");
    assert!(submitted.job_id.starts_with("job_"));
    assert_eq!(submitted.status, JobStatus::Queued);
    assert!(submitted.created_at_ns > 0);

    let sse_resp = client
        .get(format!(
            "{}/v1/analyzer/jobs/{}/stream",
            server.base_url, submitted.job_id
        ))
        .send()
        .await
        .expect("GET SSE stream");
    assert_eq!(sse_resp.status().as_u16(), 200);
    let content_type = sse_resp
        .headers()
        .get("content-type")
        .and_then(|v| v.to_str().ok())
        .unwrap_or_default()
        .to_string();
    assert!(
        content_type.contains("text/event-stream"),
        "unexpected SSE content-type: {content_type}"
    );
    let sse_events = read_sse_until_done(sse_resp).await;
    assert!(
        sse_events.iter().any(|(name, _)| name == "done"),
        "expected terminal SSE done event, got: {sse_events:?}"
    );

    let job_resp = client
        .get(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, submitted.job_id
        ))
        .send()
        .await
        .expect("GET job result");
    assert_eq!(job_resp.status().as_u16(), 200);
    let job_state: JobStateResponse = job_resp.json().await.expect("decode job state");
    assert_eq!(job_state.status, JobStatus::Succeeded);
    assert_eq!(job_state.progress.stage, "completed");
    assert_eq!(job_state.progress.percent, 100);
    assert!(job_state.finished_at_ns.is_some());
    let validate_report: ValidateReport =
        serde_json::from_value(job_state.result.expect("validate result present"))
            .expect("decode ValidateReport");
    assert!(!validate_report.clean);
    let bypass = validate_report
        .findings
        .iter()
        .find(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
        .expect("expected UnconditionalPermitBypassingTemporalGuard finding");
    assert!(
        bypass.span.is_some(),
        "expected SourceSpan on UnconditionalPermitBypassingTemporalGuard"
    );
    assert!(
        !bypass.finding_hash.is_empty(),
        "expected non-empty finding_hash"
    );

    // 2. Analyze job with export_ceiling -> ceiling_cedar returned.
    let analyze_submit = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "analyze",
            "policy": MINI_CLEAN_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": {
                "summary_mode": "may",
                "export_ceiling": true
            }
        }))
        .send()
        .await
        .expect("POST analyze job");
    assert_eq!(analyze_submit.status().as_u16(), 202);
    let analyze_job: SubmitJobResponse = analyze_submit.json().await.expect("decode analyze 202");
    let analyze_done = poll_job_terminal(&client, &server.base_url, &analyze_job.job_id).await;
    assert_eq!(
        analyze_done.status,
        JobStatus::Succeeded,
        "analyze error: {:?}",
        analyze_done.error
    );
    assert!(
        analyze_done
            .result
            .as_ref()
            .and_then(|v| v.get("summaries"))
            .and_then(Value::as_array)
            .is_some_and(|s| !s.is_empty()),
        "expected non-empty summaries in analyze result"
    );
    assert!(
        analyze_done
            .ceiling_cedar
            .as_deref()
            .is_some_and(|c| c.contains("permit")),
        "expected exported ceiling_cedar"
    );

    // 3. Health checks job -> never_errors, always_allows, always_denies with outcomes & verdicts.
    let hc_submit = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "health_checks",
            "policy": MINI_AMOUNT_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS
        }))
        .send()
        .await
        .expect("POST health_checks job");
    assert_eq!(hc_submit.status().as_u16(), 202);
    let hc_job: SubmitJobResponse = hc_submit.json().await.expect("decode health_checks 202");
    let hc_sse = client
        .get(format!(
            "{}/v1/analyzer/jobs/{}/stream",
            server.base_url, hc_job.job_id
        ))
        .send()
        .await
        .expect("GET health_checks SSE");
    let hc_events = read_sse_until_done(hc_sse).await;
    let (_, done_payload) = hc_events
        .iter()
        .find(|(ev, _)| ev == "done")
        .expect("done SSE event for health_checks");
    assert_eq!(done_payload["status"], "succeeded");
    for key in ["never_errors", "always_allows", "always_denies"] {
        assert!(
            done_payload["result"][key]["outcome"].is_object(),
            "missing outcome for {key}"
        );
        assert!(
            done_payload["result"][key]["verdict"].is_string(),
            "missing verdict for {key}"
        );
    }

    server.shutdown().await;
}

#[cfg(unix)]
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn sse_live_stream_emits_progress_before_done() {
    let tmp = TempDir::new().expect("create tempdir");
    let hold_file = tmp.path().join("sse_gate.flag");
    let pid_file = tmp.path().join("sse_gate.pid");
    std::fs::write(&hold_file, b"hold").expect("create hold file");
    let real_cvc5 = resolve_cvc5_path(None).expect("locate real cvc5");
    let wrapper = write_gated_cvc5_wrapper(tmp.path(), &hold_file, &pid_file, &real_cvc5);

    let server = TestServer::start(ServiceConfig {
        cvc5_path: Some(wrapper),
        max_concurrency: 1,
        ..ServiceConfig::default()
    })
    .await;
    let client = http_client();

    let submit_resp = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": MINI_BYPASS_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit gated validate job");
    assert_eq!(submit_resp.status().as_u16(), 202);
    let submitted: SubmitJobResponse = submit_resp.json().await.expect("decode 202");

    // Synchronize deterministically: wait until the gated solver is actively running.
    let gate_deadline = Instant::now() + Duration::from_secs(10);
    while !pid_file.exists() {
        assert!(
            Instant::now() < gate_deadline,
            "timed out waiting for gated cvc5 to start"
        );
        tokio::time::sleep(Duration::from_millis(15)).await;
    }

    // Subscribe while job is guaranteed live; release hold_file only after first `event: progress`.
    let sse_resp = client
        .get(format!(
            "{}/v1/analyzer/jobs/{}/stream",
            server.base_url, submitted.job_id
        ))
        .send()
        .await
        .expect("GET live SSE stream");
    assert_eq!(sse_resp.status().as_u16(), 200);
    let events = read_sse_releasing_gate_on_progress(sse_resp, &hold_file).await;

    let done_pos = events
        .iter()
        .position(|(name, _)| name == "done")
        .expect("expected terminal SSE done event");
    let progress_before_done: Vec<&Value> = events[..done_pos]
        .iter()
        .filter(|(name, _)| name == "progress")
        .map(|(_, payload)| payload)
        .collect();
    assert!(
        !progress_before_done.is_empty(),
        "expected at least one `event: progress` frame before `event: done`, got: {events:?}"
    );
    for payload in &progress_before_done {
        let stage = payload["progress"]["stage"]
            .as_str()
            .expect("progress.stage string");
        assert!(!stage.is_empty(), "progress.stage must not be empty");
        let percent = payload["progress"]["percent"]
            .as_u64()
            .expect("progress.percent u64");
        assert!(percent <= 100, "unexpected progress.percent: {percent}");
    }

    let (_, done_payload) = &events[done_pos];
    assert_eq!(done_payload["status"], "succeeded");
    assert_eq!(done_payload["progress"]["stage"], "completed");
    assert_eq!(done_payload["progress"]["percent"], 100);
    let report: ValidateReport =
        serde_json::from_value(done_payload["result"].clone()).expect("decode ValidateReport");
    assert!(!report.clean);
    assert!(!report.findings.is_empty());

    server.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn sse_late_subscriber_receives_immediate_done_event() {
    let server = TestServer::start(ServiceConfig::default()).await;
    let client = http_client();

    let submit_resp = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": MINI_BYPASS_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS
        }))
        .send()
        .await
        .expect("submit validate job");
    assert_eq!(submit_resp.status().as_u16(), 202);
    let submitted: SubmitJobResponse = submit_resp.json().await.expect("decode 202");

    // Wait until GET confirms the job is already terminal (`succeeded`).
    let completed = poll_job_terminal(&client, &server.base_url, &submitted.job_id).await;
    assert_eq!(completed.status, JobStatus::Succeeded);

    // Connect late to SSE stream -> must immediately receive a single terminal `event: done`.
    let sse_resp = client
        .get(format!(
            "{}/v1/analyzer/jobs/{}/stream",
            server.base_url, submitted.job_id
        ))
        .send()
        .await
        .expect("GET late SSE stream");
    assert_eq!(sse_resp.status().as_u16(), 200);
    let events = read_sse_until_done(sse_resp).await;
    assert_eq!(
        events.len(),
        1,
        "late subscriber must receive immediate terminal done frame only, got: {events:?}"
    );
    assert_eq!(events[0].0, "done");
    assert_eq!(events[0].1["status"], "succeeded");
    assert_eq!(events[0].1["progress"]["stage"], "completed");
    assert_eq!(events[0].1["progress"]["percent"], 100);
    let report: ValidateReport =
        serde_json::from_value(events[0].1["result"].clone()).expect("decode late ValidateReport");
    assert!(!report.clean);
    assert!(!report.findings.is_empty());

    server.shutdown().await;
}

#[cfg(unix)]
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn cancel_running_job_kills_cvc5_and_releases_slot() {
    let tmp = TempDir::new().expect("create tempdir");
    let hold_file = tmp.path().join("hold.flag");
    let pid_file = tmp.path().join("cvc5.pid");
    std::fs::write(&hold_file, b"hold").expect("create hold file");
    let real_cvc5 = resolve_cvc5_path(None).expect("locate real cvc5");
    let wrapper = write_slow_cvc5_wrapper(tmp.path(), &hold_file, &pid_file, &real_cvc5);

    let config = ServiceConfig {
        cvc5_path: Some(wrapper),
        max_concurrency: 1,
        max_queued_jobs: 4,
        ..ServiceConfig::default()
    };
    let server = TestServer::start(config).await;
    let client = http_client();

    // Submit Job 1 that spawns our slow mock cvc5.
    let submit1 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "health_checks",
            "policy": MINI_AMOUNT_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit slow job");
    assert_eq!(submit1.status().as_u16(), 202);
    let job1: SubmitJobResponse = submit1.json().await.expect("decode job1");

    // Wait until mock cvc5 has spawned and recorded its PID.
    let pid_deadline = Instant::now() + Duration::from_secs(10);
    let child_pid: u32 = loop {
        if let Ok(raw) = std::fs::read_to_string(&pid_file)
            && let Ok(pid) = raw.trim().parse::<u32>()
        {
            break pid;
        }
        assert!(
            Instant::now() < pid_deadline,
            "timed out waiting for mock cvc5 to write PID file"
        );
        tokio::time::sleep(Duration::from_millis(20)).await;
    };
    assert!(
        pid_is_alive(child_pid),
        "expected mock cvc5 pid {child_pid} to be alive before cancel"
    );

    // Release hold flag so subsequent jobs delegate to real cvc5.
    let _ = std::fs::remove_file(&hold_file);

    // Cancel Job 1 via DELETE.
    let cancel_resp = client
        .delete(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, job1.job_id
        ))
        .send()
        .await
        .expect("DELETE job1");
    assert_eq!(cancel_resp.status().as_u16(), 200);
    let cancelled: CancelJobResponse = cancel_resp.json().await.expect("decode cancel response");
    assert_eq!(cancelled.job_id, job1.job_id);
    assert_eq!(cancelled.status, JobStatus::Cancelled);

    // Verify GET reflects cancelled state with both human-readable error & structured error_detail.
    let job1_state: JobStateResponse = client
        .get(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, job1.job_id
        ))
        .send()
        .await
        .expect("GET cancelled job1")
        .json()
        .await
        .expect("decode job1 state");
    assert_eq!(job1_state.status, JobStatus::Cancelled);
    assert!(job1_state.error.is_some());
    assert_eq!(
        job1_state
            .error_detail
            .as_ref()
            .map(|e| e.error.code.as_str()),
        Some(error_code::JOB_CANCELLED)
    );

    // Verify child cvc5 process is terminated and reaped (`kill -0` fails).
    let kill_deadline = Instant::now() + Duration::from_secs(3);
    while pid_is_alive(child_pid) {
        assert!(
            Instant::now() < kill_deadline,
            "mock cvc5 pid {child_pid} remained alive after job cancellation"
        );
        tokio::time::sleep(Duration::from_millis(20)).await;
    }

    // Verify the single concurrency slot is immediately usable by a subsequent job.
    let health: HealthResponse = client
        .get(format!("{}/v1/analyzer/health", server.base_url))
        .send()
        .await
        .expect("GET health after cancel")
        .json()
        .await
        .expect("decode health");
    assert_eq!(health.active_jobs, 0);

    let submit2 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "health_checks",
            "policy": MINI_AMOUNT_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit follow-up job2");
    assert_eq!(submit2.status().as_u16(), 202);
    let job2: SubmitJobResponse = submit2.json().await.expect("decode job2");
    let job2_done = poll_job_terminal(&client, &server.base_url, &job2.job_id).await;
    assert_eq!(
        job2_done.status,
        JobStatus::Succeeded,
        "follow-up job2 failed: {:?}",
        job2_done.error
    );

    server.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn cancel_real_cvc5_job_frees_single_slot() {
    let real_cvc5 = resolve_cvc5_path(None).expect("locate real cvc5");
    let server = TestServer::start(ServiceConfig {
        cvc5_path: Some(real_cvc5),
        max_concurrency: 1,
        max_queued_jobs: 4,
        ..ServiceConfig::default()
    })
    .await;
    let client = http_client();

    // Launch an expensive real multi-env / high-K analysis + 4D perimeter job against real cvc5.
    let submit1 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "analyze",
            "policy": DELEGATION_AND_IFC_POLICY,
            "perimeter_preset": "grimsel-standard",
            "options": {
                "summary_mode": "all",
                "max_history_k": 8,
                "max_queries": 500,
                "bypass_cache": true
            }
        }))
        .send()
        .await
        .expect("submit real cvc5 analysis job");
    assert_eq!(submit1.status().as_u16(), 202);
    let job1: SubmitJobResponse = submit1.json().await.expect("decode real job1");

    // Wait until real cvc5 analysis enters an active solver stage.
    let run_deadline = Instant::now() + Duration::from_secs(15);
    loop {
        let st: JobStateResponse = client
            .get(format!(
                "{}/v1/analyzer/jobs/{}",
                server.base_url, job1.job_id
            ))
            .send()
            .await
            .expect("poll real cvc5 job1")
            .json()
            .await
            .expect("decode real job1 state");
        if st.status == JobStatus::Running
            && st.progress.stage != "starting"
            && st.progress.stage != "compiling"
        {
            break;
        }
        assert!(
            !st.status.is_terminal(),
            "expensive real cvc5 job1 ended before cancel: {:?}",
            st
        );
        assert!(
            Instant::now() < run_deadline,
            "timed out waiting for real cvc5 job1 to enter solver stage (last={:?})",
            st.progress
        );
        tokio::time::sleep(Duration::from_millis(15)).await;
    }
    tokio::time::sleep(Duration::from_millis(50)).await;

    // Cancel while real cvc5 is actively solving.
    let cancel_resp = client
        .delete(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, job1.job_id
        ))
        .send()
        .await
        .expect("DELETE real cvc5 job1");
    assert_eq!(cancel_resp.status().as_u16(), 200);
    let cancelled: CancelJobResponse = cancel_resp.json().await.expect("decode cancel response");
    assert_eq!(cancelled.job_id, job1.job_id);
    assert_eq!(cancelled.status, JobStatus::Cancelled);

    let health: HealthResponse = client
        .get(format!("{}/v1/analyzer/health", server.base_url))
        .send()
        .await
        .expect("GET health after real cancel")
        .json()
        .await
        .expect("decode health");
    assert_eq!(health.active_jobs, 0);
    assert_eq!(health.queued_jobs, 0);

    // Subsequent real cvc5 job must immediately acquire the single slot and succeed.
    let submit2 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "health_checks",
            "policy": MINI_AMOUNT_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit follow-up real cvc5 job");
    assert_eq!(submit2.status().as_u16(), 202);
    let job2: SubmitJobResponse = submit2.json().await.expect("decode job2");
    let job2_done = poll_job_terminal(&client, &server.base_url, &job2.job_id).await;
    assert_eq!(
        job2_done.status,
        JobStatus::Succeeded,
        "follow-up real cvc5 job failed: {:?}",
        job2_done.error
    );

    server.shutdown().await;
}

#[cfg(unix)]
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn cancel_queued_job_prevents_execution_and_decrements_queue() {
    let tmp = TempDir::new().expect("create tempdir");
    let hold_file = tmp.path().join("hold_q.flag");
    let pid_file = tmp.path().join("hold_q.pid");
    std::fs::write(&hold_file, b"hold").expect("create hold file");
    let real_cvc5 = resolve_cvc5_path(None).expect("locate real cvc5");
    let wrapper = write_slow_cvc5_wrapper(tmp.path(), &hold_file, &pid_file, &real_cvc5);

    let server = TestServer::start(ServiceConfig {
        cvc5_path: Some(wrapper),
        max_concurrency: 1,
        max_queued_jobs: 2,
        ..ServiceConfig::default()
    })
    .await;
    let client = http_client();

    // Job 1 occupies the single concurrency slot (health_checks emits no findings).
    let resp1 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "health_checks",
            "policy": MINI_AMOUNT_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit job1");
    assert_eq!(resp1.status().as_u16(), 202);
    let job1: SubmitJobResponse = resp1.json().await.expect("decode job1");

    let deadline = Instant::now() + Duration::from_secs(10);
    while !pid_file.exists() {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for job1 to occupy slot"
        );
        tokio::time::sleep(Duration::from_millis(20)).await;
    }

    // Job 2 is enqueued (`queued`) with a validate policy that WOULD persist findings if executed.
    let resp2 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": MINI_BYPASS_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit queued job2");
    assert_eq!(resp2.status().as_u16(), 202);
    let job2: SubmitJobResponse = resp2.json().await.expect("decode job2");

    let health_before: HealthResponse = client
        .get(format!("{}/v1/analyzer/health", server.base_url))
        .send()
        .await
        .expect("GET health before queued cancel")
        .json()
        .await
        .expect("decode health");
    assert_eq!(health_before.active_jobs, 1);
    assert_eq!(health_before.queued_jobs, 1);

    // DELETE job 2 while it is still queued.
    let cancel_resp = client
        .delete(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, job2.job_id
        ))
        .send()
        .await
        .expect("DELETE queued job2");
    assert_eq!(cancel_resp.status().as_u16(), 200);
    let cancelled: CancelJobResponse = cancel_resp.json().await.expect("decode cancel job2");
    assert_eq!(cancelled.status, JobStatus::Cancelled);

    let health_after: HealthResponse = client
        .get(format!("{}/v1/analyzer/health", server.base_url))
        .send()
        .await
        .expect("GET health after queued cancel")
        .json()
        .await
        .expect("decode health");
    assert_eq!(health_after.active_jobs, 1);
    assert_eq!(health_after.queued_jobs, 0);

    // Release hold flag and terminate job 1; verify job 2 never runs afterwards.
    let _ = std::fs::remove_file(&hold_file);
    let cancel1 = client
        .delete(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, job1.job_id
        ))
        .send()
        .await
        .expect("DELETE job1");
    assert_eq!(cancel1.status().as_u16(), 200);

    tokio::time::sleep(Duration::from_millis(100)).await;

    let job2_final: JobStateResponse = client
        .get(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, job2.job_id
        ))
        .send()
        .await
        .expect("GET job2 final")
        .json()
        .await
        .expect("decode job2 final");
    assert_eq!(job2_final.status, JobStatus::Cancelled);
    assert!(job2_final.result.is_none());

    let findings: FindingsResponse = client
        .get(format!("{}/v1/analyzer/findings", server.base_url))
        .send()
        .await
        .expect("GET findings")
        .json()
        .await
        .expect("decode findings");
    assert_eq!(
        findings.total, 0,
        "cancelled queued validate job must never execute or persist findings"
    );

    server.shutdown().await;
}

#[cfg(unix)]
#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn queue_full_returns_http_429() {
    let tmp = TempDir::new().expect("create tempdir");
    let hold_file = tmp.path().join("hold.flag");
    let pid_file = tmp.path().join("cvc5.pid");
    std::fs::write(&hold_file, b"hold").expect("create hold file");
    let real_cvc5 = resolve_cvc5_path(None).expect("locate real cvc5");
    let wrapper = write_slow_cvc5_wrapper(tmp.path(), &hold_file, &pid_file, &real_cvc5);

    let config = ServiceConfig {
        cvc5_path: Some(wrapper),
        max_concurrency: 1,
        max_queued_jobs: 1,
        ..ServiceConfig::default()
    };
    let server = TestServer::start(config).await;
    let client = http_client();

    let payload = json!({
        "kind": "health_checks",
        "policy": MINI_AMOUNT_POLICY,
        "schema": MINI_SCHEMA,
        "event_schema": MINI_EVENTS,
        "options": { "bypass_cache": true }
    });

    // Job 1 occupies the single concurrency slot.
    let resp1 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&payload)
        .send()
        .await
        .expect("submit job1");
    assert_eq!(resp1.status().as_u16(), 202);
    let job1: SubmitJobResponse = resp1.json().await.expect("decode job1");

    // Wait until Job 1 is actively running in mock cvc5.
    let deadline = Instant::now() + Duration::from_secs(10);
    while !pid_file.exists() {
        assert!(
            Instant::now() < deadline,
            "timed out waiting for job1 to occupy solver slot"
        );
        tokio::time::sleep(Duration::from_millis(20)).await;
    }

    // Job 2 occupies the single queue slot.
    let resp2 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&payload)
        .send()
        .await
        .expect("submit job2");
    assert_eq!(resp2.status().as_u16(), 202);
    let job2: SubmitJobResponse = resp2.json().await.expect("decode job2");

    // Job 3 must be rejected with HTTP 429 QUEUE_FULL.
    let resp3 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&payload)
        .send()
        .await
        .expect("submit job3");
    assert_eq!(resp3.status().as_u16(), 429);
    let err3: ApiError = resp3.json().await.expect("decode 429 ApiError");
    assert_eq!(err3.error.code, error_code::QUEUE_FULL);

    // Clean up both jobs so no sleep child remains.
    let _ = client
        .delete(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, job2.job_id
        ))
        .send()
        .await;
    let _ = client
        .delete(format!(
            "{}/v1/analyzer/jobs/{}",
            server.base_url, job1.job_id
        ))
        .send()
        .await;

    server.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn explain_endpoint_synchronous_ms_response() {
    let server = TestServer::start(ServiceConfig::default()).await;
    let client = http_client();

    // Warm up schema parsing & HTTP connection pool before timing.
    let warmup = client
        .post(format!("{}/v1/analyzer/explain", server.base_url))
        .json(&json!({ "policy": GRIMSEL_MINIMAL_POLICY }))
        .send()
        .await
        .expect("POST explain warmup");
    assert_eq!(warmup.status().as_u16(), 200);

    // Measure synchronous explain latency on self-contained embedded 20-rule fixture.
    let start = Instant::now();
    let resp = client
        .post(format!("{}/v1/analyzer/explain", server.base_url))
        .json(&json!({ "policy": DELEGATION_AND_IFC_POLICY }))
        .send()
        .await
        .expect("POST explain");
    let elapsed = start.elapsed();

    assert_eq!(resp.status().as_u16(), 200);
    assert!(
        elapsed < Duration::from_millis(250),
        "explain must complete synchronously within millisecond budget (<250ms), took {elapsed:?}"
    );

    let explained: ExplainResponse = resp.json().await.expect("decode ExplainResponse");
    assert_eq!(explained.rules.len(), 20);
    let rule_ids: Vec<&str> = explained
        .rules
        .iter()
        .map(|r| r.policy_id.as_str())
        .collect();
    for expected_id in [
        "shell_exec",
        "fs_read",
        "global_require_dbox_context",
        "max_delegation_depth",
        "delegation_out_of_scope",
        "delegation_risky_chain",
        "global_ifc_conf_egress_guard",
        "global_ifc_integ_destructive_guard",
        "global_taint_transition_require_clean_provenance",
        "global_taint_transition_admin_approval",
        "role_env_redactor_declassify",
    ] {
        assert!(
            rule_ids.contains(&expected_id),
            "missing expected @id rule `{expected_id}` in {rule_ids:?}"
        );
    }
    for rule in &explained.rules {
        assert!(
            !rule.explanation.trim().is_empty()
                && (rule.explanation.contains("PERMIT") || rule.explanation.contains("FORBID")),
            "unexpected explanation for {}: {}",
            rule.policy_id,
            rule.explanation
        );
        assert!(
            rule.span.is_some(),
            "expected SourceSpan for explained rule {}",
            rule.policy_id
        );
    }

    // Verify positional `policy0` fallback for unannotated rules.
    let pos_resp = client
        .post(format!("{}/v1/analyzer/explain", server.base_url))
        .json(&json!({
            "policy": MINI_CLEAN_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS
        }))
        .send()
        .await
        .expect("POST explain unannotated");
    assert_eq!(pos_resp.status().as_u16(), 200);
    let pos_explained: ExplainResponse = pos_resp.json().await.expect("decode positional explain");
    assert_eq!(pos_explained.rules.len(), 2);
    assert_eq!(pos_explained.rules[0].policy_id, "policy0");
    assert_eq!(pos_explained.rules[1].policy_id, "policy1");

    server.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn findings_sync_patch_and_persist_across_restart() {
    let tmp = TempDir::new().expect("create tempdir");
    let db_path = tmp.path().join("analyzer-findings.redb");
    let client = http_client();

    let hash_suppressed: String;
    let hash_archived: String;
    let hash_active: String;

    // Session 1: validate policy producing 3 simultaneous bypass findings on the exact same
    // guarded rule (`guarded_transfer`) & RequestEnv; independently suppress one, archive one,
    // leave one active; re-run validate and verify zero cross-talk.
    {
        let server1 = TestServer::start(ServiceConfig {
            db_path: Some(db_path.clone()),
            ..ServiceConfig::default()
        })
        .await;

        let submit = client
            .post(format!("{}/v1/analyzer/jobs", server1.base_url))
            .json(&json!({
                "kind": "validate",
                "policy": MINI_MULTI_BYPASS_POLICY,
                "schema": MINI_SCHEMA,
                "event_schema": MINI_EVENTS
            }))
            .send()
            .await
            .expect("submit multi-bypass validate #1");
        assert_eq!(submit.status().as_u16(), 202);
        let job: SubmitJobResponse = submit.json().await.expect("decode validate #1");
        let done = poll_job_terminal(&client, &server1.base_url, &job.job_id).await;
        assert_eq!(done.status, JobStatus::Succeeded);

        let report: ValidateReport =
            serde_json::from_value(done.result.expect("validate result present"))
                .expect("decode ValidateReport");
        let report_bypasses: Vec<_> = report
            .findings
            .iter()
            .filter(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
            .collect();
        assert_eq!(
            report_bypasses.len(),
            3,
            "expected 3 simultaneous bypass findings on guarded_transfer, got: {report_bypasses:?}"
        );
        let unique_report_hashes: HashSet<&str> = report_bypasses
            .iter()
            .map(|f| f.finding_hash.as_str())
            .collect();
        assert_eq!(
            unique_report_hashes.len(),
            3,
            "all 3 simultaneous bypass findings must have distinct finding_hashes"
        );

        let list_resp: FindingsResponse = client
            .get(format!(
                "{}/v1/analyzer/findings?status=active",
                server1.base_url
            ))
            .send()
            .await
            .expect("GET active findings")
            .json()
            .await
            .expect("decode findings");
        let persisted_bypasses: Vec<&FindingRecord> = list_resp
            .findings
            .iter()
            .filter(|f| f.kind == "UnconditionalPermitBypassingTemporalGuard")
            .collect();
        assert_eq!(persisted_bypasses.len(), 3);
        for rec in &persisted_bypasses {
            assert_eq!(rec.status, FindingStatus::Active);
            // Verify Grimsel StoredFinding.finding wire alignment.
            assert_eq!(
                rec.finding["finding_hash"].as_str(),
                Some(rec.finding_hash.as_str())
            );
            assert_eq!(
                rec.finding["kind"].as_str(),
                Some("UnconditionalPermitBypassingTemporalGuard")
            );
            assert!(rec.finding["severity"].is_string());
            assert!(rec.finding["message"].is_string());
            assert_eq!(rec.finding["policy_id"].as_str(), Some("policy_0"));
        }

        hash_suppressed = persisted_bypasses[0].finding_hash.clone();
        hash_archived = persisted_bypasses[1].finding_hash.clone();
        hash_active = persisted_bypasses[2].finding_hash.clone();
        assert_ne!(hash_suppressed, hash_archived);
        assert_ne!(hash_suppressed, hash_active);
        assert_ne!(hash_archived, hash_active);

        // PATCH finding #1 -> suppressed.
        let patch1 = client
            .patch(format!(
                "{}/v1/analyzer/findings/{}",
                server1.base_url, hash_suppressed
            ))
            .json(&json!({
                "status": "suppressed",
                "reason": "approved break-glass exemption",
                "operator": "secops-alice"
            }))
            .send()
            .await
            .expect("PATCH suppressed finding");
        assert_eq!(patch1.status().as_u16(), 200);
        let patched1: FindingRecord = patch1.json().await.expect("decode patched #1");
        assert_eq!(patched1.status, FindingStatus::Suppressed);
        assert_eq!(
            patched1.reason.as_deref(),
            Some("approved break-glass exemption")
        );
        assert_eq!(patched1.operator.as_deref(), Some("secops-alice"));

        // PATCH finding #2 -> archived.
        let patch2 = client
            .patch(format!(
                "{}/v1/analyzer/findings/{}",
                server1.base_url, hash_archived
            ))
            .json(&json!({
                "status": "archived",
                "reason": "reviewed and archived",
                "operator": "secops-bob"
            }))
            .send()
            .await
            .expect("PATCH archived finding");
        assert_eq!(patch2.status().as_u16(), 200);
        let patched2: FindingRecord = patch2.json().await.expect("decode patched #2");
        assert_eq!(patched2.status, FindingStatus::Archived);
        assert_eq!(patched2.reason.as_deref(), Some("reviewed and archived"));
        assert_eq!(patched2.operator.as_deref(), Some("secops-bob"));

        // Re-run validate bypassing cache -> all 3 states must be preserved independently.
        let submit2 = client
            .post(format!("{}/v1/analyzer/jobs", server1.base_url))
            .json(&json!({
                "kind": "validate",
                "policy": MINI_MULTI_BYPASS_POLICY,
                "schema": MINI_SCHEMA,
                "event_schema": MINI_EVENTS,
                "options": { "bypass_cache": true }
            }))
            .send()
            .await
            .expect("submit validate #2");
        assert_eq!(submit2.status().as_u16(), 202);
        let job2: SubmitJobResponse = submit2.json().await.expect("decode validate #2");
        let done2 = poll_job_terminal(&client, &server1.base_url, &job2.job_id).await;
        assert_eq!(done2.status, JobStatus::Succeeded);

        let all_after_rescan: FindingsResponse = client
            .get(format!("{}/v1/analyzer/findings", server1.base_url))
            .send()
            .await
            .expect("GET all findings after rescan")
            .json()
            .await
            .expect("decode findings after rescan");
        let rec_sup = all_after_rescan
            .findings
            .iter()
            .find(|f| f.finding_hash == hash_suppressed)
            .expect("suppressed finding present");
        let rec_arc = all_after_rescan
            .findings
            .iter()
            .find(|f| f.finding_hash == hash_archived)
            .expect("archived finding present");
        let rec_act = all_after_rescan
            .findings
            .iter()
            .find(|f| f.finding_hash == hash_active)
            .expect("active finding present");
        assert_eq!(rec_sup.status, FindingStatus::Suppressed);
        assert_eq!(
            rec_sup.reason.as_deref(),
            Some("approved break-glass exemption")
        );
        assert_eq!(rec_sup.operator.as_deref(), Some("secops-alice"));
        assert_eq!(rec_arc.status, FindingStatus::Archived);
        assert_eq!(rec_arc.reason.as_deref(), Some("reviewed and archived"));
        assert_eq!(rec_arc.operator.as_deref(), Some("secops-bob"));
        assert_eq!(rec_act.status, FindingStatus::Active);
        assert_eq!(rec_act.reason, None);

        // Unknown hash returns 404 NOT_FOUND.
        let missing = client
            .patch(format!(
                "{}/v1/analyzer/findings/nonexistent-hash",
                server1.base_url
            ))
            .json(&json!({ "status": "archived" }))
            .send()
            .await
            .expect("PATCH nonexistent finding");
        assert_eq!(missing.status().as_u16(), 404);
        let missing_err: ApiError = missing.json().await.expect("decode 404 ApiError");
        assert_eq!(missing_err.error.code, error_code::NOT_FOUND);

        server1.shutdown().await;
    }

    // Session 2: reopen AnalyzerService on the exact same redb file and verify independent persistence.
    let server2 = TestServer::start(ServiceConfig {
        db_path: Some(db_path),
        ..ServiceConfig::default()
    })
    .await;

    let persisted: FindingsResponse = client
        .get(format!("{}/v1/analyzer/findings", server2.base_url))
        .send()
        .await
        .expect("GET persisted findings after restart")
        .json()
        .await
        .expect("decode persisted findings");
    let rec_sup = persisted
        .findings
        .iter()
        .find(|f| f.finding_hash == hash_suppressed)
        .expect("suppressed finding persisted across restart");
    let rec_arc = persisted
        .findings
        .iter()
        .find(|f| f.finding_hash == hash_archived)
        .expect("archived finding persisted across restart");
    let rec_act = persisted
        .findings
        .iter()
        .find(|f| f.finding_hash == hash_active)
        .expect("active finding persisted across restart");
    assert_eq!(rec_sup.status, FindingStatus::Suppressed);
    assert_eq!(
        rec_sup.reason.as_deref(),
        Some("approved break-glass exemption")
    );
    assert_eq!(rec_sup.operator.as_deref(), Some("secops-alice"));
    assert_eq!(rec_arc.status, FindingStatus::Archived);
    assert_eq!(rec_arc.reason.as_deref(), Some("reviewed and archived"));
    assert_eq!(rec_arc.operator.as_deref(), Some("secops-bob"));
    assert_eq!(rec_act.status, FindingStatus::Active);

    server2.shutdown().await;

    // Also verify distinct perimeter violations in the exact same `(dimension, env)` never collide
    // and carry structured Grimsel-aligned `finding` payloads.
    let perim_store = AnalyzerStore::open(None).expect("open in-memory store");
    let shared_env = RequestEnvSummary {
        principal: "Box::Agent".to_string(),
        action: r#"Box::Action::"http:request""#.to_string(),
        resource: "Box::Resource".to_string(),
    };
    let v_a = PerimeterViolation {
        dimension: PerimeterDimension::Network,
        env: shared_env.clone(),
        check_id: Some("network:provider:providerA".to_string()),
        message: "untrusted provider A".to_string(),
        outcome: CheckOutcome::Unknown {
            reason: "provider A".to_string(),
        },
        span: None,
    };
    let v_b = PerimeterViolation {
        dimension: PerimeterDimension::Network,
        env: shared_env,
        check_id: Some("network:provider:providerB".to_string()),
        message: "untrusted provider B".to_string(),
        outcome: CheckOutcome::Unknown {
            reason: "provider B".to_string(),
        },
        span: None,
    };
    let hash_a = compute_perimeter_finding_hash(&v_a);
    let hash_b = compute_perimeter_finding_hash(&v_b);
    assert_ne!(
        hash_a, hash_b,
        "distinct perimeter violations in same (dimension, env) must never collide"
    );

    perim_store
        .sync_perimeter_violations(&[v_a.clone(), v_b.clone()])
        .expect("sync two perimeter violations");
    perim_store
        .patch_finding(
            &hash_a,
            PatchFindingRequest {
                status: FindingStatus::Suppressed,
                reason: Some("providerA exempted".to_string()),
                operator: Some("secops".to_string()),
            },
        )
        .expect("patch v_a")
        .expect("v_a must exist");
    // Resync both violations and confirm v_a stays suppressed while v_b stays active.
    perim_store
        .sync_perimeter_violations(&[v_a, v_b])
        .expect("resync two perimeter violations");

    let perim_all = perim_store
        .list_findings(&FindingsFilter::default())
        .expect("list perimeter findings");
    assert_eq!(perim_all.total, 2);
    let rec_a = perim_all
        .findings
        .iter()
        .find(|f| f.finding_hash == hash_a)
        .expect("v_a record");
    let rec_b = perim_all
        .findings
        .iter()
        .find(|f| f.finding_hash == hash_b)
        .expect("v_b record");
    assert_eq!(rec_a.status, FindingStatus::Suppressed);
    assert_eq!(rec_b.status, FindingStatus::Active);
    assert_eq!(
        rec_a.finding["check_id"].as_str(),
        Some("network:provider:providerA")
    );
    assert_eq!(rec_a.finding["dimension"].as_str(), Some("network"));
    assert_eq!(rec_a.finding["severity"].as_str(), Some("medium"));
    assert!(rec_a.finding["env"].is_object());
    assert!(rec_a.finding["outcome"].is_object());
    assert_eq!(
        rec_b.finding["check_id"].as_str(),
        Some("network:provider:providerB")
    );
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn cache_hit_ttl_expiry_and_corrupt_entry_invalidation() {
    let tmp = TempDir::new().expect("create tempdir");
    let db_path = tmp.path().join("analyzer-cache.redb");
    let client = http_client();

    let payload = json!({
        "kind": "validate",
        "policy": MINI_BYPASS_POLICY,
        "schema": MINI_SCHEMA,
        "event_schema": MINI_EVENTS
    });

    // Session 1: fresh compute populates cache; second identical call hits cache cleanly.
    let fresh_result: Value;
    {
        let server1 = TestServer::start(ServiceConfig {
            db_path: Some(db_path.clone()),
            cache_ttl_secs: 60,
            ..ServiceConfig::default()
        })
        .await;

        let submit1 = client
            .post(format!("{}/v1/analyzer/jobs", server1.base_url))
            .json(&payload)
            .send()
            .await
            .expect("submit fresh validate");
        assert_eq!(submit1.status().as_u16(), 202);
        let job1: SubmitJobResponse = submit1.json().await.expect("decode job1");
        let done1 = poll_job_terminal(&client, &server1.base_url, &job1.job_id).await;
        assert_eq!(done1.status, JobStatus::Succeeded);
        assert_eq!(done1.progress.stage, "completed");
        fresh_result = done1.result.expect("fresh validate result");

        let submit2 = client
            .post(format!("{}/v1/analyzer/jobs", server1.base_url))
            .json(&payload)
            .send()
            .await
            .expect("submit cached validate");
        assert_eq!(submit2.status().as_u16(), 202);
        let job2: SubmitJobResponse = submit2.json().await.expect("decode job2");
        let done2 = poll_job_terminal(&client, &server1.base_url, &job2.job_id).await;
        assert_eq!(done2.status, JobStatus::Succeeded);
        assert_eq!(done2.progress.stage, "completed_cached");
        assert_eq!(done2.result.as_ref(), Some(&fresh_result));

        server1.shutdown().await;
    }

    // Inject corrupt envelope JSON into redb cache table -> must invalidate & recompute fresh.
    let mutated = overwrite_all_cache_entries(&db_path, b"{corrupt-cache-json!!!");
    assert_eq!(mutated, 1, "expected exactly 1 cache entry to corrupt");

    {
        let server2 = TestServer::start(ServiceConfig {
            db_path: Some(db_path.clone()),
            cache_ttl_secs: 60,
            ..ServiceConfig::default()
        })
        .await;

        let submit3 = client
            .post(format!("{}/v1/analyzer/jobs", server2.base_url))
            .json(&payload)
            .send()
            .await
            .expect("submit after corrupt envelope");
        assert_eq!(submit3.status().as_u16(), 202);
        let job3: SubmitJobResponse = submit3.json().await.expect("decode job3");
        let done3 = poll_job_terminal(&client, &server2.base_url, &job3.job_id).await;
        assert_eq!(
            done3.status,
            JobStatus::Succeeded,
            "corrupt cache entry must not break job: {:?}",
            done3.error
        );
        assert_eq!(done3.progress.stage, "completed");
        assert_eq!(done3.result.as_ref(), Some(&fresh_result));

        // Follow-up submission hits the freshly repaired cache entry.
        let submit4 = client
            .post(format!("{}/v1/analyzer/jobs", server2.base_url))
            .json(&payload)
            .send()
            .await
            .expect("submit after cache repair");
        assert_eq!(submit4.status().as_u16(), 202);
        let job4: SubmitJobResponse = submit4.json().await.expect("decode job4");
        let done4 = poll_job_terminal(&client, &server2.base_url, &job4.job_id).await;
        assert_eq!(done4.status, JobStatus::Succeeded);
        assert_eq!(done4.progress.stage, "completed_cached");

        server2.shutdown().await;
    }

    // Inject valid CachedJobOutput envelope with malformed inner ValidateReport JSON ->
    // must invalidate corrupt cache entry and recompute fresh.
    let bad_inner = serde_json::to_vec(&CachedJobOutput {
        stored_at_secs: u64::MAX / 2,
        model_hash: None,
        result: json!({ "not_a_validate_report": true }),
        ceiling_cedar: None,
        static_ceiling_cedar: None,
        gate_passed: None,
        allow_bounded_bmc: None,
        effective_schedule: None,
        warnings: Vec::new(),
    })
    .expect("encode bad inner cache entry");
    let mutated_inner = overwrite_all_cache_entries(&db_path, &bad_inner);
    assert_eq!(mutated_inner, 1);

    {
        let server3 = TestServer::start(ServiceConfig {
            db_path: Some(db_path.clone()),
            cache_ttl_secs: 60,
            ..ServiceConfig::default()
        })
        .await;

        let submit5 = client
            .post(format!("{}/v1/analyzer/jobs", server3.base_url))
            .json(&payload)
            .send()
            .await
            .expect("submit after corrupt inner report");
        assert_eq!(submit5.status().as_u16(), 202);
        let job5: SubmitJobResponse = submit5.json().await.expect("decode job5");
        let done5 = poll_job_terminal(&client, &server3.base_url, &job5.job_id).await;
        assert_eq!(done5.status, JobStatus::Succeeded);
        assert_eq!(done5.progress.stage, "completed");
        assert_eq!(done5.result.as_ref(), Some(&fresh_result));

        server3.shutdown().await;
    }

    // Expire TTL in redb -> next submission must treat entry as expired and recompute fresh.
    let expired_count = expire_all_cache_entries(&db_path);
    assert_eq!(expired_count, 1);

    let server4 = TestServer::start(ServiceConfig {
        db_path: Some(db_path),
        cache_ttl_secs: 60,
        ..ServiceConfig::default()
    })
    .await;

    let submit6 = client
        .post(format!("{}/v1/analyzer/jobs", server4.base_url))
        .json(&payload)
        .send()
        .await
        .expect("submit after TTL expiry");
    assert_eq!(submit6.status().as_u16(), 202);
    let job6: SubmitJobResponse = submit6.json().await.expect("decode job6");
    let done6 = poll_job_terminal(&client, &server4.base_url, &job6.job_id).await;
    assert_eq!(done6.status, JobStatus::Succeeded);
    assert_eq!(done6.progress.stage, "completed");
    assert_eq!(done6.result.as_ref(), Some(&fresh_result));

    server4.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn allow_bounded_bmc_check_disjoint_fallbacks_and_cors() {
    let server = TestServer::start(ServiceConfig {
        cors_allow_origins: vec!["http://127.0.0.1:5173".to_string()],
        ..ServiceConfig::default()
    })
    .await;
    let client = http_client();

    // 1. CORS headers emitted for allowed origin & preflight, omitted for disallowed origin.
    let cors_resp = client
        .get(format!("{}/v1/analyzer/health", server.base_url))
        .header(ORIGIN, "http://127.0.0.1:5173")
        .send()
        .await
        .expect("GET health with allowed origin");
    assert_eq!(cors_resp.status().as_u16(), 200);
    assert_eq!(
        cors_resp
            .headers()
            .get(ACCESS_CONTROL_ALLOW_ORIGIN)
            .and_then(|v| v.to_str().ok()),
        Some("http://127.0.0.1:5173")
    );

    let preflight_resp = client
        .request(
            reqwest::Method::OPTIONS,
            format!("{}/v1/analyzer/jobs", server.base_url),
        )
        .header(ORIGIN, "http://127.0.0.1:5173")
        .header(ACCESS_CONTROL_REQUEST_METHOD, "POST")
        .header(ACCESS_CONTROL_REQUEST_HEADERS, "authorization,content-type")
        .send()
        .await
        .expect("OPTIONS preflight");
    assert_eq!(preflight_resp.status().as_u16(), 200);
    assert_eq!(
        preflight_resp
            .headers()
            .get(ACCESS_CONTROL_ALLOW_ORIGIN)
            .and_then(|v| v.to_str().ok()),
        Some("http://127.0.0.1:5173")
    );

    let denied_cors = client
        .get(format!("{}/v1/analyzer/health", server.base_url))
        .header(ORIGIN, "http://untrusted.example")
        .send()
        .await
        .expect("GET health with untrusted origin");
    assert_eq!(denied_cors.status().as_u16(), 200);
    assert!(
        denied_cors
            .headers()
            .get(ACCESS_CONTROL_ALLOW_ORIGIN)
            .is_none(),
        "untrusted origin must not receive Access-Control-Allow-Origin"
    );

    // 2. Unknown route returns 404 ApiError JSON; wrong HTTP method returns 405 ApiError JSON.
    let not_found_resp = client
        .get(format!("{}/v1/analyzer/does-not-exist", server.base_url))
        .send()
        .await
        .expect("GET unknown route");
    assert_eq!(not_found_resp.status().as_u16(), 404);
    let nf_err: ApiError = not_found_resp.json().await.expect("decode 404 fallback");
    assert_eq!(nf_err.error.code, error_code::NOT_FOUND);

    let wrong_method_resp = client
        .post(format!("{}/v1/analyzer/health", server.base_url))
        .send()
        .await
        .expect("POST /health");
    assert_eq!(wrong_method_resp.status().as_u16(), 405);
    let wm_err: ApiError = wrong_method_resp.json().await.expect("decode 405 fallback");
    assert_eq!(wm_err.error.code, error_code::METHOD_NOT_ALLOWED);

    // 3. `check_disjoint` requires explicit `access_policy` (no fallback to `existing_policy`).
    let missing_access = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "check_disjoint",
            "policy": MINI_AMOUNT_POLICY,
            "existing_policy": MINI_DISJOINT_FORBIDDEN_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS
        }))
        .send()
        .await
        .expect("POST check_disjoint missing access_policy");
    assert_eq!(missing_access.status().as_u16(), 400);
    let missing_access_err: ApiError = missing_access.json().await.expect("decode 400 ApiError");
    assert_eq!(missing_access_err.error.code, error_code::INVALID_REQUEST);

    let blank_access = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "check_disjoint",
            "policy": MINI_AMOUNT_POLICY,
            "access_policy": "   ",
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS
        }))
        .send()
        .await
        .expect("POST check_disjoint blank access_policy");
    assert_eq!(blank_access.status().as_u16(), 400);
    let blank_access_err: ApiError = blank_access.json().await.expect("decode 400 blank");
    assert_eq!(blank_access_err.error.code, error_code::INVALID_REQUEST);

    // 4. `check_disjoint` normalizes Grimsel's default `update_mode: "live"` to `ColdStart` safely.
    let disjoint_submit = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "check_disjoint",
            "policy": MINI_AMOUNT_POLICY,
            "access_policy": MINI_DISJOINT_FORBIDDEN_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": {
                "update_mode": "live",
                "switch_at": 2,
                "max_history_k": 4
            }
        }))
        .send()
        .await
        .expect("POST check_disjoint with live mode");
    assert_eq!(disjoint_submit.status().as_u16(), 202);
    let disjoint_job: SubmitJobResponse = disjoint_submit.json().await.expect("decode 202");
    let disjoint_done = poll_job_terminal(&client, &server.base_url, &disjoint_job.job_id).await;
    assert_eq!(
        disjoint_done.status,
        JobStatus::Succeeded,
        "check_disjoint failed: {:?}",
        disjoint_done.error
    );
    assert_eq!(disjoint_done.effective_schedule.as_deref(), Some("cold"));
    assert!(
        !disjoint_done.warnings.is_empty(),
        "expected cold-start normalization warning for check_disjoint with update_mode=live"
    );
    assert_eq!(disjoint_done.gate_passed, Some(true));
    assert_eq!(disjoint_done.allow_bounded_bmc, Some(false));
    let disjoint_report: ComparisonReport =
        serde_json::from_value(disjoint_done.result.expect("disjoint result"))
            .expect("decode disjoint ComparisonReport");
    assert!(disjoint_report.passed);

    // 5. `allow_bounded_bmc` sets `gate_passed` explicitly without mutating `ProofScope` or `passed`.
    // Cross-event existential value-binding join triggers Tier-3 bounded K proof on MINI_BOUNDED_POLICY.
    let bounded_strict_submit = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "check_no_new_access",
            "policy": MINI_BOUNDED_POLICY,
            "existing_policy": MINI_BOUNDED_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": {
                "update_mode": "live",
                "switch_at": 2,
                "max_history_k": 4,
                "allow_bounded_bmc": false
            }
        }))
        .send()
        .await
        .expect("POST bounded comparison strict");
    assert_eq!(bounded_strict_submit.status().as_u16(), 202);
    let strict_job: SubmitJobResponse = bounded_strict_submit.json().await.expect("decode 202");
    let strict_done = poll_job_terminal(&client, &server.base_url, &strict_job.job_id).await;
    assert_eq!(strict_done.status, JobStatus::Succeeded);
    assert_eq!(strict_done.effective_schedule.as_deref(), Some("live"));
    assert_eq!(strict_done.allow_bounded_bmc, Some(false));
    assert_eq!(strict_done.gate_passed, Some(false));
    let strict_report: ComparisonReport =
        serde_json::from_value(strict_done.result.expect("strict bounded result"))
            .expect("decode strict ComparisonReport");
    assert!(!strict_report.passed);
    assert!(strict_report.inconclusive);
    assert!(strict_report.all_proved_allowing_bounded());

    let bounded_allow_submit = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "check_no_new_access",
            "policy": MINI_BOUNDED_POLICY,
            "existing_policy": MINI_BOUNDED_POLICY,
            "schema": MINI_SCHEMA,
            "event_schema": MINI_EVENTS,
            "options": {
                "update_mode": "live",
                "switch_at": 2,
                "max_history_k": 4,
                "allow_bounded_bmc": true
            }
        }))
        .send()
        .await
        .expect("POST bounded comparison allow_bounded_bmc");
    assert_eq!(bounded_allow_submit.status().as_u16(), 202);
    let allow_job: SubmitJobResponse = bounded_allow_submit.json().await.expect("decode 202");
    let allow_done = poll_job_terminal(&client, &server.base_url, &allow_job.job_id).await;
    assert_eq!(allow_done.status, JobStatus::Succeeded);
    assert_eq!(allow_done.progress.stage, "completed");
    assert_eq!(allow_done.allow_bounded_bmc, Some(true));
    assert_eq!(allow_done.gate_passed, Some(true));
    let allow_report: ComparisonReport =
        serde_json::from_value(allow_done.result.expect("allow bounded result"))
            .expect("decode allow ComparisonReport");
    // Report `passed`, `inconclusive`, and `ProofScope` MUST remain unmutated!
    assert!(!allow_report.passed);
    assert!(allow_report.inconclusive);
    assert!(allow_report.all_proved_allowing_bounded());
    assert_eq!(allow_report.env_outcomes, strict_report.env_outcomes);

    // 6. Top-level `perimeter_preset` & `options.max_history_k` wire fields accepted cleanly.
    let grimsel_wire_submit = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": GRIMSEL_MINIMAL_POLICY,
            "perimeter_preset": "grimsel-standard",
            "options": { "max_history_k": 4 }
        }))
        .send()
        .await
        .expect("POST validate with top-level perimeter_preset");
    assert_eq!(grimsel_wire_submit.status().as_u16(), 202);
    let grimsel_job: SubmitJobResponse = grimsel_wire_submit.json().await.expect("decode 202");
    let grimsel_done = poll_job_terminal(&client, &server.base_url, &grimsel_job.job_id).await;
    assert_eq!(grimsel_done.status, JobStatus::Succeeded);

    server.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn grimsel_url_dynamic_schema_fetch_and_offline_fallback() {
    let client = http_client();

    // Part A: mock Grimsel server serving /v1/schema and /v1/policies with Bearer auth.
    let schema_hits = Arc::new(AtomicUsize::new(0));
    let policy_hits = Arc::new(AtomicUsize::new(0));
    let schema_hits_clone = Arc::clone(&schema_hits);
    let policy_hits_clone = Arc::clone(&policy_hits);

    let mock_grimsel = Router::new()
        .route(
            "/v1/schema",
            get(move |headers: HeaderMap| {
                let hits = Arc::clone(&schema_hits_clone);
                async move {
                    let ok = headers
                        .get(AUTHORIZATION)
                        .and_then(|v| v.to_str().ok())
                        .is_some_and(|v| v == "Bearer grimsel-secret");
                    if !ok {
                        return (StatusCode::UNAUTHORIZED, Json(json!({ "error": "unauth" })));
                    }
                    hits.fetch_add(1, Ordering::Relaxed);
                    (
                        StatusCode::OK,
                        Json(json!({
                            "action_schema": MINI_SCHEMA,
                            "event_schema": MINI_EVENTS
                        })),
                    )
                }
            }),
        )
        .route(
            "/v1/policies",
            get(move |headers: HeaderMap| {
                let hits = Arc::clone(&policy_hits_clone);
                async move {
                    let ok = headers
                        .get(AUTHORIZATION)
                        .and_then(|v| v.to_str().ok())
                        .is_some_and(|v| v == "Bearer grimsel-secret");
                    if !ok {
                        return (StatusCode::UNAUTHORIZED, Json(json!({ "error": "unauth" })));
                    }
                    hits.fetch_add(1, Ordering::Relaxed);
                    (
                        StatusCode::OK,
                        Json(json!({
                            "source": MINI_CLEAN_POLICY,
                            "generation": 1,
                            "policy_hash": "deadbeef",
                            "rule_count": 2,
                            "stable_ids": false,
                            "rules": []
                        })),
                    )
                }
            }),
        );

    let grimsel_listener = tokio::net::TcpListener::bind("127.0.0.1:0")
        .await
        .expect("bind mock grimsel");
    let grimsel_addr = grimsel_listener.local_addr().expect("mock grimsel addr");
    let (grimsel_tx, grimsel_rx) = tokio::sync::oneshot::channel::<()>();
    let grimsel_handle = tokio::spawn(async move {
        let _ = axum::serve(grimsel_listener, mock_grimsel)
            .with_graceful_shutdown(async {
                let _ = grimsel_rx.await;
            })
            .await;
    });

    let server_online = TestServer::start(ServiceConfig {
        grimsel_url: Some(format!("http://{grimsel_addr}")),
        grimsel_key: Some("grimsel-secret".to_string()),
        ..ServiceConfig::default()
    })
    .await;

    // Submit validate omitting policy, schema, and event_schema -> fetched dynamically from mock Grimsel.
    let submit_online = client
        .post(format!("{}/v1/analyzer/jobs", server_online.base_url))
        .json(&json!({ "kind": "validate" }))
        .send()
        .await
        .expect("POST validate via grimsel");
    assert_eq!(submit_online.status().as_u16(), 202);
    let job_online: SubmitJobResponse = submit_online.json().await.expect("decode online 202");
    let done_online = poll_job_terminal(&client, &server_online.base_url, &job_online.job_id).await;
    assert_eq!(
        done_online.status,
        JobStatus::Succeeded,
        "online grimsel validate failed: {:?}",
        done_online.error
    );
    assert_eq!(
        done_online.result.as_ref().and_then(|v| v.get("clean")),
        Some(&Value::Bool(true))
    );
    assert!(
        schema_hits.load(Ordering::Relaxed) >= 1,
        "expected mock grimsel /v1/schema to be fetched"
    );
    assert!(
        policy_hits.load(Ordering::Relaxed) >= 1,
        "expected mock grimsel /v1/policies to be fetched"
    );

    server_online.shutdown().await;
    let _ = grimsel_tx.send(());
    let _ = tokio::time::timeout(Duration::from_secs(5), grimsel_handle).await;

    // Part B: unreachable --grimsel-url gracefully falls back to embedded grimsel_schema_snapshot().
    let dead_listener = tokio::net::TcpListener::bind("127.0.0.1:0")
        .await
        .expect("bind ephemeral port for offline test");
    let dead_addr = dead_listener.local_addr().expect("dead local_addr");
    drop(dead_listener);

    let server_offline = TestServer::start(ServiceConfig {
        grimsel_url: Some(format!("http://{dead_addr}")),
        ..ServiceConfig::default()
    })
    .await;

    let submit_offline = client
        .post(format!("{}/v1/analyzer/jobs", server_offline.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": GRIMSEL_MINIMAL_POLICY
        }))
        .send()
        .await
        .expect("POST validate with offline grimsel fallback");
    assert_eq!(submit_offline.status().as_u16(), 202);
    let job_offline: SubmitJobResponse = submit_offline.json().await.expect("decode offline 202");
    let done_offline =
        poll_job_terminal(&client, &server_offline.base_url, &job_offline.job_id).await;
    assert_eq!(
        done_offline.status,
        JobStatus::Succeeded,
        "offline snapshot fallback failed: {:?}",
        done_offline.error
    );
    assert_eq!(
        done_offline.result.as_ref().and_then(|v| v.get("clean")),
        Some(&Value::Bool(true))
    );

    server_offline.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn verification_bundle_fetch_model_hash_cache_invalidation_and_registry_consistency() {
    let client = http_client();
    let (snap_action, snap_event) = grimsel_analyzer::grimsel_schema_snapshot();

    let bundle_hits = Arc::new(AtomicUsize::new(0));
    let bundle_version = Arc::new(AtomicUsize::new(1));
    let bundle_hits_clone = Arc::clone(&bundle_hits);
    let bundle_version_clone = Arc::clone(&bundle_version);
    let schema_cedar = snap_action.to_string();
    let event_schema = snap_event.to_string();

    let bundle_admin_key = format!("{}{}_{}", "grk", "_adm", "bundle_test");
    let expected_bearer = format!("Bearer {bundle_admin_key}");
    let wrong_admin_key = format!("{}{}_{}", "grk", "_adm", "wrong_key");

    let mock_grimsel = Router::new().route(
        "/v1/verification/bundle",
        get(move |headers: HeaderMap| {
            let hits = Arc::clone(&bundle_hits_clone);
            let version = Arc::clone(&bundle_version_clone);
            let schema_cedar = schema_cedar.clone();
            let event_schema = event_schema.clone();
            let expected_bearer = expected_bearer.clone();
            async move {
                let ok = headers
                    .get(AUTHORIZATION)
                    .and_then(|v| v.to_str().ok())
                    .is_some_and(|v| v == expected_bearer);
                if !ok {
                    return (StatusCode::UNAUTHORIZED, Json(json!({ "error": "unauth" })));
                }
                hits.fetch_add(1, Ordering::Relaxed);
                let v = version.load(Ordering::Acquire);
                let (model_hash, registry_hash, resources) = if v == 1 {
                    (
                        "sha256:model_v1",
                        "sha256:reg_v1",
                        json!([
                            { "id": "internal-vault", "tags": ["res:vault"] },
                            { "id": "env-secrets", "tags": ["secret:env:prod"] }
                        ]),
                    )
                } else {
                    // Registry removed `res:vault` while assembled_source stayed identical!
                    (
                        "sha256:model_v2",
                        "sha256:reg_v2",
                        json!([
                            { "id": "other-res", "tags": ["res:other"] },
                            { "id": "env-secrets", "tags": ["secret:env:prod"] }
                        ]),
                    )
                };
                (
                    StatusCode::OK,
                    Json(json!({
                        "generation": v,
                        "model_hash": model_hash,
                        "registry_hash": registry_hash,
                        "policy_hash": "sha256:pol_same",
                        "schema_hash": "sha256:schema_v2",
                        "schema_version": "2.1.0",
                        "assembled_source": DELEGATION_AND_IFC_POLICY,
                        "documents": [{ "id": "00-global-guardrails.dw" }],
                        "document_spans": [{ "id": "00-global-guardrails.dw", "name": "Global Guardrails", "start_line": 1, "end_line": 160 }],
                        "schema_cedar": schema_cedar,
                        "event_schema": event_schema,
                        "registry": {
                            "roles": { "coder": ["reviewer"] },
                            "agents": [{ "id": "redactor", "roles": ["env-redactor"] }],
                            "resources": resources
                        }
                    })),
                )
            }
        }),
    );

    let listener = tokio::net::TcpListener::bind("127.0.0.1:0")
        .await
        .expect("bind mock grimsel bundle");
    let addr = listener.local_addr().expect("mock addr");
    let (tx, rx) = tokio::sync::oneshot::channel::<()>();
    let handle = tokio::spawn(async move {
        let _ = axum::serve(listener, mock_grimsel)
            .with_graceful_shutdown(async {
                let _ = rx.await;
            })
            .await;
    });

    let server = TestServer::start(ServiceConfig {
        grimsel_url: Some(format!("http://{addr}")),
        grimsel_key: Some(bundle_admin_key),
        ..ServiceConfig::default()
    })
    .await;

    // 1. Validate against bundle v1: passes with 0 findings and exposes model_hash.
    let sub1 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({ "kind": "validate" }))
        .send()
        .await
        .expect("submit bundle v1 validate");
    assert_eq!(sub1.status().as_u16(), 202);
    let job1: SubmitJobResponse = sub1.json().await.expect("decode job1");
    let done1 = poll_job_terminal(&client, &server.base_url, &job1.job_id).await;
    assert_eq!(done1.status, JobStatus::Succeeded, "err={:?}", done1.error);
    assert_eq!(done1.model_hash.as_deref(), Some("sha256:model_v1"));
    assert_eq!(done1.progress.stage, "completed");
    assert_eq!(
        done1.result.as_ref().and_then(|v| v.get("clean")),
        Some(&Value::Bool(true))
    );
    assert_eq!(bundle_hits.load(Ordering::Relaxed), 1);

    // 2. Identical bundle v1 hits cache deterministically.
    let sub2 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({ "kind": "validate" }))
        .send()
        .await
        .expect("submit bundle v1 cached validate");
    assert_eq!(sub2.status().as_u16(), 202);
    let job2: SubmitJobResponse = sub2.json().await.expect("decode job2");
    let done2 = poll_job_terminal(&client, &server.base_url, &job2.job_id).await;
    assert_eq!(done2.status, JobStatus::Succeeded);
    assert_eq!(done2.model_hash.as_deref(), Some("sha256:model_v1"));
    assert_eq!(done2.progress.stage, "completed_cached");

    // 3. Perimeter check against bundle v1 with grimsel-standard passes cleanly!
    let sub_perim = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "perimeter",
            "perimeter_preset": "grimsel-standard"
        }))
        .send()
        .await
        .expect("submit bundle v1 perimeter");
    assert_eq!(sub_perim.status().as_u16(), 202);
    let job_perim: SubmitJobResponse = sub_perim.json().await.expect("decode perim job");
    let done_perim = poll_job_terminal(&client, &server.base_url, &job_perim.job_id).await;
    assert_eq!(
        done_perim.status,
        JobStatus::Succeeded,
        "err={:?}",
        done_perim.error
    );
    assert_eq!(done_perim.model_hash.as_deref(), Some("sha256:model_v1"));
    assert_eq!(
        done_perim.result.as_ref().and_then(|v| v.get("clean")),
        Some(&Value::Bool(true)),
        "bundle v1 perimeter must be clean: {:?}",
        done_perim.result
    );

    // 4. Advance Grimsel bundle to v2 (same policy text, changed model_hash & registry without res:vault):
    // cache MUST be invalidated and Policy-Registry consistency MUST report the missing res:vault tag!
    bundle_version.store(2, Ordering::Release);
    let sub3 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({ "kind": "validate" }))
        .send()
        .await
        .expect("submit bundle v2 validate");
    assert_eq!(sub3.status().as_u16(), 202);
    let job3: SubmitJobResponse = sub3.json().await.expect("decode job3");
    let done3 = poll_job_terminal(&client, &server.base_url, &job3.job_id).await;
    assert_eq!(done3.status, JobStatus::Succeeded);
    assert_eq!(done3.model_hash.as_deref(), Some("sha256:model_v2"));
    assert_eq!(
        done3.progress.stage, "completed",
        "model_hash change must deterministically invalidate cache"
    );
    assert_eq!(
        done3.result.as_ref().and_then(|v| v.get("clean")),
        Some(&Value::Bool(false)),
        "removing res:vault from registry must trigger consistency finding: {:?}",
        done3.result
    );

    // 5. Draft policy override (with explicit schema + event_schema, no registry) MUST NOT
    // inherit live server `model_hash`, yet MUST still fetch the verification bundle so
    // Policy-Registry consistency runs against the active registry!
    let (snap_action, snap_event) = grimsel_analyzer::grimsel_schema_snapshot();
    let draft_policy_with_typo = format!(
        "{DELEGATION_AND_IFC_POLICY}\n\
         @id(\"draft_bad_tag\")\n\
         forbid (principal, action == Box::Action::\"http:request\", resource)\n\
         when {{ context has dbox && context.dbox has res_tags && context.dbox.res_tags.contains(\"vault\") }};\n"
    );
    let hits_before_draft = bundle_hits.load(Ordering::Relaxed);
    let sub_draft = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": draft_policy_with_typo,
            "schema": snap_action,
            "event_schema": snap_event
        }))
        .send()
        .await
        .expect("submit draft policy validate");
    assert_eq!(sub_draft.status().as_u16(), 202);
    let job_draft: SubmitJobResponse = sub_draft.json().await.expect("decode draft job");
    let done_draft = poll_job_terminal(&client, &server.base_url, &job_draft.job_id).await;
    assert_eq!(
        done_draft.status,
        JobStatus::Succeeded,
        "err={:?}",
        done_draft.error
    );
    assert!(
        bundle_hits.load(Ordering::Relaxed) > hits_before_draft,
        "explicit policy+schema+event_schema without registry must still fetch verification bundle"
    );
    assert_eq!(
        done_draft.model_hash, None,
        "overridden draft policy must NOT inherit live server model_hash"
    );
    assert_eq!(
        done_draft.result.as_ref().and_then(|v| v.get("clean")),
        Some(&Value::Bool(false)),
        "draft policy with undeclared res_tags typo must fail Policy-Registry validation: {:?}",
        done_draft.result
    );

    // 6. JobKind::Analyze with perimeter=None preserves resolved_registry and reports
    // Policy-Registry consistency violations into report.perimeter.
    let sub_analyze = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "analyze",
            "options": { "summary_mode": "zero", "max_queries": 16 }
        }))
        .send()
        .await
        .expect("submit bundle v2 analyze");
    assert_eq!(sub_analyze.status().as_u16(), 202);
    let job_analyze: SubmitJobResponse = sub_analyze.json().await.expect("decode analyze job");
    let done_analyze = poll_job_terminal(&client, &server.base_url, &job_analyze.job_id).await;
    assert_eq!(
        done_analyze.status,
        JobStatus::Succeeded,
        "err={:?}",
        done_analyze.error
    );
    assert_eq!(done_analyze.model_hash.as_deref(), Some("sha256:model_v2"));
    assert_eq!(
        done_analyze
            .result
            .as_ref()
            .and_then(|v| v.get("perimeter"))
            .and_then(|p| p.get("clean")),
        Some(&Value::Bool(false)),
        "analyze without explicit perimeter must preserve resolved_registry and flag missing res:vault: {:?}",
        done_analyze.result
    );

    // 7. Bad Admin Key (HTTP 401 from /v1/verification/bundle) records warning in JobStateResponse.warnings.
    let bad_auth_server = TestServer::start(ServiceConfig {
        grimsel_url: Some(format!("http://{addr}")),
        grimsel_key: Some(wrong_admin_key),
        ..ServiceConfig::default()
    })
    .await;
    let sub_401 = client
        .post(format!("{}/v1/analyzer/jobs", bad_auth_server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": DELEGATION_AND_IFC_POLICY
        }))
        .send()
        .await
        .expect("submit 401 fallback validate");
    assert_eq!(sub_401.status().as_u16(), 202);
    let job_401: SubmitJobResponse = sub_401.json().await.expect("decode 401 job");
    let done_401 = poll_job_terminal(&client, &bad_auth_server.base_url, &job_401.job_id).await;
    assert_eq!(
        done_401.status,
        JobStatus::Succeeded,
        "err={:?}",
        done_401.error
    );
    assert!(
        done_401
            .warnings
            .iter()
            .any(|w| w.contains("/v1/verification/bundle") && w.contains("401")),
        "bundle fetch HTTP 401 failure must be surfaced in job warnings: {:?}",
        done_401.warnings
    );
    bad_auth_server.shutdown().await;

    server.shutdown().await;
    let _ = tx.send(());
    let _ = tokio::time::timeout(Duration::from_secs(5), handle).await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn service_engine_default_model_hash_security_403_warning_dual_ceilings_and_unified_hash() {
    let client = http_client();
    let (snap_action, snap_event) = grimsel_analyzer::grimsel_schema_snapshot();
    let schema_cedar = snap_action.to_string();
    let event_schema = snap_event.to_string();

    let explain_schema_hits = Arc::new(AtomicUsize::new(0));
    let explain_schema_hits_clone = Arc::clone(&explain_schema_hits);
    let schema_ver_state = Arc::new(std::sync::RwLock::new("2.0.0".to_string()));
    let schema_ver_clone = Arc::clone(&schema_ver_state);
    let verify_admin_key = format!("{}{}_{}", "grk", "_adm", "verify_key");
    let verify_agent_key = format!("{}{}_{}", "grk", "_agt", "agent_key");
    let verify_admin_bearer = format!("Bearer {verify_admin_key}");
    let verify_agent_bearer = format!("Bearer {verify_agent_key}");

    let mock_grimsel = Router::new()
        .route(
            "/v1/verification/bundle",
            get({
                let schema_cedar = schema_cedar.clone();
                let event_schema = event_schema.clone();
                let verify_admin_bearer = verify_admin_bearer.clone();
                let verify_agent_bearer = verify_agent_bearer.clone();
                move |headers: HeaderMap| {
                    let schema_cedar = schema_cedar.clone();
                    let event_schema = event_schema.clone();
                    let schema_ver = schema_ver_clone
                        .read()
                        .expect("read schema_ver")
                        .clone();
                    let verify_admin_bearer = verify_admin_bearer.clone();
                    let verify_agent_bearer = verify_agent_bearer.clone();
                    async move {
                        let auth = headers
                            .get(AUTHORIZATION)
                            .and_then(|v| v.to_str().ok())
                            .unwrap_or("");
                        if auth == verify_agent_bearer {
                            return (
                                StatusCode::FORBIDDEN,
                                Json(json!({ "error": "admin key required" })),
                            );
                        }
                        if auth != verify_admin_bearer {
                            return (
                                StatusCode::UNAUTHORIZED,
                                Json(json!({ "error": "unauthorized" })),
                            );
                        }
                        (
                            StatusCode::OK,
                            Json(json!({
                                "generation": 3,
                                "model_hash": "sha256:verified_live_hash",
                                "schema_version": schema_ver,
                                "assembled_source": DELEGATION_AND_IFC_POLICY,
                                "documents": [{
                                    "id": "00-global-guardrails.dw",
                                    "name": "Global Guardrails",
                                    "priority": 0,
                                    "enabled": true,
                                    "bindings": { "roles": ["coder"] }
                                }],
                                "document_spans": [{
                                    "id": "00-global-guardrails.dw",
                                    "name": "Global Guardrails",
                                    "start_line": 1,
                                    "end_line": 300
                                }],
                                "schema_cedar": schema_cedar,
                                "event_schema": event_schema,
                                "registry": {
                                    "roles": { "coder": ["reviewer"] },
                                    "agents": [{ "id": "redactor", "roles": ["env-redactor"] }],
                                    "resources": [
                                        { "id": "internal-vault", "enabled": true, "tags": ["res:vault"] },
                                        { "id": "env-secrets", "enabled": true, "tags": ["secret:env:prod"] },
                                        { "id": "disabled-res", "enabled": false, "tags": ["res:disabled-only"] }
                                    ]
                                },
                                "effective_roles": {
                                    "coder": ["coder", "reviewer"]
                                }
                            })),
                        )
                    }
                }
            }),
        )
        .route(
            "/v1/schema",
            get({
                let schema_cedar = schema_cedar.clone();
                let event_schema = event_schema.clone();
                move || {
                    let hits = Arc::clone(&explain_schema_hits_clone);
                    let schema_cedar = schema_cedar.clone();
                    let event_schema = event_schema.clone();
                    async move {
                        hits.fetch_add(1, Ordering::Relaxed);
                        Json(json!({
                            "action_schema": schema_cedar,
                            "event_schema": event_schema
                        }))
                    }
                }
            }),
        );

    let listener = tokio::net::TcpListener::bind("127.0.0.1:0")
        .await
        .expect("bind mock grimsel");
    let addr = listener.local_addr().expect("mock addr");
    let (tx, rx) = tokio::sync::oneshot::channel::<()>();
    let handle = tokio::spawn(async move {
        let _ = axum::serve(listener, mock_grimsel)
            .with_graceful_shutdown(async {
                let _ = rx.await;
            })
            .await;
    });

    let server = TestServer::start(ServiceConfig {
        grimsel_url: Some(format!("http://{addr}")),
        grimsel_key: Some(verify_admin_key),
        ..ServiceConfig::default()
    })
    .await;

    // 1. Default EngineMode is Partitioned on Grimsel bundles AND unsupported schema_version
    // ("2.0.0" and "0.0.1") MUST decline verified model_hash, set gate_passed = Some(false), and
    // emit a blocking compatibility warning!
    for unsupported_ver in ["2.0.0", "0.0.1"] {
        *schema_ver_state.write().expect("set schema_ver") = unsupported_ver.to_string();
        let sub_perim = client
            .post(format!("{}/v1/analyzer/jobs", server.base_url))
            .json(&json!({
                "kind": "perimeter",
                "perimeter_preset": "grimsel-standard",
                "options": { "bypass_cache": true }
            }))
            .send()
            .await
            .expect("submit perimeter");
        assert_eq!(sub_perim.status().as_u16(), 202);
        let job_perim: SubmitJobResponse = sub_perim.json().await.expect("decode perim");
        let done_perim = poll_job_terminal(&client, &server.base_url, &job_perim.job_id).await;
        assert_eq!(
            done_perim.status,
            JobStatus::Succeeded,
            "err={:?}",
            done_perim.error
        );
        assert_eq!(
            done_perim.model_hash, None,
            "unsupported schema_version `{unsupported_ver}` must decline verified model_hash"
        );
        assert_eq!(
            done_perim.gate_passed,
            Some(false),
            "unsupported schema_version `{unsupported_ver}` must decline gate_passed"
        );
        assert!(
            done_perim.warnings.iter().any(|w| {
                w.contains(&format!("schema_version `{unsupported_ver}`"))
                    && w.contains(grimsel_analyzer::GRIMSEL_SCHEMA_VERSION)
            }),
            "unsupported schema_version `{unsupported_ver}` must emit blocking warning: {:?}",
            done_perim.warnings
        );
        let dim_engine = done_perim
            .result
            .as_ref()
            .and_then(|r| r.get("dimension_scopes"))
            .and_then(|ds| ds.get("flow"))
            .and_then(|s| s.get("engine_mode"))
            .and_then(Value::as_str);
        assert_eq!(
            dim_engine,
            Some("partitioned"),
            "Grimsel service jobs must default engine_mode to partitioned: {:?}",
            done_perim.result
        );
    }

    // Switch mock Grimsel bundle to supported schema_version "2.1.0" for remaining checks.
    *schema_ver_state.write().expect("set schema_ver 2.1.0") =
        grimsel_analyzer::GRIMSEL_SCHEMA_VERSION.to_string();

    // 2. Explicit options.engine_mode = "global" overrides the default cleanly.
    let sub_global = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "perimeter",
            "perimeter_preset": "grimsel-standard",
            "options": { "engine_mode": "global", "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit global perimeter");
    let job_global: SubmitJobResponse = sub_global.json().await.expect("decode global");
    let done_global = poll_job_terminal(&client, &server.base_url, &job_global.job_id).await;
    assert_eq!(done_global.status, JobStatus::Succeeded);
    let global_engine = done_global
        .result
        .as_ref()
        .and_then(|r| r.get("dimension_scopes"))
        .and_then(|ds| ds.get("flow"))
        .and_then(|s| s.get("engine_mode"))
        .and_then(Value::as_str);
    assert_eq!(global_engine, Some("global"));

    // 3. Comment-different schema matches bundle (normalized AST equality), while spoofed
    // model_hash on a modified policy is rejected and warned!
    let commented_schema = format!("// different header comment\n{snap_action}");
    let commented_events = format!("// different event comment\n{snap_event}");
    let sub_comment_match = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": DELEGATION_AND_IFC_POLICY,
            "schema": commented_schema,
            "event_schema": commented_events,
            "model_hash": "sha256:verified_live_hash",
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit commented schema validate");
    let job_cm: SubmitJobResponse = sub_comment_match.json().await.expect("decode cm");
    let done_cm = poll_job_terminal(&client, &server.base_url, &job_cm.job_id).await;
    assert_eq!(done_cm.status, JobStatus::Succeeded);
    assert_eq!(
        done_cm.model_hash.as_deref(),
        Some("sha256:verified_live_hash"),
        "comment-only schema differences must still match bundle AST/content equality"
    );

    let sub_spoof = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": format!("{DELEGATION_AND_IFC_POLICY}\n// modified draft"),
            "model_hash": "sha256:spoofed_caller_hash",
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit spoofed model_hash");
    let job_spoof: SubmitJobResponse = sub_spoof.json().await.expect("decode spoof");
    let done_spoof = poll_job_terminal(&client, &server.base_url, &job_spoof.job_id).await;
    assert_eq!(done_spoof.status, JobStatus::Succeeded);
    assert_eq!(
        done_spoof.model_hash, None,
        "unverified/mismatched caller model_hash must NOT be stamped on response"
    );
    assert!(
        done_spoof
            .warnings
            .iter()
            .any(|w| w.contains("Ignoring caller-supplied model_hash")),
        "mismatched caller model_hash must emit warning: {:?}",
        done_spoof.warnings
    );

    // 4. Simultaneous export_ceiling + export_static_ceiling returns BOTH ceiling_cedar and static_ceiling_cedar.
    let sub_dual_ceil = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "analyze",
            "policy": r#"
permit (principal, action == Box::Action::"fs:read", resource)
when { context.input.path == "/workspace/readme.md" };
"#,
            "options": {
                "summary_mode": "all",
                "export_ceiling": true,
                "export_static_ceiling": true,
                "max_queries": 32,
                "max_dims": 4,
                "bypass_cache": true
            }
        }))
        .send()
        .await
        .expect("submit dual ceiling");
    assert_eq!(sub_dual_ceil.status().as_u16(), 202);
    let job_dual: SubmitJobResponse = sub_dual_ceil.json().await.expect("decode dual");
    let done_dual = poll_job_terminal(&client, &server.base_url, &job_dual.job_id).await;
    assert_eq!(
        done_dual.status,
        JobStatus::Succeeded,
        "err={:?}",
        done_dual.error
    );
    assert!(
        done_dual
            .ceiling_cedar
            .as_deref()
            .is_some_and(|c| c.contains("permit(")),
        "ceiling_cedar must be populated when both export flags are true: {:?}",
        done_dual.ceiling_cedar
    );
    assert!(
        done_dual
            .static_ceiling_cedar
            .as_deref()
            .is_some_and(|c| c.contains("permit(")),
        "static_ceiling_cedar must be populated when both export flags are true: {:?}",
        done_dual.static_ceiling_cedar
    );

    // 5. Unified CLI & Service ValidationError finding_hash equality!
    let bad_window_policy = r#"
permit (principal, action == Box::Action::"fs:read", resource)
when temporal { formerly within 0s Box::Action::"fs:read"::request{} };
"#;
    let sub_val_err = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": bad_window_policy,
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit invalid window");
    let job_val_err: SubmitJobResponse = sub_val_err.json().await.expect("decode val_err");
    let done_val_err = poll_job_terminal(&client, &server.base_url, &job_val_err.job_id).await;
    assert_eq!(done_val_err.status, JobStatus::Succeeded);
    let svc_report: grimsel_analyzer::ValidateReport =
        serde_json::from_value(done_val_err.result.clone().expect("validate report"))
            .expect("decode ValidateReport");
    assert!(!svc_report.clean);
    assert!(!svc_report.findings.is_empty());
    let svc_finding = &svc_report.findings[0];
    let expected_cli_finding = grimsel_analyzer::validation_error_finding(
        if svc_finding.leaf_id.is_some() {
            "invalid_temporal_window"
        } else {
            "dogwood_validation"
        },
        svc_finding.leaf_id.clone(),
        svc_finding.message.clone(),
    );
    assert_eq!(
        svc_finding.finding_hash, expected_cli_finding.finding_hash,
        "Service and CLI must produce identical ValidationError finding_hash"
    );
    assert_eq!(
        svc_finding.discriminator,
        expected_cli_finding.discriminator
    );

    // 6. POST /v1/analyzer/explain fetches schema from --grimsel-url when omitted.
    let hits_before_explain = explain_schema_hits.load(Ordering::Relaxed);
    let explain_resp = client
        .post(format!("{}/v1/analyzer/explain", server.base_url))
        .json(&json!({
            "policy": r#"permit (principal, action == Box::Action::"fs:read", resource);"#
        }))
        .send()
        .await
        .expect("call explain");
    assert_eq!(explain_resp.status().as_u16(), 200);
    assert!(
        explain_schema_hits.load(Ordering::Relaxed) > hits_before_explain,
        "POST /v1/analyzer/explain must resolve omitted schemas from --grimsel-url"
    );

    // 7. HTTP 403 from /v1/verification/bundle (e.g. Agent Key instead of Admin Key) surfaces
    // an explicit actionable warning in JobStateResponse.warnings.
    let agent_key_server = TestServer::start(ServiceConfig {
        grimsel_url: Some(format!("http://{addr}")),
        grimsel_key: Some(verify_agent_key),
        ..ServiceConfig::default()
    })
    .await;
    let sub_403 = client
        .post(format!("{}/v1/analyzer/jobs", agent_key_server.base_url))
        .json(&json!({
            "kind": "validate",
            "policy": DELEGATION_AND_IFC_POLICY
        }))
        .send()
        .await
        .expect("submit 403 validate");
    assert_eq!(sub_403.status().as_u16(), 202);
    let job_403: SubmitJobResponse = sub_403.json().await.expect("decode 403");
    let done_403 = poll_job_terminal(&client, &agent_key_server.base_url, &job_403.job_id).await;
    assert_eq!(
        done_403.status,
        JobStatus::Succeeded,
        "err={:?}",
        done_403.error
    );
    assert!(
        done_403.warnings.iter().any(|w| {
            w.contains("HTTP 403") && w.contains("Admin Key") && w.contains("GRIMSEL_ADMIN_KEY")
        }),
        "HTTP 403 fallback must emit explicit Admin Key guidance warning: {:?}",
        done_403.warnings
    );

    agent_key_server.shutdown().await;
    server.shutdown().await;
    let _ = tx.send(());
    let _ = tokio::time::timeout(Duration::from_secs(5), handle).await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn canonical_bundle_one_field_mutations_decline_model_hash_and_bust_cache() {
    let client = http_client();
    let (snap_action, snap_event) = grimsel_analyzer::grimsel_schema_snapshot();
    let schema_cedar = snap_action.to_string();
    let event_schema = snap_event.to_string();
    let admin_key = format!("{}{}_{}", "grk", "_adm", "canon_test");
    let expected_bearer = format!("Bearer {admin_key}");

    let base_registry = json!({
        "roles": { "coder": ["reviewer"] },
        "agents": [
            {
                "id": "agent-coder-1",
                "roles": ["coder"],
                "endpoint": "coder-1.internal:8443",
                "require_delegation": true
            },
            {
                "id": "redactor",
                "roles": ["env-redactor"],
                "require_delegation": false
            }
        ],
        "resources": [
            {
                "id": "internal-vault",
                "enabled": true,
                "match": ["http:vault.internal/**"],
                "tags": ["res:vault"]
            },
            {
                "id": "env-secrets",
                "enabled": true,
                "match": ["fs:/**/.env"],
                "tags": ["secret:env:prod"]
            },
            {
                "id": "shared-kv",
                "enabled": true,
                "match": ["http:kv.internal/**"],
                "tags": ["res:shared-store"],
                "shared": true,
                "write_methods": ["PUT", "POST"],
                "read_methods": ["GET"]
            },
            {
                "id": "task-status",
                "enabled": true,
                "match": ["channel:task-status"],
                "enum_values": ["pending", "success", "failed"],
                "max_bits": 8.0
            }
        ]
    });
    let base_effective_roles = json!({
        "coder": ["coder", "reviewer"],
        "reviewer": ["reviewer"]
    });
    let base_controls = json!({
        "max_objects": 50000,
        "max_task_ttl_secs": 3600,
        "spread_alert_threshold": 0.5,
        "risk_threshold": 2,
        "risk_window_secs": 3600,
        "retention_secs": 3600,
        "max_retained_events": 100000,
        "max_retained_bytes": 67108864,
        "ro_runtime_prefixes": ["/usr/lib"],
        "audit_retention_days": 30,
        "heartbeat_ttl_secs": 60,
        "policy_history_limit": 50
    });
    let base_documents = json!([{
        "id": "00-global-guardrails.dw",
        "name": "Global Guardrails",
        "priority": 0,
        "enabled": true,
        "bindings": { "roles": ["coder"] }
    }]);
    let base_spans = json!([{
        "id": "00-global-guardrails.dw",
        "name": "Global Guardrails",
        "start_line": 1,
        "end_line": 300
    }]);

    let live_bundle = json!({
        "generation": 11,
        "model_hash": "sha256:canon_live_bundle_hash",
        "schema_version": grimsel_analyzer::GRIMSEL_SCHEMA_VERSION,
        "assembled_source": DELEGATION_AND_IFC_POLICY,
        "documents": base_documents,
        "document_spans": base_spans,
        "schema_cedar": schema_cedar,
        "event_schema": event_schema,
        "registry": base_registry,
        "effective_roles": base_effective_roles,
        "runtime_controls": base_controls
    });

    let mock_grimsel = Router::new().route(
        "/v1/verification/bundle",
        get({
            let live_bundle = live_bundle.clone();
            let expected_bearer = expected_bearer.clone();
            move |headers: HeaderMap| {
                let live_bundle = live_bundle.clone();
                let expected_bearer = expected_bearer.clone();
                async move {
                    let ok = headers
                        .get(AUTHORIZATION)
                        .and_then(|v| v.to_str().ok())
                        .is_some_and(|v| v == expected_bearer);
                    if !ok {
                        return (StatusCode::UNAUTHORIZED, Json(json!({ "error": "unauth" })));
                    }
                    (StatusCode::OK, Json(live_bundle))
                }
            }
        }),
    );

    let listener = tokio::net::TcpListener::bind("127.0.0.1:0")
        .await
        .expect("bind mock canon grimsel");
    let addr = listener.local_addr().expect("mock addr");
    let (tx, rx) = tokio::sync::oneshot::channel::<()>();
    let handle = tokio::spawn(async move {
        let _ = axum::serve(listener, mock_grimsel)
            .with_graceful_shutdown(async {
                let _ = rx.await;
            })
            .await;
    });

    let server = TestServer::start(ServiceConfig {
        grimsel_url: Some(format!("http://{addr}")),
        grimsel_key: Some(admin_key),
        ..ServiceConfig::default()
    })
    .await;

    // 1. Exact unchanged bundle request inherits live model_hash, and identical repeat is a cache hit.
    let sub_base1 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({ "kind": "validate" }))
        .send()
        .await
        .expect("submit base1");
    assert_eq!(sub_base1.status().as_u16(), 202);
    let job_base1: SubmitJobResponse = sub_base1.json().await.expect("decode base1");
    let done_base1 = poll_job_terminal(&client, &server.base_url, &job_base1.job_id).await;
    assert_eq!(done_base1.status, JobStatus::Succeeded);
    assert_eq!(
        done_base1.model_hash.as_deref(),
        Some("sha256:canon_live_bundle_hash")
    );
    assert_eq!(done_base1.progress.stage, "completed");

    let sub_base2 = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({ "kind": "validate" }))
        .send()
        .await
        .expect("submit base2");
    let job_base2: SubmitJobResponse = sub_base2.json().await.expect("decode base2");
    let done_base2 = poll_job_terminal(&client, &server.base_url, &job_base2.job_id).await;
    assert_eq!(done_base2.status, JobStatus::Succeeded);
    assert_eq!(done_base2.progress.stage, "completed_cached");
    assert_eq!(
        done_base2.model_hash.as_deref(),
        Some("sha256:canon_live_bundle_hash")
    );

    // 2. 1-field mutations in EACH of: (a) agent.endpoint, (b) runtime_controls,
    // (c) effective_roles, (d) document_spans MUST prevent inheriting live model_hash AND miss cache!
    let mut mut_endpoint_reg = base_registry.clone();
    mut_endpoint_reg["agents"][0]["endpoint"] = json!("coder-1-mutated.internal:9443");

    let mut mut_controls = base_controls.clone();
    mut_controls["audit_retention_days"] = json!(7);

    let mut mut_effective_roles = base_effective_roles.clone();
    mut_effective_roles["coder"] = json!(["coder", "reviewer", "extra-role"]);

    let mut mut_spans = base_spans.clone();
    mut_spans[0]["end_line"] = json!(299);

    let mutation_cases = [
        (
            "endpoint",
            json!({
                "kind": "validate",
                "registry": mut_endpoint_reg,
                "model_hash": "sha256:canon_live_bundle_hash"
            }),
            "registry",
        ),
        (
            "runtime_controls",
            json!({
                "kind": "validate",
                "runtime_controls": mut_controls,
                "model_hash": "sha256:canon_live_bundle_hash"
            }),
            "runtime_controls",
        ),
        (
            "effective_roles",
            json!({
                "kind": "validate",
                "effective_roles": mut_effective_roles,
                "model_hash": "sha256:canon_live_bundle_hash"
            }),
            "effective_roles",
        ),
        (
            "document_spans",
            json!({
                "kind": "validate",
                "document_spans": mut_spans,
                "model_hash": "sha256:canon_live_bundle_hash"
            }),
            "document_spans",
        ),
    ];

    for (label, body, expected_warn_field) in mutation_cases {
        // First submission of mutated input: cache MISS + model_hash declined.
        let sub_mut = client
            .post(format!("{}/v1/analyzer/jobs", server.base_url))
            .json(&body)
            .send()
            .await
            .unwrap_or_else(|e| panic!("submit {label} mutation: {e}"));
        assert_eq!(sub_mut.status().as_u16(), 202);
        let job_mut: SubmitJobResponse = sub_mut.json().await.expect("decode mut job");
        let done_mut = poll_job_terminal(&client, &server.base_url, &job_mut.job_id).await;
        assert_eq!(
            done_mut.status,
            JobStatus::Succeeded,
            "{label} err={:?}",
            done_mut.error
        );
        assert_eq!(
            done_mut.progress.stage, "completed",
            "1-field mutation in `{label}` must miss cache rather than reusing baseline cached result"
        );
        assert_eq!(
            done_mut.model_hash, None,
            "1-field mutation in `{label}` must NOT inherit live model_hash"
        );
        assert!(
            done_mut
                .warnings
                .iter()
                .any(|w| w.contains(expected_warn_field)),
            "1-field mutation in `{label}` must report differing `{expected_warn_field}` in warnings: {:?}",
            done_mut.warnings
        );

        // Second submission of the SAME mutated input: cache HIT, still with model_hash = None.
        let sub_mut2 = client
            .post(format!("{}/v1/analyzer/jobs", server.base_url))
            .json(&body)
            .send()
            .await
            .unwrap_or_else(|e| panic!("submit {label} repeat: {e}"));
        let job_mut2: SubmitJobResponse = sub_mut2.json().await.expect("decode mut2 job");
        let done_mut2 = poll_job_terminal(&client, &server.base_url, &job_mut2.job_id).await;
        assert_eq!(done_mut2.status, JobStatus::Succeeded);
        assert_eq!(
            done_mut2.progress.stage, "completed_cached",
            "identical repeat of `{label}` mutation must hit its own cache entry"
        );
        assert_eq!(done_mut2.model_hash, None);
    }

    // 3. Verify perimeter job propagates document_spans onto PerimeterViolation spans and persisted store.
    let bad_policy = concat!(
        "// header\n",
        "@id(\"ghost_role_rule\")\n",
        "permit(principal in Box::Role::\"ghost-role\", action == Box::Action::\"fs:read\", resource);\n"
    );
    let sub_perim_span = client
        .post(format!("{}/v1/analyzer/jobs", server.base_url))
        .json(&json!({
            "kind": "perimeter",
            "policy": bad_policy,
            "perimeter_preset": "grimsel-standard",
            "document_spans": [{
                "id": "15-custom-role.dw",
                "name": "Custom Role Doc",
                "start_line": 1,
                "end_line": 10
            }],
            "options": { "bypass_cache": true }
        }))
        .send()
        .await
        .expect("submit perimeter span job");
    assert_eq!(sub_perim_span.status().as_u16(), 202);
    let job_ps: SubmitJobResponse = sub_perim_span.json().await.expect("decode ps job");
    let done_ps = poll_job_terminal(&client, &server.base_url, &job_ps.job_id).await;
    assert_eq!(done_ps.status, JobStatus::Succeeded);
    let perim_res: grimsel_analyzer::PerimeterReport =
        serde_json::from_value(done_ps.result.clone().expect("perimeter result"))
            .expect("decode PerimeterReport");
    assert!(
        perim_res.violations.iter().any(|v| {
            v.message.contains("ghost-role")
                && v.span.as_ref().is_some_and(|s| {
                    s.document_id.as_deref() == Some("15-custom-role.dw")
                        && s.document_name.as_deref() == Some("Custom Role Doc")
                        && s.document_line.is_some()
                })
        }),
        "perimeter service job must attribute document_spans on violations: {:?}",
        perim_res.violations
    );

    server.shutdown().await;
    let _ = tx.send(());
    let _ = tokio::time::timeout(Duration::from_secs(5), handle).await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 2)]
async fn api_token_env_fallback_precedence_and_blank_handling_over_http() {
    use grimsel_analyzer_service::resolve_api_token_from;

    let client = http_client();

    // 1. Primary GRIMSEL_ANALYZER_API_TOKEN wins over deprecated ANALYZER_API_TOKEN.
    let (primary_tok, primary_legacy) = resolve_api_token_from(
        None,
        Some("primary_api_token_v1".into()),
        Some("deprecated_api_token_v1".into()),
    );
    assert_eq!(primary_tok.as_deref(), Some("primary_api_token_v1"));
    assert!(!primary_legacy);

    // 2. Deprecated ANALYZER_API_TOKEN fallback applies when primary is absent or blank.
    let (fallback_tok, fallback_legacy) = resolve_api_token_from(
        Some("   ".into()),
        Some("\t\n".into()),
        Some("  deprecated_api_token_v1  ".into()),
    );
    assert_eq!(fallback_tok.as_deref(), Some("deprecated_api_token_v1"));
    assert!(fallback_legacy);

    // 3. Explicit --api-token takes highest precedence over both env vars.
    let (cli_tok, cli_legacy) = resolve_api_token_from(
        Some("explicit_cli_token".into()),
        Some("primary_api_token_v1".into()),
        Some("deprecated_api_token_v1".into()),
    );
    assert_eq!(cli_tok.as_deref(), Some("explicit_cli_token"));
    assert!(!cli_legacy);

    // 4. Blank/whitespace across all sources disables auth cleanly (None).
    let (none_tok, none_legacy) =
        resolve_api_token_from(Some("".into()), Some("   ".into()), Some("\n".into()));
    assert_eq!(none_tok, None);
    assert!(!none_legacy);

    // 5. Verify live HTTP enforcement using the resolved fallback token:
    // /v1/analyzer/health remains open, protected routes require Bearer auth.
    let auth_server = TestServer::start(ServiceConfig {
        api_token: fallback_tok,
        ..ServiceConfig::default()
    })
    .await;

    let health_resp = client
        .get(format!("{}/v1/analyzer/health", auth_server.base_url))
        .send()
        .await
        .expect("health request");
    assert_eq!(health_resp.status().as_u16(), 200);

    let unauth_resp = client
        .get(format!("{}/v1/analyzer/presets", auth_server.base_url))
        .send()
        .await
        .expect("unauth presets request");
    assert_eq!(unauth_resp.status().as_u16(), 401);

    let wrong_resp = client
        .get(format!("{}/v1/analyzer/presets", auth_server.base_url))
        .bearer_auth("wrong_token")
        .send()
        .await
        .expect("wrong token presets request");
    assert_eq!(wrong_resp.status().as_u16(), 401);

    let ok_resp = client
        .get(format!("{}/v1/analyzer/presets", auth_server.base_url))
        .bearer_auth("deprecated_api_token_v1")
        .send()
        .await
        .expect("valid token presets request");
    assert_eq!(ok_resp.status().as_u16(), 200);

    auth_server.shutdown().await;

    // 6. Verify blank-resolved `None` token starts cleanly and serves presets without Bearer header.
    let open_server = TestServer::start(ServiceConfig {
        api_token: none_tok,
        ..ServiceConfig::default()
    })
    .await;
    let open_resp = client
        .get(format!("{}/v1/analyzer/presets", open_server.base_url))
        .send()
        .await
        .expect("open presets request");
    assert_eq!(open_resp.status().as_u16(), 200);
    open_server.shutdown().await;
}
