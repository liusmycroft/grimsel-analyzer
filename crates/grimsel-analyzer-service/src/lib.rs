//! Asynchronous static analysis HTTP/SSE service wrapping `grimsel-analyzer`, `grimsel-symcc`,
//! and `dogwood-language` with bounded `cvc5` concurrency and persistent `redb` findings storage.

pub mod api;
pub mod error;
pub mod grimsel_client;
pub mod jobs;
pub mod store;

use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::Arc;
use std::time::Duration;

use axum::Router;
use axum::http::HeaderValue;
use grimsel_analyzer::presets::{PerimeterPreset, builtin_presets};
use grimsel_symcc::{EngineMode, resolve_cvc5_path};
use serde::{Deserialize, Serialize};

use crate::grimsel_client::GrimselClient;
use crate::jobs::{JobManager, JobManagerConfig};
use crate::store::AnalyzerStore;

/// Default maximum number of queued jobs awaiting a solver slot.
pub const DEFAULT_MAX_QUEUED_JOBS: usize = 32;
/// Default per-query `cvc5` timeout in milliseconds.
pub const DEFAULT_TIMEOUT_MS: u64 = 60_000;
/// Default short-term input-hash result cache TTL in seconds.
pub const DEFAULT_CACHE_TTL_SECS: u64 = 300;

const CVC5_PROBE_TIMEOUT: Duration = Duration::from_secs(3);

/// Computes the default bounded solver concurrency: `(available_parallelism / 2).clamp(1, 4)`.
pub fn default_max_concurrency() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get() / 2)
        .unwrap_or(2)
        .clamp(1, 4)
}

/// Resolves the Grimsel Admin Key with precedence: explicit CLI flag > `GRIMSEL_ADMIN_KEY` >
/// deprecated `DBOX_ADMIN_TOKEN`. Blank/whitespace-only values are ignored and fall through.
///
/// Returns `(resolved_key, used_deprecated_env)`.
pub fn resolve_grimsel_key_from(
    cli_key: Option<String>,
    grimsel_admin_key_env: Option<String>,
    dbox_admin_token_env: Option<String>,
) -> (Option<String>, bool) {
    if let Some(k) = cli_key.and_then(|s| {
        let t = s.trim();
        (!t.is_empty()).then(|| t.to_string())
    }) {
        return (Some(k), false);
    }
    if let Some(k) = grimsel_admin_key_env.and_then(|s| {
        let t = s.trim();
        (!t.is_empty()).then(|| t.to_string())
    }) {
        return (Some(k), false);
    }
    if let Some(k) = dbox_admin_token_env.and_then(|s| {
        let t = s.trim();
        (!t.is_empty()).then(|| t.to_string())
    }) {
        return (Some(k), true);
    }
    (None, false)
}

/// Resolves the Analyzer API Bearer token with precedence: explicit `--api-token` >
/// `GRIMSEL_ANALYZER_API_TOKEN` > deprecated `ANALYZER_API_TOKEN`. Blank/whitespace-only values
/// are ignored and fall through.
///
/// Returns `(resolved_token, used_deprecated_env)`.
pub fn resolve_api_token_from(
    cli_token: Option<String>,
    grimsel_analyzer_api_token_env: Option<String>,
    legacy_analyzer_api_token_env: Option<String>,
) -> (Option<String>, bool) {
    if let Some(t) = cli_token.and_then(|s| {
        let trimmed = s.trim();
        (!trimmed.is_empty()).then(|| trimmed.to_string())
    }) {
        return (Some(t), false);
    }
    if let Some(t) = grimsel_analyzer_api_token_env.and_then(|s| {
        let trimmed = s.trim();
        (!trimmed.is_empty()).then(|| trimmed.to_string())
    }) {
        return (Some(t), false);
    }
    if let Some(t) = legacy_analyzer_api_token_env.and_then(|s| {
        let trimmed = s.trim();
        (!trimmed.is_empty()).then(|| trimmed.to_string())
    }) {
        return (Some(t), true);
    }
    (None, false)
}

/// Configuration for [`AnalyzerService`].
#[derive(Debug, Clone)]
pub struct ServiceConfig {
    /// Optional explicit `cvc5` executable path (defaults to `grimsel_symcc::resolve_cvc5_path`).
    pub cvc5_path: Option<PathBuf>,
    /// Maximum concurrent `cvc5`-backed analysis jobs (`>= 1`).
    pub max_concurrency: usize,
    /// Maximum queued jobs before returning HTTP 429 `QUEUE_FULL`.
    pub max_queued_jobs: usize,
    /// Default per-query solver timeout in milliseconds (`>= 1`).
    pub default_timeout_ms: u64,
    /// Optional default temporal engine mode (`None` auto-selects `Partitioned` for Grimsel schemas/bundles or when `grimsel_url` is set).
    pub engine_mode: Option<EngineMode>,
    /// Optional Grimsel base URL for fetching Security Model Bundles (`GET /v1/verification/bundle`).
    pub grimsel_url: Option<String>,
    /// Optional Bearer Admin Key sent to `--grimsel-url`.
    pub grimsel_key: Option<String>,
    /// Optional persistent `redb` database path (`None` uses an in-memory backend).
    pub db_path: Option<PathBuf>,
    /// Allowed browser CORS origins (`"*"` permits any origin; empty disables CORS headers).
    pub cors_allow_origins: Vec<String>,
    /// Optional Bearer token required on all `/v1/analyzer/*` routes except `/v1/analyzer/health`.
    pub api_token: Option<String>,
    /// Short-term result cache TTL in seconds (default `300`).
    pub cache_ttl_secs: u64,
}

impl Default for ServiceConfig {
    fn default() -> Self {
        Self {
            cvc5_path: None,
            max_concurrency: default_max_concurrency(),
            max_queued_jobs: DEFAULT_MAX_QUEUED_JOBS,
            default_timeout_ms: DEFAULT_TIMEOUT_MS,
            engine_mode: None,
            grimsel_url: None,
            grimsel_key: None,
            db_path: None,
            cors_allow_origins: Vec::new(),
            api_token: None,
            cache_ttl_secs: DEFAULT_CACHE_TTL_SECS,
        }
    }
}

impl ServiceConfig {
    /// Validates service configuration fields prior to startup.
    pub fn validate(&self) -> Result<(), String> {
        if self.max_concurrency == 0 {
            return Err("max_concurrency must be >= 1".to_string());
        }
        if self.default_timeout_ms == 0 {
            return Err("default_timeout_ms must be >= 1".to_string());
        }
        if let Some(token) = &self.api_token
            && (token.is_empty() || !token.bytes().all(|b| (0x21..=0x7e).contains(&b)))
        {
            return Err(
                "invalid api_token: must be non-empty visible ASCII (0x21..=0x7e)".to_string(),
            );
        }
        for origin in &self.cors_allow_origins {
            let trimmed = origin.trim();
            if trimmed.is_empty() {
                return Err("CORS origin must not be empty".to_string());
            }
            if trimmed != "*" && HeaderValue::from_str(trimmed).is_err() {
                return Err(format!("invalid CORS origin `{trimmed}`"));
            }
        }
        Ok(())
    }
}

/// Result of probing the local `cvc5` executable at startup.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cvc5Probe {
    /// Whether `cvc5 --version` succeeded.
    pub available: bool,
    /// First non-empty line of `cvc5 --version` output when available.
    pub version: Option<String>,
    /// Resolved executable path when located.
    pub resolved_path: Option<PathBuf>,
}

/// Probes `cvc5 --version` with a short timeout and zero panics.
pub async fn probe_cvc5(configured: Option<&Path>) -> Cvc5Probe {
    let Ok(path) = resolve_cvc5_path(configured) else {
        return Cvc5Probe {
            available: false,
            version: None,
            resolved_path: None,
        };
    };

    let mut cmd = tokio::process::Command::new(&path);
    cmd.arg("--version")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .kill_on_drop(true);

    match tokio::time::timeout(CVC5_PROBE_TIMEOUT, cmd.output()).await {
        Ok(Ok(output)) if output.status.success() => {
            let stdout = String::from_utf8_lossy(&output.stdout);
            let stderr = String::from_utf8_lossy(&output.stderr);
            let line = stdout
                .lines()
                .chain(stderr.lines())
                .map(str::trim)
                .find(|l| !l.is_empty())
                .map(str::to_string)
                .or_else(|| Some("cvc5".to_string()));
            Cvc5Probe {
                available: true,
                version: line,
                resolved_path: Some(path),
            }
        }
        _ => Cvc5Probe {
            available: false,
            version: None,
            resolved_path: Some(path),
        },
    }
}

/// Response body for `GET /v1/analyzer/health`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HealthResponse {
    /// `"ok"` when `cvc5` is available, `"degraded"` otherwise.
    pub status: String,
    /// Whether the probed `cvc5` solver binary responded cleanly.
    pub cvc5_available: bool,
    /// Probed `cvc5 --version` summary line, or `null` when unavailable.
    pub cvc5_version: Option<String>,
    /// Number of currently active jobs holding a concurrency slot.
    pub active_jobs: usize,
    /// Number of queued jobs waiting for a concurrency slot.
    pub queued_jobs: usize,
    /// Configured maximum solver concurrency.
    pub max_concurrency: usize,
}

/// Response body for `GET /v1/analyzer/presets`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PresetsResponse {
    /// Built-in 4D `PerimeterConfig` presets for Grimsel.
    pub presets: Vec<PerimeterPreset>,
}

/// Core state container powering the `grimsel-analyzer-service` HTTP/SSE API.
pub struct AnalyzerService {
    cvc5_probe: Cvc5Probe,
    api_token: Option<String>,
    cors_allow_origins: Vec<String>,
    jobs: JobManager,
    store: AnalyzerStore,
}

impl AnalyzerService {
    /// Validates `config`, opens the `redb` store, probes `cvc5`, and initializes the job pool.
    pub async fn open(config: ServiceConfig) -> Result<Self, String> {
        config.validate()?;
        let store = AnalyzerStore::open(config.db_path.as_deref())?;
        let grimsel_client = match config.grimsel_url {
            Some(url) => Some(GrimselClient::new(url, config.grimsel_key)?),
            None => None,
        };
        let cvc5_probe = probe_cvc5(config.cvc5_path.as_deref()).await;
        let effective_cvc5_path = config
            .cvc5_path
            .or_else(|| cvc5_probe.resolved_path.clone());
        let default_engine_mode = config
            .engine_mode
            .or_else(|| grimsel_client.as_ref().map(|_| EngineMode::Partitioned));
        let jobs = JobManager::new(
            JobManagerConfig {
                max_concurrency: config.max_concurrency,
                max_queued_jobs: config.max_queued_jobs,
                default_timeout_ms: config.default_timeout_ms,
                default_engine_mode,
                cvc5_path: effective_cvc5_path,
                cache_ttl_secs: config.cache_ttl_secs,
            },
            store.clone(),
            grimsel_client,
        );
        Ok(Self {
            cvc5_probe,
            api_token: config.api_token,
            cors_allow_origins: config.cors_allow_origins,
            jobs,
            store,
        })
    }

    /// Returns a lightweight health and concurrency watermark snapshot.
    pub fn health(&self) -> HealthResponse {
        HealthResponse {
            status: if self.cvc5_probe.available {
                "ok".to_string()
            } else {
                "degraded".to_string()
            },
            cvc5_available: self.cvc5_probe.available,
            cvc5_version: self.cvc5_probe.version.clone(),
            active_jobs: self.jobs.active_jobs(),
            queued_jobs: self.jobs.queued_jobs(),
            max_concurrency: self.jobs.max_concurrency(),
        }
    }

    /// Returns all built-in Grimsel 4D perimeter presets.
    pub fn presets(&self) -> PresetsResponse {
        PresetsResponse {
            presets: builtin_presets(),
        }
    }

    /// Returns the configured Bearer API token, if authentication is enabled.
    pub fn api_token(&self) -> Option<&str> {
        self.api_token.as_deref()
    }

    /// Returns the configured CORS origins.
    pub fn cors_allow_origins(&self) -> &[String] {
        &self.cors_allow_origins
    }

    /// Returns a reference to the bounded [`JobManager`].
    pub fn jobs(&self) -> &JobManager {
        &self.jobs
    }

    /// Returns a reference to the persistent [`AnalyzerStore`].
    pub fn store(&self) -> &AnalyzerStore {
        &self.store
    }

    /// Cancels all active and queued jobs cleanly before shutdown.
    pub async fn cancel_all_jobs(&self) {
        self.jobs.cancel_all().await;
    }

    /// Builds the Axum [`Router`] bound to this service instance.
    pub fn build_router(self: &Arc<Self>) -> Router {
        api::build_router(Arc::clone(self))
    }
}
