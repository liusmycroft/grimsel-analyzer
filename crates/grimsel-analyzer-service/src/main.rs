//! CLI entrypoint for the `grimsel-analyzer-service` asynchronous static analysis HTTP/SSE daemon.

use std::net::SocketAddr;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::Arc;

use clap::{Parser, ValueEnum};
use grimsel_analyzer_service::{
    AnalyzerService, DEFAULT_CACHE_TTL_SECS, DEFAULT_MAX_QUEUED_JOBS, DEFAULT_TIMEOUT_MS,
    ServiceConfig, default_max_concurrency, resolve_api_token_from, resolve_grimsel_key_from,
};
use grimsel_symcc::EngineMode;

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum EngineArg {
    Partitioned,
    Global,
}

impl From<EngineArg> for EngineMode {
    fn from(value: EngineArg) -> Self {
        match value {
            EngineArg::Partitioned => Self::Partitioned,
            EngineArg::Global => Self::Global,
        }
    }
}

#[derive(Debug, Parser)]
#[command(
    name = "grimsel-analyzer-service",
    version,
    about = "Asynchronous Dogwood static analysis HTTP/SSE service with bounded cvc5 concurrency"
)]
struct Cli {
    /// Listen address (host:port).
    #[arg(long, default_value = "127.0.0.1:8081")]
    listen: SocketAddr,

    /// Optional explicit path to the local `cvc5` executable.
    #[arg(long)]
    cvc5: Option<PathBuf>,

    /// Maximum concurrent `cvc5` solver jobs.
    #[arg(long, default_value_t = default_max_concurrency())]
    max_concurrency: usize,

    /// Maximum queued jobs before returning HTTP 429 QUEUE_FULL.
    #[arg(long, default_value_t = DEFAULT_MAX_QUEUED_JOBS)]
    max_queued_jobs: usize,

    /// Default per-query `cvc5` timeout in milliseconds.
    #[arg(long, default_value_t = DEFAULT_TIMEOUT_MS)]
    default_timeout_ms: u64,

    /// Default temporal engine mode (`partitioned` or `global`; defaults to `partitioned` when `--grimsel-url` is set or Grimsel schemas/bundles are used).
    #[arg(long, value_enum)]
    engine: Option<EngineArg>,

    /// Optional Grimsel base URL for fetching Security Model Bundles (`GET /v1/verification/bundle`).
    #[arg(long = "grimsel-url")]
    grimsel_url: Option<String>,

    /// Optional Admin Key sent as Bearer auth to `--grimsel-url` (env: `GRIMSEL_ADMIN_KEY`, deprecated fallback: `DBOX_ADMIN_TOKEN`).
    #[arg(long = "grimsel-key", visible_alias = "grimsel-token")]
    grimsel_key: Option<String>,

    /// Path to persistent `redb` database storing findings and result cache.
    #[arg(long, default_value = "./grimsel-analyzer-service.redb")]
    db_path: PathBuf,

    /// Allowed CORS origins (comma-separated or repeatable; use `*` to allow any origin).
    #[arg(long = "cors-allow-origins", value_delimiter = ',')]
    cors_allow_origins: Vec<String>,

    /// Optional Bearer token required on all `/v1/analyzer/*` routes except `/v1/analyzer/health` (env: `GRIMSEL_ANALYZER_API_TOKEN`, deprecated fallback: `ANALYZER_API_TOKEN`).
    #[arg(long)]
    api_token: Option<String>,
}

const WORKER_THREAD_STACK_BYTES: usize = 8 * 1024 * 1024;

fn main() -> ExitCode {
    let runtime = match tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .thread_stack_size(WORKER_THREAD_STACK_BYTES)
        .build()
    {
        Ok(rt) => rt,
        Err(err) => {
            eprintln!("grimsel-analyzer-service: failed to build tokio runtime: {err}");
            return ExitCode::FAILURE;
        }
    };
    match runtime.block_on(run()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("grimsel-analyzer-service: {err}");
            ExitCode::FAILURE
        }
    }
}

async fn run() -> Result<(), Box<dyn std::error::Error>> {
    let cli = Cli::parse();
    let (grimsel_key, used_legacy_grimsel_env) = resolve_grimsel_key_from(
        cli.grimsel_key,
        std::env::var("GRIMSEL_ADMIN_KEY").ok(),
        std::env::var("DBOX_ADMIN_TOKEN").ok(),
    );
    if used_legacy_grimsel_env {
        eprintln!(
            "grimsel-analyzer-service: warning: DBOX_ADMIN_TOKEN is deprecated; migrate to GRIMSEL_ADMIN_KEY or --grimsel-key"
        );
    }
    let (api_token, used_legacy_api_token_env) = resolve_api_token_from(
        cli.api_token,
        std::env::var("GRIMSEL_ANALYZER_API_TOKEN").ok(),
        std::env::var("ANALYZER_API_TOKEN").ok(),
    );
    if used_legacy_api_token_env {
        eprintln!(
            "grimsel-analyzer-service: warning: ANALYZER_API_TOKEN is deprecated; migrate to GRIMSEL_ANALYZER_API_TOKEN or --api-token"
        );
    }
    let engine_mode = cli
        .engine
        .map(Into::into)
        .or_else(|| cli.grimsel_url.as_ref().map(|_| EngineMode::Partitioned));
    let config = ServiceConfig {
        cvc5_path: cli.cvc5,
        max_concurrency: cli.max_concurrency,
        max_queued_jobs: cli.max_queued_jobs,
        default_timeout_ms: cli.default_timeout_ms,
        engine_mode,
        grimsel_url: cli.grimsel_url,
        grimsel_key,
        db_path: Some(cli.db_path),
        cors_allow_origins: cli.cors_allow_origins,
        api_token,
        cache_ttl_secs: DEFAULT_CACHE_TTL_SECS,
    };

    let service = Arc::new(
        AnalyzerService::open(config)
            .await
            .map_err(|err| format!("failed to initialize service: {err}"))?,
    );
    let health = service.health();
    let router = service.build_router();

    let listener = tokio::net::TcpListener::bind(cli.listen).await?;
    let addr = listener.local_addr()?;
    eprintln!(
        "grimsel-analyzer-service: listening on http://{addr} (status={}, cvc5_available={}, max_concurrency={})",
        health.status, health.cvc5_available, health.max_concurrency
    );

    axum::serve(listener, router)
        .with_graceful_shutdown(shutdown_signal())
        .await?;

    service.cancel_all_jobs().await;
    Ok(())
}

async fn shutdown_signal() {
    let ctrl_c = async {
        let _ = tokio::signal::ctrl_c().await;
    };

    #[cfg(unix)]
    let terminate = async {
        match tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {
            Ok(mut sig) => {
                let _ = sig.recv().await;
            }
            Err(_) => std::future::pending::<()>().await,
        }
    };

    #[cfg(not(unix))]
    let terminate = std::future::pending::<()>();

    tokio::select! {
        () = ctrl_c => {}
        () = terminate => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_admin_key(suffix: &str) -> String {
        format!("{}{}_{}", "grk", "_adm", suffix)
    }

    #[test]
    fn grimsel_key_precedence_and_legacy_env_fallback() {
        let cli_key = test_admin_key("cli");
        let env_key = test_admin_key("env");
        let parsed_key = test_admin_key("1234");
        let alias_key = test_admin_key("5678");

        assert_eq!(
            resolve_grimsel_key_from(
                Some(cli_key.clone()),
                Some(env_key.clone()),
                Some("legacy".into())
            ),
            (Some(cli_key), false)
        );
        assert_eq!(
            resolve_grimsel_key_from(None, Some(env_key.clone()), Some("legacy".into())),
            (Some(env_key), false)
        );
        assert_eq!(
            resolve_grimsel_key_from(None, None, Some("legacy".into())),
            (Some("legacy".into()), true)
        );
        assert_eq!(
            resolve_grimsel_key_from(Some("   ".into()), Some("\t".into()), Some("legacy".into())),
            (Some("legacy".into()), true)
        );
        assert_eq!(resolve_grimsel_key_from(None, None, None), (None, false));

        let parsed = Cli::try_parse_from([
            "grimsel-analyzer-service",
            "--grimsel-url",
            "http://127.0.0.1:8080",
            "--grimsel-key",
            &parsed_key,
        ])
        .expect("--grimsel-key parses");
        assert_eq!(parsed.grimsel_key.as_deref(), Some(parsed_key.as_str()));

        let parsed_alias = Cli::try_parse_from([
            "grimsel-analyzer-service",
            "--grimsel-url",
            "http://127.0.0.1:8080",
            "--grimsel-token",
            &alias_key,
        ])
        .expect("--grimsel-token alias parses");
        assert_eq!(
            parsed_alias.grimsel_key.as_deref(),
            Some(alias_key.as_str())
        );
    }

    #[test]
    fn api_token_env_precedence_legacy_fallback_and_engine_flag() {
        // Explicit --api-token takes precedence over both env vars.
        assert_eq!(
            resolve_api_token_from(
                Some("cli_token".into()),
                Some("grimsel_env_token".into()),
                Some("legacy_env_token".into()),
            ),
            (Some("cli_token".into()), false)
        );
        // Primary GRIMSEL_ANALYZER_API_TOKEN takes precedence over deprecated ANALYZER_API_TOKEN.
        assert_eq!(
            resolve_api_token_from(
                None,
                Some("grimsel_env_token".into()),
                Some("legacy_env_token".into()),
            ),
            (Some("grimsel_env_token".into()), false)
        );
        // Deprecated ANALYZER_API_TOKEN fallback sets used_deprecated = true.
        assert_eq!(
            resolve_api_token_from(None, None, Some("legacy_env_token".into())),
            (Some("legacy_env_token".into()), true)
        );
        // Blank / whitespace CLI token falls through to primary env, and blank primary falls through to legacy env.
        assert_eq!(
            resolve_api_token_from(
                Some("   ".into()),
                Some("grimsel_env_token".into()),
                Some("legacy_env_token".into()),
            ),
            (Some("grimsel_env_token".into()), false)
        );
        assert_eq!(
            resolve_api_token_from(
                Some("".into()),
                Some("  \t\n ".into()),
                Some("  legacy_env_token\n".into()),
            ),
            (Some("legacy_env_token".into()), true)
        );
        // All blank/whitespace resolves to None without legacy warning.
        assert_eq!(
            resolve_api_token_from(Some("  ".into()), Some("".into()), Some("\n\t".into())),
            (None, false)
        );
        // Direct ServiceConfig validation rejects empty or whitespace-bearing tokens.
        assert!(
            ServiceConfig {
                api_token: Some(String::new()),
                ..ServiceConfig::default()
            }
            .validate()
            .is_err()
        );
        assert!(
            ServiceConfig {
                api_token: Some("   ".to_string()),
                ..ServiceConfig::default()
            }
            .validate()
            .is_err()
        );

        let parsed_default = Cli::try_parse_from([
            "grimsel-analyzer-service",
            "--grimsel-url",
            "http://127.0.0.1:8080",
        ])
        .expect("parse default engine");
        assert_eq!(parsed_default.engine, None);

        let parsed_global = Cli::try_parse_from([
            "grimsel-analyzer-service",
            "--engine",
            "global",
            "--api-token",
            "tok_123",
        ])
        .expect("parse --engine global");
        assert_eq!(parsed_global.engine, Some(EngineArg::Global));
        assert_eq!(parsed_global.api_token.as_deref(), Some("tok_123"));

        let parsed_part =
            Cli::try_parse_from(["grimsel-analyzer-service", "--engine", "partitioned"])
                .expect("parse --engine partitioned");
        assert_eq!(parsed_part.engine, Some(EngineArg::Partitioned));
    }
}
