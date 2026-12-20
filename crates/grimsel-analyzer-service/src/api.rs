//! Axum HTTP and SSE API router for `grimsel-analyzer-service`.

use std::convert::Infallible;
use std::sync::Arc;
use std::time::Duration;

use axum::extract::rejection::{JsonRejection, PathRejection, QueryRejection};
use axum::extract::{DefaultBodyLimit, FromRequestParts, Path, Query, State};
use axum::http::header::{ACCEPT, AUTHORIZATION, CONTENT_TYPE};
use axum::http::request::Parts;
use axum::http::{HeaderMap, HeaderName, HeaderValue, Method, StatusCode, Uri};
use axum::response::sse::{Event as SseEvent, KeepAlive, Sse};
use axum::routing::{get, patch, post};
use axum::{Json, Router};
use futures_util::stream::{self, Stream};
use tokio::sync::broadcast;
use tower_http::cors::{AllowOrigin, CorsLayer};

use crate::error::{ApiError, HttpError, error_code};
use crate::jobs::{
    CancelJobResponse, ExplainRequest, ExplainResponse, JobProgressPayload, JobStateResponse,
    JobStreamMessage, JobSubscription, SubmitJobRequest, SubmitJobResponse, explain_policy,
};
use crate::store::{
    FindingRecord, FindingsFilter, FindingsQuery, FindingsResponse, PatchFindingRequest,
};
use crate::{AnalyzerService, HealthResponse, PresetsResponse};

const POLICY_REQUEST_BODY_LIMIT: usize = 4 * 1024 * 1024;
const PATCH_BODY_LIMIT: usize = 64 * 1024;

/// Validates optional `Authorization: Bearer <token>` credentials on protected endpoints.
struct BearerAuth;

impl FromRequestParts<Arc<AnalyzerService>> for BearerAuth {
    type Rejection = HttpError;

    async fn from_request_parts(
        parts: &mut Parts,
        state: &Arc<AnalyzerService>,
    ) -> Result<Self, Self::Rejection> {
        let Some(expected) = state.api_token() else {
            return Ok(Self);
        };
        let Some(provided) = extract_bearer_token(&parts.headers) else {
            return Err(HttpError(ApiError::new(
                error_code::UNAUTHORIZED,
                "missing or malformed Authorization Bearer token",
            )));
        };
        if constant_time_eq(provided.as_bytes(), expected.as_bytes()) {
            Ok(Self)
        } else {
            Err(HttpError(ApiError::new(
                error_code::UNAUTHORIZED,
                "invalid Authorization Bearer token",
            )))
        }
    }
}

/// Builds the Axum [`Router`] exposing all `/v1/analyzer/*` HTTP and SSE endpoints.
pub fn build_router(service: Arc<AnalyzerService>) -> Router {
    let cors = build_cors_layer(service.cors_allow_origins());

    let router = Router::new()
        .route("/v1/analyzer/health", get(health_handler))
        .route("/v1/analyzer/presets", get(presets_handler))
        .route(
            "/v1/analyzer/jobs",
            post(submit_job_handler).layer(DefaultBodyLimit::max(POLICY_REQUEST_BODY_LIMIT)),
        )
        .route(
            "/v1/analyzer/jobs/{job_id}",
            get(get_job_handler).delete(cancel_job_handler),
        )
        .route("/v1/analyzer/jobs/{job_id}/stream", get(stream_job_handler))
        .route(
            "/v1/analyzer/explain",
            post(explain_handler).layer(DefaultBodyLimit::max(POLICY_REQUEST_BODY_LIMIT)),
        )
        .route("/v1/analyzer/findings", get(list_findings_handler))
        .route(
            "/v1/analyzer/findings/{finding_hash}",
            patch(patch_finding_handler).layer(DefaultBodyLimit::max(PATCH_BODY_LIMIT)),
        )
        .fallback(not_found_handler)
        .method_not_allowed_fallback(method_not_allowed_handler)
        .with_state(service);

    if let Some(cors_layer) = cors {
        router.layer(cors_layer)
    } else {
        router
    }
}

fn build_cors_layer(origins: &[String]) -> Option<CorsLayer> {
    let cleaned: Vec<&str> = origins
        .iter()
        .map(String::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect();
    if cleaned.is_empty() {
        return None;
    }
    let allow_origin = if cleaned.contains(&"*") {
        AllowOrigin::any()
    } else {
        let parsed: Vec<HeaderValue> = cleaned
            .into_iter()
            .filter_map(|origin| HeaderValue::from_str(origin).ok())
            .collect();
        if parsed.is_empty() {
            return None;
        }
        AllowOrigin::list(parsed)
    };
    Some(
        CorsLayer::new()
            .allow_origin(allow_origin)
            .allow_methods([
                Method::GET,
                Method::POST,
                Method::PATCH,
                Method::DELETE,
                Method::OPTIONS,
            ])
            .allow_headers([
                AUTHORIZATION,
                CONTENT_TYPE,
                ACCEPT,
                HeaderName::from_static("last-event-id"),
            ]),
    )
}

fn is_valid_token_secret(token: &str) -> bool {
    !token.is_empty() && token.bytes().all(|b| (0x21..=0x7e).contains(&b))
}

fn extract_bearer_token(headers: &HeaderMap) -> Option<&str> {
    let mut values = headers.get_all(AUTHORIZATION).iter();
    let raw = values.next()?.to_str().ok()?;
    if values.next().is_some() {
        return None;
    }
    let (scheme, token) = raw.split_once(' ')?;
    if !scheme.eq_ignore_ascii_case("bearer") || !is_valid_token_secret(token) {
        return None;
    }
    Some(token)
}

fn constant_time_eq(a: &[u8], b: &[u8]) -> bool {
    let mut diff = a.len() ^ b.len();
    let max_len = a.len().max(b.len());
    for i in 0..max_len {
        let ba = usize::from(a.get(i).copied().unwrap_or(0));
        let bb = usize::from(b.get(i).copied().unwrap_or(0));
        diff |= ba ^ bb;
    }
    std::hint::black_box(diff) == 0
}

fn map_json_rejection(err: JsonRejection, label: &str) -> HttpError {
    HttpError(ApiError::new(
        error_code::INVALID_REQUEST,
        format!("invalid {label} JSON: {err}"),
    ))
}

fn extract_path_param(
    path: Result<Path<String>, PathRejection>,
    label: &str,
) -> Result<String, HttpError> {
    path.map(|Path(val)| val).map_err(|err| {
        HttpError(ApiError::new(
            error_code::INVALID_REQUEST,
            format!("invalid {label} path parameter: {err}"),
        ))
    })
}

async fn not_found_handler(method: Method, uri: Uri) -> HttpError {
    HttpError(ApiError::new(
        error_code::NOT_FOUND,
        format!("route `{method} {}` not found", uri.path()),
    ))
}

async fn method_not_allowed_handler(method: Method, uri: Uri) -> HttpError {
    HttpError(ApiError::new(
        error_code::METHOD_NOT_ALLOWED,
        format!("HTTP method `{method}` is not allowed for `{}`", uri.path()),
    ))
}

async fn health_handler(State(service): State<Arc<AnalyzerService>>) -> Json<HealthResponse> {
    Json(service.health())
}

async fn presets_handler(
    _auth: BearerAuth,
    State(service): State<Arc<AnalyzerService>>,
) -> Json<PresetsResponse> {
    Json(service.presets())
}

async fn submit_job_handler(
    _auth: BearerAuth,
    State(service): State<Arc<AnalyzerService>>,
    payload: Result<Json<SubmitJobRequest>, JsonRejection>,
) -> Result<(StatusCode, Json<SubmitJobResponse>), HttpError> {
    let Json(req) = payload.map_err(|err| map_json_rejection(err, "job submission"))?;
    let resp = service.jobs().submit_job(req).await.map_err(HttpError)?;
    Ok((StatusCode::ACCEPTED, Json(resp)))
}

async fn get_job_handler(
    _auth: BearerAuth,
    State(service): State<Arc<AnalyzerService>>,
    path: Result<Path<String>, PathRejection>,
) -> Result<Json<JobStateResponse>, HttpError> {
    let job_id = extract_path_param(path, "job_id")?;
    let snapshot = service.jobs().get_job(&job_id).ok_or_else(|| {
        HttpError(ApiError::new(
            error_code::NOT_FOUND,
            format!("job `{job_id}` not found"),
        ))
    })?;
    Ok(Json(snapshot))
}

enum JobSseState {
    EmitTerminal(Box<JobStateResponse>),
    Live {
        job_id: String,
        initial_progress: Option<JobProgressPayload>,
        rx: broadcast::Receiver<JobStreamMessage>,
        service: Arc<AnalyzerService>,
    },
    Finished,
}

async fn stream_job_handler(
    _auth: BearerAuth,
    State(service): State<Arc<AnalyzerService>>,
    path: Result<Path<String>, PathRejection>,
) -> Result<Sse<impl Stream<Item = Result<SseEvent, Infallible>>>, HttpError> {
    let job_id = extract_path_param(path, "job_id")?;
    let subscription = service.jobs().subscribe_job(&job_id).ok_or_else(|| {
        HttpError(ApiError::new(
            error_code::NOT_FOUND,
            format!("job `{job_id}` not found"),
        ))
    })?;

    let initial_state = match subscription {
        JobSubscription::AlreadyTerminal(snapshot) => JobSseState::EmitTerminal(snapshot),
        JobSubscription::Live { initial, rx } => JobSseState::Live {
            job_id,
            initial_progress: Some(initial),
            rx,
            service,
        },
    };

    let stream = stream::unfold(initial_state, |state| async move {
        match state {
            JobSseState::Finished => None,
            JobSseState::EmitTerminal(snapshot) => {
                let ev = SseEvent::default()
                    .event("done")
                    .json_data(&*snapshot)
                    .ok()?;
                Some((Ok::<SseEvent, Infallible>(ev), JobSseState::Finished))
            }
            JobSseState::Live {
                job_id,
                mut initial_progress,
                mut rx,
                service,
            } => {
                if let Some(progress) = initial_progress.take()
                    && let Ok(ev) = SseEvent::default().event("progress").json_data(&progress)
                {
                    return Some((
                        Ok::<SseEvent, Infallible>(ev),
                        JobSseState::Live {
                            job_id,
                            initial_progress: None,
                            rx,
                            service,
                        },
                    ));
                }
                loop {
                    match rx.recv().await {
                        Ok(JobStreamMessage::Progress(progress)) => {
                            if let Ok(ev) =
                                SseEvent::default().event("progress").json_data(&progress)
                            {
                                return Some((
                                    Ok::<SseEvent, Infallible>(ev),
                                    JobSseState::Live {
                                        job_id,
                                        initial_progress: None,
                                        rx,
                                        service,
                                    },
                                ));
                            }
                        }
                        Ok(JobStreamMessage::Done(snapshot)) => {
                            let ev = SseEvent::default()
                                .event("done")
                                .json_data(&*snapshot)
                                .ok()?;
                            return Some((Ok::<SseEvent, Infallible>(ev), JobSseState::Finished));
                        }
                        Err(broadcast::error::RecvError::Lagged(_)) => {
                            let snap = service.jobs().get_job(&job_id)?;
                            if snap.status.is_terminal() {
                                let ev = SseEvent::default().event("done").json_data(&snap).ok()?;
                                return Some((
                                    Ok::<SseEvent, Infallible>(ev),
                                    JobSseState::Finished,
                                ));
                            }
                            let progress = JobProgressPayload {
                                job_id: snap.job_id,
                                kind: snap.kind,
                                status: snap.status,
                                progress: snap.progress,
                                elapsed_ms: snap.elapsed_ms,
                            };
                            if let Ok(ev) =
                                SseEvent::default().event("progress").json_data(&progress)
                            {
                                return Some((
                                    Ok::<SseEvent, Infallible>(ev),
                                    JobSseState::Live {
                                        job_id,
                                        initial_progress: None,
                                        rx,
                                        service,
                                    },
                                ));
                            }
                        }
                        Err(broadcast::error::RecvError::Closed) => {
                            let snap = service.jobs().get_job(&job_id)?;
                            let ev = SseEvent::default().event("done").json_data(&snap).ok()?;
                            return Some((Ok::<SseEvent, Infallible>(ev), JobSseState::Finished));
                        }
                    }
                }
            }
        }
    });

    Ok(Sse::new(stream).keep_alive(
        KeepAlive::new()
            .interval(Duration::from_secs(15))
            .text("keep-alive"),
    ))
}

async fn cancel_job_handler(
    _auth: BearerAuth,
    State(service): State<Arc<AnalyzerService>>,
    path: Result<Path<String>, PathRejection>,
) -> Result<Json<CancelJobResponse>, HttpError> {
    let job_id = extract_path_param(path, "job_id")?;
    let resp = service
        .jobs()
        .cancel_job(&job_id)
        .await
        .map_err(HttpError)?;
    Ok(Json(resp))
}

async fn explain_handler(
    _auth: BearerAuth,
    State(service): State<Arc<AnalyzerService>>,
    payload: Result<Json<ExplainRequest>, JsonRejection>,
) -> Result<Json<ExplainResponse>, HttpError> {
    let Json(mut req) = payload.map_err(|err| map_json_rejection(err, "explain request"))?;
    if req.schema.is_none() || req.event_schema.is_none() {
        let (resolved_action, resolved_event) = service
            .jobs()
            .resolve_explain_schemas(req.schema.take(), req.event_schema.take())
            .await;
        req.schema = Some(resolved_action);
        req.event_schema = Some(resolved_event);
    }
    let resp = tokio::task::spawn_blocking(move || explain_policy(&req))
        .await
        .map_err(|err| {
            HttpError(ApiError::new(
                error_code::INTERNAL_ERROR,
                format!("explain task failed: {err}"),
            ))
        })?
        .map_err(HttpError)?;
    Ok(Json(resp))
}

async fn list_findings_handler(
    _auth: BearerAuth,
    State(service): State<Arc<AnalyzerService>>,
    query: Result<Query<FindingsQuery>, QueryRejection>,
) -> Result<Json<FindingsResponse>, HttpError> {
    let Query(raw_query) = query.map_err(|err| {
        HttpError(ApiError::new(
            error_code::INVALID_REQUEST,
            format!("invalid findings query parameters: {err}"),
        ))
    })?;
    let filter = FindingsFilter::from_query(raw_query)
        .map_err(|err| HttpError(ApiError::new(error_code::INVALID_REQUEST, err)))?;
    let store = service.store().clone();
    let resp = tokio::task::spawn_blocking(move || store.list_findings(&filter))
        .await
        .map_err(|err| {
            HttpError(ApiError::new(
                error_code::INTERNAL_ERROR,
                format!("findings query task failed: {err}"),
            ))
        })?
        .map_err(|err| HttpError(ApiError::new(error_code::STORAGE_ERROR, err)))?;
    Ok(Json(resp))
}

async fn patch_finding_handler(
    _auth: BearerAuth,
    State(service): State<Arc<AnalyzerService>>,
    path: Result<Path<String>, PathRejection>,
    payload: Result<Json<PatchFindingRequest>, JsonRejection>,
) -> Result<Json<FindingRecord>, HttpError> {
    let finding_hash = extract_path_param(path, "finding_hash")?;
    let Json(patch_req) = payload.map_err(|err| map_json_rejection(err, "finding patch"))?;
    let store = service.store().clone();
    let lookup_hash = finding_hash.clone();
    let updated = tokio::task::spawn_blocking(move || store.patch_finding(&lookup_hash, patch_req))
        .await
        .map_err(|err| {
            HttpError(ApiError::new(
                error_code::INTERNAL_ERROR,
                format!("finding patch task failed: {err}"),
            ))
        })?
        .map_err(|err| HttpError(ApiError::new(error_code::STORAGE_ERROR, err)))?;
    let record = updated.ok_or_else(|| {
        HttpError(ApiError::new(
            error_code::NOT_FOUND,
            format!("finding `{finding_hash}` not found"),
        ))
    })?;
    Ok(Json(record))
}
