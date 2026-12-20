//! Unified JSON error envelope and HTTP status mappings for `grimsel-analyzer-service`.

use std::fmt;

use axum::Json;
use axum::http::StatusCode;
use axum::response::{IntoResponse, Response};
use grimsel_symcc::Error as SymccError;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};

/// Stable machine-readable error code constants returned in [`ErrorBody::code`].
pub mod error_code {
    /// Request lacked a valid `Authorization: Bearer` token (HTTP 401).
    pub const UNAUTHORIZED: &str = "UNAUTHORIZED";
    /// Request parameters or JSON body were malformed or invalid (HTTP 400).
    pub const INVALID_REQUEST: &str = "INVALID_REQUEST";
    /// Requested job, finding, or route was not found (HTTP 404).
    pub const NOT_FOUND: &str = "NOT_FOUND";
    /// HTTP method is not permitted for the target route (HTTP 405).
    pub const METHOD_NOT_ALLOWED: &str = "METHOD_NOT_ALLOWED";
    /// Job queue reached `max_queued_jobs` capacity (HTTP 429).
    pub const QUEUE_FULL: &str = "QUEUE_FULL";
    /// Policy or schema parsing, lowering, or compilation failed (HTTP 400).
    pub const POLICY_COMPILE_ERROR: &str = "POLICY_COMPILE_ERROR";
    /// Persistent findings or cache storage operation failed (HTTP 500).
    pub const STORAGE_ERROR: &str = "STORAGE_ERROR";
    /// Unexpected internal server failure (HTTP 500).
    pub const INTERNAL_ERROR: &str = "INTERNAL_ERROR";
    /// Job was cancelled by caller request before completion (HTTP 409).
    pub const JOB_CANCELLED: &str = "JOB_CANCELLED";
    /// Local `cvc5` SMT solver binary was unavailable or failed to spawn (HTTP 503).
    pub const SOLVER_UNAVAILABLE: &str = "SOLVER_UNAVAILABLE";
    /// Cancellation cleanup did not complete before the bounded wait timeout (HTTP 504).
    pub const CLEANUP_TIMEOUT: &str = "CLEANUP_TIMEOUT";
}

fn empty_details() -> Value {
    Value::Object(Map::new())
}

/// Structured error payload nested under [`ApiError::error`].
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ErrorBody {
    /// Stable machine-readable error code (see [`error_code`]).
    pub code: String,
    /// Human-readable error summary.
    pub message: String,
    /// Optional structured diagnostic details (defaults to `{}`).
    #[serde(default = "empty_details")]
    pub details: Value,
}

/// Unified JSON error envelope matching `dbox-proto` and the Grimsel API contract.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ApiError {
    /// Inner structured error details.
    pub error: ErrorBody,
}

impl ApiError {
    /// Constructs an [`ApiError`] with an empty JSON object `{}` in `details`.
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::with_details(code, message, empty_details())
    }

    /// Constructs an [`ApiError`] with explicit structured `details`.
    pub fn with_details(
        code: impl Into<String>,
        message: impl Into<String>,
        details: Value,
    ) -> Self {
        Self {
            error: ErrorBody {
                code: code.into(),
                message: message.into(),
                details,
            },
        }
    }

    /// Maps [`ErrorBody::code`] to the corresponding HTTP [`StatusCode`].
    pub fn status_code(&self) -> StatusCode {
        match self.error.code.as_str() {
            error_code::UNAUTHORIZED => StatusCode::UNAUTHORIZED,
            error_code::INVALID_REQUEST | error_code::POLICY_COMPILE_ERROR => {
                StatusCode::BAD_REQUEST
            }
            error_code::NOT_FOUND => StatusCode::NOT_FOUND,
            error_code::METHOD_NOT_ALLOWED => StatusCode::METHOD_NOT_ALLOWED,
            error_code::JOB_CANCELLED => StatusCode::CONFLICT,
            error_code::QUEUE_FULL => StatusCode::TOO_MANY_REQUESTS,
            error_code::SOLVER_UNAVAILABLE => StatusCode::SERVICE_UNAVAILABLE,
            error_code::CLEANUP_TIMEOUT => StatusCode::GATEWAY_TIMEOUT,
            error_code::STORAGE_ERROR => StatusCode::INTERNAL_SERVER_ERROR,
            _ => StatusCode::INTERNAL_SERVER_ERROR,
        }
    }
}

impl fmt::Display for ApiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.error.code, self.error.message)
    }
}

impl std::error::Error for ApiError {}

/// Axum HTTP error wrapper rendering [`ApiError`] as a JSON response with mapped status code.
#[derive(Debug, Clone)]
pub struct HttpError(pub ApiError);

impl From<ApiError> for HttpError {
    fn from(value: ApiError) -> Self {
        Self(value)
    }
}

impl IntoResponse for HttpError {
    fn into_response(self) -> Response {
        let status = self.0.status_code();
        (status, Json(self.0)).into_response()
    }
}

/// Converts a [`grimsel_symcc::Error`] into a structured [`ApiError`].
pub fn map_symcc_error(err: &SymccError) -> ApiError {
    match err {
        SymccError::SolverNotFound(detail) => ApiError::new(
            error_code::SOLVER_UNAVAILABLE,
            format!("cvc5 solver unavailable: {detail}"),
        ),
        SymccError::DogwoodFrontend(detail) => ApiError::new(
            error_code::POLICY_COMPILE_ERROR,
            format!("policy parse/lowering error: {detail}"),
        ),
        SymccError::DogwoodValidation { errors } => ApiError::with_details(
            error_code::POLICY_COMPILE_ERROR,
            format!("policy validation failed ({} error(s))", errors.len()),
            serde_json::json!({ "errors": errors }),
        ),
        SymccError::InvalidTemporalWindow { leaf_id, detail } => ApiError::with_details(
            error_code::POLICY_COMPILE_ERROR,
            format!("invalid temporal window in leaf `{leaf_id}`: {detail}"),
            serde_json::json!({ "leaf_id": leaf_id }),
        ),
        SymccError::InvalidArgs(detail) | SymccError::ConfigParse(detail) => {
            ApiError::new(error_code::INVALID_REQUEST, detail.clone())
        }
        SymccError::EmptyRequestEnvs => ApiError::new(
            error_code::INVALID_REQUEST,
            "action schema declares no applicable request environments",
        ),
        other => ApiError::new(error_code::INTERNAL_ERROR, other.to_string()),
    }
}
