//! Optional HTTP client for fetching Security Model Bundles, schemas, and active policies from Grimsel.

use std::collections::BTreeMap;
use std::time::Duration;

use grimsel_analyzer::perimeter::RegistryConsistencyConfig;
pub use grimsel_analyzer::perimeter::{
    BundleDocumentSpan, BundlePolicyBindings, BundlePolicyDocument, BundleRuntimeControls,
    canonical_bundle_inputs_digest,
};
use grimsel_analyzer::presets::{
    BundleSchemaCompatibility, check_bundle_schema_compatibility, grimsel_schema_snapshot,
};
use serde::{Deserialize, Serialize};

const GRIMSEL_CONNECT_TIMEOUT: Duration = Duration::from_secs(2);
const GRIMSEL_REQUEST_TIMEOUT: Duration = Duration::from_secs(5);

/// Schema pair fetched from Grimsel `GET /v1/schema` (legacy fallback endpoint).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GrimselSchemaPayload {
    /// Active Cedar action schema (`.cedarschema`).
    #[serde(alias = "schema_cedar")]
    pub action_schema: String,
    /// Active Dogwood event schema (`.dwschema`).
    #[serde(alias = "events_dwschema")]
    pub event_schema: String,
}

/// Unified Security Model Bundle returned by Grimsel `GET /v1/verification/bundle`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GrimselVerificationBundle {
    /// Monotonic publication generation of the bundle.
    #[serde(default)]
    pub generation: u64,
    /// Deterministic digest covering Registry, Policies, and Schema.
    pub model_hash: String,
    /// Optional World Registry snapshot digest.
    #[serde(default)]
    pub registry_hash: Option<String>,
    /// Optional assembled policy digest.
    #[serde(default)]
    pub policy_hash: Option<String>,
    /// Optional schema digest.
    #[serde(default)]
    pub schema_hash: Option<String>,
    /// Optional Security Model Bundle schema version tag (e.g. `"2.1.0"`).
    #[serde(default)]
    pub schema_version: Option<String>,
    /// Server-assembled Dogwood policy source text.
    #[serde(alias = "source")]
    pub assembled_source: String,
    /// Optional policy document metadata list (preserving `bindings` for PolicyBindings consistency).
    #[serde(default)]
    pub documents: Vec<BundlePolicyDocument>,
    /// Optional per-document line span mappings in `assembled_source`.
    #[serde(default)]
    pub document_spans: Vec<BundleDocumentSpan>,
    /// Active Cedar action schema (`.cedarschema`).
    #[serde(alias = "action_schema")]
    pub schema_cedar: String,
    /// Optional Dogwood event schema (`.dwschema`).
    #[serde(default, alias = "events_dwschema")]
    pub event_schema: Option<String>,
    /// Optional World Registry snapshot for policy-registry consistency checks.
    #[serde(default)]
    pub registry: Option<RegistryConsistencyConfig>,
    /// Pre-expanded role inheritance map emitted by Grimsel (`role -> transitive effective roles`).
    #[serde(default)]
    pub effective_roles: BTreeMap<String, Vec<String>>,
    /// Effective enabled resource records emitted by Grimsel.
    #[serde(default)]
    pub effective_resources: Vec<serde_json::Value>,
    /// Effective typed runtime control parameters emitted by Grimsel.
    #[serde(default)]
    pub runtime_controls: Option<BundleRuntimeControls>,
}

impl GrimselVerificationBundle {
    /// Returns the bundle's `RegistryConsistencyConfig` enriched with `effective_roles` when present.
    pub fn effective_registry(&self) -> Option<RegistryConsistencyConfig> {
        let mut reg = self.registry.clone();
        if !self.effective_roles.is_empty() {
            let target = reg.get_or_insert_with(RegistryConsistencyConfig::default);
            if target.effective_roles.is_empty() {
                target.effective_roles = self.effective_roles.clone();
            }
        }
        reg
    }

    /// Evaluates bundle `schema_version` compatibility using the unified analyzer compatibility
    /// check ([`check_bundle_schema_compatibility`]).
    pub fn schema_compatibility(&self) -> BundleSchemaCompatibility {
        check_bundle_schema_compatibility(self.schema_version.as_deref())
    }

    /// Validates typed [`BundleRuntimeControls`] when present on this bundle.
    pub fn validate_runtime_controls(&self) -> Result<(), String> {
        if let Some(controls) = self.runtime_controls.as_ref() {
            controls.validate()?;
        }
        Ok(())
    }

    /// Computes a deterministic 64-char SHA-256 hex digest over ALL canonical bundle inputs
    /// (`schema_version`, `assembled_source`, canonical schemas, complete `registry`,
    /// `effective_roles`, `runtime_controls`, `documents`, and `document_spans`).
    pub fn canonical_inputs_digest(&self) -> String {
        let (_, snap_event) = grimsel_schema_snapshot();
        let event_schema = self.event_schema.as_deref().unwrap_or(snap_event);
        canonical_bundle_inputs_digest(
            self.schema_version.as_deref(),
            &self.assembled_source,
            &self.schema_cedar,
            event_schema,
            self.registry.as_ref(),
            &self.effective_roles,
            self.runtime_controls.as_ref(),
            &self.documents,
            &self.document_spans,
        )
    }
}

/// Subset of Grimsel `GET /v1/policies` response used for legacy fallback.
#[derive(Debug, Clone, Deserialize)]
struct GrimselPoliciesPayload {
    source: String,
}

/// Client for querying a Grimsel control plane server.
#[derive(Debug, Clone)]
pub struct GrimselClient {
    base_url: String,
    admin_key: Option<String>,
    http: reqwest::Client,
}

impl GrimselClient {
    /// Constructs a [`GrimselClient`] pointing at `base_url` with an optional Bearer Admin Key.
    pub fn new(base_url: String, admin_key: Option<String>) -> Result<Self, String> {
        let trimmed = base_url.trim().trim_end_matches('/').to_string();
        if trimmed.is_empty() {
            return Err("grimsel_url must not be empty".to_string());
        }
        let http = reqwest::Client::builder()
            .connect_timeout(GRIMSEL_CONNECT_TIMEOUT)
            .timeout(GRIMSEL_REQUEST_TIMEOUT)
            .build()
            .map_err(|err| format!("failed to initialize HTTP client for grimsel_url: {err}"))?;
        Ok(Self {
            base_url: trimmed,
            admin_key,
            http,
        })
    }

    /// Returns the normalized base URL configured for this client.
    pub fn base_url(&self) -> &str {
        &self.base_url
    }

    /// Fetches the atomic Security Model Bundle from `GET {base_url}/v1/verification/bundle`.
    pub async fn fetch_verification_bundle(&self) -> Result<GrimselVerificationBundle, String> {
        let url = format!("{}/v1/verification/bundle", self.base_url);
        let mut req = self.http.get(&url);
        if let Some(key) = &self.admin_key {
            req = req.bearer_auth(key);
        }
        let resp = req
            .send()
            .await
            .map_err(|err| format!("GET {url} failed: {err}"))?;
        let status = resp.status();
        if !status.is_success() {
            let body = resp.text().await.unwrap_or_default();
            return Err(format!("GET {url} returned HTTP {status}: {body}"));
        }
        resp.json::<GrimselVerificationBundle>()
            .await
            .map_err(|err| format!("failed to decode verification bundle from {url}: {err}"))
    }

    /// Fetches `{ action_schema, event_schema }` from `GET {base_url}/v1/schema`.
    pub async fn fetch_schema(&self) -> Result<GrimselSchemaPayload, String> {
        let url = format!("{}/v1/schema", self.base_url);
        let mut req = self.http.get(&url);
        if let Some(key) = &self.admin_key {
            req = req.bearer_auth(key);
        }
        let resp = req
            .send()
            .await
            .map_err(|err| format!("GET {url} failed: {err}"))?;
        let status = resp.status();
        if !status.is_success() {
            let body = resp.text().await.unwrap_or_default();
            return Err(format!("GET {url} returned HTTP {status}: {body}"));
        }
        resp.json::<GrimselSchemaPayload>()
            .await
            .map_err(|err| format!("failed to decode schema response from {url}: {err}"))
    }

    /// Fetches the active policy source from `GET {base_url}/v1/policies`.
    pub async fn fetch_active_policy(&self) -> Result<String, String> {
        let url = format!("{}/v1/policies", self.base_url);
        let mut req = self.http.get(&url);
        if let Some(key) = &self.admin_key {
            req = req.bearer_auth(key);
        }
        let resp = req
            .send()
            .await
            .map_err(|err| format!("GET {url} failed: {err}"))?;
        let status = resp.status();
        if !status.is_success() {
            let body = resp.text().await.unwrap_or_default();
            return Err(format!("GET {url} returned HTTP {status}: {body}"));
        }
        let payload = resp
            .json::<GrimselPoliciesPayload>()
            .await
            .map_err(|err| format!("failed to decode policy response from {url}: {err}"))?;
        Ok(payload.source)
    }
}

#[cfg(test)]
mod tests {
    use super::{BundleDocumentSpan, GrimselVerificationBundle};
    use serde_json::json;

    #[test]
    fn deserializes_verbatim_dbox_server_document_span() {
        let raw = json!({
            "id": "00-global-guardrails",
            "name": "Global Guardrails",
            "start_line": 2,
            "end_line": 175
        });

        let span: BundleDocumentSpan =
            serde_json::from_value(raw).expect("verbatim DocumentSpan should deserialize");
        assert_eq!(
            span,
            BundleDocumentSpan {
                id: "00-global-guardrails".to_string(),
                name: "Global Guardrails".to_string(),
                start_line: 2,
                end_line: 175,
            }
        );

        let bundle_json = json!({
            "generation": 1,
            "model_hash": "sha256:bundle_test",
            "assembled_source": "permit(principal, action, resource);",
            "documents": [{ "id": "00-global-guardrails" }],
            "document_spans": [{
                "id": "00-global-guardrails",
                "name": "Global Guardrails",
                "start_line": 2,
                "end_line": 175
            }],
            "schema_cedar": "namespace Box { entity Agent; action \"fs:read\" appliesTo { principal: [Agent], resource: [Agent] }; }"
        });
        let bundle: GrimselVerificationBundle = serde_json::from_value(bundle_json)
            .expect("verification bundle with verbatim document_spans should deserialize");
        assert_eq!(bundle.document_spans.len(), 1);
        assert_eq!(bundle.document_spans[0], span);
    }

    #[test]
    fn deserializes_document_span_aliases() {
        let raw_doc_id = json!({
            "doc_id": "10-workspace",
            "layer": "Workspace Rules",
            "start_line": 176,
            "end_line": 210
        });
        let span_a: BundleDocumentSpan =
            serde_json::from_value(raw_doc_id).expect("doc_id/layer aliases should deserialize");
        assert_eq!(span_a.id, "10-workspace");
        assert_eq!(span_a.name, "Workspace Rules");
        assert_eq!(span_a.start_line, 176);
        assert_eq!(span_a.end_line, 210);

        let raw_document_id = json!({
            "document_id": "20-team",
            "start_line": 211,
            "end_line": 250
        });
        let span_b: BundleDocumentSpan = serde_json::from_value(raw_document_id)
            .expect("document_id alias without name should deserialize");
        assert_eq!(span_b.id, "20-team");
        assert_eq!(span_b.name, "");
        assert_eq!(span_b.start_line, 211);
        assert_eq!(span_b.end_line, 250);
    }
}
