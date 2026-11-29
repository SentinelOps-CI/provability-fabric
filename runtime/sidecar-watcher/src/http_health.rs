// SPDX-License-Identifier: Apache-2.0
// Minimal HTTP health endpoint for the runtime-sidecar.

use anyhow::Result;
use axum::extract::{DefaultBodyLimit, State};
use axum::http::{header, HeaderMap, StatusCode};
use axum::{routing::{get, post}, Json, Router};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{net::SocketAddr, sync::Arc};
use time::{format_description::well_known::Rfc3339, OffsetDateTime};

#[derive(Serialize)]
struct Health {
    service: &'static str,
    status: &'static str,
    version: &'static str,
    timestamp: String,
}

fn health_at(now: OffsetDateTime) -> Result<Health, time::error::Format> {
    Ok(Health {
        service: "runtime-sidecar",
        status: "healthy",
        version: env!("CARGO_PKG_VERSION"),
        timestamp: now.format(&Rfc3339)?,
    })
}

async fn health_handler() -> Result<Json<Health>, StatusCode> {
    health_at(OffsetDateTime::now_utc()).map(Json).map_err(|error| {
        tracing::error!(%error, "Could not format health timestamp");
        StatusCode::INTERNAL_SERVER_ERROR
    })
}

async fn ping_handler() -> (StatusCode, &'static str) {
    (StatusCode::OK, "ok")
}

// Deliberately narrow, explicit authorization for the production MCP read
// surface. This is not a proof verifier or a substitute for permitD. The
// authenticated ledger is trusted to supply the verified subject/tenant and
// to enforce the exact operation and database isolation. Default is denial.
const MCP_CONTRACT: &str = "pf-mcp-read-v1";

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum ReadOperation {
    Discover,
    ListTools,
    ListResources,
    QueryCapsules,
    ReadCapsules,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ReadGrant {
    issuer: String,
    tenant_id: String,
    subject: String,
    operation: ReadOperation,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ReadRequest {
    contract: String,
    nonce: String,
    issuer: String,
    tenant_id: String,
    subject: String,
    operation: ReadOperation,
}

#[derive(Serialize)]
struct ReadDecision {
    contract: &'static str,
    nonce: String,
    allowed: bool,
}

#[derive(Default)]
struct ReadPolicy {
    token_hash: Option<[u8; 32]>,
    grants: Vec<ReadGrant>,
}

fn valid_identity(s: &str) -> bool {
    !s.is_empty() && s.len() <= 512 && !s.chars().any(char::is_control)
}

impl ReadPolicy {
    fn parse(token: &str, grants: &str) -> Option<Self> {
        if token.len() != 64 || !token.bytes().all(|b| b.is_ascii_hexdigit())
            || grants.len() > 1_048_576
        {
            return None;
        }
        let grants: Vec<ReadGrant> = serde_json::from_str(grants).ok()?;
        if grants.len() > 10_000 || grants.iter().any(|g| {
            !valid_identity(&g.issuer) || !valid_identity(&g.tenant_id) || !valid_identity(&g.subject)
        }) {
            return None;
        }
        Some(Self { token_hash: Some(Sha256::digest(token.as_bytes()).into()), grants })
    }

    fn from_env() -> Self {
        match (std::env::var("PF_MCP_POLICY_TOKEN"), std::env::var("PF_MCP_READ_GRANTS")) {
            (Ok(token), Ok(grants)) => match Self::parse(&token, &grants) {
                Some(policy) => policy,
                None => {
                    tracing::error!("Invalid MCP read policy configuration; all requests denied");
                    Self::default()
                }
            },
            _ => Self::default(),
        }
    }

    fn authenticated(&self, headers: &HeaderMap) -> bool {
        let Some(expected) = self.token_hash else { return false };
        let mut values = headers.get_all(header::AUTHORIZATION).iter();
        let Some(token) = values.next().and_then(|v| v.to_str().ok())
            .and_then(|v| v.strip_prefix("Bearer ")) else { return false };
        if values.next().is_some() || token.len() != 64 { return false; }
        let actual: [u8; 32] = Sha256::digest(token.as_bytes()).into();
        expected.iter().zip(actual).fold(0u8, |acc, (a, b)| acc | (*a ^ b)) == 0
    }

    fn permits(&self, request: &ReadRequest) -> bool {
        request.contract == MCP_CONTRACT
            && request.nonce.len() == 36
            && uuid::Uuid::parse_str(&request.nonce).is_ok()
            && valid_identity(&request.issuer)
            && valid_identity(&request.tenant_id)
            && valid_identity(&request.subject)
            && self.grants.iter().any(|g| g.issuer == request.issuer
                && g.tenant_id == request.tenant_id && g.subject == request.subject
                && g.operation == request.operation)
    }
}

async fn check_constraints(
    State(policy): State<Arc<ReadPolicy>>,
    headers: HeaderMap,
    Json(request): Json<ReadRequest>,
) -> (StatusCode, Json<ReadDecision>) {
    let authenticated = policy.authenticated(&headers);
    let allowed = authenticated && policy.permits(&request);
    let status = if authenticated { StatusCode::OK } else { StatusCode::UNAUTHORIZED };
    (status, Json(ReadDecision { contract: MCP_CONTRACT, nonce: request.nonce, allowed }))
}

fn router(policy: ReadPolicy) -> Router {
    Router::new()
        .route("/api/v1/health", get(health_handler))
        .route("/health", get(ping_handler))
        .route("/check-constraints", post(check_constraints))
        .layer(DefaultBodyLimit::max(8192))
        .with_state(Arc::new(policy))
}

pub async fn serve_http(addr: SocketAddr) -> Result<()> {
    let app = router(ReadPolicy::from_env());

    let listener = tokio::net::TcpListener::bind(addr).await?;
    axum::serve(listener, app).await?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    // Actual TCP listener and HTTP serialization, using the same router as
    // serve_http. The fixture secret and explicit grants are test-only.
    #[tokio::test]
    async fn mcp_read_policy_wire_contract() {
        let token = "ab".repeat(32);
        let grants = json!([{"issuer":"https://fixture.invalid/","tenantId":"a",
            "subject":"alice","operation":"query_capsules"}]).to_string();
        let policy = ReadPolicy::parse(&token, &grants).expect("fixture policy");
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move { axum::serve(listener, router(policy)).await.unwrap() });
        let http = reqwest::Client::new();
        let url = format!("http://{addr}/check-constraints");
        let base = json!({"contract": MCP_CONTRACT, "nonce": uuid::Uuid::new_v4().to_string(),
            "issuer":"https://fixture.invalid/","tenantId":"a","subject":"alice","operation":"query_capsules"});
        for (label, field, value, allowed) in [
            ("positive", "tenantId", "a", true),
            ("foreign tenant", "tenantId", "b", false),
            ("foreign subject", "subject", "bob", false),
            ("foreign issuer", "issuer", "https://other.invalid/", false),
            ("other operation", "operation", "read_capsules", false),
            ("wrong contract", "contract", "v0", false),
            ("invalid nonce", "nonce", "wrong", false),
        ] {
            let mut body = base.clone();
            body[field] = json!(value);
            let response = http.post(&url).bearer_auth(&token).json(&body).send().await.unwrap();
            assert_eq!(response.status().as_u16(), 200, "{label}");
            let decision: Value = response.json().await.unwrap();
            assert_eq!(decision["contract"], MCP_CONTRACT, "{label}");
            assert_eq!(decision["nonce"], body["nonce"], "{label}");
            assert_eq!(decision["allowed"], allowed, "{label}");
        }
        for bad_token in [None, Some("cd".repeat(32))] {
            let mut request = http.post(&url).json(&base);
            if let Some(bad) = bad_token { request = request.bearer_auth(bad); }
            let response = request.send().await.unwrap();
            assert_eq!(response.status().as_u16(), 401);
            assert_eq!(response.json::<Value>().await.unwrap()["allowed"], false);
        }
        let mut invalid = base.clone();
        invalid["operation"] = json!("verify_behavior_guarantee");
        assert_eq!(http.post(&url).bearer_auth(&token).json(&invalid).send().await.unwrap().status().as_u16(), 422);
        invalid = base.clone();
        invalid["tenantOverride"] = json!("b");
        assert_eq!(http.post(&url).bearer_auth(&token).json(&invalid).send().await.unwrap().status().as_u16(), 422);
        assert!(!ReadPolicy::default().permits(&serde_json::from_value(base).unwrap()));
        assert!(ReadPolicy::parse("bad", &grants).is_none());
        assert!(ReadPolicy::parse(&token, "{").is_none());
        server.abort();
    }

    #[test]
    fn health_timestamp_is_rfc3339_utc() {
        let health = health_at(OffsetDateTime::UNIX_EPOCH).expect("valid timestamp");
        assert_eq!(health.service, "runtime-sidecar");
        assert_eq!(health.status, "healthy");
        assert_eq!(health.version, env!("CARGO_PKG_VERSION"));
        assert_eq!(health.timestamp, "1970-01-01T00:00:00Z");
    }

    #[test]
    fn health_timestamp_preserves_subsecond_precision() {
        let instant = OffsetDateTime::from_unix_timestamp_nanos(123_456_789)
            .expect("valid timestamp");
        let health = health_at(instant).expect("valid timestamp");
        assert_eq!(health.timestamp, "1970-01-01T00:00:00.123456789Z");
    }

    #[tokio::test]
    async fn health_handler_reports_current_utc_timestamp() {
        let Json(health) = health_handler().await.expect("healthy response");
        let parsed = OffsetDateTime::parse(&health.timestamp, &Rfc3339)
            .expect("RFC3339 timestamp");
        assert_eq!(health.status, "healthy");
        assert_eq!(parsed.offset().whole_seconds(), 0);
    }
}
