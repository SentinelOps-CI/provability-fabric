// SPDX-License-Identifier: Apache-2.0
//! Fail-closed containment of the historical JWKS authority placeholder.
//! No key generation, Vault write, token verification claim or rotation is
//! implemented here. A real independently provisioned authority is required.
use anyhow::Result;
use axum::{
    body::Bytes,
    extract::{DefaultBodyLimit, FromRequest, Request},
    http::{header, StatusCode},
    response::{IntoResponse, Response},
    Json, Router,
};
use serde::Deserialize;
use serde_json::json;

const MAX_REQUEST_BODY_BYTES: usize = 2 * 1024 * 1024;
const MAX_TOKEN_BYTES: usize = 8192;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TokenRequest { token: String }

fn unavailable() -> Response {
    (StatusCode::SERVICE_UNAVAILABLE,
        [(header::CACHE_CONTROL, "no-store")],
        Json(json!({"status":"unavailable","error":"Qualified JWKS authority unavailable"}))).into_response()
}

async fn handle_request(req: Request) -> Response {
    let method = req.method().clone();
    let path = req.uri().path().to_string();
    match (method.as_str(), path.as_str()) {
        ("GET", "/.well-known/jwks.json") | ("POST", "/rotate-keys") => unavailable(),
        ("POST", "/validate-token") => {
            let body = match Bytes::from_request(req, &()).await {
                Ok(bytes) => bytes,
                Err(rejection) => return rejection.into_response(),
            };
            match serde_json::from_slice::<TokenRequest>(&body) {
                Ok(request) if !request.token.is_empty() && request.token.len() <= MAX_TOKEN_BYTES => unavailable(),
                _ => (StatusCode::BAD_REQUEST,
                    [(header::CACHE_CONTROL,"no-store")],
                    Json(json!({"error":"Invalid or missing token in request body"}))).into_response(),
            }
        }
        _ => (StatusCode::NOT_FOUND, Json(json!({"error":"Not found"}))).into_response(),
    }
}

fn http_router() -> Router {
    Router::new().fallback(handle_request)
        .layer(DefaultBodyLimit::max(MAX_REQUEST_BODY_BYTES))
}

#[tokio::main]
async fn main() -> Result<()> {
    tracing_subscriber::fmt::init();
    let addr = std::net::SocketAddr::from(([0, 0, 0, 0], 8083));
    let listener = tokio::net::TcpListener::bind(addr).await?;
    tracing::warn!("JWKS authority disabled; recognized authority routes return unavailable");
    axum::serve(listener, http_router()).await?;
    Ok(())
}

#[cfg(test)]
mod http_transport_tests {
    use super::*;

    #[tokio::test]
    async fn test_loopback_dispatch_and_body_limit() {
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let addr = listener.local_addr().unwrap();
        let server = tokio::spawn(async move { axum::serve(listener, http_router()).await.unwrap(); });
        let client = reqwest::Client::builder().no_proxy()
            .timeout(std::time::Duration::from_secs(5)).build().unwrap();
        let base = format!("http://{addr}");
        let unknown = client.get(format!("{base}/unknown")).send().await.unwrap();
        assert_eq!(unknown.status().as_u16(), 404);
        assert_eq!(unknown.json::<serde_json::Value>().await.unwrap()["error"], "Not found");
        for response in [
            client.get(format!("{base}/.well-known/jwks.json")).send().await.unwrap(),
            client.post(format!("{base}/rotate-keys")).send().await.unwrap(),
            client.post(format!("{base}/validate-token")).json(&json!({"token":"fixture"})).send().await.unwrap(),
        ] {
            assert_eq!(response.status().as_u16(), 503);
            assert_eq!(response.headers()["cache-control"], "no-store");
            let body=response.json::<serde_json::Value>().await.unwrap();
            assert_eq!(body["status"],"unavailable");
            assert!(body.get("valid").is_none() && body.get("keys").is_none() && body.get("success").is_none());
        }
        for input in ["{}", "{\"token\":\"a\",\"token\":\"b\"}", "{\"token\":\"\",\"extra\":true}"] {
            let response=client.post(format!("{base}/validate-token")).body(input).send().await.unwrap();
            assert_eq!(response.status().as_u16(),400);
        }
        let oversized = client.post(format!("{base}/validate-token"))
            .body(vec![b'x'; MAX_REQUEST_BODY_BYTES + 1]).send().await.unwrap();
        assert_eq!(oversized.status().as_u16(), 413);
        server.abort();
    }
}
