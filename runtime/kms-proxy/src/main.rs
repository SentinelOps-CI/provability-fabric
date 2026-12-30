use anyhow::Result;
use axum::{
    body::Body,
    http::{Request, Response},
    Router,
};
use axum::{
    body::Bytes,
    extract::{rejection::BytesRejection, FromRequest},
};
use axum::{http::StatusCode, Json};
use base64::Engine;
use ed25519_dalek::{Signature, VerifyingKey};
use metrics::{counter, histogram};
use reqwest::Client;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::sync::Arc;
use time::OffsetDateTime;
use tracing::info;
use uuid::Uuid;

#[derive(Debug, Deserialize, Serialize, Clone)]
struct AttestationToken {
    token: String,
    pod_identity: String,
    policy_hash: String,
    #[serde(with = "time::serde::rfc3339")]
    timestamp: OffsetDateTime,
    signature: String,
}

#[derive(Debug, Deserialize, Serialize)]
struct KmsRequest {
    operation: String, // "encrypt", "decrypt", "sign", "verify"
    key_id: String,
    data: Option<String>,
    attestation_token: Option<AttestationToken>,
}

#[derive(Debug, Serialize)]
struct KmsResponse {
    success: bool,
    result: Option<String>,
    error: Option<String>,
    operation_id: String,
    #[serde(with = "time::serde::rfc3339")]
    timestamp: OffsetDateTime,
}

/// The issuer signs the exact UTF-8 bytes in AttestationToken.token.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Grant {
    audience: String,
    pod_identity: String,
    policy_hash: String,
    key_id: String,
    data_sha256: String,
    #[serde(with = "time::serde::rfc3339")]
    timestamp: OffsetDateTime,
}

#[derive(Debug, Deserialize, Serialize)]
struct VaultSignRequest {
    input: String,
}

#[derive(Debug, Deserialize, Serialize)]
struct VaultSignResponse {
    data: VaultSignData,
}

#[derive(Debug, Deserialize, Serialize)]
struct VaultSignData {
    signature: String,
}

#[derive(Debug, Deserialize, Serialize)]
struct KmsSignRequest {
    message: String,
    key_id: String,
}

#[derive(Debug, Deserialize, Serialize)]
struct KmsSignResponse {
    signature: String,
    key_id: String,
}

mod replay;
use replay::Ledger;

enum ReservationStore {
    Postgres(Ledger),
    #[cfg(test)]
    Model(std::sync::Mutex<tests::Consumed>),
}

impl ReservationStore {
    async fn reserve(&self, grant: &AttestationToken) -> StatusCode {
        match self {
            Self::Postgres(db) => db.reserve(grant).await,
            #[cfg(test)]
            Self::Model(model) => {
                model
                    .lock()
                    .unwrap()
                    .reserve(OffsetDateTime::now_utc(), grant, 65_536)
            }
        }
    }
}

struct KmsProxy {
    consumed: ReservationStore,
    issuer: VerifyingKey,
    policy_hash: String,
    pod_identity: String,
    client: Client,
    vault_url: String,
    vault_token: String,
    kms_endpoint: String,
    kms_key_id: String,
}

fn required(name: &str) -> Result<String> {
    let value = std::env::var(name)?;
    anyhow::ensure!(!value.trim().is_empty(), "{name} cannot be empty");
    Ok(value)
}

impl KmsProxy {
    fn new(consumed: Ledger) -> Result<Self> {
        let mut bytes = [0; 32];
        hex::decode_to_slice(required("KMS_ISSUER_PUBLIC_KEY_HEX")?, &mut bytes)?;
        let issuer = VerifyingKey::from_bytes(&bytes)?;
        anyhow::ensure!(!issuer.is_weak(), "Invalid issuer key");
        let kms_key_id = required("KMS_KEY_ID")?;
        let vault_url = std::env::var("VAULT_URL").unwrap_or_default();
        let kms_endpoint = std::env::var("KMS_ENDPOINT").unwrap_or_default();
        anyhow::ensure!(
            vault_url.is_empty() != kms_endpoint.is_empty(),
            "Specify exactly one of VAULT_URL and KMS_ENDPOINT"
        );
        let url = reqwest::Url::parse(if vault_url.is_empty() {
            &kms_endpoint
        } else {
            &vault_url
        })?;
        anyhow::ensure!(
            url.scheme() == "https"
                && url.query().is_none()
                && url.fragment().is_none()
                && url.username().is_empty()
                && url.password().is_none(),
            "Expected an HTTPS provider URL"
        );
        let vault_token = if vault_url.is_empty() {
            String::new()
        } else {
            anyhow::ensure!(
                kms_key_id
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_'),
                "Invalid Vault transit key name"
            );
            required("VAULT_TOKEN")?
        };
        Ok(Self {
            consumed: ReservationStore::Postgres(consumed),
            issuer,
            policy_hash: required("KMS_POLICY_HASH")?,
            pod_identity: required("KMS_POD_IDENTITY")?,
            client: Client::builder()
                .redirect(reqwest::redirect::Policy::none())
                .timeout(std::time::Duration::from_secs(10))
                .build()?,
            vault_url,
            vault_token,
            kms_endpoint,
            kms_key_id,
        })
    }

    fn authorize(&self, token: &AttestationToken, data: &str, now: OffsetDateTime) -> Result<()> {
        let signature = Signature::from_slice(
            &base64::engine::general_purpose::STANDARD.decode(&token.signature)?,
        )?;
        self.issuer
            .verify_strict(token.token.as_bytes(), &signature)?;
        let grant: Grant = serde_json::from_str(&token.token)?;
        let age = now - grant.timestamp;
        anyhow::ensure!(
            !age.is_negative()
                && age < time::Duration::seconds(60)
                && grant.timestamp == token.timestamp
                && grant.audience == "provability-fabric/kms/sign/v1"
                && grant.pod_identity == self.pod_identity
                && grant.pod_identity == token.pod_identity
                && grant.policy_hash == self.policy_hash
                && grant.policy_hash == token.policy_hash
                && grant.key_id == self.kms_key_id
                && grant.data_sha256 == hex::encode(Sha256::digest(data.as_bytes())),
            "Invalid signing grant"
        );
        Ok(())
    }

    async fn sign_with_kms(&self, data: &str) -> Result<String> {
        let start = std::time::Instant::now();
        let signature = if self.vault_url.is_empty() {
            self.sign_with_gateway(&self.client, data, &self.kms_key_id)
                .await?
        } else {
            self.sign_with_vault(&self.client, data, &self.kms_key_id)
                .await?
        };
        anyhow::ensure!(!signature.trim().is_empty(), "Empty signing response");
        counter!("kms_sign_success", 1);
        histogram!("kms_sign_duration_seconds", start.elapsed().as_secs_f64());
        Ok(signature)
    }

    /// Sign data using HashiCorp Vault
    async fn sign_with_vault(&self, client: &Client, data: &str, key_id: &str) -> Result<String> {
        let url = format!("{}/v1/transit/sign/{}", self.vault_url, key_id);

        let request_body = VaultSignRequest {
            input: base64::engine::general_purpose::STANDARD.encode(data),
        };

        let response = client
            .post(&url)
            .header("X-Vault-Token", &self.vault_token)
            .header("Content-Type", "application/json")
            .json(&request_body)
            .send()
            .await?;

        if response.status().is_success() {
            let vault_response: VaultSignResponse = response.json().await?;
            Ok(vault_response.data.signature)
        } else {
            Err(anyhow::anyhow!(
                "Vault signing failed with status: {}",
                response.status()
            ))
        }
    }

    /// Call the configured signing gateway. This is not a native AWS API.
    async fn sign_with_gateway(&self, client: &Client, data: &str, key_id: &str) -> Result<String> {
        let url = format!("{}/sign", self.kms_endpoint);

        let request_body = KmsSignRequest {
            message: base64::engine::general_purpose::STANDARD.encode(data),
            key_id: key_id.to_string(),
        };

        let response = client
            .post(&url)
            .header("Content-Type", "application/json")
            .json(&request_body)
            .send()
            .await?;

        if response.status().is_success() {
            let kms_response: KmsSignResponse = response.json().await?;
            anyhow::ensure!(
                kms_response.key_id == key_id,
                "Provider returned another key"
            );
            Ok(kms_response.signature)
        } else {
            Err(anyhow::anyhow!(
                "Gateway signing failed with status: {}",
                response.status()
            ))
        }
    }
}

async fn handle_request(
    req: Request<Body>,
    proxy: Arc<KmsProxy>,
) -> Result<Response<Body>, BytesRejection> {
    use axum::response::IntoResponse;
    if req.method() != axum::http::Method::POST {
        return Ok(StatusCode::METHOD_NOT_ALLOWED.into_response());
    }
    match req.uri().path() {
        "/kms/sign" => {}
        "/kms/encrypt" | "/kms/decrypt" | "/kms/verify" | "/kms/rotate-keys" => {
            return Ok(StatusCode::NOT_IMPLEMENTED.into_response())
        }
        _ => return Ok(StatusCode::NOT_FOUND.into_response()),
    }
    let bytes = Bytes::from_request(req, &()).await?;
    let Ok(request) = serde_json::from_slice::<KmsRequest>(&bytes) else {
        return Ok(StatusCode::BAD_REQUEST.into_response());
    };
    let Some(data) = request.data.filter(|d| !d.is_empty()) else {
        return Ok(StatusCode::BAD_REQUEST.into_response());
    };
    let Some(token) = request.attestation_token else {
        return Ok(StatusCode::FORBIDDEN.into_response());
    };
    if request.operation != "sign"
        || request.key_id != proxy.kms_key_id
        || proxy
            .authorize(&token, &data, OffsetDateTime::now_utc())
            .is_err()
    {
        return Ok(StatusCode::FORBIDDEN.into_response());
    }
    let status = proxy.consumed.reserve(&token).await;
    if status != StatusCode::OK {
        return Ok(status.into_response());
    }
    let Ok(signature) = proxy.sign_with_kms(&data).await else {
        return Ok(StatusCode::BAD_GATEWAY.into_response());
    };
    Ok(Json(KmsResponse {
        success: true,
        result: Some(signature),
        error: None,
        operation_id: Uuid::new_v4().to_string(),
        timestamp: OffsetDateTime::now_utc(),
    })
    .into_response())
}

#[tokio::main]
async fn main() -> Result<()> {
    tracing_subscriber::fmt::init();

    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let init = args.len() == 1 && args[0] == "--init-replay-db";
    anyhow::ensure!(
        args.is_empty() || init,
        "usage: kms-proxy [--init-replay-db]"
    );
    let url = required("KMS_REPLAY_DATABASE_URL")?;
    let ledger = Ledger::open(&url, init).await?;
    if init {
        return Ok(());
    }
    let proxy = Arc::new(KmsProxy::new(ledger)?);
    let addr = std::net::SocketAddr::from(([127, 0, 0, 1], 8082));

    let listener = tokio::net::TcpListener::bind(addr).await?;
    let app = Router::new().fallback(move |req| handle_request(req, proxy.clone()));
    info!("KMS Proxy listening on {}", addr);
    axum::serve(listener, app).await?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ed25519_dalek::{Signer, SigningKey};

    #[derive(Default)]
    pub(super) struct Consumed {
        tokens: std::collections::BTreeSet<(OffsetDateTime, [u8; 32])>,
        last_time: Option<OffsetDateTime>,
    }

    impl Consumed {
        pub(super) fn reserve(
            &mut self,
            now: OffsetDateTime,
            grant: &AttestationToken,
            capacity: usize,
        ) -> StatusCode {
            if self.last_time.is_some_and(|last| now < last) {
                return StatusCode::SERVICE_UNAVAILABLE;
            }
            self.last_time = Some(now);
            while self
                .tokens
                .first()
                .is_some_and(|(issued, _)| now - *issued >= time::Duration::minutes(1))
            {
                self.tokens.pop_first();
            }
            let entry = (
                grant.timestamp,
                Sha256::digest(grant.token.as_bytes()).into(),
            );
            if self.tokens.contains(&entry) {
                return StatusCode::CONFLICT;
            }
            if self.tokens.len() >= capacity {
                return StatusCode::SERVICE_UNAVAILABLE;
            }
            self.tokens.insert(entry);
            StatusCode::OK
        }
    }

    fn fixture(now: OffsetDateTime) -> (KmsProxy, AttestationToken) {
        let issuer = SigningKey::from_bytes(&[7; 32]);
        let proxy = KmsProxy {
            consumed: ReservationStore::Model(Default::default()),
            issuer: issuer.verifying_key(),
            pod_identity: "test-pod".into(),
            policy_hash: "test-policy".into(),
            kms_key_id: "test-key".into(),
            client: Client::builder().no_proxy().build().unwrap(),
            vault_url: String::new(),
            vault_token: String::new(),
            kms_endpoint: "http://127.0.0.1:0".into(),
        };
        let token = serde_json::json!({
            "audience": "provability-fabric/kms/sign/v1",
            "pod_identity": proxy.pod_identity,
            "policy_hash": proxy.policy_hash,
            "key_id": proxy.kms_key_id,
            "timestamp": now.format(&time::format_description::well_known::Rfc3339).unwrap(),
            "data_sha256": hex::encode(Sha256::digest(b"example")),
        })
        .to_string();
        let signature = base64::engine::general_purpose::STANDARD
            .encode(issuer.sign(token.as_bytes()).to_bytes());
        let envelope = AttestationToken {
            token,
            timestamp: now,
            signature,
            policy_hash: proxy.policy_hash.clone(),
            pod_identity: proxy.pod_identity.clone(),
        };
        (proxy, envelope)
    }

    #[test]
    fn grant_binds_identity_content_and_time() {
        let now = OffsetDateTime::UNIX_EPOCH;
        let (mut proxy, mut envelope) = fixture(now);
        assert!(proxy.authorize(&envelope, "example", now).is_ok());
        assert!(proxy.authorize(&envelope, "different", now).is_err());
        assert!(proxy
            .authorize(&envelope, "example", now - time::Duration::nanoseconds(1))
            .is_err());
        assert!(proxy
            .authorize(&envelope, "example", now + time::Duration::minutes(1))
            .is_err());
        envelope.policy_hash.push('x');
        assert!(proxy.authorize(&envelope, "example", now).is_err());
        envelope.policy_hash.pop();
        proxy.issuer = SigningKey::from_bytes(&[8; 32]).verifying_key();
        assert!(proxy.authorize(&envelope, "example", now).is_err());
    }

    #[tokio::test]
    async fn validated_request_reaches_the_configured_gateway() {
        let (mut proxy, envelope) = fixture(OffsetDateTime::now_utc());
        let listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        proxy.kms_endpoint = format!("http://{}", listener.local_addr().unwrap());
        let app = Router::new().route(
            "/sign",
            axum::routing::post(|Json(request): Json<KmsSignRequest>| async move {
                assert_eq!(request.key_id, "test-key");
                assert_eq!(request.message, "ZXhhbXBsZQ==");
                Json(KmsSignResponse {
                    key_id: request.key_id,
                    signature: "gateway-fixture".into(),
                })
            }),
        );
        let server = tokio::spawn(async move { axum::serve(listener, app).await.unwrap() });
        let body = serde_json::json!({
            "operation":"sign", "key_id":"test-key", "data":"example",
            "attestation_token":envelope
        });
        let request = Request::post("/kms/sign")
            .body(Body::from(body.to_string()))
            .unwrap();
        let reply = handle_request(request, Arc::new(proxy)).await.unwrap();
        server.abort();
        assert_eq!(reply.status(), StatusCode::OK);
        let bytes = axum::body::to_bytes(reply.into_body(), 4096).await.unwrap();
        let response: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(response["result"], "gateway-fixture");
    }

    #[test]
    fn ledger_preserves_active_entries_and_rejects_clock_rollback() {
        let mut ledger = Consumed::default();
        let now = OffsetDateTime::UNIX_EPOCH;
        let (_, first) = fixture(now);
        let (_, second) = fixture(now + time::Duration::seconds(1));
        assert_eq!(ledger.reserve(now, &first, 1), StatusCode::OK);
        assert_eq!(
            ledger.reserve(now + time::Duration::seconds(1), &second, 1),
            StatusCode::SERVICE_UNAVAILABLE
        );
        assert_eq!(
            ledger.reserve(now + time::Duration::seconds(1), &first, 1),
            StatusCode::CONFLICT
        );
        assert_eq!(
            ledger.reserve(now + time::Duration::seconds(60), &second, 1),
            StatusCode::OK
        );
        assert_eq!(
            ledger.reserve(now, &first, 1),
            StatusCode::SERVICE_UNAVAILABLE
        );
    }

    #[tokio::test]
    async fn concurrent_duplicates_allow_only_one_provider_attempt() {
        let (proxy, envelope) = fixture(OffsetDateTime::now_utc());
        let proxy = Arc::new(proxy);
        let body = serde_json::json!({
            "operation":"sign", "key_id":"test-key", "data":"example",
            "attestation_token":envelope
        })
        .to_string();
        let send = || {
            handle_request(
                Request::post("/kms/sign")
                    .body(Body::from(body.clone()))
                    .unwrap(),
                proxy.clone(),
            )
        };
        let (a, b) = tokio::join!(send(), send());
        let mut statuses = [a.unwrap().status(), b.unwrap().status()];
        statuses.sort();
        assert_eq!(statuses, [StatusCode::CONFLICT, StatusCode::BAD_GATEWAY]);
        assert_eq!(send().await.unwrap().status(), StatusCode::CONFLICT);
    }

    #[tokio::test]
    async fn failures_never_yield_simulated_success() {
        let (proxy, envelope) = fixture(OffsetDateTime::now_utc());
        let proxy = Arc::new(proxy);
        for (path, token, status) in [
            ("/kms/verify", None, StatusCode::NOT_IMPLEMENTED),
            ("/kms/sign", None, StatusCode::FORBIDDEN),
            ("/kms/sign", Some(envelope), StatusCode::BAD_GATEWAY),
        ] {
            let body = serde_json::json!({
                "operation":"sign", "key_id":"test-key", "data":"example",
                "attestation_token":token
            });
            let request = Request::post(path)
                .body(Body::from(body.to_string()))
                .unwrap();
            let response = handle_request(request, proxy.clone()).await.unwrap();
            assert_eq!(response.status(), status);
        }
    }

    #[tokio::test]
    #[ignore = "dedicated disposable PostgreSQL database required by CI"]
    async fn postgres_reservations_survive_reconnect() {
        let url = required("PF_TEST_KMS_DATABASE_URL").unwrap();
        assert!(Ledger::open(&url, false).await.is_err());
        let a = Ledger::open(&url, true).await.unwrap();
        assert!(Ledger::open(&url, true).await.is_err());
        let b = Ledger::open(&url, false).await.unwrap();
        // A separate pool observes the committed clock and row count after
        // each Lean-generated decision. All fixture times precede day one.
        let observer = sqlx::PgPool::connect(&url).await.unwrap();
        let cases = include_str!("../grant-cases.txt");
        assert_eq!(cases.lines().count(), 13);
        for (index, line) in cases.lines().enumerate() {
            let [now_ns, issued_ns, allowed, clock, rows]: [i64; 5] = line
                .split_whitespace()
                .map(|s| s.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap();
            let now = OffsetDateTime::from_unix_timestamp_nanos(now_ns.into()).unwrap();
            let (_, grant) =
                fixture(OffsetDateTime::from_unix_timestamp_nanos(issued_ns.into()).unwrap());
            let pool = if index % 2 == 0 { &a } else { &b };
            let status = pool.at(now, &grant).await;
            assert_eq!(i64::from(status == StatusCode::OK), allowed, "{line}");
            let actual: (i64, i64) = sqlx::query_as(
                "SELECT last_ns, (SELECT count(*) FROM pf_kms.reservations) FROM pf_kms.replay_clock WHERE id=1",
            )
            .fetch_one(&observer)
            .await
            .unwrap();
            assert_eq!(actual, (clock, rows), "{line}");
        }
        observer.close().await;
        let now = OffsetDateTime::UNIX_EPOCH + time::Duration::days(1);
        let (_, grant) = fixture(now);
        let (_, next) = fixture(now + time::Duration::seconds(1));
        let (x, y) = tokio::join!(a.at(now, &grant), b.at(now, &grant));
        assert!(matches!(
            (x, y),
            (StatusCode::OK, StatusCode::CONFLICT) | (StatusCode::CONFLICT, StatusCode::OK)
        ));
        drop(a);
        drop(b);
        let db = Ledger::open(&url, false).await.unwrap();
        assert_eq!(db.at(now, &grant).await, StatusCode::CONFLICT);
        assert_eq!(
            db.at(now - time::Duration::nanoseconds(1), &grant).await,
            StatusCode::SERVICE_UNAVAILABLE
        );
        assert_eq!(
            db.at(now + time::Duration::seconds(1), &next).await,
            StatusCode::SERVICE_UNAVAILABLE
        );
        let expiry = now + time::Duration::seconds(60);
        assert_eq!(db.at(expiry, &grant).await, StatusCode::FORBIDDEN);
        assert_eq!(db.at(expiry, &next).await, StatusCode::OK);
        let (mut proxy, grant) = fixture(OffsetDateTime::now_utc());
        proxy.consumed = ReservationStore::Postgres(db);
        let payload = serde_json::json!({"operation":"sign","key_id":"test-key","data":"example","attestation_token":grant}).to_string();
        let proxy = Arc::new(proxy);
        for expected in [StatusCode::BAD_GATEWAY, StatusCode::CONFLICT] {
            let req = Request::post("/kms/sign")
                .body(Body::from(payload.clone()))
                .unwrap();
            assert_eq!(
                handle_request(req, proxy.clone()).await.unwrap().status(),
                expected
            );
        }
    }

    /// Reconstruct the same grant in separate processes on either side of promotion.
    #[tokio::test]
    #[ignore = "run via scripts/qualify-replay-failover.sh"]
    async fn postgres_synchronous_promotion() {
        let url = required("PF_TEST_KMS_DATABASE_URL").unwrap();
        let phase = required("PF_TEST_REPLAY_PHASE").unwrap();
        let now = OffsetDateTime::UNIX_EPOCH + time::Duration::days(1);
        let (_, grant) = fixture(now);
        let db = Ledger::open(&url, phase == "reserve").await.unwrap();
        match phase.as_str() {
            "reserve" => assert_eq!(db.at(now, &grant).await, StatusCode::OK),
            "promoted" => {
                let earlier = now - time::Duration::nanoseconds(1);
                let (_, old) = fixture(earlier);
                assert_eq!(db.at(earlier, &old).await, StatusCode::SERVICE_UNAVAILABLE);
                assert_eq!(db.at(now, &grant).await, StatusCode::CONFLICT);
                let later = now + time::Duration::seconds(60);
                let (_, fresh) = fixture(later);
                assert_eq!(db.at(later, &fresh).await, StatusCode::OK);
                assert_eq!(db.at(later, &fresh).await, StatusCode::CONFLICT);
            }
            _ => panic!("unknown replay test phase"),
        }
    }
}
