// SPDX-License-Identifier: Apache-2.0
//! Per-certificate authorization and verification for the watcher.
use anyhow::{ensure, Context, Result};
use base64::{engine::general_purpose::STANDARD, Engine};
use ed25519_dalek::{Signature, VerifyingKey};
use reqwest::{Client, Url};
use serde::Deserialize;
use serde_json::json;
use sidecar_watcher::{egress_cert::EgressCertificate, env_config};
use std::{env, time::Duration};

pub struct EgressSigner {
    client: Client,
    issuer: Url,
    proxy: Url,
    key_id: String,
    pod: String,
    trusted: VerifyingKey,
}

#[derive(Deserialize)]
struct Authorization {
    token: String,
    signature: String,
}

#[derive(Deserialize)]
struct SigningResponse {
    success: bool,
    result: String,
}

fn endpoint(input: &str) -> Result<Url> {
    let url = Url::parse(input)?;
    let local = matches!(url.host_str(), Some("127.0.0.1" | "[::1]"));
    ensure!(
        (url.scheme() == "https" || (local && url.scheme() == "http"))
            && url.username().is_empty()
            && url.password().is_none()
            && url.fragment().is_none()
            && url.query().is_none(),
        "expected HTTPS or an HTTP loopback endpoint"
    );
    Ok(url)
}

impl EgressSigner {
    pub fn from_env() -> Result<Option<Self>> {
        let settings = [
            "KMS_PROXY_URL",
            "KMS_GRANT_URL",
            "SIGNING_KEY_ID",
            "KMS_POD_IDENTITY",
            "KMS_SIGNING_PUBLIC_KEY_B64",
        ];
        if !env_config::is_production_profile() && settings.iter().all(|k| env::var_os(k).is_none())
        {
            return Ok(None);
        }
        let required = |key: &str| -> Result<String> {
            let value = env::var(key).with_context(|| format!("missing {key}"))?;
            ensure!(!value.trim().is_empty(), "{key} is empty");
            Ok(value)
        };
        let bytes: [u8; 32] = STANDARD
            .decode(required("KMS_SIGNING_PUBLIC_KEY_B64")?)?
            .try_into()
            .map_err(|_| anyhow::anyhow!("expected 32-byte Ed25519 public key"))?;
        let trusted = VerifyingKey::from_bytes(&bytes)?;
        ensure!(!trusted.is_weak(), "invalid signing key");
        let proxy = endpoint(&required("KMS_PROXY_URL")?)?;
        ensure!(proxy.path() == "/", "KMS_PROXY_URL must be an origin");
        Ok(Some(Self {
            client: Client::builder()
                .no_proxy()
                .redirect(reqwest::redirect::Policy::none())
                .timeout(Duration::from_secs(12))
                .build()?,
            issuer: endpoint(&required("KMS_GRANT_URL")?)?,
            proxy: proxy.join("/kms/sign")?,
            pod: required("KMS_POD_IDENTITY")?,
            key_id: required("SIGNING_KEY_ID")?,
            trusted,
        }))
    }

    async fn post<T: serde::de::DeserializeOwned>(
        &self,
        url: &Url,
        body: serde_json::Value,
    ) -> Result<T> {
        let mut reply = self.client.post(url.clone()).json(&body).send().await?;
        ensure!(
            reply.status().is_success(),
            "signing service returned {}",
            reply.status()
        );
        let mut bytes = Vec::new();
        while let Some(chunk) = reply.chunk().await? {
            ensure!(
                bytes.len() + chunk.len() <= 65536,
                "oversize signing response"
            );
            bytes.extend_from_slice(&chunk);
        }
        Ok(serde_json::from_slice(&bytes)?)
    }

    pub async fn issue(&self, cert: &mut EgressCertificate) -> Result<()> {
        ensure!(!cert.is_expired(), "expired certificate");
        let policy = &cert.content.policy_hash;
        let grant: Authorization = self
            .post(
                &self.issuer,
                json!({
                    "audience": "provability-fabric/kms/sign/v1",
                    "pod_identity": self.pod,
                    "policy_hash": policy,
                    "key_id": self.key_id,
                    "data_sha256": cert.get_certificate_hash()?,
                }),
            )
            .await?;
        let claims: serde_json::Value = serde_json::from_str(&grant.token)?;
        let signed: SigningResponse = self.post(&self.proxy, json!({
            "operation": "sign", "key_id": self.key_id, "data": cert.signing_input()?,
            "attestation_token": {
                "token": grant.token, "signature": grant.signature,
                "pod_identity": self.pod, "policy_hash": policy, "timestamp": claims["timestamp"]
            }
        })).await?;
        ensure!(
            signed.success && !cert.is_expired(),
            "signing denied or certificate expired"
        );
        // Vault Transit wraps the Ed25519 signature as vault:v<version>:<base64>.
        let encoded = if let Some(rest) = signed.result.strip_prefix("vault:v") {
            let (version, raw) = rest.split_once(':').context("invalid Vault signature")?;
            ensure!(version.parse::<u32>()? > 0, "invalid Vault key version");
            raw
        } else {
            &signed.result
        };
        cert.attach_signature(
            &self.trusted,
            &Signature::from_slice(&STANDARD.decode(encoded)?)?,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restrict_plain_http_to_loopback() {
        for url in [
            "http://127.0.0.1:8082",
            "http://[::1]:8082",
            "https://issuer.example/grant",
        ] {
            assert!(endpoint(url).is_ok());
        }
        for url in [
            "http://issuer.example",
            "https://user@issuer.example",
            "https://issuer.example?x=y",
            "file:///tmp/grant",
        ] {
            assert!(endpoint(url).is_err());
        }
    }
}
