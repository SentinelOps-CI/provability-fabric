// SPDX-License-Identifier: Apache-2.0
//! Required delivery withholds results until the configured ledger acknowledges
//! the same receipt ID. The ledger is a trusted persistence authority.
use crate::receipt::AccessReceipt;
use anyhow::{Context, Result};
use reqwest::{Client, Url};
use serde::Deserialize;
use std::time::Duration;

const MAX_ACK_BYTES: usize = 1024;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Ack {
    contract: String,
    receipt_id: String,
    persisted: bool,
}

fn valid_ack(raw: &[u8], id: &str) -> bool {
    serde_json::from_slice::<Ack>(raw).is_ok_and(|ack| {
        ack.contract == "pf-retrieval-receipt-v1" && ack.receipt_id == id && ack.persisted
    })
}

pub struct ReceiptDelivery {
    client: Client,
    endpoint: Url,
    required: bool,
}

impl ReceiptDelivery {
    fn new(base: &str, mode: &str) -> Result<Self> {
        let required = match mode {
            "required" => true,
            "best_effort" => false,
            _ => anyhow::bail!("Invalid RETRIEVAL_RECEIPT_DELIVERY mode"),
        };
        let mut endpoint = Url::parse(base).context("Invalid ledger endpoint")?;
        anyhow::ensure!(
            matches!(endpoint.scheme(), "http" | "https")
                && endpoint.host().is_some()
                && endpoint.username().is_empty() && endpoint.password().is_none()
                && endpoint.query().is_none() && endpoint.fragment().is_none()
                && endpoint.path() == "/",
            "Ledger endpoint must be a credential-free HTTP(S) origin"
        );
        // Only literal loopback addresses qualify for plaintext required mode.
        let loopback = matches!(endpoint.host_str(), Some("127.0.0.1" | "[::1]"));
        anyhow::ensure!(
            !required || endpoint.scheme() == "https" || loopback,
            "Required receipt delivery needs HTTPS or literal loopback"
        );
        endpoint.set_path("/receipts");
        let client = Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .no_proxy()
            .connect_timeout(Duration::from_secs(3))
            .timeout(Duration::from_secs(8))
            .build()?;
        Ok(Self { client, endpoint, required })
    }

    pub fn from_env() -> Result<Self> {
        let mode = match std::env::var("RETRIEVAL_RECEIPT_DELIVERY") {
            Ok(value) => value,
            Err(std::env::VarError::NotPresent) => "best_effort".into(),
            Err(error) => return Err(error).context("Invalid receipt delivery mode"),
        };
        let base = match std::env::var("LEDGER_ENDPOINT") {
            Ok(value) => value,
            Err(std::env::VarError::NotPresent) if mode == "best_effort" => "http://127.0.0.1:4000".into(),
            Err(error) => return Err(error).context("Ledger endpoint must be configured"),
        };
        Self::new(&base, &mode)
    }

    pub fn required(&self) -> bool { self.required }

    pub async fn submit(&self, receipt: &AccessReceipt) -> Result<()> {
        let mut response = self.client.post(self.endpoint.clone()).json(receipt).send().await?;
        anyhow::ensure!(matches!(response.status().as_u16(), 200 | 201), "Ledger receipt not acknowledged");
        let mut bytes = Vec::new();
        while let Some(chunk) = response.chunk().await? {
            anyhow::ensure!(chunk.len() <= MAX_ACK_BYTES.saturating_sub(bytes.len()), "Ledger acknowledgment too large");
            bytes.extend_from_slice(&chunk);
        }
        anyhow::ensure!(valid_ack(&bytes, &receipt.receipt_id), "Ledger acknowledgment invalid");
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn strict_acknowledgment_binding() {
        assert!(valid_ack(br#"{"contract":"pf-retrieval-receipt-v1","receipt_id":"id","persisted":true}"#, "id"));
        for bad in [
            r#"{"contract":"pf-retrieval-receipt-v1","receipt_id":"different","persisted":true}"#,
            r#"{"contract":"pf-retrieval-receipt-v1","receipt_id":"id","persisted":false}"#,
            r#"{"contract":"pf-retrieval-receipt-v1","receipt_id":"id","persisted":"true"}"#,
            r#"{"contract":"pf-retrieval-receipt-v1","receipt_id":"id","persisted":true,"extra":1}"#,
            r#"{"contract":"pf-retrieval-receipt-v1","receipt_id":"id","persisted":true,"persisted":false}"#,
        ] { assert!(!valid_ack(bad.as_bytes(), "id")); }
    }
    #[test]
    fn required_transport_configuration() {
        for origin in ["https://ledger.example", "http://127.0.0.1:4000", "http://[::1]:4000"] {
            assert!(ReceiptDelivery::new(origin, "required").is_ok(), "{origin}");
        }
        for origin in ["http://ledger:4000", "http://localhost:4000", "https://user:secret@ledger.example",
                       "https://ledger.example/path", "https://ledger.example/?x=1",
                       "https://ledger.example/#fragment", "file:///tmp/x"] {
            assert!(ReceiptDelivery::new(origin, "required").is_err(), "{origin}");
        }
        assert!(ReceiptDelivery::new("http://ledger:4000", "best_effort").is_ok());
        assert!(ReceiptDelivery::new("https://ledger.example", "unknown").is_err());
    }
}
