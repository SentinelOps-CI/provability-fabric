// SPDX-License-Identifier: Apache-2.0
//! Source-authenticated liveness metadata, not proof of workload execution.
use hmac::{Hmac, Mac};
use serde::{Deserialize, Serialize};
use sha2::Sha256;

pub const CONTRACT: &str = "pf-liveness-v1";
const DOMAIN: &[u8] = b"pf-liveness-v1\0";

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind { Heartbeat, Terminate }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Signal {
    pub contract: String,
    pub kind: Kind,
    pub capsule_hash: String,
    pub timestamp: i64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    pub mac: String,
}

pub fn valid_capsule(value: &str) -> bool {
    !value.is_empty() && value.len() <= 128
        && value.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
}

pub fn decode_key(value: &str) -> Option<[u8; 32]> {
    if value.len() != 64 || !value.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) {
        return None;
    }
    let bytes: [u8;32] = hex::decode(value).ok()?.try_into().ok()?;
    bytes.iter().any(|b| *b != 0).then_some(bytes)
}

impl Signal {
    fn message(&self) -> Option<Vec<u8>> {
        if self.contract != CONTRACT || !valid_capsule(&self.capsule_hash) { return None; }
        let reason = match (self.kind, self.reason.as_deref()) {
            (Kind::Heartbeat, None) => "",
            (Kind::Terminate, Some(value))
                if !value.is_empty() && value.len() <= 256 && !value.chars().any(char::is_control) => value,
            _ => return None,
        };
        let mut message = DOMAIN.to_vec();
        message.push(match self.kind { Kind::Heartbeat => 0, Kind::Terminate => 1 });
        message.extend_from_slice(&(self.capsule_hash.len() as u16).to_be_bytes());
        message.extend_from_slice(self.capsule_hash.as_bytes());
        message.extend_from_slice(&self.timestamp.to_be_bytes());
        message.extend_from_slice(&(reason.len() as u16).to_be_bytes());
        message.extend_from_slice(reason.as_bytes());
        Some(message)
    }

    // The producer uses signing; the verifier binary uses only verification
    // outside its tests.
    #[allow(dead_code)]
    pub fn sign(kind: Kind, capsule_hash: String, timestamp: i64, reason: Option<String>,
                key: &[u8;32]) -> Option<Self> {
        let mut signal = Self { contract: CONTRACT.to_owned(), kind, capsule_hash, timestamp,
                                reason, mac: String::new() };
        let mut mac = Hmac::<Sha256>::new_from_slice(key).ok()?;
        mac.update(&signal.message()?);
        signal.mac = hex::encode(mac.finalize().into_bytes());
        Some(signal)
    }

    pub fn verify(&self, key: &[u8;32]) -> bool {
        let Some(message) = self.message() else { return false; };
        if self.mac.len() != 64 || !self.mac.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) {
            return false;
        }
        let Ok(tag) = hex::decode(&self.mac) else { return false; };
        let Ok(mut mac) = Hmac::<Sha256>::new_from_slice(key) else { return false; };
        mac.update(&message);
        mac.verify_slice(&tag).is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_identity_timestamp_kind_and_reason_binding() {
        let key = [17;32];
        let other = [18;32];
        let signal = Signal::sign(Kind::Heartbeat, "capsule-a".into(), 100, None, &key).unwrap();
        assert!(signal.verify(&key));
        assert!(!signal.verify(&other));
        let mut changed = signal.clone();
        changed.capsule_hash = "capsule-b".into();
        assert!(!changed.verify(&key));
        changed = signal.clone();
        changed.timestamp += 1;
        assert!(!changed.verify(&key));
        changed = signal;
        changed.kind = Kind::Terminate;
        changed.reason = Some("stop".into());
        assert!(!changed.verify(&key));
        let mut termination = Signal::sign(Kind::Terminate, "capsule-a".into(), 100, Some("stop".into()), &key).unwrap();
        assert!(termination.verify(&key));
        termination.reason = Some("other".into());
        assert!(!termination.verify(&key));
        assert!(Signal::sign(Kind::Heartbeat, "capsule:a".into(), 100, None, &key).is_none());
        assert!(decode_key(&"00".repeat(32)).is_none());
    }
}
