// SPDX-License-Identifier: Apache-2.0
//! Static, pinned snapshot registry eligibility, not a general policy engine.
//! The trusted actuator verifies the registry bytes' digest before invocation.
use sidecar_watcher::effects::{EffectSignature, EffectType, EffectsAllowList};
use std::{env, io::{self, Read}, process::ExitCode};

const MAX_REGISTRY: u64 = 65_536;
const MAX_ENTRIES: usize = 128;

fn eligible(resource: &str, bytes: &[u8]) -> Result<bool, String> {
    let entries: Vec<EffectSignature> = serde_json::from_slice(bytes)
        .map_err(|_| "invalid registry JSON".to_string())?;
    if entries.len() > MAX_ENTRIES {
        return Err("too many registry entries".into());
    }
    let mut registry = EffectsAllowList::new();
    for entry in entries {
        // Cached committed disclosures are historical. Do not present this
        // immutable policy version as a live expiration/revocation system.
        if entry.expires_at.is_some() {
            return Err("expiring entries unsupported in static snapshot policy".into());
        }
        registry.allow_effect(entry).map_err(|_| "invalid registry entry".to_string())?;
    }
    Ok(registry.is_effect_allowed(&EffectType::FileRead, resource))
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().collect();
    if args.len() != 2 || args[1].is_empty() || args[1].len() > 4096 {
        return ExitCode::from(2);
    }
    let mut bytes = Vec::new();
    if io::stdin().take(MAX_REGISTRY + 1).read_to_end(&mut bytes).is_err()
        || bytes.len() as u64 > MAX_REGISTRY
    {
        return ExitCode::from(2);
    }
    match eligible(&args[1], &bytes) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(_) => ExitCode::from(2),
    }
}
