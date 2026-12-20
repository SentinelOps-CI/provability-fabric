# Source-authenticated liveness, not runtime attestation

The watcher previously posted fixed CPU/network usage values and heartbeat
metrics initialized to zero. Those claims were not measurements. The mock
publisher and counters have been removed. The watcher remains observational;
its log-derived metrics do not establish mediation, coverage or proof of
workload execution.

The attestor now accepts only pf-liveness-v1 signed signal envelopes. Every
capsule is separately provisioned a random 32-byte HMAC key, encoded as
64 lowercase hexadecimal characters. Attestor configuration
PF_ATTESTOR_CAPSULE_KEYS is a JSON array of {capsule_hash,key}; duplicate
identities, shared keys and all-zero keys are rejected. No registry means
no authorized capsules. Set ENABLE_HEARTBEAT=true only with explicit
CAPSULE_HASH, PF_HEARTBEAT_KEY and ATTESTOR_URL. Keys are secrets; the
workload must not receive the signing key. Use authenticated private ingress
or TLS; the HMAC authenticates a bounded claim, not the transport's identity.

Wire shape: contract, kind (heartbeat or terminate), capsule_hash, timestamp,
mac; reason is required for terminate only. No metrics. HMAC-SHA256 message:
ASCII pf-liveness-v1 followed by NUL, one byte kind (0 or 1), two-byte
big-endian capsule byte length, capsule bytes, signed eight-byte big-endian
Unix seconds, two-byte big-endian reason byte length, reason UTF-8 bytes.
Verify in constant time through the HMAC implementation. Signers and
verifier share keys, so this is not independent public-key attestation.

The attestor verifies exact identity, kind, signature and freshness before
writing. An atomic Redis script denies older/conflicting writes and does
not refresh TTL on exact replay. Reads independently verify the stored
signature and freshness. New versioned keys heartbeat:v1: and terminate:v1:
ignore legacy unsigned records. The termination endpoint records authenticated
metadata only; it does not kill a workload or imply cessation. No trusted
clock rollback, Redis administrator compromise, distributed key rotation,
replay within the signed freshness window, or actual workload liveness
guarantee is claimed. Configuration rollout and per-capsule key provisioning
must precede enabling this version; legacy unsigned clients are intentionally
not accepted. No claims about real usage billing, risk or safety follow.

Native real Redis and Kind fixture qualification pending. The manual chaos
workflow receives disposable credentials but its wider risk experiment is
not qualified by this change. Production deployment and all legacy caller
migration obligations remain open.
