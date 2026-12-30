# Signing proxy deployment

This revision changes the signing contract. Configure the issuer and one provider before rollout. The proxy binds to loopback on port 8082. Keep the caller in the same network namespace and set KMS_PROXY_URL to http://127.0.0.1:8082. The caller must protect the connection if deployed across namespaces.

## Operator settings

Set KMS_ISSUER_PUBLIC_KEY_HEX to the 32-byte Ed25519 verification key of a dedicated external issuer, in hex. Configure KMS_POD_IDENTITY, KMS_POLICY_HASH and KMS_KEY_ID from trusted deployment configuration. Restart the proxy to change trust roots.

Choose one HTTPS endpoint. VAULT_URL needs VAULT_TOKEN and a transit key name containing only ASCII letters, digits, underscores or hyphens. KMS_ENDPOINT selects the existing JSON gateway with POST /sign. That gateway must return the requested key_id and a nonempty signature. It is a trusted service and must independently enforce caller access. The proxy does not implement native AWS request authentication or verify provider signatures locally.

## Issuer and caller contract

For each payload the issuer authorizes, sign the exact UTF-8 bytes of a JSON object with the following fields. No additional fields are accepted.

| Field | Value |
| --- | --- |
| audience | provability-fabric/kms/sign/v1 |
| pod_identity | Configured workload identity |
| policy_hash | Configured policy hash |
| key_id | Configured signing key |
| data_sha256 | Lowercase hexadecimal SHA-256 of the UTF-8 data string |
| timestamp | RFC 3339 issue time |

POST /kms/sign accepts operation equal to sign, key_id, data, and attestation_token. The envelope contains the original JSON string in token, the standard padded base64 Ed25519 signature in signature, and matching pod_identity, policy_hash and timestamp.

## Watcher configuration

The watcher needs all five settings below in production or whenever any one of them is present. Unknown profile names also require signing. With no signing settings in local development (unset, `dev`, `development`) or local Compose (`demo`), it records unsigned observations and does not increment the issuance counter. The separate CERT-V1 evidence path is unchanged.

| Setting | Meaning |
| --- | --- |
| KMS_PROXY_URL | Origin of the signing proxy, for example http://127.0.0.1:8082 |
| KMS_GRANT_URL | Full POST endpoint of the external workload issuer |
| KMS_POD_IDENTITY | Workload identity matching the proxy |
| SIGNING_KEY_ID | Provider key matching the proxy's KMS_KEY_ID |
| KMS_SIGNING_PUBLIC_KEY_B64 | Base64 of the raw 32-byte provider Ed25519 public key, provisioned separately from the grant issuer key |

Use HTTPS except for IP loopback. Redirects and ambient HTTP proxies are disabled on the watcher signing client. The issuer must independently authenticate the workload and decide whether to authorize the requested digest. A local issuer agent in an isolated workload namespace is one deployment option. The watcher supplies no client credential. Do not expose an unauthenticated signing service.

For each certificate the watcher posts audience, pod_identity, policy_hash, key_id and data_sha256 to KMS_GRANT_URL. The issuer adds timestamp and returns a JSON object with token and signature as described above. Static ATTESTATION_TOKEN and ATTESTATION_SIG are no longer used. A grant authorizes one specific signing input. The proxy checks the pinned issuer, policy, identity, key, payload and 60-second lifetime.

The ledger reserves each verified token before contacting the provider. HTTP 409 means the grant was already consumed. HTTP 503 means clock rollback or ledger unavailability, including 65,536 active reservations. No active entry is evicted to create room. Provider failures consume the grant and return HTTP 502. Obtain a new authorization after resolving an ambiguous outcome. All proxy replicas use the same PostgreSQL primary. Each reservation locks the clock row, checks freshness, prunes expired grants and commits with synchronous commit enabled before contacting the provider. A clock behind the last committed sample causes a temporary refusal. Keep replica clocks synchronized.

### Replay storage

Set `KMS_REPLAY_DATABASE_URL` using the deployment secret store. Use a dedicated PostgreSQL database with verified TLS (`sslmode=verify-full` except for IP loopback). Run `kms-proxy --init-replay-db` once with a provisioning role that can create the `pf_kms` schema. The command refuses to overwrite a schema. Grant the runtime role schema usage, SELECT and UPDATE on `pf_kms.replay_clock`, and SELECT, INSERT and DELETE on `pf_kms.reservations`. Do not give the runtime role schema ownership. Normal startup refuses missing tables.

Use durable storage with fsync enabled. A lagging failover target or restored snapshot can lose reservations. Require synchronous replication for automatic failover or stop issuance during recovery until prior grants have expired and clocks are checked. Storage failure leaves signing unavailable. The reservation covers a grant, not every future authorization for the same payload.

For production acceptance use a dedicated workload identity and test key with the deployment issuer and provider. Confirm the provider's audit log records one operation per grant, verify the signature against the separately provisioned key, and confirm restart persistence and provider-error handling before enabling traffic. The loopback fixtures do not qualify an external deployment.

## Egress signature format

Sign the literal ASCII prefix `provability-fabric/egress/v2/Ed25519`, one LF byte, then compact UTF-8 JSON of the typed content with recursively sorted object keys using the locked serde_json implementation. The digest covers that complete input. The signature is Ed25519 over the input itself. This is a repository-specific format. The watcher accepts standard base64 signatures or Vault Transit versioned Ed25519 responses. It verifies against the configured provider public key before counting issuance. It does not trust a key supplied inside a certificate. The signature authenticates recorded fields and does not assert that a permit was granted or that the underlying proof is valid.

The Rust certificate API now accepts a SigningKey for local signing and a trusted VerifyingKey for verification. The content digest is fallible. Legacy sig_ digests are rejected. The watcher currently logs a summary, without storing a signed certificate archive.

The production and demo profiles reject actions that declare a privacy charge without a loaded tenant budget. Both epsilon and delta must be supplied together. The in-memory budget counter is local to the watcher and is not durable across restarts.

The log cursor processes complete newline-terminated records up to 1 MiB. It recognizes observed truncation and Unix file replacement. A restart rereads the file. Truncation followed by regrowth between polls is not detectable from offsets alone. Failed actions are not automatically retried.

## Qualification

Run `cargo test --locked -p kms-proxy`. On an isolated Linux test host with TCP ports 8082 and 9090 free, Python 3.11+, cryptography, OpenSSL and psql, provision two disposable PostgreSQL databases. Set `PF_TEST_KMS_DATABASE_URL` to an empty test database and `PF_TEST_KMS_FLOW_URL` to a separate fresh `pf_kms_flow` database at 127.0.0.1. Both tests create a schema. Never use a deployment database. Run the following from the repository root.

```sh
cargo test --locked -p kms-proxy -- tests::postgres_reservations_survive_reconnect --exact --ignored
cargo build --locked -p sidecar-watcher --bin sidecar-watcher -p kms-proxy --bin kms-proxy
python3 scripts/test_egress_signing.py
```

The test uses disposable keys, a loopback grant issuer and an HTTPS provider fixture. It expects two distinct payloads, one accepted response and one wrong-key rejection. It also checks that a missing privacy budget and an incomplete charge do not reach the issuer. Production authorization, provider configuration, operational key rotation and database failover qualification remain deployment obligations. Unsupported encryption, decryption, verification and rotation endpoints return HTTP 501.

### Synchronous failover test

The Release Fence workflow builds the locked proxy test binary and runs
`scripts/qualify-replay-failover.sh` inside a private network namespace.
The script starts a disposable PostgreSQL 16 primary and physical standby,
checks synchronous streaming, reserves a deterministic grant, stops the
primary immediately and promotes the standby. A second process checks the
persisted clock, replay denial, expiry and fresh grant acceptance. Both nodes
run on one CI host. This exercises the database protocol and proxy ledger.
Deployment sign-off still needs independent failure domains, fencing of the
former writer, verified TLS, endpoint switching and provider-backed signing.

### Vault Transit rotation test

Build `cargo build --locked -p kms-proxy --bin kms-proxy -p sidecar-watcher --bin sidecar-watcher` and run
`python3 scripts/qualify_vault_rotation.py` from the repository root as an
unprivileged user on an isolated Linux test host with ports 8082 and 9090 free.
Install Python 3.11+ with cryptography and put Vault 2.2.3, initdb and
pg_ctl on PATH. The release workflow pins the Linux amd64 Vault checksum
and runs the test in a loopback-only network namespace.

The test provisions a temporary PostgreSQL cluster and an in-memory TLS
Vault instance. Only the test controller holds the development root token.
The proxy receives a short-lived token scoped to signing with one Transit
key. The test verifies both signature versions, checks the old key rejects
the new signature, and counts provider audit requests across replay and
proxy restart. It rotates the key through Transit while the proxy is stopped.
Three watcher processes use separate action files. The first accepts the original
key. After rotation the second keeps the stale public key and must report a
signature verification error with zero issuances. The third accepts the new key.
Five successful Transit operations (two direct proxy requests and three watcher
actions) must match five distinct audit request IDs. The three replays must
return HTTP 409 without extra provider calls.

This exercises restart-based cutover, with a rejection interval between rotation
and configuration update. It does not demonstrate uninterrupted service.
Production key distribution and recovery still need a deployment rehearsal
with the actual issuer, workload identity and separately provisioned public key.
