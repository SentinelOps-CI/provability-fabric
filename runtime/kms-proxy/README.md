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

The ledger reserves each verified token before contacting the provider. HTTP 409 means the grant was already consumed. HTTP 503 means clock rollback or ledger unavailability, including 65,536 active reservations. No active entry is evicted to create room. Provider failures consume the grant and return HTTP 502. Obtain a new authorization after resolving an ambiguous outcome. Reservations and the clock high-water mark persist across restarts in SQLite. An immediate write transaction commits with synchronous FULL before the provider call. Processes must share the same local file on a filesystem with reliable locking and sync. Separate hosts, database copies and restored snapshots do not share this guarantee.

### Replay storage

Set `KMS_REPLAY_DB` to an absolute path on a persistent local volume. Create an owner-only directory and run `kms-proxy --init-replay-db` once as the service account with umask 077. Initialization refuses an existing path. Normal startup refuses a missing or uninitialized database. Preserve the journal and the database together. Never initialize on every container start. Stop issuance and drain outstanding grants before switching storage. Keep issuance stopped after state loss until every prior grant has expired and the clock has been checked.

For production acceptance use a dedicated workload identity and test key with the deployment issuer and provider. Confirm the provider's audit log records one operation per grant, verify the signature against the separately provisioned key, and confirm restart persistence and provider-error handling before enabling traffic. The loopback fixtures do not qualify an external deployment.

## Egress signature format

Sign the literal ASCII prefix `provability-fabric/egress/v2/Ed25519`, one LF byte, then compact UTF-8 JSON of the typed content with recursively sorted object keys using the locked serde_json implementation. The digest covers that complete input. The signature is Ed25519 over the input itself. This is a repository-specific format. The watcher accepts standard base64 signatures or Vault Transit versioned Ed25519 responses. It verifies against the configured provider public key before counting issuance. It does not trust a key supplied inside a certificate. The signature authenticates recorded fields and does not assert that a permit was granted or that the underlying proof is valid.

The Rust certificate API now accepts a SigningKey for local signing and a trusted VerifyingKey for verification. The content digest is fallible. Legacy sig_ digests are rejected. The watcher currently logs a summary, without storing a signed certificate archive.

The production and demo profiles reject actions that declare a privacy charge without a loaded tenant budget. Both epsilon and delta must be supplied together. The in-memory budget counter is local to the watcher and is not durable across restarts.

The log cursor processes complete newline-terminated records up to 1 MiB. It recognizes observed truncation and Unix file replacement. A restart rereads the file. Truncation followed by regrowth between polls is not detectable from offsets alone. Failed actions are not automatically retried.

## Qualification

Run `cargo test --locked -p kms-proxy`. On an isolated Linux test host with TCP ports 8082 and 9090 free, Python 3.11+, cryptography and OpenSSL, run the following from the repository root.

```sh
cargo build --locked -p sidecar-watcher --bin sidecar-watcher -p kms-proxy --bin kms-proxy
python3 scripts/test_egress_signing.py
```

The test uses disposable keys, a loopback grant issuer and an HTTPS provider fixture. It expects two distinct payloads, one accepted response and one wrong-key rejection. It also checks that a missing privacy budget and an incomplete charge do not reach the issuer. Production authorization, provider configuration, operational key rotation and distributed replay protection remain deployment obligations. Unsupported encryption, decryption, verification and rotation endpoints return HTTP 501.
