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

POST /kms/sign accepts operation equal to sign, key_id, data, and attestation_token. The envelope contains the original JSON string in token, the standard padded base64 Ed25519 signature in signature, and matching pod_identity, policy_hash and timestamp. The sidecar reads ATTESTATION_TOKEN and ATTESTATION_SIG. Static environment variables only support a single payload during the validity window. Continuous operation needs a grant delivery integration. The repository does not provision an issuer.

Future grants and grants at least 60 seconds old are rejected. Repetition of the identical authorized payload within that window is possible. There is no single-use guarantee. HTTP 501 indicates unsupported encryption, decryption, verification or rotation. HTTP 502 indicates provider failure. No simulated result is returned.

Run `cargo test --locked -p kms-proxy` at the workspace root. Local tests use a fixture issuer. Live issuer and provider checks remain deployment obligations.
