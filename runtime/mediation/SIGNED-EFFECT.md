# Signed reference effect authority

Version 2 of the reference protocol replaces shared symmetric acknowledgment
keys with distinct Ed25519 signing roles. The coordinator is configured with
a grant signing key and an actuator verification key. The actuator receives
a grant verification key and its own receipt signing key. Grant and receipt
messages have distinct signature domains. The signed grant covers an explicit
deployment identity, both public keys (via the authority digest), and every
request field. The acknowledgment covers the complete grant digest.

The two databases are explicitly provisioned, role-bound, and opened in
read/write-existing mode. Missing state is an error, not an invitation to
create an empty idempotency store. The coordinator persists the actual signed
receipt and verifies it again on committed replay. An independent verifier
with the public key checks the journal receipt; no receipt private key is
necessary. Pending reservations are never released on transport failure.

This is a reference experiment, not a production PKI or sandbox. The test
harness provisions both keys under one OS user and the subprocess transport
inherits that trust boundary. A malicious coordinator with filesystem access
could read the actuator's key. The protocol assumes trusted role processes,
immutable key provisioning, unique deployment identity and durable stores
that have not been rolled back or cloned. It does not defend against a
malicious authorized grant signer, same-user key theft, compromised actuator,
store replacement, external side effects outside the actuator, or filesystem
rollback. No key rotation, expiry, cancellation, independent classifier,
distributed transaction or production runtime red-team result is claimed.
The old HMAC experiment is preserved as a separate baseline.
