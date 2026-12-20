# Durable broker plan reservation — narrow candidate

The standalone broker still has no qualified effect adapter. This candidate
changes only its admission lifetime and replay containment, not execution.

A separately provisioned private directory on a trusted local filesystem
contains a 64-lowercase-hex identity followed by newline in an owner-private
regular file named identity, and an existing owner-private writer.lock file.
Set PF_BROKER_RESERVATION_DIR and PF_BROKER_RESERVATION_ID independently.
The broker never creates the directory or identity, resets it, removes a
reservation, or recovers approval from disk. Run as the dedicated directory
owner. The operator must protect all ancestor directories and mount identity
against substitution, rollback and untrusted modification. Do not place this
store on network filesystems or ephemeral container storage.

A single exclusive writer lock is held for the process lifetime. A plan ID
is consumed by exclusive file creation, followed by a commitment to the
exact submitted plan bytes, file fsync and directory fsync, before the kernel
approval request is sent. An interrupted or partial tombstone is consumed.
A failed synchronization blocks approval; no automatic retry or deletion.
Restart loses all approvals but retains consumed IDs. There is no recovered
authorization from historical disk records. Within one process, approval
eligibility expires five minutes after submission starts (monotonic time);
no effect adapter is enabled. The current process-local cap of 4096 and
new lifetime cap of 65536 reservations fail closed on exhaustion. Capacity,
time and single-writer availability are conservative candidate choices,
not production requirements. Do not rotate/reset the store as a workaround.

This is not a durable per-effect exactly-once protocol, a distributed lock,
a power-loss/rollback guarantee, or an authenticated kernel decision. The
sidecar broker remains process-local. The effect adapter must later bind
authenticated principal, approval signature and expiry, step identity and
a durable effect reservation/commit/reconciliation record. The demo binary
requires a pre-provisioned store and its fixed demo ID is consumed after
first submission; it is not a production service. Native tests exercise
reopen, concurrent reservation, partial tombstone and abrupt process exit
(not simulated disk power loss). No production state is touched.

The broker-level test exercises its real persistent reservation hook across
reopen, verifies a fresh ID remains available, and verifies that no approval
is reconstructed. The input bound is checked before JSON parsing; expiry is
also checked after throttling and receipt verification before the candidate
returns authorization-only. These tests do not send a kernel approval request.

## Independent signed approval candidate

The standalone demo broker now requires separately pinned deployment, policy SHA256, tenant, subject and Ed25519 raw public key via PF_KERNEL_APPROVAL_DEPLOYMENT, PF_KERNEL_APPROVAL_POLICY_SHA256, PF_KERNEL_APPROVAL_TENANT, PF_KERNEL_APPROVAL_SUBJECT and PF_KERNEL_APPROVAL_PUBLIC_HEX. Its configured single principal is an operator assumption, not a network authentication service. It refuses duplicate JSON fields (including nested fields), tenant aliases, oversized request/response and absent trust policy. The kernel response must be a strict two-field envelope containing canonical unpadded base64url payload bytes and lowercase hex Ed25519 signature over PF-KERNEL-APPROVAL-V1 followed by a zero byte and exact payload. Signed claims bind contract, deployment, policy_sha256, tenant, subject, plan_id, plan_sha256 (exact submitted bytes), issued_at, expires_at and the complete typed decision. The broker checks issuance after submission start, expiry within 300 seconds, exact approved steps and receipt principal consistency. Legacy unsigned responses are refused; no receipt opt-out affects this signature. The kernel has not yet implemented the signer; no positive production submission is expected. The local monotonic eligibility is capped by the signed expiry; trusted clock and key provisioning remain assumptions. Tests use actual OpenSSL fixture signatures, wrong authority, mutated bindings, arguments, chronology and duplicate fields. No effect adapter, production keys or deploy action.

### Actual Go issuer (restricted operator-bound plan)

The new kernel library issues the exact Rust-consumable signed envelope only after evaluating an independently pinned, canonical typed plan through the actual uncached Kernel.ApprovePlan. It supports one snapshot step and operator-pinned tenant, subject, policy/system hashes, resource, content hash, operation and budget; caller capability lists alone cannot authorize arbitrary plans. The exact raw plan digest is provisioned separately. The signer is supplied by the trusted host, not the request; no network endpoint, general signing API, automatic approval issuance, durable per-effect transition or production credential is deployed. The signed lifetime is bounded by the original plan and five minutes. The dedicated native Go test creates a disposable key, verifies refusal and mutation cases and emits only public fixture bytes, then the actual Rust verifier consumes that envelope and rejects tampering/expiry. The existing cached fast path is deliberately excluded; it uses PlanID as a cache hash and requires a separate authority redesign. This library is not an authentication service or general policy refinement proof.

Run 46791606419 failed before Go compilation: missing cespare/xxhash/v2 v2.2.0 go.mod checksum. An isolated native checksum-resolution experiment now retains the old/new sums, full module inventory, public-checksum resolver metadata and actual Go test results; it rejects a changed go.mod or removed/replaced old checksum. The original tracked locked cross-language gate is retained, and must still reject until the exact qualified sums are independently imported. No unchecked module graph is accepted.


Native archive 15562948666 from run 46794725543 at 28a87fa6d21a05c0f79f57347886b022b1e9d4dd was independently rehashed (archive SHA256 4b4b0287c7dc5e3e42edd46df1db19d0b37885e091fcf63a7b7a1ca657b059ea). The prior go.mod and go.sum blob identities match the tracked baseline; go.mod is unchanged, 32 checksums were added and none removed or replaced. The actual isolated Go issuer test passed, and go mod verify reported all modules verified. Import only the exact native go.sum (SHA256 c7bcea92d08cd994dbc0d4558bb243e871a628d93c59b7648635cb95ba6ed034, Git blob 07ce9d10a18ac5ca0281e62754ddb81e944fcb7e). Subsequent isolated resolution must be byte-stable; original locked Go-to-Rust and durable replay tests remain mandatory. No claim that the cross-language test has passed on the imported revision or that production transport exists.


### Bounded Linux issuer transport candidate

The Go connection handler accepts one framed exact plan, authenticates the peer via SO_PEERCRED before reading, and requires EOF before evaluation/signing. The Rust broker checks the issuer UID before transmitting the plan and independently verifies the signed envelope. Both sides bound message sizes and framing time. The previous HTTP submission path is replaced; the one-shot binary requires PF_BROKER_PLAN_FILE, PF_KERNEL_APPROVAL_SOCKET and PF_KERNEL_APPROVAL_UID plus the existing durable reservation and independent authority configuration. It reports approval only and executes no effects. The native fixture runs the real Go issuer with an in-memory disposable signing key in a separate process, exercises wrong server UID, modified plan, actual broker submission, signature verification and durable replay across reopen. The fixture uses a common runner UID: it is not evidence of separate production UID confinement. A production listener host, distinct-UID deployment, independent signing key provisioning and the protected effect adapter remain separate obligations. No production release or effect execution is authorized.

The live native case plan additionally fixes both peer-UID mismatch outcomes, modified exact plan refusal, zero/oversized/truncated/trailing request refusals and one positive submission. The Go server checks the specific error for each negative control and checks for extra connections after approval. The Linux handler uses the standard-library peer credential interface; non-Linux builds retain the original issuer tests but refuse the live Linux fixture. This remains same-UID test evidence, not deployed role isolation.

### Durable approval export boundary

The verified broker submission now yields an optional public verification package only for a positive signed decision. The one-shot client can publish it to a separately provisioned private output directory via PF_BROKER_APPROVAL_OUT. The package retains exact plan bytes and the actual verified envelope, not a re-signed or reconstructed decision. Exclusive creation, file fsync and directory fsync prevent replacement by a retry on the assumed trusted local filesystem. Interrupted writes are ambiguous; no deletion, refund or recovery of approval is attempted. The independently pinned snapshot profile must still verify the package, scope, cost and freshness. Publication does not imply current eligibility at consumption time. Native transport tests export and independently reverify actual Go-signed material; the separate storage test checks size limits, exclusive creation and existing-file preservation. No effect adapter, production deployment or raw signing key export.

### Restricted issuer listener lifecycle

The Linux ServeBoundApproval entry point consumes a pre-bound filesystem Unix listener and an independently constructed BoundApprovalIssuer. It refuses root or same-UID broker/issuer configuration, accepts requests sequentially, bounds connection attempts to 64 and listener lifetime to five minutes, closes connections and the listener, and terminates after one successfully written signed envelope. It does not claim client receipt. The operator must protect socket ancestry, provision the signer and scope, and supervise the listener; socket cancellation does not interrupt an arbitrary blocking signer. Native lifecycle tests use disposable same-UID transport through the internal helper and separately assert rejection by the public distinct-UID entry point. A positive separate-UID production deployment, secure signer provisioning and general service operation are still unqualified. No private key storage or deployment configuration is added.

### Orderly writer-lock release

The exclusive writer lock uses an RAII guard that explicitly releases the Linux file lock before closing its descriptor, including construction failures after acquisition. A duplicated descriptor can otherwise retain the underlying open file description during concurrent subprocess creation. The native regression holds a live duplicate while the original store is dropped, verifies immediate reopening, preserves consumed IDs and confirms that the new writer still excludes contenders. Abrupt termination still relies on kernel descriptor cleanup; there is no retry or lock stealing. The dedicated campaign retains serialized tests and adds the ordinary parallel suite.

### Provisioned issuer host candidate

The Linux command core/policy-kernel/cmd/pf-bound-issuer hosts the existing one-plan issuer with an explicit operator-supplied configuration. The configuration and plan must be root-owned regular single-link files, mode no broader than 0640; the PKCS8 Ed25519 signer must be issuer-owned, mode no broader than 0600, and match an independently pinned lowercase raw public key. File reads are bounded and reject terminal symlinks and hardlinks. The canonical typed configuration JSON is the exact compact encoding of the command's config struct (one final newline permitted); fields include policy, plan_file, key_file, public_hex, socket and broker_uid. Paths are absolute; the dedicated non-root issuer binds a previously absent socket in its private, non-group-writable directory. The operator must provision group membership, stable trusted ancestor directories, private key custody, policy/plan and broker peer UID independently. Socket access does not replace SO_PEERCRED. No fallback key, key generation, generic signing endpoint, effect execution or deployment is added. The host is one-shot, not a durable issuer replay store; the broker reservation and downstream effect controls remain necessary. No restart automation is configured. The file backend is not KMS/HSM or independent production trust evidence. Native host tests and compilation are required; distinct-role integration of this executable remains outstanding.

### Provisioned executable full-path qualification

The existing disposable PostgreSQL campaign retains its three preceding profiles and adds a fourth using the actual locked pf-bound-issuer executable, not a test process serving the approval socket. A Go fixture emits only canonical plan bytes and scope; the supervisor separately provisions an Ed25519 PKCS8 key, pinned public key, root-owned plan/config, issuer/broker UID separation and private socket directory. Actual startup refusal is required for a wrong public pin and an overly permissive private-key mode before the valid path. The existing actual broker export/replay, snapshot, monitor and PostgreSQL commitment controls are retained. The independent verifier requires the externally selected producer profile and binary digests and rejects missing provisioning-refusal observations. Fixture-supplied keys and observations do not establish independent production custody or a production workload campaign. Fresh qualification required.
