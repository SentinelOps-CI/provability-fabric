# Tool broker — signed approval candidate

The standalone Rust broker is a one-shot, authorization-only client. It is not a general execution service, an approval issuer, or a production mediation boundary. It verifies a separately configured Go issuer's signed response to an exact plan. It does not execute protected effects, restore approvals after restart, or start under the default or full Compose profiles.

## Configuration

All authority and persistence inputs are mandatory; none have a default. Set these independently of workload requests:

| Variable | Contract |
|---|---|
| PF_KERNEL_APPROVAL_SOCKET | Absolute Linux Unix socket path |
| PF_KERNEL_APPROVAL_UID | Expected non-root issuer UID |
| PF_KERNEL_APPROVAL_PUBLIC_HEX | Pinned raw Ed25519 public key, lowercase hex |
| PF_KERNEL_APPROVAL_DEPLOYMENT | Expected deployment identifier |
| PF_KERNEL_APPROVAL_POLICY_SHA256 | Pinned policy digest, lowercase hex |
| PF_KERNEL_APPROVAL_TENANT | Expected tenant |
| PF_KERNEL_APPROVAL_SUBJECT | Expected subject |
| PF_BROKER_PLAN_FILE | Exact independently approved plan file |
| PF_BROKER_RESERVATION_DIR | Pre-provisioned private local directory |
| PF_BROKER_RESERVATION_ID | Expected independently provisioned store identity, lowercase hex |

The process verifies the peer UID before transmitting bounded plan bytes, reserves the plan ID durably before requesting approval, and independently verifies the signed envelope and exact request binding. No unsigned response or HTTP fallback is supported. A consumed plan ID is never automatically refunded or restored. The issuer library and bounded Go connection handler exist, with an actual native cross-process test, but a production issuer listener and separately qualified role isolation are outstanding. Do not run a production deployment based on the disposable same-UID fixture.

After the operator has provisioned all authority and persistence inputs, the locked candidate binary can be invoked from the repository root:

```sh
cargo run --locked -p tool-broker
```

Its successful output is approval only, with effect_status=not_executed. Nonzero exit means the approval exchange did not complete successfully. It does not establish that a consumed reservation was rolled back.

The independent image build is retained:

```sh
docker build -f runtime/tool-broker/Dockerfile .
```

This does not provision the issuer, storage, workload isolation or private authority. The image has no default approval endpoint and must not be started as an unattended service.

## Native qualification

```sh
cargo test --locked -p tool-broker
cargo check --locked -p tool-broker
(cd core/policy-kernel && go test -mod=readonly -count=1 -run '^TestBoundApprovalActualKernel$' -v .)
```

The dedicated durable-broker workflow additionally runs the actual signed Go-to-Rust interoperability and live socket tests. The rate-limit and approval-state components are still tested, including Lean transition correspondence in the independent approval-state workflow. Their local state does not prove a production effect, durable human approval or distributed rate limiting. Historical descriptions remain available in Git history.

See [durable broker reservation](../../docs/security/durable-broker-reservation.md) for the threat model, residual assumptions and exact qualification scope.

Apache-2.0.

### Explicit operator handoff

Optional `PF_BROKER_APPROVAL_OUT` names an absolute, previously absent file in a separately provisioned private local directory, not the reservation store. The broker exports only a verified positive approval package (public key, exact plan bytes as unpadded base64url, signed envelope); it does not issue a new authorization. Publication uses exclusive creation, file synchronization and parent-directory synchronization, with a snapshot-specific 8192-byte bound. An unsuccessful or interrupted publication consumes the original plan ID and must not be retried automatically. The plan may contain confidential application metadata: protect the output directory and do not upload real packages to logs or shared artifacts. The operator must independently provision the actuator's pinned approval digest and public authority. The package is not a proof of execution, rollback resistance or an automatically trusted grant.

The separate Linux host candidate is built with `(cd core/policy-kernel && go build -mod=readonly ./cmd/pf-bound-issuer)`. It accepts only an explicitly provisioned root-owned configuration, exact plan and separately pinned Ed25519 signer. See the host contract in the durable reservation document. The host does not deploy itself or authorize effects. Native qualification of the new executable and deployment integration are outstanding.
