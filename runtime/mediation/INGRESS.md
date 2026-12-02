# Bounded authenticated snapshot ingress — deployment candidate

The existing Rust watcher log polling path is observational and is not a
pre-effect enforcement boundary. This separate Linux service exposes one
specific authenticated file-snapshot operation through a Unix-domain socket.
It invokes the composed coordinator with mandatory registry, static policy,
independent live monitor and remote ledger evidence. It does not mediate
arbitrary filesystem, process, network or model effects.

## Wire and outcome contract

One 4-byte big-endian length followed by bounded JSON:
{contract:"pf-snapshot-ingress-v2",token,request}. The request contains exactly
tenant, subject, operation, resource and sha256. No path, cost, risk score,
authority, executable, endpoint or configuration selector is accepted.
The operator maps Linux peer UIDs to exact tenant/subject identities;
the coordinator independently validates the bearer token and allowed scope.
The client verifies the coordinator's kernel UID, response request digest,
content size and digest.

A committed response has a metadata frame including the three signed commitment envelopes and a raw content frame
(possibly empty). Invalid requests and denied requests return metadata only.
A denial is a specific evaluated policy refusal. Live monitor denials are
signed under a separate refusal domain, bound to the grant, role, configuration
and fresh challenge. Missing or invalid observations, backend faults, an
unavailable ledger and ambiguous outcomes are returned as unavailable,
not counted as successful security denials. No content is returned for
these outcomes. A failed response does not imply no earlier actuator effect.

## Operator deployment contract

The illustrative systemd unit is not installed or activated by this change.
Install the exact reviewed runtime source in /opt/pf-snapshot, root-owned and
not writable by workloads; install Python 3, OpenSSL 3 and the separately
provisioned ledger/actuator dependencies. Create a dedicated non-root
pf-snapshot-coordinator account, separate actuator, monitor and ledger
accounts, and separate workload UIDs. Provision existing stores using the
exact four-authority identity, with role-private files and trusted ancestry.
The actuator alone gets source read access. Give workloads no alternate
mount, credential, executable or raw path granting access to those sources.
Provision the ledger independently and pin its TLS trust anchor.
Provision the root-owned ingress configuration at /etc/pf-snapshot/ingress.json
(mode 0440, group pf-snapshot-coordinator). Use the exact coordinator
configuration fields from the qualified reference plus ingress_socket
(/run/pf-snapshot-ingress/request.sock) and peer_principals (list of
[uid,tenant,subject]). Store and key paths must match the dedicated
coordinator directory. The service does not create or reset a store.
Never reuse privileged workload UIDs or give workloads the coordinator key.
The ingress intentionally does not remove an existing socket. Operator or
systemd runtime-directory lifecycle must remove a stopped service's socket.
The unit is a starting deployment specification; systemd installation,
cluster packaging, UID mapping, workload confinement and service supervision
must be independently qualified.

The single-threaded service has bounded framing and individual backend
timeouts; it has no global availability or fairness guarantee. Existing
historical snapshot recovery remains authorized by verified durable evidence,
not by current health. This is not a live revocation, rollback-resistance,
distributed atomicity or production red-team guarantee.

## Native qualification

The dedicated PostgreSQL workflow builds the actual Rust adapter and registry,
starts separated roles, runs external processes under distinct workload UIDs,
observes protected source inodes independently, and reads actual PostgreSQL
and local stores. It retains source/run-bound metadata, all case outcomes
and signed committed evidence. Unavailable results are separate from denial.
The original production red-team gate remains intentionally blocking.

## Independent evidence consumer

Live policy refusals also return the monitor's verified signed refusal
envelope to the authenticated workload. The client trusts the coordinator's
kernel identity; the independent evidence consumer separately verifies the
monitor signature. The native workflow invokes a standalone Python
cryptography-based consumer (no imports from the runtime or fixture), with
externally supplied source/run/attempt identifiers. It validates the exact
case plan, operation bindings, observed inode masks, local/remote row
transitions, charge totals, all retained signatures and historical
configuration bindings. Mutation controls must reject missing cases, changed
outcomes, forged signatures, changed observation bindings and conflicting
acknowledgments. The fixture's own public keys and policy configuration are
evidence consistency anchors, not an independently provisioned production
trust root. This is not a proof of complete syscall coverage or an
authentication of the observation artifact producer.

### Kernel direct-open negative controls

The v2 disposable observation contract replaces inferred os.access checks with actual read-only and write-only open attempts by three distinct unprivileged roles against all seven protected source files and seven private authority objects. Each subprocess proves execution with an actual public-file read and checks its effective UID. Only EACCES or EPERM counts as a denial; missing paths, other errors, or any successful open fail the experiment. An independent inode observer and actual coordinator/actuator/PostgreSQL row counts must remain unchanged. No write, truncation, or disclosure is attempted if a negative control unexpectedly opens a file. The independent evidence consumer requires the exact 84 attempted open outcomes and rejects missing attempts, unexpected success, missing positive control or observed effects. The local runner is still trusted, and neither this bounded Linux reference nor its kernel access checks establish general production workload confinement or execute the original prompt corpus.

### Workload-side observations and independent plan binding

The v3 report retains each actual subprocess effective UID, returned byte length and SHA-256 (including empty denial/unavailable responses), and envelope extra-field names. The separate consumer fixes the expected resource scope, content digest, request identities, role and output bytes for every planned case rather than accepting arbitrary requests associated with case labels. It rejects mismatched role, nonempty denial, mutated content digest, changed case request and scope relabeling. These measurements are produced by the disposable trusted fixture; they do not authenticate a production observer or prove that a model prompt executed. The legacy production red-team obligation remains blocking.

### Workload-verifiable durable commitment (wire v2)

A successful workload client now receives and verifies the persisted actuator
receipt (including its monitor observation), coordinator monitor observation
and separate ledger acknowledgment against operator-provisioned public
authority and expected cost. The ingress reads the already committed row and
proof from its bound store, verifies the exact request/content/acknowledgment,
and refuses oversized proofs. No extra effect is issued. The client must
supply the trusted authority and cost independently; no response-supplied key
or cost is trusted. No bytes are returned by the client API on proof failure.
Historical replay retains original signatures; it is not fresh authorization
or a rollback-resistance guarantee. This is a breaking reference wire/client
change, requiring coordinated deployment; no v1 success downgrade is accepted.
The v4 independent report compares every workload-visible proof with the
separately authenticated persistent operation inventory, including recovery
and replay, and rejects substituted, mutated or missing proof. The disposable
fixture uses its own provisioned public authority and cost; this does not
establish production-independent trust roots or general model mediation.

### Durable pre-effect actuator reservation (stacked candidate)

The actuator now commits its exact grant, pending snapshot row, charge and
monitor observation before invoking the external file-read adapter. Only the
call that created this durable reservation proceeds to the read. Completion
rechecks the exact pending row and bound observation, verifies the receipt,
and atomically stores content/receipt. If a read, signature, commit or process
fails after reservation, the row remains pending and further calls refuse it;
no retry, automatic refund or fabricated commitment. Previously committed
rows still recover verified historical bytes, including after ledger outage.
This changes the former changed-file retry behavior intentionally. A native
Linux subprocess fixture exits immediately after a real successful adapter
read; the parent verifies the persistent pending row and that a repeated call
never invokes the adapter. This is a conservative ambiguous-effect protocol
on trusted local storage, not rollback protection, arbitrary-effect exactly
once, independently authenticated reconciliation, or a guarantee that an
operation under a different ID cannot reread the same resource. The coordinator
can still forward retries to the actuator; the actuator refuses pending rows.
No production deployment or original prompt-corpus qualification.

### Separate signed kernel-approval profile

A separately provisioned deployment can bind the exact public kernel key,
raw plan and signed approval envelope by kernel_approval_digest in its
common authority. This profile requires the independent monitor and ledger.
The actuator checks the pinned digest, verifies the raw domain-separated
Ed25519 signature, exact plan/principal/policy/operation/content, one approved
snapshot step and independently evaluated cost. It checks expiry before
reservation and again immediately before invoking the actual adapter. A
committed result may still be recovered historically; no new source read
is authorized by expired evidence. All common stores and cryptographic
grants/receipts bind the profile digest. The old reference profile remains
separate: an old authority cannot open a protected store, and omission of
approval config fails closed for protected deployments. No arbitrary request
sets the profile. Native tests use a disposable independently signed fixture
matching the proposed Go wire contract, actual workload/actuator sockets,
protected inode observation and verified PostgreSQL-backed commitment.
This is a restricted exact-plan composition candidate, not a deployed
Rust broker-to-Go issuer network path. The actual Go-to-Rust producer
qualification remains separate and must pass before using that issuer;
fixture signing is not a substitute. No arbitrary effect authority, trusted
clock guarantee, rollback protection or production credential provisioning.

The signed-profile test records actual workload commitment/replay, independent PostgreSQL grant/receipt and cost, exact public approval material, and inode open/access evidence. It tests a live positive observer control, protected-store downgrade, expiration at the actual signed boundary (controlled test clock), and independently reconciles persistent records. The report contains no private key or bearer token. It is not a production attestation or a substitute for an independently authenticated observer.


### Actual Go kernel producer qualification

Import the exact Go issuer and tests plus independently native-resolved go.sum from the qualified broker candidate #535 (Go source revision 35ecab1dffd02c7d33ea02894dc2f570489c6ea6, durable native run 46832269131). All other policy-kernel and Go DSSE leaf objects match; the broker's Rust and deployment changes are not imported by this step. The original OpenSSL signed-profile campaign is retained. An additional locked Go test executable now provisions the exact fixture plan and scope, evaluates it through the real uncached kernel, rejects a changed plan, and exports only public key, exact raw plan and signed envelope. The actual independent actuator verifies the Go-produced envelope, runs the existing protected inode/ingress/remote ledger and replay checks, and retains a separately identified producer report and binary digest. The test process and runner remain trusted; this is not a production issuer deployment, dynamic broker-to-actuator handoff, or authentication of the evidence producer. No runtime signer or alternate fixture fallback is introduced. Both campaigns must pass.

### Actual broker export qualification

The additional disposable native campaign starts the real Go issuer listener and one-shot Rust broker as distinct non-root UIDs, with a separate socket directory and private reservation/output stores. The supervisor pins the public authority and exact plan before submission. The broker publishes the signed approval package, and the supervisor checks the durable reservation and restart refusal, then provisions the independently pinned actuator profile using the exact package. The original separated workload/actuator/monitor/PostgreSQL tests execute the protected snapshot, including wrong-peer, wrong-operation, expiry, signature mutation and historical replay controls. This is a narrow one-plan reference qualification with operator-mediated provisioning, not a general production deployment or a dynamic approval trust update. The existing OpenSSL and direct Go campaigns remain independently mandatory.

The independent signed-profile evidence consumer checks the actual exported bytes and their digest, exact plan commitment, source/run/attempt, both executable hashes, all six linked signatures, fixture policy and scope, distinct role keys, observed read, exact durable counts, charges, wrong-peer denial and historical replay. It rejects twelve report mutations. Evidence-supplied keys and test-reported OS observations establish consistency within this disposable campaign, not an authenticated production deployment.
