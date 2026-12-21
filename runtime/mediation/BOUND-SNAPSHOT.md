# Principal-bound actual snapshot reference

This experiment composes the signed reference authority with the actual
seccomp-enabled Rust file-read CLI, not a simulated read. Exact allow-list
tuples bind tenant, subject, resource identifier and SHA-256. The signed grant
also binds the operation and deployment/key/scope identity. The actuator maps
the resource to a trusted operator-provisioned relative path and commits the
verified bytes and signed receipt in an existing-only SQLite store. The
coordinator reserves before dispatch and releases bytes only after durable
receipt verification and storage. Replays retrieve the committed snapshot,
including after loss of acknowledgment, rather than reopening a changed file.

Scope: same-user trusted roles in this experiment; prior distinct-UID
qualification covers the previous debit protocol only. The resource map,
root ancestry, executable, credentials, database and role keys are trusted.
The Rust effect registry is not invoked by this reference allow-list. There
is no budget/spam/assumption composition, remote ledger, rollback protection,
general filesystem isolation, delivery acknowledgment or production
authorization. A read before a failed commit is not rollbackable; repeated
reads before first commit are possible. The 64 KiB result bound is not a
general transport or memory bound against a malicious executable. Keep #502
and the legacy runtime red-team gate blocked.

## Distinct-role transport extension

The separate Linux qualification starts a real actuator and per-request
coordinator under different unprivileged UIDs, with independent key/store
directories, a root-provisioned source file readable only by the actuator
group, and read-only program files. Both ends verify SO_PEERCRED. Each
connection accepts one bounded grant, then returns a bounded signed receipt
and a raw content frame of at most 64 KiB. The coordinator still independently
verifies and durably records the response before returning content. Tests
cover full-size content, wrong peer UID in both directions, a valid signature
outside the permitted scope, oversized request framing and lost-ack recovery
after source deletion. Native qualification is required.

This is a local disposable trust-boundary experiment; root, kernel, operator,
trusted role code, socket directory and file ancestry are in the trusted base.
It does not establish general sandboxing, availability, revocation, policy
budget composition, remote deployment identity, or production mediation.

## Static Rust registry composition

The isolated socket now requires a pinned registry identity and exact lexical
resource-map digest in the signed authority and durable store identity.
The actuator verifies the registry bytes and invokes the actual sidecar
EffectsAllowList implementation with FileRead and the exact mapped absolute
path before the file adapter or actuator transaction. Unknown resources,
wrong types, unevaluated constraints and invalid policy bytes refuse. Static
policy disallows expiring entries, because committed coordinator replay
returns the previously authorized snapshot; it is not a current-policy
revocation check. Existing same-user reference remains a separate legacy
experiment, not the registry-qualified isolated transport.

The gate executable, role configuration, keys, root ancestry and stores are
trusted and operator-provisioned. The logical resource map is pinned, not a
general mount-identity or filesystem confinement proof. No budget/spam/
assumption integration, remote ledger, rollback resistance, or production
red-team claim. Native qualification pending.

## Static policy-state and independent accounting extension

The isolated transport also requires an immutable policy digest in its
deployment authority. Exact operator-provisioned scope facts specify an
integer cost, spam score in ppm, assumption epoch and assumption validity.
The client supplies none of these fields. Both roles independently validate
complete policy coverage, digest, assumption state and spam threshold.
Each role uses its own SQLite BEGIN IMMEDIATE transaction and charge table:
coordinator charges pending and committed operations, actuator charges only
committed snapshots. A failed adapter transaction rolls back its actuator
charge; an uncertain coordinator reservation is never automatically refunded.
Identical operation replay does not charge again; conflicts refuse.

This is a static, finite reference policy, not a production classifier,
live assumption monitor, monetary accounting system or revocation mechanism.
A trusted operator must independently establish the facts and bind them to
the authority. Both role stores, keys and code are trusted; rollback of
either store is outside the model. The existing same-user legacy reference
is retained separately. Tests target concurrent budget exhaustion, independent
actuator denial of validly signed out-of-policy/over-budget grants, tenant
isolation, tampered policy and lost-ack recovery. Native qualification pending.

## Independent disposable effect observations

A privileged fixture observer watches the actual provisioned source inodes
using Linux inotify; each watch is calibrated with a root read and drained
before serial operations. The observer rejects lost watches or queue overflow.
Positive operations require observed OPEN and ACCESS masks and an independent
committed store row. Denied credential, signed principal, registry, assumption,
spam and budget cases require no observed source access and unchanged actuator
rows/charges. Replay requires no additional source access or charge.
The fixture reads both SQLite stores independently, verifies signed receipt
payloads and exact content commitments, and retains a run/source-bound report.
This does not count syscalls exactly (inotify coalesces events), authenticate
an individual syscall's actor, prove absence of effects outside watched inodes,
or independently establish production provenance. Fixture root, kernel, roles,
keys and stable inodes remain trusted. No remote ledger or production red-team
qualification follows. Native qualification pending.

## Separate network ledger reference

An optional ledger public key binds a third signing authority into the
deployment and both SQLite identities. Ledger-bound coordinator disclosure
requires a durable, independently signed acknowledgment of the exact grant,
actuator receipt envelope and provisioned cost. The coordinator atomically
stores the verified acknowledgment with its local committed snapshot. On
recovery it verifies the stored acknowledgment before returning content.

The reference ledger process listens on loopback TLS/TCP, verifies paired
Ed25519 grant/receipt signatures against operator-provisioned keys, validates
scope and static policy, and checks its own database identity. It uses a
restricted PostgreSQL login and parameterized queries, append-only entries,
per-tenant transaction advisory locking and synchronous_commit=on. It signs
only after a successful database commit. Exact replay is idempotent; conflicting
replay refuses. Lost or forged acknowledgments leave coordinator reservations
pending. The actuator can have committed before the ledger is available.

This is an isolated experimental PostgreSQL ledger service, not the existing
production ledger API. TLS authenticates the server; paired envelopes
authenticate evidence, not a unique network client. Metadata only, no
snapshot bytes are sent. The ledger trusts the actuator receipt as an assertion
of execution, not an independent observation of the filesystem. Root, roles,
code, TLS and signing key provisioning, and database administration are
trusted. No rollback resistance, distributed atomic commit, HA, live
revocation or production release claim. Native qualification pending.

## Independent live admission extension

An optional separately provisioned Ed25519 monitor key and configuration
digest bind a further authority into the deployment. New coordinator
reservations and new actuator effects independently obtain a nonce-bound,
role-bound observation over a kernel-UID-authenticated local socket. The
monitor validates the actual signed grant, pinned scope and static policy.
It reads a bounded root-owned regular state file (no final symlink), checks
the expected epoch, positive health value and observation freshness, and
counts distinct admitted operations per tenant over a monotonic sliding
window in its own durable SQLite store. Same operation is counted once
within the window, including the two role checks. Boot identity and monotonic
regression are checked. Admission is conservative: lost responses and
subsequent execution failure do not refund a monitor admission.
The monitor signs only after its admission transaction commits. Each role
verifies the response against its independently generated nonce, grant,
role, authority and short response deadline, and persists the observation
atomically with its local reservation or effect. Historical replay checks
the stored signature, not present health or rate. Pending operations still
need a fresh actuator observation if the actuator has no committed effect.

This is measured operation-attempt intensity, not a semantic spam score.
The state file records an external trusted operator's observation; the
monitor verifies the record, not the underlying truth. Root ancestry,
operator publication, clock, monitor code and keys, local store integrity
and the kernel are trusted. There is a time-of-check/use interval between
monitor approval and the read. No live revocation of historical snapshots,
rollback protection, remote observation receipt binding, or production
safety claim. The static policy remains enforced. This extension is
optional and distinct from the previous reference. Native pending.

The PostgreSQL qualification also exercises a composed four-role fixture.
It independently observes source access, monitor admission records, both
local observations/commitments and remote PostgreSQL evidence. An unhealthy
source prevents new execution; ledger outage after a successful live
admission and actual read prevents disclosure. Recovery of the already
committed actuator effect needs its historical monitor evidence and a real
ledger acknowledgment, but does not create another admission or reread the
file. After durable acknowledgment, cached disclosure is historical even
when both services are unavailable. The ledger still does not verify the
monitor observation itself: this is composition at the coordinator/actuator
boundary, not a remotely verifiable dynamic-policy proof.

## Remote verification of dynamic evidence

The monitor-enabled deployment identity now includes an explicit
bound-observations-v1 evidence contract. Fresh stores must be provisioned;
old monitor identities and receipts are not silently accepted. The actuator
signs its exact independently authenticated observation inside its receipt.
The coordinator sends its separately stored signed observation to the ledger
alongside that receipt and grant. The ledger independently provisions and
validates the monitor configuration, verifies both monitor signatures, exact
grant, role, configuration, epoch, rate limit, historical freshness interval,
challenge distinction and issue order. PostgreSQL retains the full coordinator
envelope and the full actuator envelope inside the receipt. Conflicting
evidence for an already committed operation refuses. The signed acknowledgment
binds the coordinator envelope digest and receipt digest (therefore both
observations); cached local disclosure verifies that binding. No monitor-free
reference is forced to supply observations.

Historical validation does not establish current policy health or independent
truth of the original observation. The remote ledger trusts the monitor's
signed admitted count and the actuator's signed commitment; it does not
recompute the monotonic history or establish atomicity with the external
source. Native qualification pending.
