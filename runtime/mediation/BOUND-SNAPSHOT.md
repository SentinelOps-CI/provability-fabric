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
