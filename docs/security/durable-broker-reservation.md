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
