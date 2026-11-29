# Retrieval receipt persistence qualification (candidate)

The integration campaign uses the real Rust retrieval binary and the real
compiled production Node ledger, with separate database roles and databases
on disposable pgvector PostgreSQL. The active ledger migrations run under
the fixture owner. Only public receipt keys are given to the ledger; the
retrieval issuer is separate from both independently generated producer keys.
Tenant A and B use distinct producer keys. The actual result commitment and
receipt signature are checked independently by Python and OpenSSL. The owner
observes the exact persisted canonical payload, signature, mapped tenant and
key fingerprint after each admitted query.

Negative controls: valid tenant-B capability presented through tenant-A
producer, tampered signed receipt, revoked ledger INSERT privilege, direct
unscoped SELECT, ledger outage. Required delivery must withhold results on
failure. After ledger restart, exact replay must acknowledge the original
record, leave the rows unchanged and permit fresh delivery. A scoped direct
database SELECT must expose only its own receipt.

The loopback fixture tests neither externally provisioned HTTPS nor a deployed
issuer. Producer signatures authenticate assertions, not independent proof
of the retrieval operation. No exactly-once execution or retry/outbox claim.
The experiment passed at 9d16f20c9340b374e347216259b82009da26e62c,
run 46274492653, job 141382567141. Both actual cross-service control
groups passed: exact persisted bytes, cross-tenant signer and database
denials, direct RLS, outage withholding, restart persistence, exact replay
and recovered delivery. These are exact-revision disposable fixture results,
not deployed trust or TLS certification.
