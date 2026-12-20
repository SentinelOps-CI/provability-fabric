# Seeded cross-service authority integration

This draft joins the exact #300 RLS predicate changes with the exact #456
database authority candidate using a two-parent integration commit. Neither
parent is promoted. The two overlapping paths are unchanged in #456 relative
to their common retrieval ancestor.

A separate disposable CI-only Compose overlay uses PostgreSQL 15 with pgvector,
seeds six retrieval rows (two tenants; public, private, mixed and unclassified
labels), and creates a distinct read-only retrieval login. The evidence runtime
login and offline migration retain their independent roles. Both services use
the same disposable database, with nonempty protected populations. Actual
database login checks require zero rows outside a tenant transaction, and
SQLSTATE 42501 for cross-service table access. HTTP cases verify independently
signed nonempty retrieval receipts, cross-service credential substitution,
tenant/label substitution, classification change without stale cache, and
persistence and continued retrieval across evidence migration replay. The
three phases retain 33 observed HTTP outcomes and exact source/run identity,
public receipt key and archive checksums; no bearer or private keys retained.

This is not production DB provisioning, a general proof of noninterference,
a production trusted ledger acknowledgment, or independent artifact producer
authentication. Both images and fixture run on a disposable CI host. The
existing separate PostgreSQL and filesystem campaigns remain mandatory.

## Consolidated-candidate qualification

The preceding description records the historical #534 campaign at
`78cdf17b2fd6f6296f2865fcb439db43759f117c` (run 46780184672).
Its fixture and probe blobs are retained in the consolidated draft #536;
the workflow additionally targets the consolidated draft's actual base.
The historical success does not qualify the consolidated revision. Require a
fresh exact-head seeded campaign alongside the separate existing gates.
No production promotion or issue acceptance is implied.
