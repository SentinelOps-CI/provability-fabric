# Multi-tenant ledger and Kubernetes authorization

This document describes the qualified boundaries of the consolidated security
candidate, not a deployment-wide guarantee. See
[production ledger authority](../security/ledger-production-authority.md)
for operator configuration and the supported production API subset.

## Ledger identity and isolation

The production entrypoint validates signed RS256 JWTs against the configured
issuer, audience and JWKS endpoint. An external tenant claim maps to an
internal Tenant identity. The serving database login is independently
provisioned, is not the migration owner, and must lack privileged roles and
RLS bypass. The migration owner connection is used only for migrations.

The active migration
[runtime/ledger/prisma/migrations/20261129121000_tenant_row_policies/migration.sql](https://github.com/SentinelOps-CI/provability-fabric/blob/1f48f6869ae6672dd88cd06791fc91dd10b60d8d/runtime/ledger/prisma/migrations/20261129121000_tenant_row_policies/migration.sql)
enables RLS on Tenant, Capsule, PremiumQuote, UsageEvent and TenantInvoice.
A separate active migration protects RetrievalReceipt. Trusted application
code establishes tenant context transaction-locally on the same connection
as protected queries. The transaction helper uses app.external_tenant_id
during tenant mapping and app.tenant_id for the mapped internal tenant.
These settings are not authentication in themselves: arbitrary SQL access
using the serving login is outside the client threat model and must not be
granted. Tenant ownership relationships and parameterized operations are
separate controls.

Production GraphQL fields execute within individual tenant transactions;
multiple fields are not a request-wide atomic transaction. REST and the
limited production MCP subset have distinct admission boundaries. Local
development profiles and disposable fixtures must not be deployed as
production authority configurations.

## Kubernetes authorization

The enforcement chart uses a dedicated admission service account and
disables automatic service-account token mounting. The qualified RBAC
fixture tests that actual account in a disposable Kind cluster. It obtains
a genuine short-lived TokenRequest credential, constructs an isolated
kubeconfig, confirms the principal identity, and verifies access denial
against independently created secrets. A temporary exact grant admits
the intended secret; removing the grant restores denial. The fixture
does not establish tenant-facing Kubernetes namespace authorization or
authorization of all workload service accounts.

## Qualification

Use the [Ledger native GraphQL entrypoints workflow](https://github.com/SentinelOps-CI/provability-fabric/blob/1f48f6869ae6672dd88cd06791fc91dd10b60d8d/.github/workflows/ledger-native-graphql-entrypoints.yml)
and [RBAC Test workflow](https://github.com/SentinelOps-CI/provability-fabric/blob/1f48f6869ae6672dd88cd06791fc91dd10b60d8d/.github/workflows/rbac-test.yaml). These
exercise actual deployment migrations, restricted PostgreSQL login, real
signed credentials from an independent disposable issuer, seeded positive
and negative tenant controls, native and default-image production entrypoints,
and Kubernetes account authorization. The PostgreSQL mutation control
disables RLS only on the disposable fixture table, observes the foreign row,
restores RLS, and confirms denial again.

The native scripts are
[qualify-tenant-rls.mjs](https://github.com/SentinelOps-CI/provability-fabric/blob/1f48f6869ae6672dd88cd06791fc91dd10b60d8d/runtime/ledger/tests/qualify-tenant-rls.mjs),
[qualify-native-graphql-entrypoints.mjs](https://github.com/SentinelOps-CI/provability-fabric/blob/1f48f6869ae6672dd88cd06791fc91dd10b60d8d/runtime/ledger/tests/qualify-native-graphql-entrypoints.mjs)
and [qualify_admission_rbac.sh](https://github.com/SentinelOps-CI/provability-fabric/blob/1f48f6869ae6672dd88cd06791fc91dd10b60d8d/tools/ci/qualify_admission_rbac.sh).
Run them through their provisioning workflows, not against live tenant data.
The old simulated-JWT script is retired because generic authentication
failure does not establish tenant isolation or SQL injection prevention.

The evidence is scoped to exact tested revisions and disposable configurations.
No claim of SOC 2, GDPR, HIPAA or FedRAMP compliance or certification follows.
Production deployment configuration, operator provisioning, all ingress paths,
and release authorization remain independent obligations.
