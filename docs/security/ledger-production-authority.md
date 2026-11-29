# Ledger production authority — draft integration

This candidate separates the migration owner from the serving database login.
Apply the active Prisma migrations using an administrative connection in a
separate deployment job. Launch the compiled production entrypoint with
`DATABASE_URL` for a separately provisioned restricted login, not the migration
owner. The production entrypoint refuses privileged roles before listening.

The serving login needs USAGE on the application schema, SELECT on Tenant,
and SELECT/INSERT/UPDATE/DELETE on Capsule, PremiumQuote, UsageEvent and
TenantInvoice. It must not own the database, schema or protected tables,
have elevated role privileges, or be a member of privileged/owner roles.
Do not grant arbitrary SQL access to clients. The transaction-local settings
represent claims already verified by trusted application code.

Each top-level GraphQL resolver runs its database work inside one interactive
transaction; separate GraphQL fields are not an atomic request-wide unit.
REST operations materialize results before committing and responding. Billing
uses the same transaction client. Tenant route/body selectors are checked
against the mapped internal tenant ID.

The legacy MCP HTTP and WebSocket transports are temporarily unavailable
in this draft candidate because their authority binding is unqualified.
This is a release blocker and a compatibility impact, not an accepted
replacement for MCP functionality. Restore authenticated and scoped
transports with independent positive/negative controls before integration.

The existing Docker automatic-migration command and deployment manifests
must be migrated to separate migration and serving identities before release.
The two Prisma models outside the active migration chain remain a separate
schema and authority obligation.
