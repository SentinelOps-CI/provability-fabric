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

The Docker image defaults to serving only. Run migrations separately
using the same immutable image reference, with the owner connection supplied
only to that one-shot job. For example, with a deployment-provisioned Docker
network, a private environment file containing the migration DATABASE_URL,
and a separate file containing the serving DATABASE_URL and JWT configuration:

```sh
docker run --rm --network "$LEDGER_NETWORK" \
  --env-file "$LEDGER_MIGRATION_ENV_FILE" \
  "$LEDGER_IMAGE" npx prisma migrate deploy

docker run --rm --network "$LEDGER_NETWORK" \
  --env-file "$LEDGER_SERVING_ENV_FILE" \
  -p 4000:4000 "$LEDGER_IMAGE"
```

Provision the serving grants after migrations and before startup. Do not
mount or inject migration credentials into the serving container. The root
and standalone Compose files explicitly use local development profiles
with disposable owner credentials; those are not production deployment
configurations. The CI Compose overlay uses actual migrations instead of
schema push. Existing external deployment manifests and production role
provisioning still need operator review.
The two Prisma models outside the active migration chain remain a separate
schema and authority obligation.
