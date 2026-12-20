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

The production MCP HTTP read subset uses the versioned `pf-mcp-read-v1`
sidecar policy contract, verified JWTs and the restricted tenant transaction
helper. Discovery, tool/resource listing and capsule reads each need an
explicit sidecar grant for the exact issuer, mapped internal tenant, subject
and operation. The sidecar loads `PF_MCP_READ_GRANTS` as a JSON array of
objects with `issuer`, `tenantId`, `subject`, `operation` fields. Supported
operations: discover, list_tools, list_resources, query_capsules, read_capsules.
Both services need a separately provisioned shared random 32-byte token
encoded as 64 hexadecimal characters in `PF_MCP_POLICY_TOKEN`. No default
grants or token. The sidecar trusts the ledger to verify the identity and
bind the actual operation; the caller must never receive this token.
Use loopback in a shared trust domain or HTTPS with authenticated TLS
termination and private sidecar ingress. Remote plaintext is rejected by
the ledger. This explicit allow-list is not the formal permitD policy engine.
Grants are loaded at sidecar startup; runtime revocation needs a restart.
The read policy does not authorize tool mutation, fabricated proof or audit
records, aggregate statistics, or WebSocket subscriptions. These remain
release blockers. The legacy unsupported filter fields are rejected. The
capsule resource URI is historical; results represent stored records,
not evidence of runtime activity. Quota/rate checks remain single-instance.
The bounded HTTP implementation passed native and default-image qualification
at cb465709a319019e04cf269bcc7aaf6e0a57d1d3. WebSocket RPC reuses the same
dispatcher and limiter. Upgrade requires an Authorization bearer header and
an explicit discover grant. Each text message has the exact envelope
{"type":"mcp_request","mcpRequest":<JSON-RPC request>}; no tenant selectors,
query-string tokens or binary messages. Every RPC rechecks expiry, tenant
mapping against the immutable connection identity, quota and actual policy.
Sessions expire at the earlier of JWT expiration and 15 minutes. One
outstanding RPC per connection; bounded payload, admission and connections.
No subscriptions or broadcasts are acknowledged because no real authorized
event source is integrated. Browser clients needing native WebSocket APIs
cannot set arbitrary Authorization headers; an authenticated intermediary
or separately designed browser-safe handshake is needed. This is not
full MCP transport compatibility. The corrected native and default-image
qualification at ac9783392bfab05f339e19e98f098cd9f4a895d3 passed 50/50
entrypoint controls per configuration, including WebSocket and owner refusal.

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

## Disposable Kind startup fixture

The reusable PF CI workflow runs legacy TRUST-FIRE simulations, not
production safety experiments. Its Kind ledger previously used schema push
and the administrator URL with no issuer configuration, and the hardened
entrypoint correctly refused startup (run 46266088167). The corrected
fixture migrates through a separate Job, deletes its secret and Job,
provisions an independent restricted role, and starts the image's default
production command with the serving secret only. The reserved .invalid
issuer and audience support startup/health and anonymous GraphQL rejection
only; no positive JWT, deployed issuer, TLS or real TRUST-FIRE safety
claim follows from this fixture. Fresh Kind qualification is pending.

## Strict retrieval receipt ingestion (candidate)

A separate RetrievalReceipt migration introduces an append-only, tenant-scoped
receipt table, with SELECT and INSERT RLS policies. It does not activate the
legacy AccessReceipt handlers or schema. Enable POST /receipts only via
PF_RETRIEVAL_RECEIPT_KEYS_JSON, a JSON array of {tenant, publicKey} entries:
tenant is the exact external tenant identity mapped through Tenant.auth0Id;
publicKey is canonical standard base64 of the 44-byte Ed25519 SPKI DER.
Deployers must explicitly provision trusted retrieval public keys per tenant.
The signer is trusted to assert the retrieval observation; this does not
independently prove end-user identity, result correctness or authorization.
Grant SELECT, INSERT on "RetrievalReceipt" only when enabling ingestion.
The configured startup guard requires RLS, nonownership and those grants,
and rejects UPDATE, DELETE or TRUNCATE privileges. No receipt read API exists.

The route strictly validates the signed wire format, v2 result commitment,
canonical Ed25519 signature, tenant key and timestamp (24-hour past/5-minute
future tolerance); PF_ENFORCE_DSSE has no effect on this boundary. Store
the exact canonical payload, signature and signer fingerprint after mapping
the signed external tenant in a transaction. Tenant + receipt UUID is the
idempotency identity; identical replay returns 200, initial committed insert
201, conflicting signed reuse 409. Only committed responses include
{contract:"pf-retrieval-receipt-v1",receipt_id,persisted:true}.
No trust keys means 503 for admitted requests, never implicit signature acceptance.
Before JSON parsing, signature verification or database access, a fixed-key,
in-process limiter admits at most 120 POST requests per 60-second fixed window
across all receipt producers. Excess requests return 429 with Retry-After.
Malformed and unauthorized requests consume the same budget; the limiter does
not trust forwarded addresses or unverified tenant names. This is a conservative
local overload ceiling, not a measured throughput target, distributed quota,
per-tenant fairness guarantee or a complete denial-of-service defense. An
untrusted caller reaching the route could exhaust its shared budget; deploy
behind private authenticated HTTPS ingress with separately qualified upstream
traffic controls. The budget resets on process restart and each replica has
its own budget. This is signed producer authentication, not user JWT auth.
Rotation, retention, durable retry/outbox and deployed producer trust
provisioning are separate obligations. The new native/image fixture is
pending execution.

## Bounded MCP admission and legacy signed constraints

The production MCP subset rejects any verified JWT carrying the legacy
rls_token_hash claim, including empty or malformed values, before mapping
tenant authority or invoking the sidecar. This intentionally breaks
compatibility with that token variant until a trusted claim registry and
verified interpretation are designed. The old certificate manager and
tool-signature simulation are not reactivated. HTTP discovery, RPC and
WebSocket upgrade share the same rejection path.

The production dispatcher now admits at most 64 concurrent operations
and retains at most 4096 rate-window keys, each bounded to 4096 UTF-8 bytes
and at most 100 timestamps in a monotonic 60-second window. A full live
state denies new admissions with 503; it never evicts live quota entries.
Expired keys are reclaimed under capacity pressure. Per-key rate and
tenant quota denial stays 429. A concurrency permit is released on every
dispatch exit, and a rejected concurrency admission charges no budget.
These are process-local limits after JWT verification; they do not bound
all incoming HTTP connections, issuer verification or replica-wide rates.
The exact-head native and image campaigns now expect 62 control groups,
including bounded-state transition checks and real signed legacy-token
rejection across both transports. Fresh qualification is pending.
