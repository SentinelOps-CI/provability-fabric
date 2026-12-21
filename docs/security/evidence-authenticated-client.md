# Authenticated evidence client migration

The strict evidence service accepts independently provisioned per-principal
credentials. The CLI search migration is an explicit new client path:

```sh
pf cert search --evidence-url https://evidence.example.invalid \
  --credential-file /operator/provisioned/token --tenant tenant-a --json
```

The credential file contains the canonical unpadded base64url encoding of
32 random bytes and optionally a final LF. It must be in an operator-controlled
location. The client never attaches it to unrelated platform endpoints, does
not follow redirects, disables ambient HTTP proxies, and uses ordinary
certificate and hostname verification for HTTPS. Literal loopback HTTP is
available only with the explicit disposable-test flag. No credential
configuration is passed in the URL or printed in diagnostics.

The historical gateway path is preserved when no new flags are supplied;
it is not a fallback after any authenticated failure. Browser console
credential mediation, packet export (currently unavailable), server-side
signing, and deployed TLS/role provisioning are separate migration
obligations. This client path does not establish production compatibility.

## Live PostgreSQL qualification

The dedicated campaign builds the exact CLI and service, migrates a disposable
PostgreSQL 16 schema, provisions a restricted runtime role, creates separate
tenant credentials and seeds two unsigned records through real HTTP storage.
Four authorized CLI searches must return exactly their tenant record. Cross-
tenant requests, a write-only credential, an invalid credential and implicit
HTTP must fail. The database administrator independently checks two persisted
rows and zero rows for the restricted role outside a tenant transaction.
Credentials remain temporary. This is loopback interoperability evidence,
not deployed TLS, browser mediation or production provisioning.

## Disposable TLS qualification

The combined candidate extends the real CLI/PostgreSQL fixture with a separately generated trusted CA, unrelated CA, and an IP-bound TLS certificate on a fixed loopback reverse proxy. Verify two successful tenant searches, cross-tenant and invalid-token rejection after TLS admission, and untrusted CA and hostname mismatch rejection before any HTTP forwarding. The actual CLI uses normal system-root/hostname verification, with a disposable per-process root bundle; no insecure TLS flag or global trust change. The proxy forwards only search to the independently seeded evidence service. This tests client-to-fixture TLS and the actual restricted service, not the deployed reverse proxy, internal TLS, production CA provisioning or browser identity. Native qualification pending.

## Deployment caller inventory (main 5c154b92)

The browser console uses a shared Axios instance with only Content-Type and X-Requested-With; it calls evidence search, certificate detail, validation and compliance packet routes without per-principal credential mediation. The API gateway routes evidence and compliance via NewSingleHostReverseProxy; it is not an issuer or a tenant identity provider. The root Compose service URL is plaintext on the local network. The strict CLI path supports operator-provisioned credentials; the legacy gateway path does not constitute an authenticated replacement. Before rollout: establish an authenticated server-side session-to-tenant binding and credential brokerage, review every protected endpoint and unavailable signed issuance/export, configure ingress and backend transport, provision the restricted DB role via reviewed migration, rehearse backup/restore and disable unqualified legacy routes. No shared privileged credential in browser bundles, no identity inferred from request tenant, no insecure fallback.
