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
