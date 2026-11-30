# Admission deployment contract (draft)

This chart is a singleton, opt-in namespace enrollment model. The API
server selects enrolled namespaces by the operator-controlled label
`pf/enforce=true`; pod labels cannot opt out. System and release namespaces
are excluded. Namespace labeling and webhook management must be restricted
to trusted administrators. Existing enrolled pods must be evaluated before
rollout; UPDATE is guarded and an existing unmutated pod may need recreation.

Supply independently approved immutable repository@sha256 references for
the admission and watcher images, the name of an externally provisioned
TLS Secret, its public CA bundle (base64 PEM), and explicit HTTPS LeanCheck
and ledger endpoints. The server certificate must match
pf-enforce-admission.<release namespace>.svc. The chart does not create
or rotate private keys; coordinate trust overlap and cert rollout separately.
A digest identifies bytes, not publisher approval, verified provenance, or
runtime availability. Do not deploy placeholder fixture digests.

The mutator handles CREATE and UPDATE and declares NoneOnDryRun because
real requests can attempt best-effort ledger publication. The final validator
rechecks the same strict sidecar and LeanCheck verdict, emits no patch, and
does not publish to the ledger. It refuses a pod that still needs mutation.
This does not establish independent Lean proof validity, policy authority,
committed ledger effects, protection against namespace administrators or
all pod subresources. The existing revoked-prefix check is not OPA.
No Kubernetes API access is needed by this HTTP webhook; automatic
service-account token mounting is disabled and the chart grants no RBAC.
The legacy standalone chart is not a complete enforcing installation.

Native tests use synthetic verdicts and a deliberately nonpullable
fixture watcher digest; no workload is scheduled. Helm rendering and
server-side dry-run establish manifest validity, not deployed trust.

Runtime startup also requires explicit upstream URLs, with HTTPS for non-loopback endpoints and a literal loopback HTTP exception for colocated fixtures. This does not qualify the remote verifier's actual authority or TLS deployment. Both charts require HTTPS. No live endpoint or credentials were contacted.
