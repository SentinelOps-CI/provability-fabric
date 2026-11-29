# Prospective ledger resolution

The native audit at run 46233507069 reported five high production affected
package entries in each lockfile, including the Apollo/GraphQL Tools chain
and jws. It also reported three moderate entries. The resolver experiment
migrates the three existing Express middleware imports to Apollo's separate
Express 4 integration and uses npm to resolve Apollo >=5.5.0 within major
5, GraphQL >=16.11.0 within major 16, and Morgan >=1.12.1 within major 1.
No lockfile is hand edited. npm audit fix runs without force; unresolved
advisories are retained and fail the high/critical production gate.

The generated manifest, both lockfiles, diff and advisory reports are
prospective artifacts. Review every changed package and graph before import.
A native passing candidate still needs RBAC and central CI on the imported
tree. The experiment does not modify the currently committed dependencies.

## Third native candidate: explicit compatibility exception

Run 46245048145 passed direct parity, 21 ledger and 14 SDK tests, and the
production image build. GHSA-7mx3-vvmw-hjmv affects the 10.9.1 fallback;
combined with GHSA-c4qx-w738-7hr3, no version in Apollo 5.5.2's declared
utils range is acceptable. The prospective experiment records current
registry metadata and explicitly overrides only Apollo's utils edge to
12.1.0 in each npm root. Every other edge must satisfy its declared range.
This is an upstream compatibility exception, not a supported resolution.
It must receive independent review and live ledger RBAC qualification
before import/merge. Node 22 is selected because a resolved promise-helpers
package declares >=22.15.0; engine-strict installation rejects mismatches.
The new loopback test exercises Apollo's actual HTTP middleware with
query, mutation, validation, context and execution-error controls.
No advisory is suppressed; the production audit gate is unchanged.
