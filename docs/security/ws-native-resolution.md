# Narrow ws native resolution

GHSA-37g9-w4hg-h9qr / CVE-2026-140009, reviewed Dec 1 2026,
rejects ws 8.x below 8.23.0. The integrated candidate's dependency
review (46773222211), demo audit (46773226215), and ledger audits
(46773223191) failed on the new advisory. Exact lock inventory:
ledger standalone and workspace 8.21.0; demo standalone 8.22.0.

This prospective experiment pins 8.23.0 using npm's native resolver,
checks the registry tarball/integrity metadata, rejects all unrelated
manifest or lock graph changes, and tests actual locked builds and
dependency audits. The historical Apollo exception remains subject to
its existing independent compatibility gate. It does not stress or
exploit the denial-of-service vulnerability. Existing production
WebSocket admission, authentication, payload and backpressure checks
remain separate. No security threshold or advisory exception changes.

The resulting native lockfiles require independent archive verification
and import. The previous demo workflow pins an exact historical lock
hash; after import, update that explicit expected hash from the native
artifact, then rerun the original full qualification and RBAC gates.

Source: https://github.com/advisories/GHSA-37g9-w4hg-h9qr
