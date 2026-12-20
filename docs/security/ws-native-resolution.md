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

## Recovered candidate import (draft only)

Run 46776577139 produced artifact 15557271897, whose downloaded archive
SHA-256 is 20f87ef7ba9c535b10754295e5da1f41e5b60a3b251dff3f366e336995e6b759.
The first run rejected at the graph-shape check, before compilation or audits:
npm relocated ws from the workspace root to runtime/ledger/node_modules/ws.
The retained patch contains only the three ws lock entries, two direct pins,
that exact relocation and addition of the MIT license field in the standalone
ledger entry. Independent inspection verified all five raw file hashes and
Git blob identities. Import these exact bytes on this draft only. The revised
checker constructs the entire expected graph from the immutable baseline,
allows only that exact relocation with no other ws consumer, and pins all
five SHA-256 values. Native resolution stability, actual install/build/tests,
HTTP/stdio and full/production audits are still required. The original
rejected run is retained, and no claim of historical successful qualification
is made. The demo's historical lock digest is updated to the recovered exact
new digest; its original native and audit gates remain intact.

The qualification uses independent disposable ledger-workspace and demo
archives to preserve their original resolution contexts. It also imports
only the three audit implementation/test/workflow blobs from #477 revision
05376a0bfbe6aeb748d3436208117d1622ae3f65. Run 46777135512 passed the audit
contract tests and actual capture, then correctly rejected the vulnerable
ledger graph; no historical lockfile is imported from #477. The current
candidate already contains the newer SDK cross-spawn override and lock, but
its fresh standalone SDK audit is still required.
