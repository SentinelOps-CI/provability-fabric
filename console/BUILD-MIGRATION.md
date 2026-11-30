# Console build migration candidate

Issue #494. The first native CRA resolution compiled and served HTML, but
both dependency audits reported 68 vulnerable package entries (3 critical,
39 high, 15 moderate, 11 low). This draft removes react-scripts and unused
direct dependencies after inspection of all 13 TS/TSX source files, uses
Vite 8 and TypeScript 5.9, and moves React Router to major 7. It keeps
React 18, application source routes, the nginx production proxy, and the
default same-origin API base. The build accepts the explicit
VITE_API_BASE_URL or legacy REACT_APP_API_BASE_URL setting.

The production image uses the base-image digests observed in the prior
native build; this does not establish base-image vulnerability clearance or
multi-architecture support. The existing CRA test/eject scripts are removed:
the source tree contained no console test files, and a typecheck is not a
substitute for frontend behavioral tests. ESLint retains the existing
shared policy locally, but lint correctness is not claimed by this campaign.

This first migration resolution intentionally generates a new lock in a
disposable CI workspace while retaining the old lock as evidence. The
checked-in lock is still the old CRA graph and must be replaced with the
native result before integration. Do not merge until both audits pass,
the recovered lock is checked in, all installation fallbacks are removed,
and the exact committed revision passes qualification. Static HTML and
JavaScript asset retrieval do not establish browser behavior or API
compatibility; those need a separate integration test.
