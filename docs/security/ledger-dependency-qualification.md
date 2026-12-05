# Ledger dependency qualification

The ledger has two independent installation paths: the root npm workspace and
the standalone lockfile used by the container build. Direct dependency parity
does not establish transitive parity. The audit campaign retains both complete
npm advisory reports and production-only reports, with lockfile digests.
Registry failures and malformed reports fail qualification. The production
gate rejects any reported high or critical finding; lower-severity and
development findings remain separately reviewable in the retained reports.

The container builds from its standalone lockfile and removes development
dependencies after TypeScript compilation and Prisma client generation.
The image test checks dependency resolution, generated Prisma import, migration
CLI availability and absence of Jest/TypeScript executables. RBAC CI builds
the image directly, avoiding a redundant mutable host npm installation.
The Docker context excludes local dependency trees and build outputs.

No advisory is suppressed. This candidate does not claim that npm findings
have been fixed: exact advisory paths, reachable affected code and compatible
updates must be assessed from the fresh audit records. A successful dev-profile
RBAC experiment is not production identity-provider qualification.

### Integrated audit availability failure

Run 47084400398 passed the image and compatibility jobs and recorded zero findings for standalone-production, then rejected the standalone-all report as invalid or unavailable. The raw response is retained in artifact 15707704369; its contents were not recovered, so the cause is not established. The collector now attempts all four existing scopes independently, retains raw stdout/stderr plus their hashes, process status and pre/post lock identities, and records an explicit invalid state. No summary is emitted if any case is invalid; the original high/critical production threshold and exact report gate remain unchanged. Fresh qualification required. The workflow now explicitly checks out the PR head and labels audit artifacts by source and attempt.
