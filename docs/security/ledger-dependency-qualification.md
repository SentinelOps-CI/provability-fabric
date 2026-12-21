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
