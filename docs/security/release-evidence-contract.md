# Release evidence contract: interim containment

Tracking: #485. The historical Release Fence evaluated fixed simulated
NI, SLO, evidence-completeness and security metrics. It also reported
external testbed completion without consuming an actual result. The
historical implementation is retained in Git.

The replacement is deliberately a containment mechanism, not an implemented
production release gate. Tag events and non-dry-run dispatches fail. A
manual dry run or PR exercises rejection tests only. No deployment,
publication or cross-repository dispatch occurs. A failed report write
also blocks the workflow. Runner identity fields are diagnostic metadata,
not independently authenticated provenance.

A green containment test means the rejection executable passed its tests.
It supplies no production approval, runtime security measurement, or
release evidence. The workflow does not prevent tag creation or manual
GitHub Release publication: separate administrative controls are required.

## Required subsequent implementation

The trusted release policy must identify mandatory obligations independently
of the candidate-supplied report. For each obligation, require authenticated
producer identity, exact source revision, release reference, artifact digest
and policy revision, run identity, freshness, an observed result and an
independently verified outcome. Reject missing or duplicate obligations,
invalid signatures, mismatches, untrusted producers, simulation records and
failed checks. Preserve the original numerical thresholds. Require actual
NI, SLO, evidence-completeness and security metrics, external testbed
results, native/formal qualification and fresh dependency scans.

Define the threat model, key lifecycle, trusted runner and verifier
boundary, release approval semantics and protected publication controls.
Formalize the abstract decision contract and independently test the
implementation against it. Do not introduce a positive approval path until
these obligations have been implemented and qualified.

## Abstract decision model (separate from production containment)

`Runtime/ReleaseEvidence.lean` specifies a fixed nine-obligation policy
and eight independently established Boolean predicates for each obligation.
It proves soundness and completeness of conjunction relative to those
abstract predicates and exact coverage. Coverage is a trusted input to
the Lean model, not a proof of parser correctness. The separate Python
reference model derives exact coverage from its rows, rejects unknown,
missing and duplicate obligations, malformed field sets and non-Boolean
values, and exhaustively tests the Boolean obligation and per-row domains.
The two implementations share a documented policy; no refinement theorem
for Python parsing or cryptographic verification is claimed.

The predicates represent results of future trusted verifiers:
authenticated producer; source/release/artifact binding; policy binding;
run identity binding; freshness; observed (non-simulated) result; pass
under the original metric threshold; and independent verification. The
model does not authenticate claims, calculate metrics, retrieve artifacts
or check external services. Its positive verdict is a synthetic contract
result only. It is not called by the production containment executable.
There is no publication or deployment path. Full #485 remains open.

## GitHub Actions evidence adapter (metadata only)

`tools/ci/github_run_evidence.py` retrieves run and attempt-specific job
metadata through authenticated HTTPS to api.github.com. It requires an
operator-controlled policy specifying numeric repository/workflow IDs, exact
workflow path, branch, source SHA, event, run ID, attempt, time window and
mandatory job/step names. It refuses redirects, malformed responses,
incomplete job pagination, mismatched identity, stale/incomplete results,
duplicate required job names and skipped or failed required steps.
It checks successful workflow metadata, not executed command semantics,
artifact digests, checkout identity inside jobs, producer independence or
the truth of security metrics. A passing result is not release approval.
The adapter is deliberately disconnected from the production containment
executable. Tests use synthetic API responses; a separate historical API
smoke verifies retrieval of a known main push record. Its fixed clock is
a retrospective evidence check, not current release freshness.

## Artifact byte integrity adapter

The independent artifact adapter binds a caller-pinned numeric repository, run and artifact ID, exact name, source branch and SHA, and expected SHA-256 to authenticated artifact metadata. It refuses expired artifacts, missing or malformed digests, incorrect archive lengths, and byte mutations. A separate HTTPS request follows exactly one API-issued signed redirect to a restricted artifact storage origin, omitting the API credential; subsequent redirects are rejected. The archive is streamed with a 64 MiB cap and is never extracted. The expected digest must originate from trusted policy, not the metadata lookup being verified. The adapter does not establish attempt-level provenance (the artifact metadata lacks that field), producer identity, source checkout semantics, signatures, or evidence content validity. It is not wired into production approval. Unit tests exercise synthetic evidence; live native archive retrieval is a separate qualification obligation.

The native archive smoke creates a new synthetic artifact in the same PR workflow, pins the uploader-returned artifact ID and digest, then independently retrieves its authenticated metadata and streamed archive bytes. It is restricted to same-repository PRs, has read-only repository and Actions permissions, and retains the synthetic artifact for seven days. This tests the service transport and archive digest contract; the uploader and verifier share a runner trust domain, so this does not establish independent production producer authenticity or attempt provenance.

## Detached signed artifact provenance (candidate contract)

The statement verifier accepts exact UTF-8 JSON bytes and a detached 64-byte Ed25519 signature over the fixed domain prefix plus those bytes. An independently configured policy pins the raw producer public key, producer identity, source repository/commit/branch, workflow identity, run and attempt, expected job ID and name, release tag, policy SHA-256, artifact ID/name and archive SHA-256. Unknown, duplicate, substituted or missing fields, stale/future timestamps and inconsistent run/artifact policy reject. The verifier uses the trusted local OpenSSL executable; it never selects a key or algorithm from the signed input. Its result is an authenticated producer assertion of the expected artifact binding, not independent proof of the checkout, execution, actual uploader job, evidence contents, tag protection or release approval. Job and artifact bindings must separately be established by trusted API/evidence consumers; the trust root must be provisioned outside candidate-controlled CI. Native tests generate disposable signer and wrong-signer keys and exercise exact-byte, domain, identity, freshness and malformed-record negative controls. No production signing keys or positive approval path are introduced.

## Composed artifact binding verifier

The composition executes detached statement verification first, then authenticated push-run and attempt-specific job verification, then archive byte verification. It matches the named producer job to its exact numeric ID at the corresponding required-job policy position and compares the returned archive hash with the authenticated statement digest. Any failed stage rejects; invalid statements and substituted job IDs prevent downstream retrieval. A typed binding record is returned, not a release verdict. Native tests use real disposable Ed25519 signatures and mocked API/transport consumers to isolate composition and short-circuit behavior. Prior individual live API and archive smokes do not establish a live composed push-run campaign. The artifact metadata still lacks uploader job and attempt attribution; the producer's signed assertion supplies those bindings under the explicitly trusted producer assumption, not independent proof. Production key provisioning, protected workflow execution, content/metric verifiers and production containment remain separate.

### Redacted retrieval diagnostics

Transport and decoding failures expose only one fixed stage label (`metadata_transport`, `metadata_decode`, `redirect_transport`, `archive_transport`, or `archive_read`). HTTP framing errors, including incomplete reads, fail closed under the same diagnostic contract. Exception text, headers, URLs, body bytes and bearer credentials are not copied into the reported error. No automatic retries or release-approval paths are introduced; a failed attempt remains failed. Stage labels distinguish the failing boundary but do not establish its root cause. An HTTP failure also exposes its bounded numeric status (or `unknown`); HTTP errors are closed, not retried. This distinguishes missing metadata from access or server errors without exposing headers or URLs.

### Attempt-level job freshness and diagnostic boundary

Run freshness alone is insufficient: a recent metadata update does not establish
that a required job completed recently. Every required job must have an ordered
start and completion time, with completion no later than the run update and
inside the trusted freshness window. This checks provider metadata, not actual
execution timing or independent measurement. Run and attempt-job retrieval
fail closed on HTTP framing, transport and parser failures, with fixed `run`,
`run_decode`, `jobs` or `jobs_decode` diagnostics and suppressed exception chains.
No production approval path is introduced.

The PR archive smoke now measures the actual Git checkout against the provider's
PR merge revision (`github.sha`), requires a clean worktree, and embeds that
measurement in its synthetic fixture before upload. PR run metadata separately
binds the source head, which is not the merge revision. This is a local checkout
measurement in the same trust domain, not an independently authenticated
production checkout attestation. No source-head/merge-SHA equivalence is assumed.

### Exact archive content boundary

The archive adapter now optionally returns immutable bytes only after exact
provider identity, size and independently expected SHA-256 checks. A separate
content verifier requires a trusted ordered tuple of exact member names,
lengths and SHA-256 values. It rejects duplicate or case-aliased policy names,
extra or missing members, path traversal, directory/special/encrypted entries,
unknown compression, comments, multi-disk and ZIP64 layout, and bounds entry
count (128), member size (16 MiB) and total expanded size (64 MiB). It never
extracts files. The composed provenance path checks signature and exact run/job
before downloading the archive. Returned bytes still need obligation-specific
semantic adjudication; trusted member digests cannot be derived solely from
the candidate archive. The live PR smoke recomputes the expected synthetic
member from provider checkout identity independently of downloaded contents.
The producer and verifier remain within the same PR trust domain. This is
not independent production execution evidence or a production approval path.

### First semantic measurement adjudicator

The historical executable thresholds at main 5c154b925ff76d5d972d23dc91bc9d4a006d198c are preserved: NI 100%, p95 <= 2 s, p99 <= 4 s, errors <= 0.1 percent (the historical log specifies percent), completeness >= 99%, injection blocks >= 95%, ABAC violations zero, PII count <= 50000. The historical success log's PII=0 claim was inconsistent with its actual threshold. The new candidate uses exact integer arithmetic and nearest-rank quantiles; no rounded rates or caller-supplied pass flags. It requires a nonempty independently specified exact case inventory, exact source/deployment/window bindings, a complete 24h window ending at most 15 minutes before adjudication, unique cases and typed observations. The 15-minute tolerance and nearest-rank definition are explicit new conservative policy choices requiring review. Each metric contract is separate; security observations assume a common independently defined evaluated case population, not unrelated aggregate counters. The test suite uses synthetic records only. Real production population enumeration, independent observation authentication, source-specific adapters, and remaining five obligations are not implemented. The production fence remains blocked; this module is not called by release preflight.

A second candidate authority signs the exact measurement member, independent population digest, deployment/window and digest of all pinned producer/release bindings under a distinct domain and key. The composed path checks that witness before retrieving producer-authenticated archive contents, and recomputes the measurement result. A correct witness signature does not override a failed threshold. Separate key bytes and IDs are enforced, but real independent observation, key custody and protected release infrastructure must be provisioned outside the PR; this is still a synthetic composition test, not a production approval mechanism.

### Coherent measurement campaign

The four numerical obligations now have an explicit composition contract: one source/repository/branch/tag, deployment and 24-hour window; exactly one record per obligation; distinct artifact identities; globally disjoint producer and observer IDs and keys. A protected operator must independently pin the digest of the static plan (population hashes/counts, key identities, workflow/job/step requirements, freshness limits, and member names) before collection. Each producer assertion must bind that same plan digest. Dynamic artifact/run identities are still verified by the individual evidence contracts. No partial success is returned if any obligation fails. The four-obligation result is not a release verdict: dependency, native, formal, external testbed, and artifact provenance obligations still need their own complete semantic composition and protected production authority. Tests isolate the campaign composition using mocked individual verifiers; independent signature and transport tests remain separate.

### Additional semantic qualification consumers (partial obligations)

The new independent Python consumers adjudicate all eight npm audit cases against four operator-pinned lock hashes, recompute actual finding severities and require known lock nodes. Existing ledger production high/critical, SDK all-severity and demo moderate-or-higher thresholds remain unchanged. Ledger all-scope findings remain diagnostic. Separate exact-inventory consumers validate one actual Rust libtest transcript (all planned tests executed successfully) and one strict Lean axiom-audit transcript (all planned declarations, exact per-declaration permitted axioms, no sorryAx, exit zero). They are intentionally narrow and reject unexpected formats. Tests exercise negative mutations, not production evidence. These functions still need authenticated collector/checkout bindings and actual complete scope plans, Cargo/Go/Python and other dependency obligations, native target coverage, trusted formal source and theorem-statement binding. No positive release decision or publication path.

The qualification collector contract separately pins a static plan digest, exact source tree, workflow and toolchain digests, required jobs/steps, authority keys and expected population. A distinct Ed25519 collector signs the checkout identities, exact archive member inventory and observation chronology; a producer independently signs the artifact/run binding. The verifier authenticates the collector before any retrieval, checks each member again and executes the fixed semantic consumer. The fixture tests exercise real disposable collector signatures and mocked archive transport. The checkout/tree/workflow/toolchain identities are authenticated collector assertions, not independently retrieved provider Git objects or measured production state. Independent provisioning, protected signing and the remaining full obligation inventories are still required. No release approval path is introduced.

A dedicated PR-only smoke invokes the actual locked five-test DSSE library
suite and the Lean 4.7.0 release model, preserves their native stdout/stderr,
process exits and exact checkout/tree/toolchain/source hashes, and passes the
raw outputs to the independent semantic consumers. The four expected axiom
sets were checked against the actual historical Lean Offline Build run
46773222071. This is a format/consumer execution smoke on the candidate, not
full cryptographic or formal release qualification, authenticated independent
collector execution or proof of production deployment.

### Independent provider source binding (candidate)

A separate read-only verifier resolves the independently pinned exact release
tag through the repository Git-object API. It accepts lightweight or one-level
annotated tags only, checks repository numeric identity, exact tag object and
commit/tree, walks ordinary Git trees to the pinned workflow, rejects symlinks
and truncated/ambiguous trees, and recomputes Git blob identity plus SHA-256
of the actual workflow bytes. It rereads the tag before returning. Tests use
synthetic API responses; the production composition must independently supply
the tag object, expected tree and workflow digest, authenticate the collector,
and protect the tag against movement before publication. The provider is in
the trust base; a tag reread is not atomic publication authorization, nor
proof of actual runner checkout. No tag is created and no release gate opens.

The source-bound qualification entry point additionally compares the operator's
source policy with the collector/provenance policies before network access,
authenticates the collector, verifies provider source binding, adjudicates the
authenticated archive and rechecks the provider binding before returning.
It refuses observed source drift and never produces a publication verdict.
The original individual semantic entry point remains a partial diagnostic.

### Uncached Go native transcript adjudication

The release qualification consumer now accepts a bounded JSON event stream from an independently specified Go test population. It requires exact package and test names, start/run/pass lifecycle, valid pause/continue transitions, package completion and process exit zero. Cached, skipped, failed, duplicate, omitted and unexpected tests reject. The signed collector and source-bound path use the same fixed semantic consumer. A dedicated PR-only native smoke runs all seven Go DSSE tests with count=1, readonly module resolution and the repository checkout. This extends the native obligation coverage; it is not a complete release test inventory, a proof of executed command semantics, or production collector authentication. The production fence is unchanged.

### Artifact availability boundary

Run 46907908942 successfully uploaded its fixture and read matching metadata, but the ZIP endpoint returned HTTP 404. The smoke now separates upload and authenticated retrieval into dependent jobs, using the exact uploader outputs and the independently reconstructed fixture bytes. This tests whether the completed producer-job boundary resolves availability; it does not establish the original cause or guarantee download availability before the entire workflow completes. Non-302 archive endpoint errors retain a redacted stage and numeric status, fail closed and do not retry. Same-workflow trust remains shared. No release approval path changes.

### Native event chronology

A signed Go qualification collector now binds the transcript events to its authenticated start/completion window. Each package's event times must be nondecreasing, and every event in the signed composition must lie within that window. An otherwise valid stale or future transcript is rejected even if its bytes are signed by the collector. This checks recorded chronology, not independent wall-clock correctness, actual runner execution or all native qualification scopes. The PR-only standalone Go format smoke does not supply an independent collector window.

### Cross-profile composition and bounded deliverable provenance

The partial campaign composes the four metric profiles and exactly five currently implemented qualification profiles (npm, Rust libtest, Go JSON, Lean axioms, bounded release deliverables). These are nine profiles, not nine satisfied release obligations. The independent source policies bind one repository, branch, tag object, commit and tree; each workflow digest and subordinate plan digest is included in the independently pinned campaign digest. Artifact IDs must be distinct across the campaign, and all producer/observer/collector identity-to-key mappings must be consistent and role-disjoint. All detached statements authenticate before provider retrieval. Fixed semantic consumers execute; source identity is checked before and after the entire campaign. No partial result on failure.

The deliverable profile requires exact independently provisioned names under deliverables/, lengths and SHA-256 values, checked against actual retrieved archive bytes and a distinct signed collector observation. This bounded profile establishes content identity under the stated authorities, not build reproducibility, actual distribution identity or full release provenance. It never accepts an archive-derived manifest as the independent pin. Complete dependency/native/formal inventories, genuine external testbed, actual independent production observation/key custody and deployment/publication binding remain outstanding. The existing deep replay tool explicitly reports event-dispatch-simulation and must not substitute for genuine external-testbed evidence. The partial campaign returns production_approved=false unconditionally; release preflight remains unchanged. Tests use disposable keys and mocked network/composition boundaries; fresh native qualification required.
