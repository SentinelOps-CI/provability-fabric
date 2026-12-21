# Native Dalek remediation import

RUSTSEC-2026-0620: independently retrieved artifact 15553264297 from
run 46773033119, PR #532 head ba12a0ccd27b0c7b1ec94d663db229594ca6e116.
The producer checked out merge revision 66e7b6da77247db3bffab3cdbd05a4cc8d9694dc
(merging that head into this candidate's previous revision 309532a78b70e71c925415f9b4a57ebade401708).

Archive SHA-256 independently computed from downloaded bytes:
906b2787b9e2045e52bbdb2a09378188ccef1ad0089bc0d83f07cbad5ca5a175.
Native Cargo.lock SHA-256:
54e9299f4c1eef833aee245673fa9b1dd9d7861c272a1d0d9426dfaa1e445258.
Exact Git blob: 30d561534544d680f5e63467b76e911120a65154.
The seven source/manifest blobs match the postimage IDs in the retained
native patch. The lockfile is byte-identical to the downloaded native lock
as established by its Git object identity. The KMS historical version
assertion is updated to require both patched versions, not removed.
No advisory exception or performance change.

The native campaign reported 349 passing tests, four ignored tests and
two zero-test binaries, plus affected-target compilation and full cargo
deny. These results apply to the experimental graph and not this new
committed tree. Mandatory subsequent gates: full workspace lock, all
targets, native authorization/cryptographic tests, external COSE and DSSE
wire checks, disposable Vault signing, image and independent review.
The separately consolidated #483 graph uses SHA-2 0.11.2; this import
preserves the native experiment's 0.11.3. Do not infer identical locks
or replace an integrated graph solely from this historical result.

Source: https://github.com/SentinelOps-CI/provability-fabric/actions/runs/46773033119
