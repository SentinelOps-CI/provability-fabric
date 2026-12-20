# CLI advisory and JWKS authority containment

The historical SBOM scan on consolidated revision a02b9689dbfc0cc2f659e6828753d3300ed165b8 reported vulnerable CLI oauth2 and protobuf and Rust jsonwebtoken. Exact tracked CLI go.mod selects oauth2 v0.11.0 and protobuf v1.31.0. The Go vulnerability database GO-2025-3488 and GHSA-8r3f-844c-mc37 identify first fixed versions v0.27.0 and v1.33.0. Run a native resolution experiment at these minima, preserving exact before/after module graphs, checksums, tests, vet and build; no go.mod/go.sum is imported until evidence is recovered and checked. This is targeted remediation, not a fresh comprehensive advisory guarantee.

Inspection of runtime/jwks-manager shows a more fundamental trust failure:
the previous service generated placeholder RSA moduli, certificate strings
and fingerprints, and accepted tokens based on header kid presence, without
cryptographic verification. It also exposed a rotation endpoint and wrote
placeholder keys to Vault when configured. jsonwebtoken was a direct
manifest dependency, not used by that validation implementation. The
candidate disables all three authority operations (HTTP 503 with no-store),
preserves malformed request and size-limit controls, and emits no key
material, valid result, rotation success, or Vault write. The prior source
is preserved in Git history. This is explicit containment, not a functional
JWKS service or successful token verification. Existing integrations relying
on those routes must remain blocked until replaced with real operator-bound
authority; no production deployment is authorized.

Native candidate removal of the unused jsonwebtoken edge is performed only
on the disposable runner. The verifier rejects changed surviving lock
entries, requires actual removal of jsonwebtoken from all-feature metadata
and preserves the generated lock/manifest evidence. Full existing cargo-deny
policy still applies. This avoids an unnecessary major-version migration
for unused code. Native graph removal and source containment qualification
remain pending; do not infer a complete dependency or production release pass.

Native run 46789431749 passed both jobs. Archives 15562896539 and 15562628861 were independently rehashed, all four native file hashes and Git blob identities verified. The Go graph changed oauth2, protobuf and cloud metadata, removed cloud compute; Rust removed exactly jsonwebtoken and simple_asn1 (563 -> 561 packages), with only the jwks-manager direct dependency list changed among surviving packages. Exact generated files are imported, with fresh locked tests, graph checks, tidy stability and cargo-deny required. No claim of a comprehensive vulnerability scan or functioning JWKS authority. The fixed Cargo.lock digest is specific to this candidate; a changed consolidated graph needs new independently verified identity, not a waiver.

Consolidated liveness revision 3b59a3b4651ee235fd3ece74c10a228b59766e3d retains the exact JWT-pruned package inventory and JWKS manifest. The only lockfile changes relative to 483c6b05e0cae0255f14faac873b4debf5f7ed0b are the three existing-package edges: attestor -> hmac and sidecar-watcher -> hex, hmac. Independently recomputed workspace lock SHA-256: 6c2a8b78ef5c26b16d0f3112f2320a987a47c0dc8f35ab861ee10c115b389f21. The workflow pins this new digest and retains native all-feature metadata, HTTP containment, locked compile and full cargo-deny checks. Fresh qualification required.

Consolidated Wasmtime resolution 581d08377e7cf4fe664c70cf1c92675484b7a1a7 changes 26 coordinated Wasmtime, Cranelift and Pulley package versions and checksums relative to 3b59a3b4651ee235fd3ece74c10a228b59766e3d. All 561 package names/sources and dependency lists match in order; all other package records are identical. The JWT-pruned graph still excludes jsonwebtoken and simple_asn1; the JWKS manifest is byte-identical. Independently recomputed Cargo.lock SHA-256: a39faa5cfecfceb378d91b876fcee14916f36d4ca3e4d5fee53d100f7c567ab1. Native Wasmtime resolution, sandbox image and Cargo deny passed on the source revision (47511794138, 47511794061, 47511793915). The JWKS job 47511794094 stopped at the obsolete digest before HTTP qualification. The new digest is pinned; fresh native JWKS HTTP containment, locked compilation, all-feature metadata and policy verification are required. No authority functionality or release clearance is established by this correction.
