# SBOM evidence integrity — supply-chain candidate

Historical consolidated run 46773224780 had a successful critical-only Grype
gate, yet reported GHSA-6v2p-p543-phr9 (High, golang.org/x/oauth2 v0.11.0),
GHSA-8r3f-844c-mc37 (Medium, protobuf v1.31.0) and
GHSA-h395-gr6q-cpjc (Medium, jsonwebtoken 9.3.1). These are historical
scanner observations, not independent current exploitability conclusions.

Artifact 15555290002 was independently downloaded and SHA-256 verified:
19895e776cfc9ae1a8ccfc97278f536ff3117e5b372656c6c067035f4c661045.
Its Syft inventory contains 2039 entries: 741 npm, 563 Rust, 393 GitHub
actions, 326 Go, 12 GitHub workflows and 4 Python. The Go findings are
attributed to core/cli/pf/go.mod; the Rust finding to Cargo.lock.

The existing workflow incorrectly reported no high/critical findings and
compared only names, missing version substitutions. It now retains the
actual Grype JSON, stderr, exit, scanner version, checkout and SBOM/policy
hashes; preserves the existing critical severity gate; requires successful
scan and license jobs for the compliance report; and reports a version-,
type-, location- and multiplicity-aware inventory diff. Baseline scanning
uses a separate worktree. It does not silently treat ignored or high
findings as clean. Existing Grype ignore rules remain unchanged; they
require separate scoped review, and tool binaries/DB provenance, source
coverage, container scanning and independent release adjudication remain
outstanding. No production release approval follows from this workflow.
