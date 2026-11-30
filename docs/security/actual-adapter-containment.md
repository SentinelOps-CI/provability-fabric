# Actual adapter containment

The former witness methods treated nonempty strings as signatures and Merkle
proofs. Both actual Rust adapters now reject witness/IFC modes before any
effect. Unverified response metadata does not claim verified witnesses or
label derivation. This is an explicit removal of unsupported functionality.

The file adapter accepts only an absolute path within an explicitly
configured non-root directory and no parent traversal; opens each component
with a held descriptor and O_NOFOLLOW; rejects nonregular files, hardlinks,
oversized reads and unsupported mode flags. The CLI requires PF_FILE_READ_ROOT.
Content and metadata derive from the opened descriptor, not a second path
lookup. The configured roots and directory ancestry must be trusted and
stable, with no adversarial rename, mount or device creation. This is not
openat2 RESOLVE_BENEATH, a general filesystem sandbox or a hard I/O deadline.

The HTTP adapter requires exact configured URL identity, refuses redirects and
ambient proxies, permits plaintext only to loopback fixtures, and retains
bounded response reads. The CLI requires PF_HTTP_GET_URL. The configured
destination must be trusted and independently approved; DNS/private-address
policy, remote service side effects and arbitrary SSRF resistance are not
established. The caller must not control the trusted configuration. Neither
CLI alone is a principal-bound broker. The native tests exercise actual
Rust file and network operations and actual seccomp-enabled binaries.

The file CLI additionally exposes `--bound-json <path> <sha256>` for an independently approved content snapshot. It uses a 64 KiB limit, validates lowercase SHA-256, hashes the actual read bytes and emits only a typed JSON snapshot when the hash matches. No stdout on digest mismatch, missing configuration, or rejected path. The native filtered binary test observes exact content bytes and negative cases. This is the adapter interface for a future signed resource grant, not a principal authentication or delivered-disclosure receipt.
