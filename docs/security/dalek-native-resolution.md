# Dalek migration experiment

RUSTSEC-2026-0620 affects the locked curve25519-dalek 4.1.3 when its
AVX-512 backend is selected. The upstream advisory identifies 5.1.0 as
the first patched release. ed25519-dalek 2.2.0 constrains the curve to ^4.
This experiment attempts native resolution of ed25519-dalek 3.0.0 and
curve25519-dalek 5.1.0, checks the complete locked graph, and records the
exact diff and compiler diagnostics. The rand_core, signature and PKCS8
major-version changes require source compatibility review; compilation
failure is a useful rejection, not permission to import a partial lock.

No advisory exception, production manifest edit, compiler flag change,
or release authorization is introduced. The runner mutates only its
disposable checkout. The resulting lock and source changes require
separate review and exact-head qualification, including cross-language
DSSE/COSE, signature negative controls, and production images.

Source: https://rustsec.org/advisories/RUSTSEC-2026-0620
