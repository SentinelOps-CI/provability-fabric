# Core base-image pin qualification

First tranche: admission, evidence, retrieval and watcher. Eight FROM uses
are pinned to five registry manifest-index digests whose raw bytes were
SHA-256 verified in native registry inventory 46531636146 (also
46435474151 and 46434471942). The indexes advertise linux/amd64 and
linux/arm64. The new build matrix constructs and inspects the four final
linux/amd64 images; existing dedicated functional suites remain distinct.

This is neither a publisher attestation nor a vulnerability scan, and does
not establish arm64 functionality. OS package repositories and Dockerfile
frontend references are still mutable. Retain build logs and qualify
advisories, provenance, architecture and update cadence separately. The
CUDA adapter is excluded pending compatibility and upstream-source review.
No registry publication or production deployment is performed.

## Native architecture extension

The prior matrix established only amd64 builds. The follow-up adds four
native ARM64 jobs, retaining the four amd64 jobs and the same digest pins.
Each checks the host architecture, Docker image architecture, and the actual
ELF machine identifier of the copied service binary; the watcher non-root
check remains mandatory. Logs, exact checkout, base references, image
inspection and executable hash are retained per architecture. Image IDs
are local configuration identities, not registry publication digests.
Native build and binary inspection do not establish functional equivalence,
publisher provenance, OS package immutability or advisory clearance.

The follow-up also re-fetches each exact pinned index and independently
checks the raw SHA-256, unique native platform descriptor, child manifest
SHA-256 and size, and its config/layer descriptor identities before building.
The native registry evidence is retained beside image/binary metadata.
This does not rehash each registry layer, independently attest the publisher,
or establish a signed publication; the builder remains trusted.
