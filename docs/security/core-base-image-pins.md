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
