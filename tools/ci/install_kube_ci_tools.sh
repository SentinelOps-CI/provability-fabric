#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Disposable Linux amd64 CI toolchain only. Publisher checksum integrity,
# not independent signature verification.
set -euo pipefail
if [[ $# != 3 || "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
  echo "usage: install_kube_ci_tools.sh KIND_VERSION KUBECTL_VERSION HELM_VERSION (Linux amd64)" >&2
  exit 2
fi
KIND_VERSION=$1
KUBECTL_VERSION=$2
HELM_VERSION=$3
for version in "$KIND_VERSION" "$KUBECTL_VERSION" "$HELM_VERSION"; do
  if [[ ! "$version" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
    echo "invalid tool version" >&2
    exit 2
  fi
done
# Fail on HTTP errors, malformed checksums and byte mismatches before
# installing or extracting anything. Publisher checksums are fetched
# from the official versioned endpoints, not an independent signature.
d="$(mktemp -d "${RUNNER_TEMP:-/tmp}/pf-clis.XXXXXX")"
trap 'rm -rf "$d"' EXIT
cd "$d"
fetch() {
  # Log only the original public versioned URL, never a redirected URL
  # containing a signed short-lived release-asset credential.
  printf 'Downloading %s from %s\n' "$2" "$1"
  # Nonstandard upstream HTTP errors (observed 618) are not covered by
  # curl's default retry status set. Bound retries of all failures, then
  # fail closed; no unverified alternate download or cached binary.
  curl --fail --location --silent --show-error \
    --retry 2 --retry-all-errors --retry-max-time 120 \
    --connect-timeout 15 --max-time 60 \
    --proto '=https' --proto-redir '=https' --output "$2.partial" "$1"
  mv -- "$2.partial" "$2"
}
verify_checksum() {
  python3 - "$1" "$2" <<'PY'
import hashlib, hmac, pathlib, re, sys
target, checksum = map(pathlib.Path, sys.argv[1:])
with checksum.open("rb") as stream:
    raw = stream.read(1025)
match = re.fullmatch(rb"([0-9a-fA-F]{64})(?:[ \t]+\*?" + re.escape(target.name.encode()) + rb")?\r?\n?", raw)
if match is None:
    raise SystemExit("invalid publisher checksum format")
with target.open("rb") as stream:
    observed = hashlib.file_digest(stream, "sha256").hexdigest()
if not hmac.compare_digest(observed, match.group(1).decode().lower()):
    raise SystemExit("publisher checksum mismatch")
print(target.name, observed)
PY
}
kind_url="https://github.com/kubernetes-sigs/kind/releases/download/${KIND_VERSION}/kind-linux-amd64"
fetch "$kind_url" kind-linux-amd64
fetch "$kind_url.sha256sum" kind-linux-amd64.sha256sum
verify_checksum kind-linux-amd64 kind-linux-amd64.sha256sum
kubectl_url="https://dl.k8s.io/release/${KUBECTL_VERSION}/bin/linux/amd64/kubectl"
fetch "$kubectl_url" kubectl
fetch "$kubectl_url.sha256" kubectl.sha256
verify_checksum kubectl kubectl.sha256
helm_archive="helm-${HELM_VERSION}-linux-amd64.tar.gz"
fetch "https://get.helm.sh/$helm_archive" "$helm_archive"
fetch "https://get.helm.sh/$helm_archive.sha256sum" "$helm_archive.sha256sum"
verify_checksum "$helm_archive" "$helm_archive.sha256sum"
# All three downloads are verified before any installation.
tar -xzf "$helm_archive" linux-amd64/helm
sudo install -m 0755 kind-linux-amd64 /usr/local/bin/kind
sudo install -m 0755 kubectl /usr/local/bin/kubectl
sudo install -m 0755 linux-amd64/helm /usr/local/bin/helm
kind version
kubectl version --client
helm version
