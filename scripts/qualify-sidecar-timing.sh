#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run from the repository root. Every invocation counts, including the first.
set -euo pipefail
export CARGO_TERM_COLOR=never
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
filters=(
  concurrency::tests::test_performance_benchmark
  dfa::tests::test_performance_benchmark
  ifc_labels::tests::test_performance_benchmark
  crypto::tests::test_signing_performance_benchmark
)
cargo test --locked -p sidecar-watcher --lib --no-run
# Record hardware context without selecting or discarding any measurements.
if [[ -r /proc/cpuinfo ]]; then
  awk '/^(model name|Hardware)[[:space:]]*:/ {print; exit}' /proc/cpuinfo
fi
status=0
for trial in 1 2 3; do
  echo "Timing trial $trial of 3"
  if ! cargo test --locked -p sidecar-watcher --lib -- \
      --test-threads=1 --exact --nocapture "${filters[@]}" 2>&1 | tee "$tmp/$trial"; then
    status=1
  fi
  if ! grep -q '^test result: ok. 4 passed; 0 failed; 0 ignored;' "$tmp/$trial"; then
    status=1
  fi
done
exit "$status"
