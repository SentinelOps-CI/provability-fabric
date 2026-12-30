#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Local test-profile entry point. Every invocation counts, including the first.
set -euo pipefail
export CARGO_TERM_COLOR=never
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
source_id=$(git rev-parse HEAD 2>/dev/null || echo local)
report=${1:-"$tmp/report"}
python3 scripts/sidecar_timing.py build "$tmp/bin" --source "$source_id" --profile test
python3 scripts/sidecar_timing.py run "$tmp/bin" --source "$source_id" --profile test --report "$report"
