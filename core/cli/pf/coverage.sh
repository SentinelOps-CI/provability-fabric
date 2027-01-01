#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Collect both package tests and the CLI processes launched from cmd/.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PF_CLI_TEST_BINARY="$work/pf"
export PF_CLI_COVERAGE_DIR="$work/counters"
mkdir "$PF_CLI_COVERAGE_DIR"
go build -mod=readonly -cover -covermode=set -coverpkg=./... -o "$PF_CLI_TEST_BINARY" .
go test -mod=readonly -count=1 -v -covermode=set -coverpkg=./... -coverprofile="$work/tests.out" ./...
compgen -G "$PF_CLI_COVERAGE_DIR/covcounters.*" >/dev/null || {
  echo "Missing CLI subprocess coverage" >&2
  exit 1
}
go tool covdata textfmt -i="$PF_CLI_COVERAGE_DIR" -o="$work/cli.out"
python3 check_coverage.py "$work/tests.out" "$work/cli.out"
