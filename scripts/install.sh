#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# Install selected development components, not a deployed platform.
set -euo pipefail

mode=${INSTALL_MODE:-full}
fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }
for arg in "$@"; do
    case "$arg" in
        --minimal|--standard|--full) mode=${arg#--} ;;
        *) fail "unknown argument: $arg" ;;
    esac
done
case "$mode" in minimal|standard|full) ;; *) fail "unknown install mode: $mode" ;; esac
root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
cd "$root"
printf 'Installing development components (%s)\n' "$mode"

command -v go >/dev/null 2>&1 || fail 'Go 1.23+ required (see core/cli/pf/go.mod)'
if [[ "$mode" != minimal ]]; then
    command -v cargo >/dev/null 2>&1 || fail 'Rust/cargo required for standard/full'
fi
if [[ "$mode" == full ]]; then
    if command -v python3 >/dev/null 2>&1; then py=python3
    elif command -v python >/dev/null 2>&1; then py=python
    else fail 'Python required for full dependency install'
    fi
fi

# Build into new paths; an old binary must not satisfy a failed or missing build.
scratch=$(mktemp -d "${TMPDIR:-/tmp}/pf-install.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
(cd core/cli/pf && go build -o "$scratch/pf" .) || fail 'CLI build failed'
[[ -s "$scratch/pf" && -x "$scratch/pf" ]] || fail 'CLI build produced no executable'
mv -f -- "$scratch/pf" core/cli/pf/pf
mkdir -p bundles
printf 'PASS: CLI build\n'

if [[ -f cmd/specdoc/main.go ]]; then
    (cd cmd/specdoc && go build -o "$scratch/specdoc" .) || fail 'SpecDoc build failed'
    [[ -s "$scratch/specdoc" && -x "$scratch/specdoc" ]] || fail 'SpecDoc build produced no executable'
    mv -f -- "$scratch/specdoc" cmd/specdoc/specdoc
    printf 'PASS: SpecDoc build\n'
else
    printf 'SKIP: optional SpecDoc source absent\n'
fi

if [[ "$mode" != minimal ]]; then
    cargo build --workspace || fail 'Rust workspace build failed'
    printf 'PASS: Rust workspace build\n'
fi

if [[ "$mode" == full ]]; then
    for req in tests/integration/requirements.txt tests/proof-fuzz/requirements.txt tools/compliance/requirements.txt tools/insure/requirements.txt tools/proofbot/requirements.txt; do
        if [[ -f "$req" ]]; then
            "$py" -m pip install -r "$req" || fail "dependency install failed: $req"
        fi
    done
    if [[ -f console/package.json ]]; then
        if command -v node >/dev/null 2>&1; then
            command -v npm >/dev/null 2>&1 || fail 'npm missing for console install'
            (cd console && npm install --no-audit --no-fund) || fail 'console dependency install failed'
            printf 'PASS: console dependencies\n'
        else
            printf 'SKIP: optional console dependencies (Node.js absent)\n'
        fi
    else
        printf 'SKIP: optional console source absent\n'
    fi
fi

# Reuse the strict first-run CLI smoke; it owns its temporary bundle and archive.
bash scripts/test-new-user.sh --minimal || fail 'CLI first-run smoke failed'
if [[ "$mode" != minimal ]]; then
    if command -v lake >/dev/null 2>&1; then
        (cd spec-templates/v1/proofs && lake build) || fail 'Lean template build failed'
        printf 'PASS: Lean template build\n'
    else
        printf 'SKIP: optional Lean toolchain absent\n'
    fi
else
    printf 'SKIP: Lean and Rust outside minimal installation scope\n'
fi

printf 'PASS: selected development installation steps (%s); not full platform qualification\n' "$mode"
printf 'See docs/guides/reuse-and-extend.md and CONTRIBUTING.md for scoped tests.\n'
