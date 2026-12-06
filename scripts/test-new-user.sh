#!/bin/bash
# SPDX-License-Identifier: Apache-2.0
# First-run smoke checks; does not establish full platform qualification.
set -euo pipefail

mode=${TEST_MODE:-full}
fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }
for arg in "$@"; do
    case "$arg" in
        --minimal|--standard|--full) mode=${arg#--} ;;
        *) fail "unknown argument: $arg" ;;
    esac
done
case "$mode" in minimal|standard|full) ;; *) fail "unknown mode: $mode" ;; esac

root=$(cd -- "$(dirname -- "$0")/.." && pwd -P)
pf="$root/core/cli/pf/pf"
if [[ ! -x "$pf" ]]; then pf="$pf.exe"; fi
[[ -f "$pf" && -x "$pf" ]] || fail 'CLI binary missing; build it first'

# pf init resolves templates relative to its working directory. Use a fresh
# temporary workspace so no existing user bundle or archive is overwritten.
work=$(mktemp -d "${TMPDIR:-/tmp}/pf-onboarding.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/spec-templates"
cp -R "$root/spec-templates/v1" "$work/spec-templates/v1"
cd "$work"

"$pf" --help || fail 'CLI help failed'
"$pf" init test-new-user-agent || fail 'CLI init failed'
bundle=bundles/test-new-user-agent
required=(spec.yaml spec.md proofs/Spec.lean proofs/lakefile.lean)
for path in "${required[@]}"; do
    [[ -f "$bundle/$path" && -s "$bundle/$path" ]] || fail "missing or empty bundle file: $path"
done
"$pf" bundle pack "$bundle" -o "$work/bundle.tar.gz" || fail 'bundle pack failed'
[[ -s "$work/bundle.tar.gz" ]] || fail 'bundle archive missing or empty'
tar -tzf "$work/bundle.tar.gz" > "$work/archive-members.txt" || fail 'invalid bundle archive'
for path in "${required[@]}"; do
    grep -Fxq -- "$path" "$work/archive-members.txt" || fail "missing archive member: $path"
done
printf 'PASS: CLI help, init, required files and unsigned bundle archive\n'

if [[ "$mode" != minimal ]]; then
    if [[ -f "$root/cmd/specdoc/specdoc" || -f "$root/cmd/specdoc/specdoc.exe" ]]; then
        printf 'INFO: optional SpecDoc binary present (not executed)\n'
    else
        printf 'SKIP: optional SpecDoc binary absent\n'
    fi
    if command -v lake >/dev/null 2>&1; then
        # The repository template references vendored libraries by relative path.
        (cd "$root/spec-templates/v1/proofs" && lake build) || fail 'Lean build failed'
        printf 'PASS: Lean repository template build\n'
    else
        printf 'SKIP: optional Lean toolchain absent\n'
    fi
    command -v cargo >/dev/null 2>&1 || fail 'Rust toolchain required for standard/full smoke'
    cd "$root"
    cargo test --workspace --exclude sidecar-watcher || fail 'Rust workspace tests failed'
    cargo test -p sidecar-watcher --lib || fail 'sidecar library tests failed'
    cargo test -p sidecar-watcher --tests || fail 'sidecar integration tests failed'
    printf 'PASS: selected Rust tests\n'
else
    printf 'SKIP: Lean and Rust checks outside minimal scope\n'
fi
printf 'PASS: required first-run smoke checks (%s); not full platform qualification\n' "$mode"
