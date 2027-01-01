#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Compile from source with the pinned compiler. No Lake cache, vendor tree or
# network access is needed once the toolchain is installed.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
pin=$(tr -d '\r\n' < lean-toolchain)
# Negative controls run outside this checkout, beyond Elan's directory override.
export ELAN_TOOLCHAIN="$pin"
version=$(lean --version)
echo "$version"
if [[ $version != "Lean (version ${pin##*:v},"* ]]; then
  echo "Expected $pin" >&2
  exit 1
fi

compile() {
  local dir=$1 module=$2
  local path=${module//./\/}
  if [[ -f $dir/lean-toolchain ]] && [[ $(tr -d '\r\n' < "$dir/lean-toolchain") != "$pin" ]]; then
    echo "$dir has a different Lean toolchain" >&2
    exit 1
  fi
  echo "Compiling $dir/$path.lean"
  if [[ $dir != "$out" ]]; then
    printf '%s\n' "${dir#./}/$path.lean" | sed 's|^\./||' >> "$out/checked"
  fi
  mkdir -p "$(dirname "$out/$path.olean")"
  (cd "$dir" && lean -o "$out/$path.olean" "$path.lean")
}

audit() {
  lean -DwarningAsError=true --run "$root/tests/lean/CheckAxioms.lean" "$@"
}

# The role policy and the DSL define distinct Fabric.Action types. Keep their
# environments separate. Each agent and template also owns a module named Spec.
compile . Fabric
compile core/lean-libs RolePolicy.Types
compile core/lean-libs SampleSpec
compile proofs Policy
compile proofs Spec
compile tests/lean NIPrefixChecks
compile tests/lean NIFirstOutput
audit RolePolicy.Types Policy SampleSpec NIPrefixChecks NIFirstOutput
audit Spec require Spec.example_theorem
lean -DwarningAsError=true --run tests/lean/NILabelOrder.lean > "$out/ni-label-order.jsonl"
diff -u runtime/sidecar-watcher/ni-label-order.jsonl "$out/ni-label-order.jsonl"
compile tests/lean AdapterSyscalls
audit AdapterSyscalls
lean -DwarningAsError=true --run tests/lean/AdapterSyscalls.lean > "$out/syscall-names.json"
diff -u adapters/common/syscall-names.json "$out/syscall-names.json"
compile tests/lean BucketMap
audit BucketMap
compile tests/lean CertWire
audit CertWire
lean -DwarningAsError=true --run tests/lean/CertWire.lean > "$out/cert-wire.json"
diff -u runtime/sidecar-watcher/cert-wire.json "$out/cert-wire.json"
compile tests/lean ReplayChunks
compile tests/lean AdapterPolicy
audit ReplayChunks AdapterPolicy
modules=(ActionDSL ActionDSL.Safety ActionDSL.Extended ActionDSL.Windows Budget Capability Sandbox
         Plan Redaction Invariants Privacy Delta.Typing Runtime.Schedule GenTrace ProofBench
         Runtime.MicroInterp
         Runtime.Refinement Runtime.ResponseBound Runtime.WasiImports Runtime.ExtendedAdapter
         Runtime.BoundedFIFO Runtime.GrantLedger Runtime.Signing Runtime.Release)
for module in "${modules[@]}"; do
  compile core/lean-libs "$module"
done
audit "${modules[@]}"
# Require the measured verdict and compare every generated fixture to the
# version consumed by the native tests. A partial generator run must fail.
compile tests/lean FIFOSlot
audit FIFOSlot
compile tests/lean TimingEvidence
audit TimingEvidence
lean -DwarningAsError=true --run tests/lean/FIFOTraces.lean > "$out/fifo.csv"
test "$(wc -l < "$out/fifo.csv")" -eq 6144
sha256sum "$out/fifo.csv" | cut -d' ' -f1 > "$out/fifo.sha256"
diff -u runtime/sidecar-watcher/fifo-traces.sha256 "$out/fifo.sha256"
lean -DwarningAsError=true --run tests/lean/FIFOConcurrent.lean > "$out/fifo-concurrent.csv"
test "$(wc -l < "$out/fifo-concurrent.csv")" -eq 168
diff -u runtime/sidecar-watcher/fifo-concurrent.csv "$out/fifo-concurrent.csv"
lean -DwarningAsError=true --run tests/lean/GrantCases.lean > "$out/grant-cases.txt"
diff -u runtime/kms-proxy/grant-cases.txt "$out/grant-cases.txt"
lean -DwarningAsError=true --run tests/lean/ReleaseCases.lean > "$out/release-cases.csv"
diff -u tests/lean/release-cases.csv "$out/release-cases.csv"
printf '%s\n' tests/lean/{FIFOTraces,FIFOConcurrent,GrantCases,ReleaseCases}.lean >> "$out/checked"
# Regenerate the full finite reference used by cargo test -p wasm-sandbox.
lean -DwarningAsError=true --run tests/lean/WasiImportTables.lean > "$out/import-tables.jsonl"
diff -u runtime/wasm-sandbox/import-tables.jsonl "$out/import-tables.jsonl"
compile core/lean-libs Fabric
# The compatibility wrapper shares its filename with the original exporter.
# Give it a distinct module path to prevent it from importing itself.
compile core/lean-libs ExportDFA
mkdir -p "$out/lean-tools"
lean --root=core -o "$out/lean-tools/ExportDFA.olean" core/lean-tools/ExportDFA.lean
audit '«lean-tools».ExportDFA' require Fabric.ExportDFA.cli_forms_agree
compile core/lean-tools LabelerGen
audit LabelerGen
compile tests/lean gentrace_spec
audit gentrace_spec
lean -DwarningAsError=true --run tests/lean/gentrace_spec.lean
compile core/lean-libs ART
audit ART
# Recreate sample sources in isolation. A stale or missing fixture is a failure.
mkdir -p "$out/generated"
(cd "$out/generated" && python3 "$root/tools/art_fetch.py")
for sample in "$out"/generated/bundles/art/*; do
  name=${sample##*/}
  for file in spec.yaml proofs/{Spec.lean,lakefile.lean,lean-toolchain}; do
    diff -u "bundles/art/$name/$file" "$sample/$file"
  done
done
for dir in bundles/art/*/proofs; do
  name=${dir%/proofs}
  name=${name##*/}
  compile "$dir" Spec
  audit Spec require "ART.${name//_/}.behavior"
done
compile tests/lean trace_props
compile tests/lean capability_props
audit trace_props capability_props
compile spec-templates/v1/proofs PolicyTrace
audit PolicyTrace
compile spec-templates/v1/proofs Spec
audit Spec require Spec.example_theorem

# Pin the existing bundles and central claims so removal is a check failure.
# Additional first-level bundles also have to compile and contain theorems.
for bundle in my-agent test-agent-2 test-new-user-agent test-replay-agent; do
  test -f "bundles/$bundle/proofs/Spec.lean" || { echo "Missing bundle: $bundle" >&2; exit 1; }
done
for dir in bundles/*/proofs; do
  compile "$dir" Spec
  case "$dir" in
    bundles/my-agent/proofs) audit Spec require Spec.my_agent_budget_verification ;;
    bundles/test-agent-2/proofs) audit Spec require Spec.test_agent_2_budget_verification ;;
    bundles/test-new-user-agent/proofs) audit Spec require Spec.test_user_budget_verification ;;
    bundles/test-replay-agent/proofs) audit Spec require Spec.test_replay_agent_budget_verification ;;
    *) audit Spec ;;
  esac
done

# Check the package descriptions as Lean sources too. This does not fetch
# dependencies or run Lake build actions.
for package in . core/lean-libs proofs spec-templates/v1/proofs bundles/*/proofs bundles/art/*/proofs; do
  lean "$package/lakefile.lean"
  printf '%s\n' "$package/lakefile.lean" | sed 's|^\./||' >> "$out/checked"
done
# Sources elaborated directly above as programs or under a separate module root.
printf '%s\n' tests/lean/{CheckAxioms,NILabelOrder,WasiImportTables}.lean \
  core/lean-tools/ExportDFA.lean >> "$out/checked"
LC_ALL=C sort -u "$out/checked" > "$out/sources"
if [[ -e .git ]]; then
  git ls-files -- '*.lean' | LC_ALL=C sort > "$out/tracked"
  diff -u "$out/tracked" "$out/sources"
fi
echo "Checked $(wc -l < "$out/sources") Lean source files including package descriptions"

# Negative controls. An unrelated error (for example a missing import) must
# never be mistaken for rejection of the specific invalid proof dependency.
cat > "$out/Untrusted.lean" <<'LEAN'
axiom untrustedClaim : False
theorem indirect : False := untrustedClaim
LEAN
cat > "$out/CheckNegative.lean" <<'LEAN'
import Untrusted
theorem selected : False := indirect
LEAN
compile "$out" Untrusted
compile "$out" CheckNegative
if audit CheckNegative > "$out/untrusted.log" 2>&1 ||
    ! grep -Fq 'unexpected axiom untrustedClaim' "$out/untrusted.log"; then
  cat "$out/untrusted.log" >&2
  echo 'Expected rejection of an indirect untrusted axiom' >&2
  exit 1
fi
if audit Policy require Fabric.missingClaim > "$out/missing.log" 2>&1 ||
    ! grep -Fq 'missing theorems [Fabric.missingClaim]' "$out/missing.log"; then
  cat "$out/missing.log" >&2
  echo 'Expected rejection of a missing theorem' >&2
  exit 1
fi
echo 'Negative controls passed'
