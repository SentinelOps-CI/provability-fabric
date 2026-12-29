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
  mkdir -p "$(dirname "$out/$path.olean")"
  (cd "$dir" && lean -o "$out/$path.olean" "$path.lean")
}

audit() {
  lean -DwarningAsError=true --run "$root/tests/lean/CheckAxioms.lean" "$@"
}

# The role policy and the DSL define distinct Fabric.Action types. Keep their
# environments separate. Each agent and template also owns a module named Spec.
compile proofs Policy
compile proofs Spec
audit Policy Spec
modules=(ActionDSL ActionDSL.Safety ActionDSL.Extended Budget Runtime.MicroInterp
         Runtime.Refinement Runtime.ResponseBound Runtime.ExtendedAdapter)
for module in "${modules[@]}"; do
  compile core/lean-libs "$module"
done
audit "${modules[@]}"
compile core/lean-libs Fabric
for dir in spec-templates/v1/proofs bundles/*/proofs; do
  compile "$dir" Spec
  audit Spec
done
