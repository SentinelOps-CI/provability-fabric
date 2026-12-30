#!/usr/bin/env bash
# Admission / sidecar audit parity vs reference normalize.py (Phase 7 PR-4).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PF_CORE_REF="${PF_CORE_REF:-$ROOT/../provability-fabric-core}"
export PF_CORE_REF

# This explicit qualification must not succeed by skipping missing references.
for reference in adapters/provability-fabric/mcp_sidecar/normalize.py pf-core/validator/pf_core/cli.py pf-core/schemas; do
  if [[ ! -e "$PF_CORE_REF/$reference" ]]; then
    echo "Missing PF-Core reference: $reference" >&2
    exit 1
  fi
done
python3 -c "import pytest" 2>/dev/null || python3 -m pip install -q pytest
cd "$ROOT/runtime/sidecar-watcher"
cargo build --locked --quiet --bin emit_observation
cd "$ROOT"
PYTHONPATH="$PF_CORE_REF/pf-core/validator" python3 -m pytest tests/pf_core_admission_parity/test_sidecar_normalize_parity.py -v
echo "OK: admission/sidecar normalize parity"
