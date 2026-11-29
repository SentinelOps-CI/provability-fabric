#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Prospective resolution only: run from a disposable checkout.
set -euo pipefail
test "${GITHUB_ACTIONS:-}" = true
out="${1:?output directory required}"
mkdir -p "$out"
git diff --exit-code
# Official Apollo 5 Express v4 integration; preserve the existing middleware.
python3 - <<'PY'
from pathlib import Path
files = sorted(Path("runtime/ledger/src").rglob("*.ts"))
changed = []
for path in files:
    text = path.read_text(encoding="utf-8")
    if "@apollo/server/express4" in text:
        path.write_text(text.replace("@apollo/server/express4", "@as-integrations/express4"), encoding="utf-8")
        changed.append(str(path))
assert set(changed) == {"runtime/ledger/src/simple-server.ts",
                        "runtime/ledger/src/profiles/dev.ts",
                        "runtime/ledger/src/profiles/production.ts"}, changed
PY
# The observed audit excludes Apollo <=5.4.0 and morgan <=1.12.0.
# Let the registry resolve the compatible integration and GraphQL version;
# save the exact selected direct versions. No forced overrides.
(
  cd runtime/ledger
  npm install --workspaces=false --package-lock-only --ignore-scripts --save-exact --no-audit --no-fund \
    '@apollo/server@^5.5.0' '@as-integrations/express4@^1' 'graphql@^16.11.0' 'morgan@^1.12.1'
  if npm audit fix --workspaces=false --package-lock-only --ignore-scripts --no-fund --json > "$out/standalone-fix.json"; then
    echo "Standalone audit fix exited zero"
  else
    code=$?
    test "$code" -eq 1
    echo "Standalone audit fix reports remaining findings"
  fi
)
npm install --package-lock-only --ignore-scripts --no-audit --no-fund
if npm audit fix --workspace=provability-fabric-ledger --include-workspace-root=false --package-lock-only --ignore-scripts --no-fund --json > "$out/workspace-fix.json"; then
  echo "Workspace audit fix exited zero"
else
  code=$?
  test "$code" -eq 1
  echo "Workspace audit fix reports remaining findings"
fi
# Keep the generated candidate even when subsequent qualification fails.
git diff --binary > "$out/candidate.patch"
git diff --name-only > "$out/changed-files.txt"
mkdir -p "$out/locks"
cp package-lock.json "$out/locks/root-package-lock.json"
cp runtime/ledger/package-lock.json "$out/locks/ledger-package-lock.json"
cp runtime/ledger/package.json "$out/locks/ledger-package.json"
node scripts/check_npm_lockfile_parity.mjs
node scripts/ledger_dependency_audit.mjs "$out/reports"
npm ci -w provability-fabric-ledger --include-workspace-root=false --no-audit --no-fund
(
  cd runtime/ledger
  npm run prisma:generate
  npm run typecheck:server
  npm run build
  npm test -- --runInBand
)
docker build -t pf-ledger:apollo5-candidate runtime/ledger
node scripts/ledger_dependency_audit.mjs "$out/reports" --gate
