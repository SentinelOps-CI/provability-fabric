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
# The first native resolution chose Apollo 5.5.2 with utils 12.0.1,
# still affected by GHSA-c4qx-w738-7hr3. Apollo permits 10.9.1,
# while its resolved merge/schema packages need ^12.0.1. Pin the
# former as an explicit resolution constraint and let npm resolve
# the latter separately. Verify every affected edge and audit again.
# Align the four shared dev tools to the previously resolved workspace
# versions, preserving explicit parity across both standalone paths.
python3 - <<'PY'
import json
from pathlib import Path
for name in ("runtime/ledger/package.json", "core/sdk/typescript/package.json"):
    path = Path(name)
    data = json.loads(path.read_text())
    for key, version in {"@eslint/js": "9.39.5", "eslint": "9.39.5",
                         "typescript": "5.9.3", "typescript-eslint": "8.74.0"}.items():
        assert key in data["devDependencies"]
        data["devDependencies"][key] = version
    path.write_text(json.dumps(data, indent=2) + "\n")
PY
(
  cd core/sdk/typescript
  npm install --workspaces=false --package-lock-only --ignore-scripts --no-audit --no-fund
)

(
  cd runtime/ledger
  npm install --workspaces=false --package-lock-only --ignore-scripts --save-exact --no-audit --no-fund \
    '@apollo/server@5.5.2' '@as-integrations/express4@1.1.2' 'graphql@16.15.0' 'morgan@1.12.1' '@graphql-tools/utils@10.9.1'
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
cp core/sdk/typescript/package.json "$out/locks/sdk-package.json"
cp core/sdk/typescript/package-lock.json "$out/locks/sdk-package-lock.json"
node scripts/ledger_dependency_audit.mjs "$out/reports"
node scripts/check_npm_lockfile_parity.mjs
npm ci -w provability-fabric-ledger --include-workspace-root=false --no-audit --no-fund
(
  cd runtime/ledger
  npm run prisma:generate
  npm run typecheck:server
  npm run build
  npm test -- --runInBand
)
# Check the actual dependency ranges, independently of npm's override semantics.
node --input-type=commonjs <<'JS'
const assert = require("node:assert/strict");
const semver = require("semver");
const path = require("node:path").posix;
for (const file of ["package-lock.json", "runtime/ledger/package-lock.json"]) {
  const lock = JSON.parse(require("node:fs").readFileSync(file, "utf8"));
  const packages = lock.packages;
  const name = "@graphql-tools/utils";
  let edges = 0;
  for (const [location, pkg] of Object.entries(packages)) {
    const range = pkg.dependencies?.[name];
    if (!range) continue;
    let parent = location, resolved;
    while (true) {
      resolved = packages[path.join(parent, "node_modules", name)];
      if (resolved || !parent || parent === ".") break;
      parent = path.dirname(parent);
    }
    assert(resolved && semver.satisfies(resolved.version, range), file + ": " + location + " " + range);
    assert(!semver.satisfies(resolved.version, ">=10.10.1 <=12.0.1"), "vulnerable utils: " + resolved.version);
    edges++;
    console.log(file, location, range, resolved.version);
  }
  assert(edges >= 3, file + ": missing dependency edges");
}
JS
npm ci -w @provability-fabric/core-sdk-typescript --include-workspace-root=false --no-audit --no-fund
npm test -w @provability-fabric/core-sdk-typescript -- --runInBand
docker build -t pf-ledger:apollo5-candidate runtime/ledger
node scripts/ledger_dependency_audit.mjs "$out/reports" --gate
