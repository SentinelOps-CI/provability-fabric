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
# The two observed advisories cover Apollo 5.5.2's entire utils range.
# Capture current registry metadata, then qualify a narrowly scoped,
# explicit compatibility override. This is NOT an upstream-supported range.
npm view @apollo/server@5 version dependencies engines --json > "$out/apollo-registry.json"
npm view @graphql-tools/utils@12.1.0 version engines dependencies --json > "$out/utils-registry.json"
# Align shared dev tools and use Node 22 for the workspace and ledger.
export npm_config_engine_strict=true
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
for name in ("package.json", "runtime/ledger/package.json"):
    path = Path(name)
    data = json.loads(path.read_text())
    data["engines"]["node"] = ">=22.15.0"
    overrides = data.setdefault("overrides", {})
    assert "@apollo/server" not in overrides
    overrides["@apollo/server"] = {"@graphql-tools/utils": "12.1.0"}
    path.write_text(json.dumps(data, indent=2) + "\n")
path = Path("runtime/ledger/Dockerfile")
text = path.read_text()
assert text.count("node:20-bookworm-slim") == 2
path.write_text(text.replace("node:20-bookworm-slim", "node:22-bookworm-slim"))
for name in (".github/workflows/ledger-dependency-qualification.yml",
             ".github/workflows/reusable-ci-go-node.yml"):
    path = Path(name)
    text = path.read_text()
    path.write_text(text.replace("node-version: '20'", "node-version: '22'")
                        .replace('node-version: "20"', 'node-version: "22"'))
PY
(
  cd core/sdk/typescript
  npm install --workspaces=false --package-lock-only --ignore-scripts --no-audit --no-fund
)

(
  cd runtime/ledger
  npm install --workspaces=false --package-lock-only --ignore-scripts --save-exact --no-audit --no-fund \
    '@apollo/server@5.5.2' '@as-integrations/express4@1.1.2' 'graphql@16.15.0' 'morgan@1.12.1'
  if npm audit fix --workspaces=false --package-lock-only --ignore-scripts --no-fund --json > "$out/standalone-fix.json"; then
    echo "Standalone audit fix exited zero"
  else
    code=$?
    test "$code" -eq 1
    echo "Standalone audit fix reports remaining findings"
  fi
)
# Run 46248322189 resolved the standalone graph to zero findings, but npm
# retained stale nested workspace nodes despite updated manifest snapshots.
# Resolve a clean root graph from the independently generated direct pins.
# All pin changes and the native graph are retained for review.
cp package-lock.json "$out/original-root-package-lock.json"
python3 - <<'PY'
import json
from pathlib import Path
for workspace in ("runtime/ledger", "core/sdk/typescript"):
    path = Path(workspace) / "package.json"
    lock = json.loads((path.parent / "package-lock.json").read_text())["packages"]
    manifest = json.loads(path.read_text())
    for field in ("dependencies", "devDependencies"):
        for name in manifest.get(field, {}):
            version = lock["node_modules/" + name]["version"]
            assert isinstance(version, str) and version
            manifest[field][name] = version
    path.write_text(json.dumps(manifest, indent=2) + "\n")
PY
for workspace in runtime/ledger core/sdk/typescript; do
  (
    cd "$workspace"
    npm install --workspaces=false --package-lock-only --ignore-scripts --no-audit --no-fund
  )
done
rm package-lock.json
npm install --package-lock-only --ignore-scripts --no-audit --no-fund
# Do not mutate a fresh graph with audit fix before measuring it.
# Keep the generated candidate even when subsequent qualification fails.
git diff --binary > "$out/candidate.patch"
git diff --name-only > "$out/changed-files.txt"
mkdir -p "$out/locks"
cp package.json "$out/locks/root-package.json"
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
    assert(resolved, file + ": unresolved " + location);
    const compatible = semver.satisfies(resolved.version, range);
    if (!compatible) {
      assert(location.endsWith("/@apollo/server") && pkg.version === "5.5.2" &&
             resolved.version === "12.1.0", file + ": unexpected override " + location + " " + range);
      console.log("EXPLICIT APOLLO RANGE EXCEPTION", file, location, range, resolved.version);
    }
    assert(semver.gt(resolved.version, "12.0.1"), "vulnerable utils: " + resolved.version);
    edges++;
    console.log(file, location, range, resolved.version);
  }
  assert(edges >= 3, file + ": missing dependency edges");
  for (const [location, pkg] of Object.entries(packages)) {
    if (location.endsWith("/@graphql-tools/utils")) {
      assert(semver.gt(pkg.version, "12.0.1"), file + ": vulnerable locked package " + location);
    }
  }
}
JS
(cd runtime/ledger && node --input-type=module < ../../scripts/qualify_ledger_graphql_http.mjs)
npm ci -w @provability-fabric/core-sdk-typescript --include-workspace-root=false --no-audit --no-fund
npm test -w @provability-fabric/core-sdk-typescript -- --runInBand
docker build -t pf-ledger:apollo5-candidate runtime/ledger
docker run --rm --entrypoint node pf-ledger:apollo5-candidate --version
node scripts/ledger_dependency_audit.mjs "$out/reports" --gate
