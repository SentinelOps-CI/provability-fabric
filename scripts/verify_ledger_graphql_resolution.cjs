// SPDX-License-Identifier: Apache-2.0
// Regression gate for the explicitly out-of-range Apollo dependency override.
// Resolve semver from the installed, locked owner that actually declares it.
// The old root-level copy was hoisted from Jest and is removed by pruning.
const assert = require("node:assert/strict");
const { createRequire } = require("node:module");
const fs = require("node:fs");
const nativePath = require("node:path");
const path = nativePath.posix;
const root = nativePath.resolve(__dirname, "..");
const workspace = JSON.parse(fs.readFileSync(nativePath.join(root, "package-lock.json"), "utf8"));
const owner = "node_modules/@typescript-eslint/typescript-estree";
const declared = workspace.packages[owner]?.dependencies?.semver;
assert(typeof declared === "string", "locked semver owner missing");
const requireFromOwner = createRequire(nativePath.join(root, owner, "package.json"));
const installedManifest = requireFromOwner.resolve("semver/package.json");
const location = nativePath.relative(root, nativePath.dirname(installedManifest)).split(nativePath.sep).join("/");
assert(location === owner + "/node_modules/semver" || location === "node_modules/semver",
       "semver resolved outside the expected workspace graph: " + location);
const installed = JSON.parse(fs.readFileSync(installedManifest, "utf8"));
assert.equal(installed.version, workspace.packages[location]?.version, "installed semver differs from lock");
const semver = requireFromOwner("semver");
assert(semver.satisfies(installed.version, declared), "installed semver violates owner range");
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
