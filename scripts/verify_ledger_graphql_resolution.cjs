// SPDX-License-Identifier: Apache-2.0
// Regression gate for the explicitly out-of-range Apollo dependency override.
// semver is provided by the installed locked ledger development graph.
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
