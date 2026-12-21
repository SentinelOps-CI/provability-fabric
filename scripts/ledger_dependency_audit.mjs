// SPDX-License-Identifier: Apache-2.0
// Capture npm's actual advisory inventory, not a reconstructed version guess.
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";

const root = process.cwd();
const out = resolve(process.argv[2] ?? "");
if (!process.argv[2] || out === root) throw new Error("Specify a separate audit output directory");
const cases = [
  ["standalone-production", "runtime/ledger", ["--workspaces=false", "--omit=dev"]],
  ["standalone-all", "runtime/ledger", ["--workspaces=false"]],
  ["workspace-production", ".", ["--workspace=provability-fabric-ledger", "--include-workspace-root=false", "--omit=dev"]],
  ["workspace-all", ".", ["--workspace=provability-fabric-ledger", "--include-workspace-root=false"]],
];
function loadReport(name) {
  const report = JSON.parse(readFileSync(resolve(out, name + ".json"), "utf8"));
  const counts = report.metadata?.vulnerabilities;
  if (report.error || !counts || !report.vulnerabilities ||
      !["info","low","moderate","high","critical","total"].every(k => Number.isSafeInteger(counts[k]) && counts[k] >= 0)) {
    throw new Error("Invalid or unavailable npm audit report: " + name);
  }
  if (counts.total !== counts.info + counts.low + counts.moderate + counts.high + counts.critical) {
    throw new Error("Inconsistent npm audit counts: " + name);
  }
  return counts;
}
if (process.argv[3] === "--gate") {
  const failed = cases.filter(([name]) => name.endsWith("-production"))
    .filter(([name]) => { const c = loadReport(name); return c.high + c.critical > 0; });
  if (failed.length) {
    console.error("High/critical production advisories: " + failed.map(x => x[0]).join(", "));
    process.exitCode = 1;
  }
} else {
  mkdirSync(out, { recursive: false });
  const summary = {};
  for (const [name, cwd, flags] of cases) {
    const lock = resolve(root, cwd, "package-lock.json");
    const before = createHash("sha256").update(readFileSync(lock)).digest("hex");
    const run = spawnSync("npm", ["audit", "--package-lock-only", "--json", ...flags], {
      cwd: resolve(root, cwd), encoding: "utf8", timeout: 120_000, maxBuffer: 16 * 1024 * 1024,
    });
    writeFileSync(resolve(out, name + ".json"), run.stdout ?? "");
    writeFileSync(resolve(out, name + ".stderr.txt"), run.stderr ?? "");
    if (run.error || ![0, 1].includes(run.status)) throw new Error("npm audit process failed: " + name);
    const counts = loadReport(name);
    const after = createHash("sha256").update(readFileSync(lock)).digest("hex");
    if (before !== after) throw new Error("Audit mutated lockfile: " + name);
    summary[name] = { lock_sha256: before, npm_exit: run.status, counts };
    console.log(name, JSON.stringify(summary[name]));
  }
  writeFileSync(resolve(out, "summary.json"), JSON.stringify(summary, null, 2) + "\n");
}
