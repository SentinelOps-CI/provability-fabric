// SPDX-License-Identifier: Apache-2.0
// Capture actual npm audit reports and bind their gate to current lockfiles.
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

const SEVERITIES = ["info", "low", "moderate", "high", "critical"];
const cases = [
  ["standalone-production", "runtime/ledger", ["--workspaces=false", "--omit=dev"]],
  ["standalone-all", "runtime/ledger", ["--workspaces=false"]],
  ["workspace-production", ".", ["--workspace=provability-fabric-ledger", "--include-workspace-root=false", "--omit=dev"]],
  ["workspace-all", ".", ["--workspace=provability-fabric-ledger", "--include-workspace-root=false"]],
];
const hash = data => createHash("sha256").update(data).digest("hex");
const record = value => value !== null && typeof value === "object" && !Array.isArray(value);
const sameKeys = (value, keys) => record(value) && Object.keys(value).length === keys.length &&
  keys.every(key => Object.hasOwn(value, key));
const natural = value => Number.isSafeInteger(value) && value >= 0;

export function validateReport(report, lock, name) {
  const counts = report?.metadata?.vulnerabilities;
  if (!record(report) || report.error || report.auditReportVersion !== 2 ||
      !record(report.vulnerabilities) || !record(lock?.packages) ||
      !sameKeys(counts, [...SEVERITIES, "total"]) || !Object.values(counts).every(natural) ||
      !natural(report.metadata?.dependencies?.total) || report.metadata.dependencies.total === 0) {
    throw new Error("Invalid or unavailable npm audit report: " + name);
  }
  const actual = Object.fromEntries(SEVERITIES.map(key => [key, 0]));
  for (const [key, finding] of Object.entries(report.vulnerabilities)) {
    if (!record(finding) || finding.name !== key || !SEVERITIES.includes(finding.severity) ||
        !Array.isArray(finding.nodes) || finding.nodes.length === 0 ||
        new Set(finding.nodes).size !== finding.nodes.length ||
        finding.nodes.some(node => typeof node !== "string" || !Object.hasOwn(lock.packages, node))) {
      throw new Error("Invalid npm audit finding or unknown lockfile node: " + name);
    }
    actual[finding.severity]++;
  }
  if (SEVERITIES.some(key => counts[key] !== actual[key]) ||
      counts.total !== Object.values(actual).reduce((a, b) => a + b, 0)) {
    throw new Error("Inconsistent npm audit counts: " + name);
  }
  return counts;
}

function validateCase(root, out, name, cwd, exit) {
  if (![0, 1].includes(exit)) throw new Error("Invalid audit process status: " + name);
  const lockBytes = readFileSync(resolve(root, cwd, "package-lock.json"));
  const reportBytes = readFileSync(resolve(out, name + ".json"));
  const counts = validateReport(JSON.parse(reportBytes), JSON.parse(lockBytes), name);
  if ((counts.total === 0 && exit !== 0) || (counts.high + counts.critical > 0 && exit !== 1)) {
    throw new Error("Audit status inconsistent with findings: " + name);
  }
  return { lock_sha256: hash(lockBytes), report_sha256: hash(reportBytes), npm_exit: exit, counts };
}

export function gate(root, out) {
  const summary = JSON.parse(readFileSync(resolve(out, "summary.json"), "utf8"));
  if (!sameKeys(summary, cases.map(([name]) => name))) throw new Error("Incomplete audit case inventory");
  const rejected = [];
  for (const [name, cwd] of cases) {
    const entry = summary[name];
    if (!sameKeys(entry, ["lock_sha256", "report_sha256", "npm_exit", "counts"])) {
      throw new Error("Invalid audit summary: " + name);
    }
    const actual = validateCase(root, out, name, cwd, entry.npm_exit);
    if (entry.lock_sha256 !== actual.lock_sha256 || entry.report_sha256 !== actual.report_sha256 ||
        !sameKeys(entry.counts, [...SEVERITIES, "total"]) ||
        Object.keys(actual.counts).some(key => entry.counts[key] !== actual.counts[key])) {
      throw new Error("Audit evidence does not match current lock or retained report: " + name);
    }
    if (name.endsWith("-production") && actual.counts.high + actual.counts.critical > 0) rejected.push(name);
  }
  return rejected;
}

function main() {
  const root = process.cwd();
  const out = resolve(process.argv[2] ?? "");
  if (!process.argv[2] || out === root) throw new Error("Specify a separate audit output directory");
  if (process.argv[3] === "--gate") {
    const failed = gate(root, out);
    if (failed.length) {
      console.error("High/critical production advisories: " + failed.join(", "));
      process.exitCode = 1;
    }
    return;
  }
  if (process.argv[3] !== undefined) throw new Error("Unknown audit mode");
  capture(root, out);
}

export function capture(root, out, runAudit = spawnSync) {
  mkdirSync(out, { recursive: false });
  const summary = {};
  const attempts = {};
  const failed = [];
  for (const [name, cwd, flags] of cases) {
    const lock = resolve(root, cwd, "package-lock.json");
    const before = hash(readFileSync(lock));
    const run = runAudit("npm", ["audit", "--package-lock-only", "--json", ...flags], {
      cwd: resolve(root, cwd), encoding: "utf8", timeout: 120_000, maxBuffer: 16 * 1024 * 1024,
    });
    const stdout = run.stdout ?? "";
    const stderr = run.stderr ?? "";
    writeFileSync(resolve(out, name + ".json"), stdout);
    writeFileSync(resolve(out, name + ".stderr.txt"), stderr);
    const after = hash(readFileSync(lock));
    const row = { lock_before_sha256: before, lock_after_sha256: after,
      report_sha256: hash(stdout), stderr_sha256: hash(stderr),
      npm_exit: run.status ?? null, signal: run.signal ?? null,
      status: "invalid" };
    attempts[name] = row;
    try {
      if (run.error || ![0, 1].includes(run.status)) throw new Error("process");
      if (after !== before) throw new Error("lock_mutation");
      const entry = validateCase(root, out, name, cwd, run.status);
      if (entry.lock_sha256 !== before) throw new Error("lock_mutation");
      summary[name] = entry;
      row.status = "valid";
      console.log(name, JSON.stringify(entry));
    } catch {
      failed.push(name);
      console.error("Invalid or unavailable npm audit evidence: " + name);
    }
    // Persist partial accounting after every attempt, even on later failure.
    writeFileSync(resolve(out, "attempts.json"), JSON.stringify(attempts, null, 2) + "\n");
  }
  if (failed.length) throw new Error("Incomplete or invalid audit evidence: " + failed.join(", "));
  writeFileSync(resolve(out, "summary.json"), JSON.stringify(summary, null, 2) + "\n");
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) main();
