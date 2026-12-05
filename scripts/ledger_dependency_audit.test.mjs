// SPDX-License-Identifier: Apache-2.0
import assert from "node:assert/strict";
import { test } from "node:test";
import { createHash } from "node:crypto";
import { mkdtempSync, mkdirSync, writeFileSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { capture, gate, validateReport } from "./ledger_dependency_audit.mjs";

const lock = { packages: { "": {}, "node_modules/ws": {version: "8.21.0"} } };
const counts = high => ({info: 0, low: 0, moderate: 0, high, critical: 0, total: high});
function report(high = 0) {
  return { auditReportVersion: 2, vulnerabilities: high ? {
    ws: {name: "ws", severity: "high", nodes: ["node_modules/ws"]}
  } : {}, metadata: { vulnerabilities: counts(high), dependencies: { total: 2 } } };
}
const hash = bytes => createHash("sha256").update(bytes).digest("hex");
function fixture(t, high = 0) {
  const root = mkdtempSync(join(tmpdir(), "pf-audit-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const out = join(root, "out");
  mkdirSync(out);
  mkdirSync(join(root, "runtime", "ledger"), {recursive: true});
  const raw = JSON.stringify(lock);
  for (const path of ["package-lock.json", "runtime/ledger/package-lock.json"]) writeFileSync(join(root,path),raw);
  const summary = {};
  for (const name of ["standalone-production","standalone-all","workspace-production","workspace-all"]) {
    const value = JSON.stringify(report(high));
    writeFileSync(join(out,name+".json"),value);
    summary[name] = { lock_sha256: hash(raw), report_sha256: hash(value), npm_exit: high ? 1 : 0, counts: counts(high) };
  }
  writeFileSync(join(out,"summary.json"),JSON.stringify(summary));
  return {root,out,summary};
}
test("recompute severity counts and require real locked nodes", () => {
  assert.deepEqual(validateReport(report(1),lock,"test"),counts(1));
  const bad = report(1); bad.metadata.vulnerabilities = counts(0);
  assert.throws(() => validateReport(bad,lock,"test"),/Inconsistent/);
  const missing = report(1); missing.vulnerabilities.ws.nodes = ["node_modules/absent"];
  assert.throws(() => validateReport(missing,lock,"test"),/unknown lockfile node/);
  const zero = report(); zero.metadata.dependencies.total = 0;
  assert.throws(() => validateReport(zero,lock,"test"),/Invalid/);
});
test("all four exact reports are required, and production findings reject", t => {
  const clean=fixture(t); assert.deepEqual(gate(clean.root,clean.out),[]);
  const bad=fixture(t,1);
  assert.deepEqual(gate(bad.root,bad.out),["standalone-production","workspace-production"]);
  delete bad.summary["workspace-all"];
  writeFileSync(join(bad.out,"summary.json"),JSON.stringify(bad.summary));
  assert.throws(() => gate(bad.root,bad.out),/Incomplete/);
});
test("reject changed lockfile and modified report even if counts stay unchanged", t => {
  const a=fixture(t);
  writeFileSync(join(a.root,"package-lock.json"),JSON.stringify({...lock,changed:true}));
  assert.throws(() => gate(a.root,a.out),/does not match/);
  const b=fixture(t);
  const path=join(b.out,"standalone-production.json");
  writeFileSync(path,readFileSync(path,"utf8")+"\n");
  assert.throws(() => gate(b.root,b.out),/does not match/);
});

test("capture every scope even when one report is invalid, and never emit a passing summary", t => {
  const {root} = fixture(t);
  const out = join(root,"attempts");
  let calls=0;
  assert.throws(() => capture(root,out,() => {
    calls++;
    return { status: calls===2 ? 1 : 0,
      stdout: JSON.stringify(calls===2 ? {error:{code:"EUNAVAILABLE"}} : report()),
      stderr: "", signal:null };
  }), /standalone-all/);
  assert.equal(calls,4);
  const records=JSON.parse(readFileSync(join(out,"attempts.json"),"utf8"));
  assert.deepEqual(Object.keys(records),["standalone-production","standalone-all","workspace-production","workspace-all"]);
  assert.equal(records["standalone-all"].status,"invalid");
  assert.equal(records["workspace-all"].status,"valid");
  assert.throws(() => gate(root,out));
  for (const name of Object.keys(records)) {
    assert.equal(records[name].report_sha256,hash(readFileSync(join(out,name+".json"))));
  }
});
