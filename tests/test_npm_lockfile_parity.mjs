// SPDX-License-Identifier: Apache-2.0
import assert from "node:assert/strict";
import { test } from "node:test";
import { checkLockMetadata, checkWorkspace } from "../scripts/check_npm_lockfile_parity.mjs";

test("local workspace manifests and links do not need tarball metadata", () => {
  const packages = {
    "": {},
    "runtime/ledger": { version: "1.0.0" },
    "node_modules/ledger": { resolved: "runtime/ledger", link: true },
    "node_modules/testlib": { resolved: "https://mirror.example/testlib.tgz", integrity: "sha512-a" },
  };
  assert.deepEqual(checkLockMetadata("root", { packages }), []);
});

test("every external package needs a source and digest, including nested dependencies", () => {
  const path = "runtime/ledger/node_modules/a/node_modules/@scope/lib";
  const packages = {
    [path]: { resolved: "https://mirror.example/lib.tgz", integrity: "  " },
    "node_modules/b": { integrity: "sha512-b" },
  };
  assert.deepEqual(checkLockMetadata("root", { packages }), [
    `root: ${path}: missing integrity`,
    "root: node_modules/b: missing resolved",
  ]);
});

function fixture() {
  const ws="runtime/ledger";
  const m={dependencies:{"@scope/lib":"^1.0.0"},devDependencies:{testlib:"^2.0.0"}};
  const copy=x=>JSON.parse(JSON.stringify(x));
  const root={lockfileVersion:3,packages:{[ws]:copy(m),[ws+"/node_modules/@scope/lib"]:{version:"1.1.0",integrity:"sha512-a"},"node_modules/testlib":{version:"2.0.0"}}};
  const local={lockfileVersion:3,packages:{"":copy(m),"node_modules/@scope/lib":{version:"1.1.0",integrity:"sha512-a"},"node_modules/testlib":{version:"2.0.0"}}};
  return {ws,m,root,local};
}

test("matching nested and hoisted dependencies", () => {
  const f = fixture();
  (f=>{})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 0, errors.join("\n"));
});

test("stale manifest snapshot", () => {
  const f = fixture();
  (f=>{f.root.packages[f.ws].dependencies["@scope/lib"]="^0.9.0"})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 1, errors.join("\n"));
});

test("unexpected manifest dependency", () => {
  const f = fixture();
  (f=>{f.local.packages[""].dependencies.extra="1.0.0"})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 1, errors.join("\n"));
});

test("runtime version mismatch", () => {
  const f = fixture();
  (f=>{f.local.packages["node_modules/@scope/lib"].version="1.2.0"})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 1, errors.join("\n"));
});

test("development version mismatch", () => {
  const f = fixture();
  (f=>{f.root.packages["node_modules/testlib"].version="2.1.0"})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 1, errors.join("\n"));
});

test("missing package", () => {
  const f = fixture();
  (f=>{delete f.root.packages["node_modules/testlib"]})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 1, errors.join("\n"));
});

test("conflicting integrity", () => {
  const f = fixture();
  (f=>{f.local.packages["node_modules/@scope/lib"].integrity="sha512-b"})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 1, errors.join("\n"));
});

test("missing snapshot", () => {
  const f = fixture();
  (f=>{delete f.root.packages[f.ws]})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 1, errors.join("\n"));
});

test("unsupported lockfile version", () => {
  const f = fixture();
  (f=>{f.local.lockfileVersion=2})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 1, errors.join("\n"));
});

test("nested precedence", () => {
  const f = fixture();
  (f=>{f.root.packages["node_modules/@scope/lib"]={version:"9.0.0"}})(f);
  const errors = checkWorkspace(f.ws, f.m, f.root, f.local);
  assert.equal(errors.length, 0, errors.join("\n"));
});

function parserFixture() {
  const f = fixture();
  for (const [packages, prefix] of [[f.root.packages, f.ws + "/"], [f.local.packages, ""]]) {
    const lib = packages[prefix + "node_modules/@scope/lib"];
    lib.dependencies = { parser: "^1" };
    packages[prefix + "node_modules/parser"] = {
      version: "1.0.0", dependencies: { "js-yaml": "^4", "@scope/lib": "^1" },
    };
    packages[prefix + "node_modules/js-yaml"] = { version: "4.3.3", integrity: "sha512-good" };
  }
  return f;
}

test("parser parity follows scoped consumers, cycles and hoisted copies", () => {
  const { ws, m, root, local } = parserFixture();
  root.packages["node_modules/js-yaml"] = root.packages[ws + "/node_modules/js-yaml"];
  delete root.packages[ws + "/node_modules/js-yaml"];
  root.packages["other/node_modules/js-yaml"] = { version: "4.1.0" };
  assert.deepEqual(checkWorkspace(ws, m, root, local), []);
});

test("a stale nested parser wins over an up-to-date hoisted copy", () => {
  const { ws, m, root, local } = parserFixture();
  root.packages[ws + "/node_modules/parser/node_modules/js-yaml"] =
    { version: "4.3.2", integrity: "sha512-old" };
  assert.match(checkWorkspace(ws, m, root, local).join("\n"), /workspace only: parser@1.0.0 -> js-yaml@4.3.2/);
});

test("a missing or altered standalone parser fails parity", () => {
  const { ws, m, root, local } = parserFixture();
  local.packages["node_modules/js-yaml"].integrity = "sha512-other";
  assert.match(checkWorkspace(ws, m, root, local).join("\n"), /standalone only: .*sha512-other/);
  delete local.packages["node_modules/js-yaml"];
  assert.match(checkWorkspace(ws, m, root, local).join("\n"), /unresolved js-yaml/);
});
