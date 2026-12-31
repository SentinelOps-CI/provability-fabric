// SPDX-License-Identifier: Apache-2.0
// Read-only check for npm workspace and standalone installation paths.
import { readFileSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

// npm ci verifies downloaded bytes against the recorded integrity. A missing
// digest leaves nothing to compare, even when both manifests agree on versions.
export function checkLockMetadata(label, lock) {
  const errors = [];
  for (const [path, entry] of Object.entries(lock?.packages ?? {})) {
    // The root, local workspace manifests and symlinks are not tarballs.
    if (!path.includes("node_modules/") || entry?.link === true) continue;
    for (const field of ["resolved", "integrity"]) {
      if (typeof entry?.[field] !== "string" || !entry[field].trim()) {
        errors.push(`${label}: ${path}: missing ${field}`);
      }
    }
  }
  return errors;
}

// Look up a dependency as Node would, trying the closest installed copy first.
// Lockfile package paths use '/' on all platforms, including for scoped names.
function resolvePackage(packages, from, name) {
  let parent = from;
  while (true) {
    const path = (parent ? parent + "/" : "") + "node_modules/" + name;
    if (Object.hasOwn(packages, path)) return path;
    if (!parent) return null;
    const split = parent.lastIndexOf("/node_modules/");
    parent = split < 0 ? "" : parent.slice(0, split);
  }
}

// Compare parser resolutions by consumer, independent of npm hoisting. Start
// from this workspace's direct dependencies so another workspace cannot mask
// an outdated copy. This covers regular dependency edges, not peer resolution.
function parserEdges(packages, workspace, manifest, errors) {
  const edges = new Set();
  const seen = new Set();
  const pending = Object.keys({ ...manifest.dependencies, ...manifest.devDependencies })
    .map(name => resolvePackage(packages, workspace, name));
  while (pending.length) {
    const path = pending.pop();
    if (!path || seen.has(path)) continue;
    seen.add(path);
    const parent = packages[path];
    for (const name of Object.keys(parent.dependencies ?? {})) {
      const childPath = resolvePackage(packages, path, name);
      if (name === "js-yaml") {
        const child = packages[childPath];
        if (!childPath || !child?.version || !child.integrity) {
          errors.push(`${path}: unresolved js-yaml version or integrity`);
          continue;
        }
        const consumer = path.split("node_modules/").at(-1);
        edges.add(`${consumer}@${parent.version} -> js-yaml@${child.version} (${child.integrity})`);
      }
      if (childPath) pending.push(childPath);
    }
  }
  return edges;
}

export function checkWorkspace(workspace, manifest, rootLock, standaloneLock) {
  const errors = [];
  if (rootLock?.lockfileVersion !== 3 || standaloneLock?.lockfileVersion !== 3) return [`${workspace}: expected lockfileVersion 3`];
  const rp = rootLock.packages, lp = standaloneLock.packages;
  if (!rp?.[workspace] || !lp?.[""]) return [`${workspace}: missing manifest snapshot`];
  for (const field of ["dependencies", "devDependencies", "optionalDependencies", "peerDependencies"]) {
    const expected = manifest[field] ?? {};
    for (const [label, snapshot] of [["root", rp[workspace]], ["standalone", lp[""]]]) {
      const actual = snapshot[field] ?? {};
      for (const name of [...new Set([...Object.keys(expected), ...Object.keys(actual)])].sort()) {
        if (expected[name] !== actual[name]) errors.push(`${workspace}: ${label} ${field}.${name}: expected ${expected[name] ?? "<absent>"}, found ${actual[name] ?? "<absent>"}`);
      }
    }
  }
  // Direct runtime and development dependencies only; not full transitive parity.
  for (const name of Object.keys({...manifest.dependencies, ...manifest.devDependencies}).sort()) {
    const root = rp[`${workspace}/node_modules/${name}`] ?? rp[`node_modules/${name}`];
    const local = lp[`node_modules/${name}`];
    if (typeof root?.version !== "string" || typeof local?.version !== "string") errors.push(`${workspace}: missing direct dependency ${name}`);
    else if (root.version !== local.version) errors.push(`${workspace}: ${name}: root ${root.version}, standalone ${local.version}`);
    else if (root.integrity && local.integrity && root.integrity !== local.integrity) errors.push(`${workspace}: ${name}: conflicting integrity hashes for ${root.version}`);
  }
  const rootEdges = parserEdges(rp, workspace, manifest, errors);
  const localEdges = parserEdges(lp, "", manifest, errors);
  for (const edge of rootEdges) {
    if (!localEdges.has(edge)) errors.push(`${workspace}: workspace only: ${edge}`);
  }
  for (const edge of localEdges) {
    if (!rootEdges.has(edge)) errors.push(`${workspace}: standalone only: ${edge}`);
  }
  return errors;
}

function main() {
  const root = fileURLToPath(new URL("../", import.meta.url));
  const read = path => JSON.parse(readFileSync(resolve(root, path), "utf8"));
  const rootLock = read("package-lock.json");
  const errors = checkLockMetadata("root", rootLock);
  for (const ws of ["runtime/ledger", "core/sdk/typescript"]) {
    const standaloneLock = read(ws + "/package-lock.json");
    errors.push(...checkLockMetadata(ws, standaloneLock));
    errors.push(...checkWorkspace(ws, read(ws + "/package.json"), rootLock, standaloneLock));
  }
  if (errors.length) {
    for (const error of errors) console.error(error);
    console.error("Synchronize both npm lockfiles and rerun the check.");
    process.exitCode = 1;
  } else {
    console.log("Lockfile metadata, direct dependencies and js-yaml parity verified for Ledger and TypeScript SDK.");
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(resolve(process.argv[1])).href) {
  try {
    main();
  } catch (error) {
    console.error("Unable to verify npm lockfiles:", error.message);
    process.exitCode = 1;
  }
}
