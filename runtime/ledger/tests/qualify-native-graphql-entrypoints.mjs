// SPDX-License-Identifier: Apache-2.0
// Native entrypoint qualification. Disposable PostgreSQL and independent local
// RSA issuer only. No mock middleware, database-context function or IdP.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { createServer } from "node:https";
import { generateKeyPairSync, sign } from "node:crypto";
import { readFileSync } from "node:fs";
import { once } from "node:events";
import { setTimeout as delay } from "node:timers/promises";
import { PrismaClient } from "@prisma/client";

const db = new PrismaClient();
const { privateKey, publicKey } = generateKeyPairSync("rsa", { modulusLength: 2048 });
const untrusted = generateKeyPairSync("rsa", { modulusLength: 2048 }).privateKey;
const kid = "fixture-rsa";
const issuer = "https://fixture.invalid/";
const audience = "pf-ledger-native-fixture";
const tlsDir = process.env.PF_TEST_TLS_DIR;
assert(tlsDir, "fixture TLS directory required");
const jwk = { ...publicKey.export({ format: "jwk" }), kid, alg: "RS256", use: "sig" };
let jwksRequests = 0;
const jwks = createServer({ key: readFileSync(tlsDir + "/key.pem"), cert: readFileSync(tlsDir + "/cert.pem") }, (req, res) => {
  if (req.url !== "/.well-known/jwks.json") { res.writeHead(404).end(); return; }
  jwksRequests++;
  res.writeHead(200, { "content-type": "application/json" });
  res.end(JSON.stringify({ keys: [jwk] }));
});
const checks = [];
async function check(name, fn) {
  try { await fn(); checks.push({ name, pass: true }); console.log("PASS:", name); }
  catch (error) { checks.push({ name, pass: false }); console.error("FAIL:", name, String(error.message)); }
}
function jwt(overrides = {}, key = privateKey) {
  const now = Math.floor(Date.now() / 1000);
  const enc = value => Buffer.from(JSON.stringify(value)).toString("base64url");
  const msg = enc({ alg: "RS256", typ: "JWT", kid }) + "." + enc({
    iss: issuer, aud: audience, sub: "fixture-user", tid: "external-a",
    email: "fixture@example.invalid", iat: now - 5, exp: now + 600, ...overrides,
  });
  return msg + "." + sign("RSA-SHA256", Buffer.from(msg), key).toString("base64url");
}
async function request(port, query, token, variables = {}) {
  const headers = { "content-type": "application/json" };
  if (token !== undefined) headers.authorization = "Bearer " + token;
  const response = await fetch("http://127.0.0.1:" + port + "/graphql", {
    method: "POST", headers, body: JSON.stringify({ query, variables }),
    signal: AbortSignal.timeout(5000),
  });
  const text = await response.text();
  let body; try { body = JSON.parse(text); } catch { body = undefined; }
  return { status: response.status, body };
}
function positive(result) {
  assert.equal(result.status, 200, "positive HTTP status");
  assert(result.body && !result.body.errors, "positive GraphQL execution");
  return result.body.data;
}
async function runProfile(profile, entry, port, exercise, extraEnv = {}) {
  let exited = false;
  const child = spawn(process.execPath, [entry], {
    env: { ...process.env, PROFILE: profile, PF_PROFILE: profile, NODE_ENV: "production",
      PORT: String(port), AUTH0_DOMAIN: "fixture.invalid", AUTH0_AUDIENCE: audience,
      JWKS_URI: "https://127.0.0.1:" + jwks.address().port + "/.well-known/jwks.json",
      NODE_EXTRA_CA_CERTS: tlsDir + "/cert.pem", CERTIFICATE_PINS: "", ...extraEnv,
    }, stdio: ["ignore", "pipe", "pipe"],
  });
  child.on("exit", () => { exited = true; });
  // Preserve bounded process diagnostics, never send credentials to the logger.
  let logs = "";
  for (const stream of [child.stdout, child.stderr]) stream.on("data", data => { logs = (logs + data).slice(-12000); });
  let failed = false;
  try {
    let ready = false;
    for (let i = 0; i < 100 && !exited; i++) {
      try {
        const r = await fetch("http://127.0.0.1:" + port + "/health", { signal: AbortSignal.timeout(1000) });
        if (r.ok) { ready = true; break; }
      } catch {}
      await delay(200);
    }
    assert(ready, profile + " entrypoint failed to become healthy");
    // Dev profile listens before installing GraphQL. Wait for route registration,
    // not a successful authorization decision.
    for (let i = 0; i < 50; i++) {
      const r = await request(port, "{ __typename }");
      if (r.status !== 404) break;
      if (i === 49) throw new Error("GraphQL route never registered");
      await delay(100);
    }
    await exercise(port);
    assert(!exited, profile + " exited during probes");
  } catch (error) {
    failed = true;
    throw error;
  } finally {
    if (!exited) {
      const done = once(child, "exit");
      child.kill("SIGTERM");
      await Promise.race([done, delay(3000)]);
      if (!exited) { child.kill("SIGKILL"); await done; }
    }
    if (failed || checks.some(c => !c.pass)) console.error("Bounded entrypoint diagnostics:", logs);
  }
}
try {
  jwks.listen(0, "127.0.0.1");
  await once(jwks, "listening");
  for (const suffix of ["a", "b"]) {
    await db.tenant.create({ data: { id: "native-" + suffix, name: "Native " + suffix, auth0Id: "external-" + suffix } });
    await db.capsule.create({ data: { hash: "native-hash-" + suffix, specSig: "fixture", riskScore: 0.1, tenantId: "native-" + suffix } });
  }
  // Independent database controls: execute against migrated PostgreSQL before
  // starting the HTTP service. A middleware denial cannot satisfy these checks.
  for (const suffix of ["a", "b"]) {
    await check("database admits same-tenant quote " + suffix, async () => {
      const quote = await db.premiumQuote.create({
        data: { id: "native-quote-" + suffix, capsuleHash: "native-hash-" + suffix,
          tenantId: "native-" + suffix, riskScore: 0.1, annualUsd: 100 },
      });
      assert.equal(quote.tenantId, "native-" + suffix);
      assert.equal(quote.capsuleHash, "native-hash-" + suffix);
    });
  }
  await check("database rejects cross-tenant quote insert", async () => {
    await assert.rejects(
      db.premiumQuote.create({
        data: { id: "native-cross-quote", capsuleHash: "native-hash-b",
          tenantId: "native-a", riskScore: 0.1, annualUsd: 100 },
      }),
      error => error?.code === "P2003",
    );
    assert.equal(await db.premiumQuote.count({ where: { id: "native-cross-quote" } }), 0);
  });
  await check("database rejects cross-tenant quote update and preserves row", async () => {
    await assert.rejects(
      db.premiumQuote.update({ where: { id: "native-quote-a" },
        data: { capsuleHash: "native-hash-b" } }),
      error => error?.code === "P2003",
    );
    const persisted = await db.premiumQuote.findUniqueOrThrow({ where: { id: "native-quote-a" } });
    assert.equal(persisted.capsuleHash, "native-hash-a");
    assert.equal(persisted.tenantId, "native-a");
  });
  const functions = await db.$queryRaw`SELECT to_regprocedure('set_tenant_context(text)')::text AS tenant_context`;
  console.log("Active migration tenant-context function:", functions[0].tenant_context ?? "absent");
  await check("simple actual entrypoint query and mutation", () => runProfile("simple", "dist/simple-server.js", 18401, async port => {
    assert.deepEqual(positive(await request(port, "{ health hello }")), { health: "healthy", hello: "Hello from Provability-Fabric Ledger!" });
    assert.deepEqual(positive(await request(port, "mutation($message:String!){echo(message:$message)}", undefined, { message: "fixture" })), { echo: "Echo: fixture" });
  }));
  await check("dev actual entrypoint tenant-scoped query", () => runProfile("dev", "dist/index.js", 18402, async port => {
    const token = "e30." + Buffer.from(JSON.stringify({ tid: "native-a" })).toString("base64url") + ".";
    assert.deepEqual(positive(await request(port, "{ capsules { hash tenantId } }", token)), { capsules: [{ hash: "native-hash-a", tenantId: "native-a" }] });
  }));
  await check("production actual entrypoint", () => runProfile("production", "dist/index.js", 18403, async port => {
    const query = "{ capsules { hash tenantId } }";
    for (const [name, token] of [
      ["missing", undefined], ["malformed", "invalid"], ["wrong signature", jwt({}, untrusted)],
      ["wrong audience", jwt({ aud: "other" })], ["wrong issuer", jwt({ iss: "https://other.invalid/" })],
      ["expired", jwt({ exp: 1 })],
    ]) await check("production denies " + name, async () => assert.equal((await request(port, query, token)).status, 401));
    await check("production rejects unknown signed tenant", async () => assert.equal((await request(port, query, jwt({ tid: "unknown" }))).status, 403));
    for (const suffix of ["a", "b"]) await check("production admits signed tenant " + suffix, async () => {
      const result = positive(await request(port, query, jwt({ tid: "external-" + suffix })));
      assert.deepEqual(result, { capsules: [{ hash: "native-hash-" + suffix, tenantId: "native-" + suffix }] });
    });
    await check("production rejects cross-tenant read", async () => {
      const result = positive(await request(port, '{ capsule(hash:"native-hash-b") { hash } }', jwt()));
      assert.deepEqual(result, { capsule: null });
    });
    await check("production JWKS actually contacted", async () => assert(jwksRequests > 0));
  }));
  await check("production rejects incorrect pin without exiting", () => runProfile("production", "dist/index.js", 18404, async port => {
    const before = jwksRequests;
    const denied = await request(port, "{ capsules { hash } }", jwt());
    assert(denied.status >= 400 && denied.status < 600, "bad pin admitted");
    const health = await fetch("http://127.0.0.1:" + port + "/health", { signal: AbortSignal.timeout(5000) });
    assert.equal(health.status, 200, "bad pin terminated server");
    assert.equal(jwksRequests, before, "bad pin allowed JWKS HTTP request");
  }, { CERTIFICATE_PINS: "sha256/" + Buffer.alloc(32).toString("base64") }));
} finally {
  await db.$disconnect();
  if (jwks.listening) await new Promise(resolve => jwks.close(resolve));
}
console.log(JSON.stringify({ checks, jwksRequests }));
assert(checks.length >= 19 && checks.every(c => c.pass), "native entrypoint qualification failed");
