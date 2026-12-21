// SPDX-License-Identifier: Apache-2.0
// Native entrypoint qualification. Disposable PostgreSQL and independent local
// RSA issuer only. No mock middleware, database-context function or IdP.
import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { createServer } from "node:https";
import { createServer as createHttpServer } from "node:http";
import { createConnection } from "node:net";
import { generateKeyPairSync, randomBytes, randomUUID, sign } from "node:crypto";
import { readFileSync } from "node:fs";
import { once } from "node:events";
import { setTimeout as delay } from "node:timers/promises";
import { PrismaClient } from "@prisma/client";
import WebSocket from "ws";
import { ProductionMcpAdmission } from "../dist/server/production-mcp-admission.js";

const ownerUrl = new URL(process.env.DATABASE_URL ?? "");
assert.equal(process.env.PF_LEDGER_RLS_FIXTURE, "1", "explicit disposable fixture opt-in required");
assert.equal(ownerUrl.hostname, "127.0.0.1");
assert.equal(ownerUrl.pathname, "/pf_ledger_fixture");
const db = new PrismaClient();
const role = "pf_http_" + randomBytes(8).toString("hex");
const password = randomBytes(24).toString("hex");
const servingUrl = new URL(ownerUrl);
servingUrl.username = role;
servingUrl.password = password;
// Reuse the same serving connection across alternating tenant requests.
servingUrl.searchParams.set("connection_limit", "1");
let roleCreated = false;
const { privateKey, publicKey } = generateKeyPairSync("rsa", { modulusLength: 2048 });
const untrusted = generateKeyPairSync("rsa", { modulusLength: 2048 }).privateKey;
const receiptA = generateKeyPairSync("ed25519");
const receiptB = generateKeyPairSync("ed25519");
const receiptTrust = JSON.stringify([
  { tenant: "external-a", publicKey: receiptA.publicKey.export({ format: "der", type: "spki" }).toString("base64") },
  { tenant: "external-b", publicKey: receiptB.publicKey.export({ format: "der", type: "spki" }).toString("base64") },
  { tenant: "external-unknown", publicKey: receiptA.publicKey.export({ format: "der", type: "spki" }).toString("base64") },
]);
function signedReceipt(tenant, key, overrides = {}) {
  const body = { receipt_id: randomUUID(), tenant, subject_id: "receipt-fixture",
    query_hash: "a".repeat(64), index_shard: "shard_" + tenant,
    timestamp: Math.floor(Date.now() / 1000), result_hash: "sha256-v2:" + "b".repeat(64),
    result_count: 2, query_time_ms: 3, ...overrides };
  const payload = { ...body, signature: "" };
  if (payload.result_count === 0) delete payload.result_count;
  if (payload.query_time_ms === 0) delete payload.query_time_ms;
  const canonical = JSON.stringify(Object.fromEntries(Object.keys(payload).sort().map(k => [k,payload[k]])));
  return { ...body, sign_alg: "ed25519", sig: sign(null, Buffer.from(canonical), key).toString("base64") };
}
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
async function connectWs(port, token, expected = 101, path = "/mcp/ws") {
  const ws = new WebSocket("ws://127.0.0.1:" + port + path, {
    headers: token === undefined ? {} : { authorization: "Bearer " + token },
    handshakeTimeout: 10000,
  });
  // Preserve listener after admission so a later transport error cannot crash
  // the fixture. The individual waiters still reject on errors.
  ws.on("error", () => {});
  try {
    const status = await new Promise((resolve, reject) => {
      ws.once("open", () => resolve(101));
      ws.once("unexpected-response", (_req, response) => {
        response.resume();
        resolve(response.statusCode);
        ws.terminate();
      });
      ws.once("error", reject);
    });
    assert.equal(status, expected, "WebSocket upgrade status");
    return ws;
  } catch (error) { ws.terminate(); throw error; }
}
async function wsMessage(ws, message) {
  const reply = once(ws, "message", { signal: AbortSignal.timeout(6000) });
  ws.send(JSON.stringify(message));
  const [raw] = await reply;
  return JSON.parse(raw.toString());
}
function wsRpc(ws, method, params, id = "ws-rpc") {
  return wsMessage(ws, { type: "mcp_request", mcpRequest: { jsonrpc: "2.0", id, method, params } });
}
// A successful TCP connection would violate the startup guard even if no
// HTTP response is returned. Poll independently of application diagnostics.
function isListening(port) {
  return new Promise(resolve => {
    const socket = createConnection({ host: "127.0.0.1", port });
    const finish = value => { socket.destroy(); resolve(value); };
    socket.once("connect", () => finish(true));
    socket.once("error", () => finish(false));
    socket.setTimeout(250, () => finish(false));
  });
}
function positive(result) {
  assert.equal(result.status, 200, "positive HTTP status");
  assert(result.body && !result.body.errors, "positive GraphQL execution");
  return result.body.data;
}
// Image-mode production probes execute the image's actual default CMD.
// The allowlisted environment excludes administrative fixture credentials.
function startProfile(profile, entry, port, extraEnv = {}) {
  const env = { ...process.env, PROFILE: profile, PF_PROFILE: profile, NODE_ENV: "production",
      PORT: String(port), AUTH0_DOMAIN: "fixture.invalid", AUTH0_AUDIENCE: audience,
      JWKS_URI: "https://127.0.0.1:" + jwks.address().port + "/.well-known/jwks.json",
      NODE_EXTRA_CA_CERTS: tlsDir + "/cert.pem", CERTIFICATE_PINS: "",
      SIDECAR_URL: "http://127.0.0.1:8006", PF_MCP_POLICY_TOKEN: "",
      PF_RETRIEVAL_RECEIPT_KEYS_JSON: "", PF_ENFORCE_DSSE: "0",
      ...(profile === "production" ? { DATABASE_URL: servingUrl.toString() } : {}), ...extraEnv,
  };
  const image = process.env.PF_LEDGER_CONTAINER_IMAGE;
  if (profile === "production" && image) {
    const name = "pf-ledger-native-" + randomBytes(8).toString("hex");
    env.NODE_EXTRA_CA_CERTS = "/run/pf-fixture-ca.pem";
    const keys = ["DATABASE_URL", "PORT", "AUTH0_DOMAIN", "AUTH0_AUDIENCE", "JWKS_URI",
      "NODE_EXTRA_CA_CERTS", "CERTIFICATE_PINS", "SIDECAR_URL", "PF_MCP_POLICY_TOKEN",
      "PF_RETRIEVAL_RECEIPT_KEYS_JSON", "PF_ENFORCE_DSSE"];
    const args = ["run", "--rm", "--network", "host", "--name", name,
      "--mount", "type=bind,src=" + tlsDir + "/cert.pem,dst=/run/pf-fixture-ca.pem,readonly",
      ...keys.flatMap(key => ["-e", key]), image];
    const child = spawn("docker", args, { env, stdio: ["ignore", "pipe", "pipe"] });
    return { child, cleanup: () => {
      const result = spawnSync("docker", ["rm", "-f", name], { encoding: "utf8", timeout: 10000 });
      if (result.status !== 0 && !/No such container/.test(result.stderr ?? "")) {
        throw new Error("Failed to clean up qualification container");
      }
    } };
  }
  return { child: spawn(process.execPath, [entry], { env, stdio: ["ignore", "pipe", "pipe"] }), cleanup: () => {} };
}
async function runProfile(profile, entry, port, exercise, extraEnv = {}) {
  let exited = false;
  const { child, cleanup } = startProfile(profile, entry, port, extraEnv);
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
    cleanup();
    if (failed || checks.some(c => !c.pass)) console.error("Bounded entrypoint diagnostics:", logs);
  }
}
try {
  await check("MCP bounded admission state expires without evicting live budgets", async () => {
    let now = 0;
    const admission = new ProductionMcpAdmission(() => now, 2, 2);
    assert.equal(admission.charge("a", 1), "allow");
    assert.equal(admission.charge("a", 1), "rate");
    now = 1;
    assert.equal(admission.charge("b", 1), "allow");
    assert.equal(admission.charge("c", 1), "capacity");
    assert.equal(admission.charge("a", 1), "rate");
    now = 60000;
    assert.equal(admission.charge("c", 1), "allow");
    assert.equal(admission.charge("b", 1), "rate");
    assert.equal(admission.charge("x".repeat(4097), 1), "capacity");
    const first = admission.enter(), second = admission.enter();
    assert(first && second);
    assert.equal(admission.enter(), undefined);
    first(); first();
    const third = admission.enter();
    assert(third);
    assert.equal(admission.enter(), undefined);
    second(); third();
    assert(admission.enter());
  });
  // The serving login is independently provisioned by the fixture owner.
  await db.$executeRawUnsafe(`CREATE ROLE "${role}" LOGIN NOSUPERUSER NOCREATEDB NOCREATEROLE NOINHERIT NOBYPASSRLS PASSWORD '${password}'`);
  roleCreated = true;
  await db.$executeRawUnsafe(`GRANT USAGE ON SCHEMA public TO "${role}"`);
  await db.$executeRawUnsafe(`GRANT SELECT ON TABLE "Tenant" TO "${role}"`);
  await db.$executeRawUnsafe(`GRANT SELECT, INSERT, UPDATE, DELETE ON TABLE "Capsule", "PremiumQuote", "UsageEvent", "TenantInvoice" TO "${role}"`);
  await db.$executeRawUnsafe(`GRANT SELECT, INSERT ON TABLE "RetrievalReceipt" TO "${role}"`);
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
  await check("production refuses migration owner before serving", async () => {
    const { child, cleanup } = startProfile("production", "dist/index.js", 18405, {
      DATABASE_URL: ownerUrl.toString(),
    });
    let logs = "";
    for (const stream of [child.stdout, child.stderr]) stream.on("data", data => { logs = (logs + data).slice(-12000); });
    // Use close, not exit, to collect the complete bounded diagnostics.
    const done = once(child, "close");
    let completed = false;
    done.then(() => { completed = true; }, () => { completed = true; });
    // Docker creation and teardown are outside the application startup
    // contract. Keep the native deadline; allow bounded container overhead.
    const deadline = performance.now() + (process.env.PF_LEDGER_CONTAINER_IMAGE ? 30000 : 8000);
    let listening = false;
    try {
      while (!completed && performance.now() < deadline) {
        listening ||= await isListening(18405);
        assert(!listening, "privileged service opened a TCP listener");
        if (!completed) await delay(100);
      }
      assert(completed, "privileged startup refusal did not complete before the fixture deadline");
      const result = await done;
      assert.equal(result[0], 1);
      assert.match(logs, /Ledger serving role must be a restricted non-owner login/);
      assert(!logs.includes("Ledger service ready"));
      assert.equal(await isListening(18405), false, "privileged listener remains reachable");
    } catch (error) {
      // No fixture credential material should enter diagnostics.
      const redacted = logs.replaceAll(ownerUrl.toString(), "[fixture database URL]")
        .replaceAll(ownerUrl.password, "[redacted]").replaceAll(password, "[redacted]");
      console.error("Bounded privileged startup diagnostics:", redacted);
      throw error;
    } finally {
      if (child.exitCode === null && child.signalCode === null) { child.kill("SIGKILL"); await done; }
      cleanup();
    }
  });
  await check("production actual entrypoint", () => runProfile("production", "dist/index.js", 18403, async port => {
    const query = "{ capsules { hash tenantId } }";
    for (const [name, token] of [
      ["missing", undefined], ["malformed", "invalid"], ["wrong signature", jwt({}, untrusted)],
      ["wrong audience", jwt({ aud: "other" })], ["wrong issuer", jwt({ iss: "https://other.invalid/" })],
      ["expired", jwt({ exp: 1 })], ["missing expiration", jwt({ exp: undefined })],
      ["missing subject", jwt({ sub: undefined })], ["missing tenant", jwt({ tid: undefined })],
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
    await check("production nested quote and tenant read", async () => {
      const result = positive(await request(port, '{ capsules { hash tenant { id } premiumQuotes { tenantId capsuleHash } } }', jwt()));
      assert.deepEqual(result, { capsules: [{ hash: "native-hash-a", tenant: { id: "native-a" },
        premiumQuotes: [{ tenantId: "native-a", capsuleHash: "native-hash-a" }] }] });
    });
    await check("production admits own-tenant mutation for both identities", async () => {
      for (const suffix of ["a", "b"]) {
        const result = positive(await request(port,
          'mutation($hash:String!){ updateCapsule(hash:$hash,riskScore:0.25){hash tenantId riskScore} }',
          jwt({ tid: "external-" + suffix }), { hash: "native-hash-" + suffix }));
        assert.deepEqual(result.updateCapsule, { hash: "native-hash-" + suffix, tenantId: "native-" + suffix, riskScore: 0.25 });
        assert.equal((await db.capsule.findUniqueOrThrow({ where: { hash: "native-hash-" + suffix } })).riskScore, 0.25);
      }
    });
    await check("production rejects cross-tenant mutation and preserves target", async () => {
      const result = await request(port, 'mutation { updateCapsule(hash:"native-hash-b",riskScore:0.9){hash} }', jwt());
      assert.equal(result.status, 200);
      assert(result.body?.errors?.length);
      assert.equal(result.body.data, null);
      assert.equal((await db.capsule.findUniqueOrThrow({ where: { hash: "native-hash-b" } })).riskScore, 0.25);
    });
    await check("production admits own-tenant quote and rejects cross-tenant quote", async () => {
      const query = 'mutation($hash:String!){ createPremiumQuote(capsuleHash:$hash,riskScore:0.25,annualUsd:250){id tenantId capsuleHash} }';
      const own = positive(await request(port, query, jwt(), { hash: "native-hash-a" })).createPremiumQuote;
      assert.equal(own.tenantId, "native-a");
      assert.equal(own.capsuleHash, "native-hash-a");
      assert.equal((await db.premiumQuote.findUniqueOrThrow({ where: { id: own.id } })).tenantId, "native-a");
      const denied = await request(port, query, jwt(), { hash: "native-hash-b" });
      assert.equal(denied.status, 200);
      assert(denied.body?.errors?.length);
      assert.equal(denied.body.data, null);
      assert.equal(await db.premiumQuote.count({ where: { tenantId: "native-a", capsuleHash: "native-hash-b" } }), 0);
    });
    await check("production alternating concurrent tenant requests through one-connection pool", async () => {
      const suffixes = Array.from({ length: 12 }, (_, i) => i % 2 ? "b" : "a");
      const results = await Promise.all(suffixes.map(suffix => request(port, query, jwt({ tid: "external-" + suffix }))));
      for (let i = 0; i < results.length; i++) {
        const suffix = suffixes[i];
        assert.deepEqual(positive(results[i]), { capsules: [{ hash: "native-hash-" + suffix, tenantId: "native-" + suffix }] });
      }
    });
    const rest = (path, token, body) => fetch("http://127.0.0.1:" + port + path, {
      method: body === undefined ? "GET" : "POST",
      headers: { ...(token === undefined ? {} : { authorization: "Bearer " + token }), "content-type": "application/json" },
      ...(body === undefined ? {} : { body: JSON.stringify(body) }), signal: AbortSignal.timeout(5000),
    });
    await check("production REST capsule read binds path to identity", async () => {
      for (const suffix of ["a", "b"]) {
        const response = await rest("/tenant/native-" + suffix + "/capsules", jwt({ tid: "external-" + suffix }));
        assert.equal(response.status, 200);
        assert.deepEqual((await response.json()).map(row => row.tenantId), ["native-" + suffix]);
      }
      assert.equal((await rest("/tenant/native-b/capsules", jwt())).status, 403);
      assert.equal((await rest("/tenant/native-a/capsules")).status, 401);
    });
    await check("production REST quote rejects foreign target and admits own", async () => {
      const before = await db.premiumQuote.count({ where: { tenantId: "native-b" } });
      assert.equal((await rest("/tenant/native-b/quote/native-hash-b", jwt())).status, 403);
      assert.equal((await rest("/tenant/native-a/quote/native-hash-b", jwt())).status, 404);
      assert.equal(await db.premiumQuote.count({ where: { tenantId: "native-b" } }), before);
      const own = await rest("/tenant/native-a/quote/native-hash-a", jwt());
      assert.equal(own.status, 200);
      const quote = await own.json();
      assert.equal((await db.premiumQuote.findUniqueOrThrow({ where: { id: quote.quote_id } })).tenantId, "native-a");
    });
    await check("production usage binds body to verified tenant and validates counters", async () => {
      const before = await db.usageEvent.count({ where: { tenantId: "native-b" } });
      assert.equal((await rest("/usage", jwt(), { tenantId: "native-b", cpuMs: 10, netBytes: 20 })).status, 403);
      assert.equal((await rest("/usage", jwt(), { tenantId: "native-a", cpuMs: -1, netBytes: 20 })).status, 400);
      assert.equal(await db.usageEvent.count({ where: { tenantId: "native-b" } }), before);
      for (const suffix of ["a", "b"]) {
        const response = await rest("/usage", jwt({ tid: "external-" + suffix }), { tenantId: "native-" + suffix, cpuMs: 10, netBytes: 20, ts: "2026-01-02T00:00:00Z" });
        assert.equal(response.status, 201);
        assert.equal(await db.usageEvent.count({ where: { tenantId: "native-" + suffix } }), 1);
      }
    });
    await check("production invoice CSV and PDF scoped to authenticated tenant", async () => {
      for (const suffix of ["a", "b"]) {
        const token = jwt({ tid: "external-" + suffix });
        for (const format of ["csv", "pdf"]) {
          const response = await rest("/tenant/native-" + suffix + "/invoice/" + format + "?period=2026-01", token);
          assert.equal(response.status, 200);
          if (format === "csv") {
            assert.match(response.headers.get("content-type"), /^text\/csv/);
            assert((await response.text()).includes("Native " + suffix + ",2026-01"));
          } else {
            assert.match(response.headers.get("content-type"), /^application\/pdf/);
            assert.equal(Buffer.from(await response.arrayBuffer()).subarray(0, 5).toString(), "%PDF-");
          }
          assert.equal((await rest("/tenant/native-" + (suffix === "a" ? "b" : "a") + "/invoice/" + format + "?period=2026-01", token)).status, 403);
        }
        assert.equal(await db.tenantInvoice.count({ where: { tenantId: "native-" + suffix } }), 1);
      }
    });
    await check("unconfigured production MCP and WebSocket fail closed", async () => {
      assert.equal((await rest("/api/mcp/servers", jwt())).status, 503);
      assert.equal((await rest("/api/mcp/servers")).status, 401);
      await connectWs(port, undefined, 401);
      await connectWs(port, jwt(), 503);
    });
    await check("production JWKS actually contacted", async () => assert(jwksRequests > 0));
  }));
  const signedA = signedReceipt("external-a", receiptA.privateKey);
  const signedB = signedReceipt("external-b", receiptB.privateKey, { receipt_id: signedA.receipt_id, result_count: 0, query_time_ms: 0 });
  const submit = (port, body) => fetch("http://127.0.0.1:" + port + "/receipts", {
    method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body),
    signal: AbortSignal.timeout(5000),
  });
  await check("receipt ingress disabled by default", () => runProfile("production", "dist/index.js", 18409, async port => {
    assert.equal((await submit(port, signedA)).status, 503);
  }));
  await check("receipt ingress strict production persistence", () => runProfile("production", "dist/index.js", 18409, async port => {
    await check("receipt signature, tenant and shape rejection even with DSSE opt-out", async () => {
      for (const body of [
        signedReceipt("external-a", receiptB.privateKey),
        { ...signedA, subject_id: "changed" },
        signedReceipt("external-b", receiptA.privateKey),
        signedReceipt("external-unknown", receiptA.privateKey),
        signedReceipt("external-a", receiptA.privateKey, { timestamp: 1 }),
      ]) assert.equal((await submit(port, body)).status, 403);
      assert.equal((await submit(port, { ...signedA, action: "unsigned" })).status, 400);
      assert.equal(await db.retrievalReceipt.count(), 0);
    });
    await check("receipt simultaneous exact replay persists once", async () => {
      const replies = await Promise.all(Array.from({ length: 8 }, () => submit(port, signedA)));
      assert.deepEqual(replies.map(r => r.status).sort(), [200,200,200,200,200,200,200,201]);
      for (const r of replies) assert.deepEqual(await r.json(), { contract: "pf-retrieval-receipt-v1", receipt_id: signedA.receipt_id, persisted: true });
      assert.equal(await db.retrievalReceipt.count({ where: { tenantId: "native-a" } }), 1);
    });
    await check("receipt conflicting signed replay denied and prior record unchanged", async () => {
      const changed = signedReceipt("external-a", receiptA.privateKey, { receipt_id: signedA.receipt_id, result_count: 4 });
      assert.equal((await submit(port, changed)).status, 409);
      const row = await db.retrievalReceipt.findUniqueOrThrow({ where: { tenantId_receiptId: { tenantId: "native-a", receiptId: signedA.receipt_id } } });
      assert.equal(row.signature, signedA.sig);
      assert.equal(JSON.parse(row.payload).result_count, 2);
    });
    await check("receipt ID scoped to tenant and zero fields canonicalized", async () => {
      assert.equal((await submit(port, signedB)).status, 201);
      assert.equal(await db.retrievalReceipt.count(), 2);
      const row = await db.retrievalReceipt.findUniqueOrThrow({ where: { tenantId_receiptId: { tenantId: "native-b", receiptId: signedB.receipt_id } } });
      assert.equal(row.signature, signedB.sig);
      assert(!Object.hasOwn(JSON.parse(row.payload), "result_count"));
    });
    await check("receipt RLS protects direct restricted login and forbids mutation", async () => {
      const restricted = new PrismaClient({ datasources: { db: { url: servingUrl.toString() } } });
      try {
        assert.equal(await restricted.retrievalReceipt.count(), 0);
        await restricted.$transaction(async tx => {
          await tx.$queryRaw`SELECT set_config('app.tenant_id', 'native-a', true)`;
          assert.equal(await tx.retrievalReceipt.count(), 1);
          assert.equal(await tx.retrievalReceipt.count({ where: { tenantId: "native-b" } }), 0);
        });
        await assert.rejects(restricted.retrievalReceipt.deleteMany());
        await assert.rejects(restricted.retrievalReceipt.create({ data: {
          tenantId: "native-b", receiptId: randomUUID(), payload: "{}", signature: "fake", signerFingerprint: "fake",
        } }));
      } finally { await restricted.$disconnect(); }
    });
  }, { PF_RETRIEVAL_RECEIPT_KEYS_JSON: receiptTrust }));
  await check("receipt persists across production restart", () => runProfile("production", "dist/index.js", 18409, async port => {
    assert.equal((await submit(port, signedA)).status, 200);
    assert.equal((await submit(port, signedB)).status, 200);
    assert.equal(await db.retrievalReceipt.count(), 2);
  }, { PF_RETRIEVAL_RECEIPT_KEYS_JSON: receiptTrust }));
  await check("receipt admission bounds pre-auth requests and prevents persistence", () => runProfile("production", "dist/index.js", 18409, async port => {
    const start = performance.now();
    const before = await db.retrievalReceipt.count();
    for (let i = 0; i < 120; i++) {
      const response = await submit(port, { tenant: "untrusted-" + i });
      assert.equal(response.status, 400, "admitted malformed receipt " + i);
      await response.text();
    }
    const blocked = signedReceipt("external-a", receiptA.privateKey);
    const denied = await submit(port, blocked);
    assert.equal(denied.status, 429);
    assert.deepEqual(await denied.json(), { error: "Receipt admission rate exceeded" });
    assert(Number(denied.headers.get("retry-after")) > 0);
    // A malformed JSON request must also be rejected before the parser.
    const malformed = await fetch("http://127.0.0.1:" + port + "/receipts", {
      method: "POST", headers: { "content-type": "application/json", "x-forwarded-for": "192.0.2.1" },
      body: "{", signal: AbortSignal.timeout(5000),
    });
    assert.equal(malformed.status, 429);
    await malformed.text();
    assert(performance.now() - start < 60_000, "rate-limit fixture crossed a window");
    assert.equal(await db.retrievalReceipt.count(), before);
    assert.equal(await db.retrievalReceipt.count({ where: { receiptId: blocked.receipt_id } }), 0);
    const health = await fetch("http://127.0.0.1:" + port + "/health", { signal: AbortSignal.timeout(5000) });
    assert.equal(health.status, 200);
    await health.text();
  }, { PF_RETRIEVAL_RECEIPT_KEYS_JSON: receiptTrust }));
  await check("receipt admission recovers after a new serving process", () => runProfile("production", "dist/index.js", 18409, async port => {
    const replay = await submit(port, signedA);
    assert.equal(replay.status, 200);
    await replay.text();
    assert.equal(await db.retrievalReceipt.count(), 2);
  }, { PF_RETRIEVAL_RECEIPT_KEYS_JSON: receiptTrust }));
  // Positive authorization uses the actual compiled Rust sidecar listener.
  const sidecarBinary = process.env.PF_LEDGER_SIDECAR_BIN;
  assert(sidecarBinary, "actual sidecar binary required");
  const policyToken = randomBytes(32).toString("hex");
  const operations = ["discover", "list_tools", "list_resources", "query_capsules", "read_capsules"];
  const grants = ["a", "b"].flatMap(suffix => operations.map(operation => ({
    issuer, tenantId: "native-" + suffix, subject: "fixture-user-" + suffix, operation,
  })));
  grants.push({ issuer, tenantId: "native-a", subject: "discover-only", operation: "discover" });
  const sidecarUrl = "http://127.0.0.1:18407";
  const sidecar = spawn(sidecarBinary, [], {
    env: { PATH: process.env.PATH, HOME: process.env.HOME, PORT: "18407",
      PF_MCP_POLICY_TOKEN: policyToken, PF_MCP_READ_GRANTS: JSON.stringify(grants),
      LEDGER_URL: "http://127.0.0.1:18406", ENABLE_HEARTBEAT: "0" },
    stdio: ["ignore", "pipe", "pipe"],
  });
  let sidecarLogs = "";
  for (const stream of [sidecar.stdout, sidecar.stderr]) stream.on("data", data => { sidecarLogs = (sidecarLogs + data).slice(-8000); });
  const sidecarDone = once(sidecar, "exit");
  async function stopSidecar() {
    if (sidecar.exitCode !== null || sidecar.signalCode !== null) return;
    sidecar.kill("SIGTERM");
    await Promise.race([sidecarDone, delay(3000, undefined, { ref: false })]);
    if (sidecar.exitCode === null && sidecar.signalCode === null) { sidecar.kill("SIGKILL"); await sidecarDone; }
  }
  try {
    let ready = false;
    for (let i = 0; i < 100; i++) {
      if (sidecar.exitCode !== null || sidecar.signalCode !== null) break;
      try { if ((await fetch(sidecarUrl + "/health", { signal: AbortSignal.timeout(500) })).ok) { ready = true; break; } } catch {}
      await delay(200);
    }
    assert(ready, "actual sidecar failed to become healthy: " + sidecarLogs);
    await check("production MCP actual sidecar read transport", () => runProfile("production", "dist/index.js", 18406, async port => {
      const rpc = async (method, params, token, id = "mcp") => {
        const response = await fetch("http://127.0.0.1:" + port + "/api/mcp/jsonrpc", {
          method: "POST", headers: { "content-type": "application/json", ...(token === undefined ? {} : { authorization: "Bearer " + token }) },
          body: JSON.stringify({ jsonrpc: "2.0", id, method, params }), signal: AbortSignal.timeout(5000),
        });
        return { status: response.status, body: await response.json().catch(() => undefined) };
      };
      const tokenFor = suffix => jwt({ tid: "external-" + suffix, sub: "fixture-user-" + suffix });
      const query = { name: "query_capsules", arguments: { limit: 10 } };
      await check("MCP rejects missing and invalid JWT and unknown tenant", async () => {
        assert.equal((await rpc("tools/call", query)).status, 401);
        assert.equal((await rpc("tools/call", query, jwt({}, untrusted))).status, 401);
        assert.equal((await rpc("tools/call", query, jwt({ tid: "missing" }))).status, 403);
      });
      await check("MCP denies unsupported signed legacy RLS claim across HTTP and WebSocket", async () => {
        for (const claim of ["a".repeat(64), "", null, 0]) {
          const token = jwt({ sub: "fixture-user-a", rls_token_hash: claim });
          const result = await rpc("tools/call", query, token);
          assert.equal(result.status, 403);
          assert(result.body?.error && !result.body.result);
          assert.equal((await fetch("http://127.0.0.1:" + port + "/api/mcp/servers", {
            headers: { authorization: "Bearer " + token }, signal: AbortSignal.timeout(5000),
          })).status, 403);
          await connectWs(port, token, 403);
        }
      });
      await check("MCP actual policy denies signed subject lacking grant", async () => {
        const denied = await rpc("tools/call", query, jwt({ sub: "discover-only" }));
        assert.equal(denied.status, 403);
        assert(denied.body?.error && !denied.body.result);
        assert.equal((await rpc("tools/call", query, jwt({ tid: "external-b", sub: "fixture-user-a" }))).status, 403);
      });
      await check("MCP both granted tenant subjects receive only their own capsules", async () => {
        for (const suffix of ["a", "b"]) {
          const result = await rpc("tools/call", query, tokenFor(suffix), "query-" + suffix);
          assert.equal(result.status, 200);
          assert.equal(result.body.id, "query-" + suffix);
          const data = JSON.parse(result.body.result.content[0].text);
          assert.equal(data.tenantId, "native-" + suffix);
          assert.deepEqual(data.capsules.map(row => [row.hash, row.tenantId]), [["native-hash-" + suffix, "native-" + suffix]]);
        }
      });
      await check("MCP discovery and lists contain only supported operations", async () => {
        const response = await fetch("http://127.0.0.1:" + port + "/api/mcp/servers", {
          headers: { authorization: "Bearer " + tokenFor("a") }, signal: AbortSignal.timeout(5000),
        });
        assert.equal(response.status, 200);
        assert.deepEqual((await response.json()).servers.map(row => row.tenantId), ["native-a"]);
        const tools = await rpc("tools/list", {}, tokenFor("a"));
        assert.equal(tools.status, 200);
        assert.deepEqual(tools.body.result.tools.map(row => row.name), ["query_capsules"]);
        const resources = await rpc("resources/list", {}, tokenFor("a"));
        assert.equal(resources.status, 200);
        assert.deepEqual(resources.body.result.resources.map(row => row.uri), ["provability://capsules/active"]);
        assert.equal((await rpc("tools/list", {}, jwt({ sub: "discover-only" }))).status, 403);
      });
      await check("MCP resource reads are tenant scoped", async () => {
        for (const suffix of ["a", "b"]) {
          const result = await rpc("resources/read", { uri: "provability://capsules/active" }, tokenFor(suffix));
          assert.equal(result.status, 200);
          assert.deepEqual(JSON.parse(result.body.result.contents[0].text).capsules.map(row => row.tenantId), ["native-" + suffix]);
        }
      });
      await check("MCP rejects unsupported filters, tenant injection, synthetic proofs and audit", async () => {
        for (const [method, params] of [
          ["tools/call", { name: "query_capsules", arguments: { tenantId: "native-b" } }],
          ["tools/call", { name: "query_capsules", arguments: { filter: { status: "active" } } }],
          ["tools/call", { name: "query_capsules", arguments: { limit: 101 } }],
          ["tools/call", { name: "verify_behavior_guarantee", arguments: {} }],
          ["tools/call", { name: "log_audit_event", arguments: {} }],
          ["resources/read", { uri: "provability://proofs/lean" }],
          ["resources/read", { uri: "provability://audit/events" }],
        ]) {
          const result = await rpc(method, params, tokenFor("a"));
          assert.equal(result.status, 400);
          assert(result.body?.error && !result.body.result);
        }
      });
      await check("MCP concurrent alternating tenant reads preserve RLS", async () => {
        const suffixes = Array.from({ length: 12 }, (_, i) => i % 2 ? "b" : "a");
        const results = await Promise.all(suffixes.map(suffix => rpc("tools/call", query, tokenFor(suffix))));
        for (let i = 0; i < results.length; i++) {
          assert.equal(results[i].status, 200);
          assert.deepEqual(JSON.parse(results[i].body.result.content[0].text).capsules.map(row => row.tenantId), ["native-" + suffixes[i]]);
        }
      });
      await check("WebSocket handshake authenticates identity and discovery grant", async () => {
        await connectWs(port, undefined, 401);
        await connectWs(port, jwt({}, untrusted), 401);
        await connectWs(port, jwt({ exp: 1 }), 401);
        await connectWs(port, jwt({ tid: "missing" }), 403);
        await connectWs(port, jwt(), 403);
        await connectWs(port, tokenFor("a"), 404, "/mcp/ws?token=forbidden");
        await connectWs(port, tokenFor("a"), 404, "/other");
      });
      await check("WebSocket both tenant identities execute scoped reads and reject injected selectors", async () => {
        const sockets = [];
        try {
          for (const suffix of ["a", "b"]) sockets.push(await connectWs(port, tokenFor(suffix)));
          for (let i = 0; i < sockets.length; i++) {
            const ws = sockets[i], suffix = ["a", "b"][i];
            const result = await wsRpc(ws, "tools/call", query, suffix);
            assert.equal(result.status, 200);
            assert.equal(result.response.id, suffix);
            assert.deepEqual(JSON.parse(result.response.result.content[0].text).capsules.map(row => row.tenantId), ["native-" + suffix]);
            const foreign = await wsMessage(ws, { type: "mcp_request", tenantId: "native-" + (suffix === "a" ? "b" : "a"), mcpRequest: { jsonrpc: "2.0", id: 1, method: "tools/call", params: query } });
            assert.equal(foreign.status, 400);
            assert(foreign.response.error && !foreign.response.result);
            const injected = await wsRpc(ws, "tools/call", { name: "query_capsules", arguments: { tenantId: "native-b" } });
            assert.equal(injected.status, 400);
            const subscribe = await wsMessage(ws, { type: "subscribe", eventTypes: ["capsules"] });
            assert.equal(subscribe.status, 400);
            assert(subscribe.response.error && !subscribe.response.result);
          }
        } finally { for (const ws of sockets) ws.terminate(); }
      });
      await check("WebSocket discovery grant does not authorize a read", async () => {
        const ws = await connectWs(port, jwt({ sub: "discover-only" }));
        try {
          const result = await wsRpc(ws, "tools/call", query);
          assert.equal(result.status, 403);
          assert(result.response.error && !result.response.result);
        } finally { ws.terminate(); }
      });
      await check("HTTP and WebSocket share the original per-tenant method limit", async () => {
        const ws = await connectWs(port, tokenFor("b"));
        try {
          // No earlier tools/list calls for tenant B.
          for (let i = 0; i < 5; i++) {
            assert.equal((await rpc("tools/list", {}, tokenFor("b"))).status, 200);
            assert.equal((await wsRpc(ws, "tools/list", {})).status, 200);
          }
          assert.equal((await wsRpc(ws, "tools/list", {})).status, 429);
          assert.equal((await rpc("tools/list", {}, tokenFor("b"))).status, 429);
        } finally { ws.terminate(); }
      });
      await check("WebSocket connection cannot follow external tenant remapping", async () => {
        const ws = await connectWs(port, tokenFor("a"));
        try {
          await db.$transaction([
            db.tenant.update({ where: { id: "native-a" }, data: { auth0Id: "temporary-a" } }),
            db.tenant.update({ where: { id: "native-b" }, data: { auth0Id: "external-a" } }),
          ]);
          const result = await wsRpc(ws, "tools/call", query);
          assert.equal(result.status, 403);
          assert(result.response.error && !result.response.result);
        } finally {
          ws.terminate();
          await db.$transaction([
            db.tenant.update({ where: { id: "native-b" }, data: { auth0Id: "external-b" } }),
            db.tenant.update({ where: { id: "native-a" }, data: { auth0Id: "external-a" } }),
          ]);
        }
      });
      await check("WebSocket terminates at JWT expiry", async () => {
        const ws = await connectWs(port, jwt({ sub: "fixture-user-a", exp: Math.floor(Date.now() / 1000) + 5 }));
        try {
          const closed = once(ws, "close", { signal: AbortSignal.timeout(8000) });
          assert.equal((await wsRpc(ws, "tools/call", query)).status, 200);
          assert.equal((await closed)[0], 1008);
        } finally { ws.terminate(); }
      });
      await check("WebSocket rejects binary and oversized messages", async () => {
        for (const [payload, code] of [[Buffer.from("binary"), 1003], ["x".repeat(17 * 1024), 1009]]) {
          const ws = await connectWs(port, tokenFor("b"));
          try {
            const closed = once(ws, "close", { signal: AbortSignal.timeout(5000) });
            ws.send(payload);
            assert.equal((await closed)[0], code);
          } finally { ws.terminate(); }
        }
      });
      await check("MCP actual sidecar outage fails closed and ledger remains live", async () => {
        const ws = await connectWs(port, tokenFor("a"));
        try {
          await stopSidecar();
          assert.equal((await rpc("tools/call", query, tokenFor("a"))).status, 503);
          const result = await wsRpc(ws, "tools/call", query);
          assert.equal(result.status, 503);
          assert(result.response.error && !result.response.result);
          await connectWs(port, tokenFor("a"), 503);
          assert.equal((await fetch("http://127.0.0.1:" + port + "/health")).status, 200);
        } finally { ws.terminate(); }
      });
    }, { SIDECAR_URL: sidecarUrl, PF_MCP_POLICY_TOKEN: policyToken }));
  } finally { await stopSidecar(); }

  // Negative-only responder: none of these deliberately malformed replies
  // may authorize a database operation.
  let mode = "string";
  const adversarial = createHttpServer(async (req, res) => {
    let raw = "";
    for await (const chunk of req) raw += chunk;
    const body = JSON.parse(raw);
    if (mode === "redirect") { res.writeHead(302, { location: "/allowed" }).end(); return; }
    const decision = { contract: "pf-mcp-read-v1", nonce: body.nonce, allowed: true };
    if (mode === "string") decision.allowed = "true";
    if (mode === "nonce") decision.nonce = "different";
    if (mode === "extra") decision.extra = true;
    res.writeHead(200, { "content-type": "application/json" }).end(JSON.stringify(decision));
  });
  adversarial.listen(0, "127.0.0.1");
  await once(adversarial, "listening");
  try {
    await check("MCP malformed sidecar decisions never authorize", () => runProfile("production", "dist/index.js", 18408, async port => {
      for (mode of ["string", "nonce", "extra", "redirect"]) {
        const response = await fetch("http://127.0.0.1:" + port + "/api/mcp/jsonrpc", {
          method: "POST", headers: { "content-type": "application/json", authorization: "Bearer " + jwt() },
          body: JSON.stringify({ jsonrpc: "2.0", id: mode, method: "tools/call", params: { name: "query_capsules" } }),
          signal: AbortSignal.timeout(5000),
        });
        assert.equal(response.status, 503, mode);
        assert((await response.json()).error);
      }
    }, { SIDECAR_URL: "http://127.0.0.1:" + adversarial.address().port, PF_MCP_POLICY_TOKEN: policyToken }));
  } finally { await new Promise(resolve => adversarial.close(resolve)); }
  await check("production rejects incorrect pin without exiting", () => runProfile("production", "dist/index.js", 18404, async port => {
    const before = jwksRequests;
    const denied = await request(port, "{ capsules { hash } }", jwt());
    assert(denied.status >= 400 && denied.status < 600, "bad pin admitted");
    const health = await fetch("http://127.0.0.1:" + port + "/health", { signal: AbortSignal.timeout(5000) });
    assert.equal(health.status, 200, "bad pin terminated server");
    assert.equal(jwksRequests, before, "bad pin allowed JWKS HTTP request");
  }, { CERTIFICATE_PINS: "sha256/" + Buffer.alloc(32).toString("base64") }));
} finally {
  try {
    if (roleCreated) {
      await db.$executeRawUnsafe(`DROP OWNED BY "${role}"`);
      await db.$executeRawUnsafe(`DROP ROLE "${role}"`);
    }
  } finally {
    await db.$disconnect();
    if (jwks.listening) await new Promise(resolve => jwks.close(resolve));
  }
}
console.log(JSON.stringify({ checks, jwksRequests, productionTransport: process.env.PF_LEDGER_CONTAINER_IMAGE ? "image-default-command" : "native" }));
assert(checks.length === 62 && checks.every(c => c.pass), "native entrypoint qualification failed");
