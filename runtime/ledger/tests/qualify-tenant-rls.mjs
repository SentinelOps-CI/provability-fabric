// SPDX-License-Identifier: Apache-2.0
// Native PostgreSQL policy qualification. Deliberately uses a separately
// authenticated non-owner login and a one-connection pool for reuse controls.
import assert from 'node:assert/strict';
import { randomBytes } from 'node:crypto';
import { setTimeout as delay } from 'node:timers/promises';
import { PrismaClient } from '@prisma/client';
import { UnknownTenantError, withVerifiedTenantTransaction } from '../dist/server/tenant-transaction.js';

const url = new URL(process.env.DATABASE_URL ?? '');
assert.equal(process.env.PF_LEDGER_RLS_FIXTURE, '1', 'explicit disposable fixture opt-in required');
assert.equal(url.hostname, '127.0.0.1');
assert.equal(url.pathname, '/pf_ledger_fixture');
const owner = new PrismaClient();
const role = 'pf_rls_' + randomBytes(8).toString('hex');
const password = randomBytes(24).toString('hex');
const roleUrl = new URL(url);
roleUrl.username = role;
roleUrl.password = password;
roleUrl.searchParams.set('connection_limit', '1');
const clients = [];
let roleCreated = false;
const checks = [];
async function check(name, action) {
  await action();
  checks.push(name);
  console.log('PASS:', name);
}
function scoped(client, suffix, action) {
  return withVerifiedTenantTransaction(client, 'rls-external-' + suffix, action);
}
async function snapshot(tx) {
  const [tenant, capsule, quote, usage, invoice] = await Promise.all([
    tx.tenant.findMany({ select: { id: true } }),
    tx.capsule.findMany({ select: { tenantId: true } }),
    tx.premiumQuote.findMany({ select: { tenantId: true } }),
    tx.usageEvent.findMany({ select: { tenantId: true } }),
    tx.tenantInvoice.findMany({ select: { tenantId: true } }),
  ]);
  return [tenant.map(row => row.id), ...[capsule, quote, usage, invoice].map(rows => rows.map(row => row.tenantId))];
}
function expected(suffix) {
  return Array.from({ length: 5 }, () => ['rls-' + suffix]);
}
const empty = [[], [], [], [], []];
try {
  // These identifiers and password are locally generated hexadecimal strings.
  // The owner connection is used only for fixture provisioning and independent
  // persisted-state verification. The policy probes use the separate login.
  await owner.$executeRawUnsafe(`CREATE ROLE "${role}" LOGIN NOSUPERUSER NOCREATEDB NOCREATEROLE NOINHERIT NOBYPASSRLS PASSWORD '${password}'`);
  roleCreated = true;
  await owner.$executeRawUnsafe(`GRANT USAGE ON SCHEMA public TO "${role}"`);
  await owner.$executeRawUnsafe(`GRANT SELECT ON TABLE "Tenant" TO "${role}"`);
  await owner.$executeRawUnsafe(`GRANT SELECT, INSERT, UPDATE, DELETE ON TABLE "Capsule", "PremiumQuote", "UsageEvent", "TenantInvoice" TO "${role}"`);
  for (const suffix of ['a', 'b']) {
    const tenantId = 'rls-' + suffix;
    const hash = 'rls-hash-' + suffix;
    await owner.tenant.create({ data: { id: tenantId, name: tenantId, auth0Id: 'rls-external-' + suffix } });
    await owner.capsule.create({ data: { hash, specSig: 'fixture', riskScore: 0.1, tenantId } });
    await owner.premiumQuote.create({ data: { capsuleHash: hash, tenantId, riskScore: 0.1, annualUsd: 100 } });
    await owner.usageEvent.create({ data: { tenantId, cpuMs: 1, netBytes: 1 } });
    await owner.tenantInvoice.create({ data: { tenantId, periodStart: new Date('2026-01-01T00:00:00Z'), periodEnd: new Date('2026-01-31T00:00:00Z'), costUsd: 10, usageEvents: 1, totalCpuMs: 1, totalNetBytes: 1 } });
  }
  const [a, b] = [0, 1].map(() => {
    const client = new PrismaClient({ datasources: { db: { url: roleUrl.toString() } } });
    clients.push(client);
    return client;
  });
  await check('separate login has no owner or bypass authority', async () => {
    const [identity] = await a.$queryRaw`SELECT current_user::text AS role, rolsuper, rolbypassrls FROM pg_roles WHERE rolname = current_user`;
    assert.deepEqual(identity, { role, rolsuper: false, rolbypassrls: false });
    const tables = await a.$queryRaw`SELECT relname, relrowsecurity, pg_has_role(relowner, 'MEMBER') AS owner_member
      FROM pg_class JOIN pg_namespace ON pg_namespace.oid = relnamespace
      WHERE nspname = 'public' AND relname IN ('Tenant','Capsule','PremiumQuote','UsageEvent','TenantInvoice')`;
    assert.equal(tables.length, 5);
    assert(tables.every(t => t.relrowsecurity && !t.owner_member));
  });
  await check('missing context sees zero rows in all five seeded tables', async () => {
    assert.deepEqual(await snapshot(a), empty);
  });
  await check('external claim maps to own rows for each tenant', async () => {
    for (const suffix of ['a', 'b']) {
      await scoped(a, suffix, async (tx, id) => {
        assert.equal(id, 'rls-' + suffix);
        assert.deepEqual(await snapshot(tx), expected(suffix));
      });
    }
  });
  await check('unknown external claim rejected before callback', async () => {
    let invoked = false;
    await assert.rejects(withVerifiedTenantTransaction(a, 'missing', async () => { invoked = true; }), UnknownTenantError);
    assert.equal(invoked, false);
    assert.deepEqual(await snapshot(a), empty);
  });
  await check('cross-tenant update affects zero rows', async () => {
    const result = await scoped(a, 'a', tx => tx.capsule.updateMany({ where: { hash: 'rls-hash-b' }, data: { riskScore: 0.9 } }));
    assert.equal(result.count, 0);
    assert.equal((await owner.capsule.findUniqueOrThrow({ where: { hash: 'rls-hash-b' } })).riskScore, 0.1);
  });
  await check('cross-tenant insert rejected by PostgreSQL policy', async () => {
    await assert.rejects(scoped(a, 'a', tx => tx.$executeRaw`INSERT INTO "Capsule"
      ("id","hash","specSig","riskScore","tenantId","updatedAt")
      VALUES ('rls-forbidden','rls-forbidden','fixture',0.1,'rls-b',CURRENT_TIMESTAMP)`),
      error => error?.code === 'P2010' && error?.meta?.code === '42501');
    assert.equal(await owner.capsule.count({ where: { hash: 'rls-forbidden' } }), 0);
  });
  await check('successful own-tenant mutation commits; context cleared on same backend', async () => {
    const [before] = await a.$queryRaw`SELECT pg_backend_pid() AS pid`;
    await scoped(a, 'a', async tx => {
      const [inside] = await tx.$queryRaw`SELECT pg_backend_pid() AS pid`;
      assert.equal(inside.pid, before.pid);
      const result = await tx.capsule.updateMany({ where: { hash: 'rls-hash-a' }, data: { riskScore: 0.2 } });
      assert.equal(result.count, 1);
    });
    const [after] = await a.$queryRaw`SELECT pg_backend_pid() AS pid`;
    assert.equal(after.pid, before.pid);
    assert.deepEqual(await snapshot(a), empty);
    assert.equal((await owner.capsule.findUniqueOrThrow({ where: { hash: 'rls-hash-a' } })).riskScore, 0.2);
  });
  await check('rollback reverts mutation and context on reused backend', async () => {
    const [before] = await a.$queryRaw`SELECT pg_backend_pid() AS pid`;
    const marker = new Error('intentional rollback');
    await assert.rejects(scoped(a, 'a', async tx => {
      const [inside] = await tx.$queryRaw`SELECT pg_backend_pid() AS pid`;
      assert.equal(inside.pid, before.pid);
      const result = await tx.capsule.updateMany({ where: { hash: 'rls-hash-a' }, data: { riskScore: 0.8 } });
      assert.equal(result.count, 1);
      throw marker;
    }), error => error === marker);
    const [after] = await a.$queryRaw`SELECT pg_backend_pid() AS pid`;
    assert.equal(after.pid, before.pid);
    assert.deepEqual(await snapshot(a), empty);
    assert.equal((await owner.capsule.findUniqueOrThrow({ where: { hash: 'rls-hash-a' } })).riskScore, 0.2);
  });
  await check('overlapping transactions on distinct backends preserve tenant isolation', async () => {
    let arrived = 0;
    let release;
    const gate = new Promise(resolve => { release = resolve; });
    const results = await Promise.all([[a, 'a'], [b, 'b']].map(([client, suffix]) => scoped(client, suffix, async tx => {
      const [backend] = await tx.$queryRaw`SELECT pg_backend_pid() AS pid`;
      if (++arrived === 2) release();
      await Promise.race([gate, delay(2000, undefined, { ref: false }).then(() => { throw new Error('concurrent probe did not overlap'); })]);
      assert.deepEqual(await snapshot(tx), expected(suffix));
      return backend.pid;
    })));
    assert.notEqual(results[0], results[1]);
    assert.deepEqual(await snapshot(a), empty);
    assert.deepEqual(await snapshot(b), empty);
  });
  await check('disposable RLS mutation exposes cross-tenant row and restoration denies it', async () => {
    // The owner and restricted serving login are independent connections.
    // Only the explicit loopback disposable database above is eligible.
    const before = await owner.$queryRaw`SELECT relrowsecurity FROM pg_class
      WHERE oid = 'public."Capsule"'::regclass`;
    assert.deepEqual(before, [{ relrowsecurity: true }]);
    const [target] = await owner.$queryRaw`SELECT current_database() AS name`;
    assert.equal(target.name, 'pf_ledger_fixture');
    const probe = () => scoped(a, 'a', tx => tx.capsule.findMany({
      where: { hash: 'rls-hash-b' }, select: { hash: true, tenantId: true },
    }));
    assert.deepEqual(await probe(), []);
    try {
      // Committed DDL, only in this throwaway DB; otherwise another connection
      // would wait on the uncommitted ACCESS EXCLUSIVE lock.
      await owner.$executeRaw`ALTER TABLE "Capsule" DISABLE ROW LEVEL SECURITY`;
      assert.deepEqual(await probe(), [{ hash: 'rls-hash-b', tenantId: 'rls-b' }]);
    } finally {
      await owner.$executeRaw`ALTER TABLE "Capsule" ENABLE ROW LEVEL SECURITY`;
    }
    assert.deepEqual(await probe(), []);
    const after = await owner.$queryRaw`SELECT relrowsecurity FROM pg_class
      WHERE oid = 'public."Capsule"'::regclass`;
    assert.deepEqual(after, before);
    assert.equal((await owner.capsule.findUniqueOrThrow({ where: { hash: 'rls-hash-b' } })).tenantId, 'rls-b');
  });
  assert.equal(checks.length, 10);
  console.log(JSON.stringify({ checks, qualified: true, boundary: 'native PostgreSQL policies and transaction helper; production HTTP integration excluded' }));
} finally {
  await Promise.all(clients.map(client => client.$disconnect()));
  try {
    if (roleCreated) {
      await owner.$executeRawUnsafe(`DROP OWNED BY "${role}"`);
      await owner.$executeRawUnsafe(`DROP ROLE "${role}"`);
    }
  } finally {
    await owner.$disconnect();
  }
}
