// SPDX-License-Identifier: Apache-2.0
import { createHash, createPublicKey, verify, type KeyObject } from 'node:crypto'
import { json, type Express } from 'express'
import { rateLimit } from 'express-rate-limit'
import type { PrismaClient } from '@prisma/client'
import { canonicalReceiptPayload, type ReceiptFields } from '../crypto/dsse.js'
import { UnknownTenantError, withVerifiedTenantTransaction } from './tenant-transaction.js'

type TrustedSigner = { key: KeyObject; fingerprint: string }
type WireReceipt = ReceiptFields & { result_count: number; query_time_ms: number; sign_alg: 'ed25519'; sig: string }
const fields = [
  'receipt_id', 'tenant', 'subject_id', 'query_hash', 'index_shard', 'timestamp',
  'result_hash', 'result_count', 'query_time_ms', 'sign_alg', 'sig',
] as const
const uuid = /^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/
const hash = /^[0-9a-f]{64}$/
const identity = (value: unknown): value is string =>
  typeof value === 'string' && value.trim().length > 0 &&
  Buffer.byteLength(value, 'utf8') <= 512 && !/[\x00-\x1f\x7f]/.test(value) &&
  Buffer.from(value, 'utf8').toString('utf8') === value
const record = (value: unknown): value is Record<string, unknown> =>
  typeof value === 'object' && value !== null && !Array.isArray(value)
function base64(value: unknown, length: number): Buffer | undefined {
  if (typeof value !== 'string' || value.length !== Math.ceil(length / 3) * 4) return
  const decoded = Buffer.from(value, 'base64')
  if (decoded.length === length && decoded.toString('base64') === value) return decoded
}

/** Public keys are deployment-managed and explicitly bound to external tenant IDs.
 * A signature authenticates the receipt producer's assertion, not the end user's
 * identity or the truth of the underlying retrieval operation. */
export function loadReceiptSigners(raw: string | undefined): ReadonlyMap<string, TrustedSigner> {
  const result = new Map<string, TrustedSigner>()
  if (raw === undefined || raw === '') return result
  const entries: unknown = JSON.parse(raw)
  if (!Array.isArray(entries) || entries.length === 0 || entries.length > 1024) {
    throw new Error('Invalid retrieval receipt trust configuration')
  }
  for (const entry of entries) {
    if (!record(entry) || Object.keys(entry).length !== 2 || !identity(entry.tenant) || result.has(entry.tenant)) {
      throw new Error('Invalid or duplicate retrieval receipt tenant')
    }
    // RFC 8410 Ed25519 SubjectPublicKeyInfo: 12-byte DER prefix and 32-byte key.
    const der = base64(entry.publicKey, 44)
    if (!der || der.subarray(0, 12).toString('hex') !== '302a300506032b6570032100') {
      throw new Error('Invalid retrieval receipt Ed25519 public key')
    }
    const key = createPublicKey({ key: der, format: 'der', type: 'spki' })
    if (key.asymmetricKeyType !== 'ed25519') throw new Error('Invalid retrieval receipt key type')
    result.set(entry.tenant, { key, fingerprint: createHash('sha256').update(der).digest('hex') })
  }
  return result
}

function parseReceipt(body: unknown): WireReceipt | undefined {
  if (!record(body) || Object.keys(body).length !== fields.length ||
      !fields.every(field => Object.prototype.hasOwnProperty.call(body, field))) return
  const integer = (value: unknown, max: number): value is number =>
    typeof value === 'number' && Number.isSafeInteger(value) && value >= 0 && value <= max
  if (typeof body.receipt_id !== 'string' || !uuid.test(body.receipt_id) ||
      !identity(body.tenant) || !identity(body.subject_id) ||
      body.index_shard !== 'shard_' + body.tenant ||
      typeof body.query_hash !== 'string' || !hash.test(body.query_hash) ||
      typeof body.result_hash !== 'string' || !/^sha256-v2:[0-9a-f]{64}$/.test(body.result_hash) ||
      !integer(body.timestamp, Number.MAX_SAFE_INTEGER) ||
      !integer(body.result_count, 2147483647) || !integer(body.query_time_ms, 2147483647) ||
      body.sign_alg !== 'ed25519' || !base64(body.sig, 64)) return
  return body as unknown as WireReceipt
}

export async function assertReceiptServingRole(prisma: PrismaClient): Promise<void> {
  const [row] = await prisma.$queryRaw<{ restricted: boolean }[]>`
    SELECT c.relrowsecurity AND NOT pg_has_role(c.relowner, 'MEMBER')
      AND has_table_privilege(c.oid, 'SELECT') AND has_table_privilege(c.oid, 'INSERT')
      AND NOT has_table_privilege(c.oid, 'UPDATE')
      AND NOT has_table_privilege(c.oid, 'DELETE')
      AND NOT has_table_privilege(c.oid, 'TRUNCATE') AS restricted
    FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace
    WHERE n.nspname = current_schema() AND c.relname = 'RetrievalReceipt' AND c.relkind = 'r'
  `
  if (!row?.restricted) throw new Error('Retrieval receipt ingestion requires restricted insert/select grants and RLS')
}

/** Signature-only producer authentication. No unsigned metadata, read API or
 * ambient PF_ENFORCE_DSSE override is accepted at this boundary. */
export function registerProductionReceipts(app: Express, prisma: PrismaClient,
  signers: ReadonlyMap<string, TrustedSigner>): void {
  // A fixed process-wide key bounds aggregate admissions and avoids allocating
  // a limiter entry for each untrusted source, tenant or forwarded address.
  // This is a local overload ceiling, not a distributed or per-tenant quota.
  const receiptLimiter = rateLimit({
    windowMs: 60_000,
    limit: 120,
    keyGenerator: () => 'receipt-ingress',
    standardHeaders: 'draft-7',
    legacyHeaders: false,
    message: { error: 'Receipt admission rate exceeded' },
  })
  app.post('/receipts', receiptLimiter, json(), async (req, res) => {
    if (!signers.size) { res.status(503).json({ error: 'Receipt ingestion unavailable' }); return }
    const receipt = parseReceipt(req.body)
    if (!receipt) { res.status(400).json({ error: 'Invalid receipt' }); return }
    const signer = signers.get(receipt.tenant)
    const now = Math.floor(Date.now() / 1000)
    if (!signer || receipt.timestamp > now + 300 || receipt.timestamp < now - 86400) {
      res.status(403).json({ error: 'Receipt authorization denied' }); return
    }
    const payload = canonicalReceiptPayload(receipt)
    let verified = false
    try { verified = verify(null, Buffer.from(payload, 'utf8'), signer.key, Buffer.from(receipt.sig, 'base64')) }
    catch { /* Invalid signature/key material never grants admission. */ }
    if (!verified) { res.status(403).json({ error: 'Receipt authorization denied' }); return }
    try {
      const outcome = await withVerifiedTenantTransaction(prisma, receipt.tenant, async (tx, tenantId) => {
        // ON CONFLICT serializes simultaneous duplicate insertions. A separate
        // statement at READ COMMITTED observes the committed competing row.
        const inserted = await tx.$executeRaw`
          INSERT INTO "RetrievalReceipt" ("tenantId","receiptId","payload","signature","signerFingerprint")
          VALUES (${tenantId},${receipt.receipt_id},${payload},${receipt.sig},${signer.fingerprint})
          ON CONFLICT ("tenantId","receiptId") DO NOTHING
        `
        if (inserted === 1) return 'created'
        const prior = await tx.retrievalReceipt.findUnique({
          where: { tenantId_receiptId: { tenantId, receiptId: receipt.receipt_id } },
          select: { payload: true, signature: true, signerFingerprint: true },
        })
        if (!prior) throw new Error('Receipt conflict could not be resolved')
        return prior.payload === payload && prior.signature === receipt.sig &&
          prior.signerFingerprint === signer.fingerprint ? 'replayed' : 'conflict'
      }, { isolationLevel: 'ReadCommitted' })
      if (outcome === 'conflict') { res.status(409).json({ error: 'Receipt identity conflict' }); return }
      res.status(outcome === 'created' ? 201 : 200).json({
        contract: 'pf-retrieval-receipt-v1', receipt_id: receipt.receipt_id, persisted: true,
      })
    } catch (error) {
      if (error instanceof UnknownTenantError) { res.status(403).json({ error: 'Receipt authorization denied' }); return }
      console.error('Retrieval receipt transaction failed')
      res.status(500).json({ error: 'Receipt persistence failed' })
    }
  })
}
