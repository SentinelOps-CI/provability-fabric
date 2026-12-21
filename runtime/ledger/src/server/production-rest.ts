// SPDX-License-Identifier: Apache-2.0
import type { Prisma, PrismaClient } from '@prisma/client'
import type { Express, Request, Response, RequestHandler } from 'express'
import { BillingService } from '../billing.js'
import { authMiddleware } from '../auth.js'
import { verifiedUser } from './production-authority.js'
import { UnknownTenantError, withVerifiedTenantTransaction } from './tenant-transaction.js'

class RequestError extends Error {
  constructor(readonly status: number, message: string) { super(message) }
}
type Result = { status?: number; body: unknown; type?: string; filename?: string }

/** Materialize results inside the transaction; send only after commit. */
export function registerProductionRestRoutes(app: Express, prisma: PrismaClient): void {
  const scoped = (operation: (req: Request, tx: Prisma.TransactionClient, id: string) => Promise<Result>): RequestHandler =>
    async (req: Request, res: Response) => {
      const user = verifiedUser(req)
      if (!user) { res.status(401).json({ error: 'Missing or invalid required claims' }); return }
      try {
        const result = await withVerifiedTenantTransaction(prisma, user.tid, async (tx, id) => {
          const requested = req.params.tenantId ?? req.params.tid
          if (requested !== undefined && requested !== id) throw new RequestError(403, 'Tenant access denied')
          return operation(req, tx, id)
        })
        res.status(result.status ?? 200)
        if (result.type) res.type(result.type)
        if (result.filename) res.setHeader('Content-Disposition', 'attachment; filename="' + result.filename + '"')
        if (result.type) res.send(result.body)
        else res.json(result.body)
      } catch (error) {
        if (error instanceof UnknownTenantError) { res.status(403).json({ error: 'Tenant access denied' }); return }
        if (error instanceof RequestError) { res.status(error.status).json({ error: error.message }); return }
        console.error('Ledger protected REST operation failed')
        res.status(500).json({ error: 'Internal server error' })
      }
    }
  app.get('/health', (_req, res) => {
    res.json({ status: 'healthy', timestamp: new Date().toISOString(), mcp: 'read-only-policy-gated' })
  })
  app.get('/tenant/:tid/capsules', authMiddleware, scoped(async (_req, tx, id) => ({
    body: await tx.capsule.findMany({ where: { tenantId: id }, include: { tenant: true, premiumQuotes: true } })
  })))
  app.get('/tenant/:tid/quote/:hash', authMiddleware, scoped(async (req, tx, id) => {
    const capsule = await tx.capsule.findFirst({ where: { hash: req.params.hash, tenantId: id } })
    if (!capsule) throw new RequestError(404, 'Capsule not found')
    const baseRate = Number(process.env.BASE_RATE ?? '1000.0')
    if (!Number.isFinite(baseRate) || baseRate < 0) throw new Error('Invalid base rate')
    const annualUsd = capsule.riskScore * baseRate
    const quote = await tx.premiumQuote.create({ data: {
      capsuleHash: capsule.hash, riskScore: capsule.riskScore, annualUsd, tenantId: id,
    } })
    return { body: { risk: capsule.riskScore, premium: annualUsd, quote_id: quote.id, created_at: quote.createdAt } }
  }))
  app.post('/usage', authMiddleware, scoped(async (req, tx, id) => {
    const { tenantId, cpuMs, netBytes, ts } = req.body ?? {}
    if (tenantId !== undefined && tenantId !== id) throw new RequestError(403, 'Tenant access denied')
    const validCounter = (n: unknown): n is number =>
      typeof n === 'number' && Number.isInteger(n) && n >= 0 && n <= 2147483647
    if (!validCounter(cpuMs) || !validCounter(netBytes)) throw new RequestError(400, 'Invalid usage counters')
    if (ts !== undefined && typeof ts !== 'string') throw new RequestError(400, 'Invalid timestamp')
    const timestamp = ts === undefined ? undefined : new Date(ts)
    if (timestamp && (!Number.isFinite(timestamp.getTime()) || timestamp > new Date())) throw new RequestError(400, 'Invalid timestamp')
    await new BillingService(undefined, tx).recordUsageEvent({ tenantId: id, cpuMs, netBytes, ts: timestamp })
    return { status: 201, body: { message: 'Usage event recorded' } }
  }))
  for (const format of ['pdf', 'csv'] as const) {
    app.get('/tenant/:tenantId/invoice/' + format, authMiddleware, scoped(async (req, tx, id) => {
      const period = req.query.period
      if (typeof period !== 'string' || !/^[1-9][0-9]{3}-(0[1-9]|1[0-2])$/.test(period)) {
        throw new RequestError(400, 'Period must be YYYY-MM')
      }
      const service = new BillingService(undefined, tx)
      const body = format === 'pdf' ? await service.generatePDFInvoice(id, period) : await service.getInvoiceCSV(id, period)
      return { body, type: format === 'pdf' ? 'application/pdf' : 'text/csv', filename: 'invoice-' + period + '.' + format }
    }))
  }
}
