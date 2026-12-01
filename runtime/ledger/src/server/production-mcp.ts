// SPDX-License-Identifier: Apache-2.0
import type { Express, Request, Response } from 'express'
import type { Prisma, PrismaClient } from '@prisma/client'
import { randomUUID } from 'node:crypto'
import { authMiddleware } from '../auth.js'
import { ProductionMcpAdmission } from './production-mcp-admission.js'
import { verifiedUser, type VerifiedIdentity } from './production-authority.js'
import { UnknownTenantError, withVerifiedTenantTransaction } from './tenant-transaction.js'

const CONTRACT = 'pf-mcp-read-v1'
type Operation = 'discover' | 'list_tools' | 'list_resources' | 'query_capsules' | 'read_capsules'
export type Parsed = { id: string | number; operation: Operation; limit: number }
type Decision = 'allow' | 'deny' | 'unavailable'
type RecordValue = Record<string, unknown>

const TOOL = {
  name: 'query_capsules',
  description: 'Read capsules owned by the authenticated tenant',
  inputSchema: {
    type: 'object',
    properties: { limit: { type: 'integer', minimum: 1, maximum: 100, default: 10 } },
    additionalProperties: false,
  },
}
const RESOURCE = {
  uri: 'provability://capsules/active',
  name: 'Tenant capsules',
  description: 'Stored capsule records; no assertion of runtime activity or proof validity',
  mimeType: 'application/json',
}
export function record(value: unknown): value is RecordValue {
  return typeof value === 'object' && value !== null && !Array.isArray(value)
}
export function only(value: RecordValue, fields: string[]): boolean {
  return Object.keys(value).every(key => fields.includes(key))
}
export function requestId(value: unknown): string | number | null {
  if (!record(value)) return null
  const id = value.id
  return typeof id === 'string' && id.length <= 128 ||
    typeof id === 'number' && Number.isSafeInteger(id) ? id as string | number : null
}
export class RpcError extends Error {
  constructor(readonly code: number, message: string) { super(message) }
}
/** Strict, bounded read-only subset. No caller-supplied tenant or identity selectors. */
export function parse(value: unknown): Parsed {
  const id = requestId(value)
  if (!record(value) || id === null || value.jsonrpc !== '2.0' ||
      !only(value, ['jsonrpc', 'id', 'method', 'params'])) {
    throw new RpcError(-32600, 'Invalid request')
  }
  const params = value.params === undefined ? {} : value.params
  if (!record(params)) throw new RpcError(-32602, 'Invalid parameters')
  switch (value.method) {
    case 'tools/list':
    case 'resources/list':
      if (!only(params, [])) throw new RpcError(-32602, 'Invalid parameters')
      return { id, operation: value.method === 'tools/list' ? 'list_tools' : 'list_resources', limit: 100 }
    case 'tools/call': {
      if (params.name !== TOOL.name) throw new RpcError(-32601, 'Unsupported tool')
      if (!only(params, ['name', 'arguments'])) throw new RpcError(-32602, 'Invalid parameters')
      const args = params.arguments === undefined ? {} : params.arguments
      if (!record(args) || !only(args, ['limit'])) throw new RpcError(-32602, 'Invalid arguments')
      const limit = args.limit === undefined ? 10 : args.limit
      if (typeof limit !== 'number' || !Number.isInteger(limit) || limit < 1 || limit > 100) {
        throw new RpcError(-32602, 'Invalid limit')
      }
      return { id, operation: 'query_capsules', limit }
    }
    case 'resources/read':
      if (!only(params, ['uri']) || params.uri !== RESOURCE.uri) {
        throw new RpcError(-32602, 'Unsupported resource')
      }
      return { id, operation: 'read_capsules', limit: 100 }
    default:
      throw new RpcError(-32601, 'Unsupported method')
  }
}

export interface ReadPolicyClient {
  decide(tenantId: string, subject: string, operation: Operation): Promise<Decision>
}

/**
 * Strict decision wire protocol. Only local plaintext or authenticated HTTPS;
 * no redirects, permissive truthiness, or fallback on transport errors.
 * Policy authorization is distinct from JWT authentication and PostgreSQL RLS.
 */
export function createReadPolicyClient(endpoint: string, issuer: string, token?: string): ReadPolicyClient {
  let url: URL | undefined
  try {
    const base = new URL(endpoint)
    const loopback = ['localhost', '127.0.0.1', '[::1]'].includes(base.hostname)
    if ((base.protocol === 'https:' || (base.protocol === 'http:' && loopback)) &&
        !base.username && !base.password && !base.search && !base.hash && base.pathname === '/') {
      url = new URL('/check-constraints', base)
    }
  } catch { /* invalid configuration denies all operations */ }
  const configured = url && token && /^[a-fA-F0-9]{64}$/.test(token)
  return {
    async decide(tenantId, subject, operation) {
      if (!configured || !url) return 'unavailable'
      const nonce = randomUUID()
      try {
        const response = await fetch(url, {
          method: 'POST', redirect: 'error', signal: AbortSignal.timeout(3000),
          headers: { 'content-type': 'application/json', authorization: 'Bearer ' + token },
          body: JSON.stringify({ contract: CONTRACT, nonce, issuer, tenantId, subject, operation }),
        })
        if (response.status !== 200 || !response.body) {
          await response.body?.cancel()
          return 'unavailable'
        }
        const reader = response.body.getReader()
        const parts: Uint8Array[] = []
        let length = 0
        try {
          for (;;) {
            const { done, value } = await reader.read()
            if (done) break
            length += value.byteLength
            if (length > 4096) { await reader.cancel(); return 'unavailable' }
            parts.push(value)
          }
        } finally { reader.releaseLock() }
        const decision: unknown = JSON.parse(Buffer.concat(parts).toString('utf8'))
        if (!record(decision) || !only(decision, ['contract', 'nonce', 'allowed']) ||
            decision.contract !== CONTRACT || decision.nonce !== nonce ||
            typeof decision.allowed !== 'boolean') return 'unavailable'
        return decision.allowed === true ? 'allow' : 'deny'
      } catch { return 'unavailable' }
    },
  }
}

async function execute(tx: Prisma.TransactionClient, tenantId: string, operation: Operation, limit: number): Promise<unknown> {
  if (operation === 'discover') return { servers: [{
    id: tenantId, name: 'provability-fabric-mcp', version: '1.0.0',
    tenantId, capabilities: ['tools', 'resources'],
  }] }
  if (operation === 'list_tools') return { tools: [TOOL] }
  if (operation === 'list_resources') return { resources: [RESOURCE] }
  // Same explicit owner filter as GraphQL; RLS independently enforces it.
  const capsules = await tx.capsule.findMany({
    where: { tenantId }, orderBy: { id: 'asc' }, take: limit,
    select: { id: true, hash: true, specSig: true, riskScore: true, reason: true, createdAt: true, tenantId: true },
  })
  const text = JSON.stringify({ capsules, total: capsules.length, tenantId })
  return operation === 'query_capsules'
    ? { content: [{ type: 'text', text }] }
    : { contents: [{ uri: RESOURCE.uri, mimeType: RESOURCE.mimeType, text }] }
}

export type McpOutcome =
  | { status: 200; tenantId: string; result: unknown }
  | { status: 401 | 403 | 429 | 500 | 503; error: { code: number; message: string } }
export type DispatchMcp = (user: VerifiedIdentity, parsed: Parsed, expectedTenant?: string) => Promise<McpOutcome>

function expired(user: VerifiedIdentity): boolean {
  return user.expiresAt <= Date.now() / 1000
}

/** One execution path, one limiter, and one policy boundary for all transports. */
export function createMcpDispatcher(prisma: PrismaClient, policy: ReadPolicyClient): DispatchMcp {
  const admission = new ProductionMcpAdmission()
  return async (user, parsed, expectedTenant) => {
    const error = (status: 401 | 403 | 429 | 500 | 503, code: number, message: string): McpOutcome =>
      ({ status, error: { code, message } })
    if (expired(user)) return error(401, -32000, 'Expired identity')
    // The retired proxy interpreted this signed constraint. It is unsupported
    // by the new read-only contract; ignoring it would silently widen authority.
    if (user.legacyRlsClaimPresent) return error(403, -32000, 'Unsupported legacy RLS claim')
    const release = admission.enter()
    if (!release) return error(503, -32000, 'MCP admission capacity exhausted')
    try {
      const mapped = await withVerifiedTenantTransaction(prisma, user.tid, async (tx, id) => ({
        id, count: await tx.capsule.count({ where: { tenantId: id } }),
      }))
      if (expectedTenant !== undefined && mapped.id !== expectedTenant) {
        return error(403, -32000, 'Tenant access denied')
      }
      const limit = parsed.operation === 'list_tools' ? 10 :
        parsed.operation === 'read_capsules' ? 50 : parsed.operation === 'query_capsules' ? 100 : 20
      if (mapped.count >= 100) return error(429, -32000, 'Tenant quota or rate limit exceeded')
      const rate = admission.charge(JSON.stringify([mapped.id, parsed.operation]), limit)
      if (rate === 'capacity') return error(503, -32000, 'MCP admission capacity exhausted')
      if (rate === 'rate') return error(429, -32000, 'Tenant quota or rate limit exceeded')
      // No transaction is held across the external decision.
      const decision = await policy.decide(mapped.id, user.sub, parsed.operation)
      if (decision !== 'allow') {
        return error(decision === 'deny' ? 403 : 503, -32000, 'MCP policy did not authorize operation')
      }
      if (expired(user)) return error(401, -32000, 'Expired identity')
      const result = await withVerifiedTenantTransaction(prisma, user.tid, async (tx, id) => {
        if (id !== mapped.id) throw new UnknownTenantError()
        if (await tx.capsule.count({ where: { tenantId: id } }) >= 100) {
          throw new RpcError(-32000, 'Tenant quota exceeded')
        }
        return execute(tx, id, parsed.operation, parsed.limit)
      })
      if (expired(user)) return error(401, -32000, 'Expired identity')
      console.info('Production MCP read completed', { operation: parsed.operation })
      return { status: 200, tenantId: mapped.id, result }
    } catch (cause) {
      if (cause instanceof UnknownTenantError) return error(403, -32000, 'Tenant access denied')
      if (cause instanceof RpcError) return error(429, cause.code, cause.message)
      console.error('Production MCP operation failed')
      return error(500, -32603, 'Internal error')
    } finally { release() }
  }
}

/** Only authenticated, explicitly policy-authorized read operations are restored. */
export function registerProductionMcp(app: Express, dispatch: DispatchMcp): void {
  const handle = async (req: Request, res: Response, parsed: Parsed, rpc: boolean): Promise<void> => {
    const user = verifiedUser(req)
    const outcome: McpOutcome = user
      ? await dispatch(user, parsed)
      : { status: 401, error: { code: -32000, message: 'Invalid identity' } }
    res.status(outcome.status).json(outcome.status === 200
      ? (rpc ? { jsonrpc: '2.0', id: parsed.id, result: outcome.result } : outcome.result)
      : (rpc ? { jsonrpc: '2.0', id: parsed.id, error: outcome.error } : { error: outcome.error.message }))
  }
  app.post('/api/mcp/jsonrpc', authMiddleware, async (req, res) => {
    let parsed: Parsed
    try { parsed = parse(req.body) }
    catch (cause) {
      const failure = cause instanceof RpcError ? cause : new RpcError(-32600, 'Invalid request')
      res.status(400).json({ jsonrpc: '2.0', id: requestId(req.body), error: { code: failure.code, message: failure.message } })
      return
    }
    await handle(req, res, parsed, true)
  })
  app.get('/api/mcp/servers', authMiddleware, (req, res) =>
    handle(req, res, { id: 'discover', operation: 'discover', limit: 100 }, false))
  // Aggregate statistics, simulated evidence and subscriptions are excluded.
  app.use('/api/mcp', (_req, res) => {
    res.status(503).json({ error: 'MCP operation unavailable in production' })
  })
}
