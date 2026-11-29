// SPDX-License-Identifier: Apache-2.0
import type { PrismaClient } from '@prisma/client'
import type { Request, Response, NextFunction } from 'express'
import type { UserContext } from './types.js'
import { UnknownTenantError, withVerifiedTenantTransaction } from './tenant-transaction.js'

export interface VerifiedIdentity extends UserContext {
  readonly expiresAt: number
  readonly legacyRlsClaimPresent: boolean
}

/** Invoke only after express-jwt; never decode unverified bearer tokens here. */
export function verifiedUser(req: Request): VerifiedIdentity | undefined {
  const value = (req as Request & { user?: unknown }).user
  if (!value || typeof value !== 'object') return undefined
  const claims = value as Record<string, unknown>
  if (typeof claims.tid !== 'string' || !claims.tid.trim() ||
      typeof claims.sub !== 'string' || !claims.sub.trim() ||
      typeof claims.exp !== 'number' || !Number.isFinite(claims.exp) ||
      claims.exp <= Date.now() / 1000) return undefined
  return { tid: claims.tid, sub: claims.sub, email: typeof claims.email === 'string' ? claims.email : '',
    expiresAt: claims.exp, legacyRlsClaimPresent: Object.prototype.hasOwnProperty.call(claims, 'rls_token_hash') }
}

/** Preserve HTTP 401/403 distinction; re-resolve inside every protected operation. */
export function requireVerifiedTenant(prisma: PrismaClient) {
  return async (req: Request, res: Response, next: NextFunction): Promise<void> => {
    const user = verifiedUser(req)
    if (!user) { res.status(401).json({ error: 'Missing or invalid required claims' }); return }
    try {
      await withVerifiedTenantTransaction(prisma, user.tid, async () => undefined)
      next()
    } catch (error) {
      if (error instanceof UnknownTenantError) res.status(403).json({ error: 'Tenant access denied' })
      else { console.error('Ledger tenant authorization failed'); res.status(500).json({ error: 'Internal server error' }) }
    }
  }
}
