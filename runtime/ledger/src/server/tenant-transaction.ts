// SPDX-License-Identifier: Apache-2.0
import type { Prisma, PrismaClient } from '@prisma/client'

export class UnknownTenantError extends Error {
  constructor() {
    super('Tenant not found or access denied')
    this.name = 'UnknownTenantError'
  }
}

/**
 * Resolve a verified external tenant claim and perform the protected operation
 * on the same PostgreSQL transaction. Only call after signature, issuer,
 * audience and lifetime checks. The serving database role must be non-owner
 * and lack SUPERUSER, BYPASSRLS and membership in an owner/bypass role.
 *
 * The callback must use the supplied transaction client exclusively. Do not
 * perform network calls or send an HTTP response before this promise commits.
 * PostgreSQL transaction-local settings revert on commit and rollback.
 */
export async function withVerifiedTenantTransaction<T>(
  prisma: PrismaClient,
  externalTenantId: string,
  operation: (tx: Prisma.TransactionClient, tenantId: string) => Promise<T>,
  options?: { isolationLevel: Prisma.TransactionIsolationLevel },
): Promise<T> {
  if (typeof externalTenantId !== 'string' || externalTenantId.length === 0) {
    throw new UnknownTenantError()
  }
  return prisma.$transaction(async tx => {
    await tx.$queryRaw`SELECT set_config('app.tenant_id', '', true)`
    await tx.$queryRaw`SELECT set_config('app.external_tenant_id', ${externalTenantId}, true)`
    const tenant = await tx.tenant.findUnique({
      where: { auth0Id: externalTenantId },
      select: { id: true },
    })
    if (!tenant) throw new UnknownTenantError()
    await tx.$queryRaw`SELECT set_config('app.tenant_id', ${tenant.id}, true)`
    await tx.$queryRaw`SELECT set_config('app.external_tenant_id', '', true)`
    return operation(tx, tenant.id)
  }, options)
}
