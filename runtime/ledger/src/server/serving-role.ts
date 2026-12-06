// SPDX-License-Identifier: Apache-2.0
import type { PrismaClient } from '@prisma/client'

/** Startup configuration guard; independent deployment grants remain necessary. */
export async function assertRestrictedServingRole(prisma: PrismaClient): Promise<void> {
  const [role] = await prisma.$queryRaw<{ restricted: boolean }[]>`
    SELECT current_user = session_user
      AND NOT EXISTS (
        SELECT 1 FROM pg_roles r
        WHERE pg_has_role(r.oid, 'MEMBER')
          AND (r.rolsuper OR r.rolbypassrls OR r.rolcreaterole OR r.rolcreatedb)
      )
      AND NOT pg_has_role(d.datdba, 'MEMBER')
      AND NOT pg_has_role(n.nspowner, 'MEMBER') AS restricted
    FROM pg_database d CROSS JOIN pg_namespace n
    WHERE d.datname = current_database() AND n.nspname = current_schema()
  `
  if (!role?.restricted) throw new Error('Ledger serving role must be a restricted non-owner login')
  const tables = await prisma.$queryRaw<{ name: string; rls: boolean; ownerMember: boolean }[]>`
    SELECT c.relname::text AS name, c.relrowsecurity AS rls,
           pg_has_role(c.relowner, 'MEMBER') AS "ownerMember"
    FROM pg_class c JOIN pg_namespace n ON n.oid = c.relnamespace
    WHERE n.nspname = current_schema() AND c.relkind = 'r'
      AND c.relname IN ('Tenant','Capsule','PremiumQuote','UsageEvent','TenantInvoice')
  `
  if (tables.length !== 5 || tables.some(t => !t.rls || t.ownerMember)) {
    throw new Error('Ledger serving role requires all tenant row policies and non-owned tables')
  }
}
