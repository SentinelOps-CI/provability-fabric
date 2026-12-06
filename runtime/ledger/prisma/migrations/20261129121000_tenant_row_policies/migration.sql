-- SPDX-License-Identifier: Apache-2.0
-- Policies for the five tenant-owned tables installed by active migrations.
-- The migration owner retains administrative access; the serving role must
-- be independently provisioned as a non-owner, NOBYPASSRLS, NOSUPERUSER role.
-- GUCs carry identity from trusted application code, not from arbitrary SQL
-- callers. Set them transaction-locally on the same connection as the query.
BEGIN;

ALTER TABLE "Tenant" ENABLE ROW LEVEL SECURITY;
CREATE POLICY "tenant_identity_read" ON "Tenant" FOR SELECT USING (
    CASE WHEN NULLIF(current_setting('app.tenant_id', true), '') IS NOT NULL
         THEN "id" = NULLIF(current_setting('app.tenant_id', true), '')
         ELSE "auth0Id" = NULLIF(current_setting('app.external_tenant_id', true), '')
    END
);

ALTER TABLE "Capsule" ENABLE ROW LEVEL SECURITY;
CREATE POLICY "tenant_owned_rows" ON "Capsule" FOR ALL
    USING ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''))
    WITH CHECK ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''));

ALTER TABLE "PremiumQuote" ENABLE ROW LEVEL SECURITY;
CREATE POLICY "tenant_owned_rows" ON "PremiumQuote" FOR ALL
    USING ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''))
    WITH CHECK ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''));

ALTER TABLE "UsageEvent" ENABLE ROW LEVEL SECURITY;
CREATE POLICY "tenant_owned_rows" ON "UsageEvent" FOR ALL
    USING ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''))
    WITH CHECK ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''));

ALTER TABLE "TenantInvoice" ENABLE ROW LEVEL SECURITY;
CREATE POLICY "tenant_owned_rows" ON "TenantInvoice" FOR ALL
    USING ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''))
    WITH CHECK ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''));

COMMIT;
