-- SPDX-License-Identifier: Apache-2.0
-- Dedicated signed receipt ingestion, separate from the inactive legacy table.
BEGIN;
CREATE TABLE "RetrievalReceipt" (
    "tenantId" TEXT NOT NULL,
    "receiptId" TEXT NOT NULL,
    "payload" TEXT NOT NULL,
    "signature" TEXT NOT NULL,
    "signerFingerprint" TEXT NOT NULL,
    "createdAt" TIMESTAMP(3) NOT NULL DEFAULT CURRENT_TIMESTAMP,
    CONSTRAINT "RetrievalReceipt_pkey" PRIMARY KEY ("tenantId", "receiptId"),
    CONSTRAINT "RetrievalReceipt_tenantId_fkey" FOREIGN KEY ("tenantId")
      REFERENCES "Tenant"("id") ON DELETE RESTRICT ON UPDATE RESTRICT
);
ALTER TABLE "RetrievalReceipt" ENABLE ROW LEVEL SECURITY;
CREATE POLICY "receipt_select" ON "RetrievalReceipt" FOR SELECT
  USING ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''));
CREATE POLICY "receipt_insert" ON "RetrievalReceipt" FOR INSERT
  WITH CHECK ("tenantId" = NULLIF(current_setting('app.tenant_id', true), ''));
COMMIT;
