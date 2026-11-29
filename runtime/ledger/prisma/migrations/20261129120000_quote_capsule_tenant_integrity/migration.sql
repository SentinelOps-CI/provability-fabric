-- SPDX-License-Identifier: Apache-2.0
-- Preserve ownership across the PremiumQuote -> Capsule relation.
-- Reject inconsistent historical rows; do not rewrite or delete evidence.
BEGIN;

CREATE UNIQUE INDEX "Capsule_hash_tenantId_key" ON "Capsule"("hash", "tenantId");

ALTER TABLE "PremiumQuote"
    ADD CONSTRAINT "PremiumQuote_capsuleHash_tenantId_fkey"
    FOREIGN KEY ("capsuleHash", "tenantId")
    REFERENCES "Capsule"("hash", "tenantId")
    ON DELETE RESTRICT ON UPDATE RESTRICT;

ALTER TABLE "PremiumQuote" DROP CONSTRAINT "PremiumQuote_capsuleHash_fkey";

COMMIT;
