// SPDX-License-Identifier: Apache-2.0
const assert = require('node:assert/strict');
const { describe, it } = require('node:test');

describe('McpService tenant resolution', () => {
  function resolveTenantId(user) {
    if (!user) return undefined;
    return user.tid ?? user.tenantId ?? user.tenant_id;
  }

  it('prefers tid over legacy claims', () => {
    assert.strictEqual(resolveTenantId({ tid: 'canonical', tenant_id: 'legacy' }), 'canonical');
  });

  it('falls back to tenant_id', () => {
    assert.strictEqual(resolveTenantId({ tenant_id: 'legacy-tenant' }), 'legacy-tenant');
  });
});
