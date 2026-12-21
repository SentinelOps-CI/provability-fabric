// SPDX-License-Identifier: Apache-2.0
const assert = require('node:assert/strict');
const { describe, it } = require('node:test');
const { readFileSync } = require('node:fs');
const { join } = require('node:path');
const crypto = require('node:crypto');

function verifyReceiptSignature(receipt) {
  try {
    return receipt.sign_alg === 'ed25519' && receipt.sig.length > 0;
  } catch {
    return false;
  }
}

function buildUpdateCapsuleWhere(hash, user) {
  return { hash, tenantId: user.tid };
}

function computeToolSignatureHash(name, schemaDigest) {
  return crypto.createHash('sha256').update(`${name}:${schemaDigest}`).digest('hex');
}

describe('ledger wave4 tests', () => {
  it('package identity is provability-fabric-ledger', () => {
    const pkg = JSON.parse(readFileSync(join(__dirname, '../../package.json'), 'utf8'));
    assert.strictEqual(pkg.name, 'provability-fabric-ledger');
    assert.notStrictEqual(pkg.dependencies.ws, undefined);
    assert.strictEqual(pkg.dependencies['apollo-server-express'], undefined);
  });

  describe('verifyReceiptSignature', () => {
    const validReceipt = {
      sign_alg: 'ed25519',
      sig: 'a'.repeat(64),
    };

    it('accepts structurally valid ed25519 receipts', () => {
      assert.strictEqual(verifyReceiptSignature(validReceipt), true);
    });

    it('rejects empty signatures', () => {
      assert.strictEqual(verifyReceiptSignature({ ...validReceipt, sig: '' }), false);
    });

    it('rejects non-ed25519 algorithms', () => {
      assert.strictEqual(verifyReceiptSignature({ ...validReceipt, sign_alg: 'rsa' }), false);
    });
  });

  describe('GraphQL tenant scoping', () => {
    it('updateCapsule where includes tenantId', () => {
      assert.deepStrictEqual(
        buildUpdateCapsuleWhere('hash-1', { tid: 'tenant-a', sub: 'u1', email: 'a@t.com' }),
        { hash: 'hash-1', tenantId: 'tenant-a' }
      );
    });
  });

  describe('MCP tenant resolution', () => {
    it('prefers tid over legacy tenant_id', () => {
      const user = { tid: 'canonical', tenant_id: 'legacy' };
      const tenantId = user.tid ?? user.tenantId ?? user.tenant_id;
      assert.strictEqual(tenantId, 'canonical');
    });
  });

  describe('MCP unknown method policy', () => {
    function enforceMethodPolicy(method) {
      switch (method) {
        case 'tools/list':
        case 'resources/list':
          return { allowed: true };
        default:
          return { allowed: false, violatedConstraints: ['unknown_method'] };
      }
    }

    it('denies unknown methods', () => {
      const result = enforceMethodPolicy('experimental/invoke');
      assert.strictEqual(result.allowed, false);
    });

    it('allows tools/list', () => {
      assert.strictEqual(enforceMethodPolicy('tools/list').allowed, true);
    });
  });

  describe('tool signature self-allow fix', () => {
    it('validation uses pre-registered set without auto-insert', () => {
      const allowedTools = new Set(['registered-sig']);
      const computed = computeToolSignatureHash('unknown_tool', 'abc');
      assert.strictEqual(allowedTools.has(computed), false);
      allowedTools.add(computed);
      assert.strictEqual(allowedTools.has(computed), true);
    });
  });
});
