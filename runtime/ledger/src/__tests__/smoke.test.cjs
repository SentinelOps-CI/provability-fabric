// SPDX-License-Identifier: Apache-2.0
const assert = require('node:assert/strict');
const { describe, it } = require('node:test');
const { readFileSync } = require('node:fs');
const { join } = require('node:path');

describe('ledger smoke', () => {
  it('package identity is provability-fabric-ledger', () => {
    const pkg = JSON.parse(
      readFileSync(join(__dirname, '../../package.json'), 'utf8'),
    );
    assert.strictEqual(pkg.name, 'provability-fabric-ledger');
  });
});
