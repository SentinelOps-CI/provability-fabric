// SPDX-License-Identifier: Apache-2.0
import assert from 'node:assert/strict';
import { describe, it } from 'node:test';
import { readFileSync } from 'fs';
import { join } from 'path';

describe('core-sdk-typescript smoke', () => {
  it('package identity is @provability-fabric/core-sdk-typescript', () => {
    const pkg = JSON.parse(
      readFileSync(join(__dirname, '../../package.json'), 'utf8'),
    ) as { name: string };
    assert.strictEqual(pkg.name, '@provability-fabric/core-sdk-typescript');
  });
});
