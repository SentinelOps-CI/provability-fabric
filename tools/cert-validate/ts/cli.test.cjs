// SPDX-License-Identifier: Apache-2.0
const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const { mkdtempSync, rmSync, writeFileSync } = require('node:fs');
const { tmpdir } = require('node:os');
const { join } = require('node:path');
const { test } = require('node:test');

test('only positional files are checked against the supplied schema', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'cert-validate-'));
  t.after(() => rmSync(cwd, { force: true, recursive: true }));
  writeFileSync(join(cwd, 'schema.json'), '{"type":"object","required":["id"]}');
  writeFileSync(join(cwd, 'valid.json'), '{"id":1}');
  writeFileSync(join(cwd, 'invalid.json'), '{}');
  const run = (...args) => spawnSync(process.execPath, [join(__dirname, 'dist/cli.js'), ...args],
    { cwd, encoding: 'utf8' });
  const result = run('--schema', 'schema.json', 'valid.json');
  assert.equal(result.status, 0, result.stderr);
  assert.deepEqual(JSON.parse(result.stdout), { ok: true, total: 1, invalid: 0 });
  const invalid = run('valid.json', '--schema', 'schema.json', 'invalid.json');
  assert.equal(invalid.status, 1);
  assert.match(invalid.stderr, /Invalid: invalid.json/);
  assert.doesNotMatch(invalid.stderr, /Invalid: schema.json/);
  for (const args of [['--schema'], ['--schema', 'schema.json'], ['--unknown', 'valid.json'],
    ['--schema', 'schema.json', 'missing.json']]) {
    assert.equal(run(...args).status, 2);
  }
});
