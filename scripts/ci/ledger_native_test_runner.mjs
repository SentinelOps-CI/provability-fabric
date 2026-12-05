// SPDX-License-Identifier: Apache-2.0
// Isolated ledger test runner candidate; no runtime dependencies added.
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readdirSync, rmSync } from 'node:fs';
import { createRequire } from 'node:module';
import { dirname, join, relative } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const require = createRequire(import.meta.url);
const args = process.argv.slice(2);
if (args.length > 1 || args.some(arg => arg !== '--runInBand')) {
  console.error('Usage: native-test.mjs [--runInBand]');
  process.exit(2);
}
function files(dir) {
  return readdirSync(dir, { withFileTypes: true })
    .sort((a, b) => a.name.localeCompare(b.name))
    .flatMap(entry => {
      const path = join(dir, entry.name);
      if (entry.isDirectory()) return files(path);
      if (entry.isFile()) return [path];
      if (entry.isSymbolicLink()) throw new Error('Unexpected symlink: ' + path);
      return [];
    });
}
function run(argv) {
  const result = spawnSync(process.execPath, argv, { cwd: root, stdio: 'inherit' });
  if (result.error) throw result.error;
  if (result.signal) console.error('Child terminated:', result.signal);
  return result.status ?? 1;
}
function main() {
  const output = mkdtempSync(join(root, '.test-dist-'));
  try {
    const compile = run([require.resolve('typescript/bin/tsc'), '-p',
      'tsconfig.native-test.json', '--outDir', output, '--noEmitOnError']);
    if (compile !== 0) return compile;
    const source = join(root, 'src');
    const tests = files(source).filter(path => /\.test\.(?:cjs|ts)$/.test(path))
      .map(path => path.endsWith('.ts')
        ? join(output, relative(source, path).replace(/\.ts$/, '.js'))
        : path);
    if (tests.length === 0) throw new Error('No ledger tests discovered');
    return run(['--test', ...(args.length ? ['--test-concurrency=1'] : []), ...tests]);
  } finally {
    rmSync(output, { recursive: true, force: true });
  }
}
try {
  process.exitCode = main();
} catch (error) {
  console.error(error);
  process.exitCode = 1;
}
