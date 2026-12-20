// SPDX-License-Identifier: Apache-2.0
// Disposable candidate: native TypeScript SDK test entrypoint.
import { createHash } from 'node:crypto';
import { spawn } from 'node:child_process';
import { mkdtempSync, readFileSync, readdirSync, rmSync } from 'node:fs';
import { createRequire } from 'node:module';
import { dirname, join, relative } from 'node:path';
import { fileURLToPath } from 'node:url';
import { setTimeout as delay } from 'node:timers/promises';

const root = dirname(dirname(fileURLToPath(import.meta.url)));
const require = createRequire(import.meta.url);
const args = process.argv.slice(2);
const supported = new Set(['--watch', '--runInBand']);
if (args.some(arg => !supported.has(arg)) || new Set(args).size !== args.length) {
  console.error('Usage: native-test.mjs [--watch] [--runInBand]');
  process.exit(2);
}
const watch = args.includes('--watch');
const serial = args.includes('--runInBand');
let stopping = false;
let active = null;
let escalation = null;

function signalChild(signal) {
  if (!active?.pid) return;
  try {
    if (process.platform === 'win32') active.kill(signal);
    else process.kill(-active.pid, signal);
  } catch (error) {
    if (error.code !== 'ESRCH') throw error;
  }
}

function stop(signal) {
  if (stopping) return;
  stopping = true;
  process.exitCode = signal === 'SIGINT' ? 130 : 143;
  if (active) {
    signalChild('SIGTERM');
    escalation = setTimeout(() => signalChild('SIGKILL'), 3000);
    escalation.unref();
  }
}
process.on('SIGINT', () => stop('SIGINT'));
process.on('SIGTERM', () => stop('SIGTERM'));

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

// Content-based polling covers creation, deletion and atomic editor saves on
// Node 18+ without relying on platform-specific recursive fs.watch support.
function snapshot() {
  const hash = createHash('sha256');
  const paths = [
    join(root, 'package.json'),
    join(root, 'tsconfig.json'),
    join(root, 'tsconfig.test-experiment.json'),
    ...files(join(root, 'src')),
  ];
  for (const path of paths) {
    hash.update(JSON.stringify([relative(root, path), createHash('sha256').update(readFileSync(path)).digest('hex')]));
  }
  return hash.digest('hex');
}

async function run(argv) {
  if (stopping) return 1;
  return new Promise((resolve, reject) => {
    const child = spawn(process.execPath, argv, {
      cwd: root, stdio: 'inherit', detached: process.platform !== 'win32',
    });
    active = child;
    child.once('error', reject);
    child.once('close', (code, signal) => {
      if (active === child) active = null;
      if (escalation) { clearTimeout(escalation); escalation = null; }
      if (signal && !stopping) console.error('[sdk-test] child terminated:', signal);
      resolve(code ?? 1);
    });
  });
}

async function cycle(input) {
  const output = mkdtempSync(join(root, '.test-dist-'));
  try {
    const compile = await run([require.resolve('typescript/bin/tsc'),
      '-p', 'tsconfig.test-experiment.json', '--outDir', output, '--noEmitOnError']);
    if (stopping) return 1;
    if (compile !== 0) {
      console.error('[sdk-test] compile failed');
      return compile;
    }
    if (watch && snapshot() !== input) {
      console.log('[sdk-test] inputs changed during compilation; retrying');
      return 1;
    }
    const tests = files(join(output, '__tests__')).filter(path => path.endsWith('.test.js'));
    if (tests.length === 0) throw new Error('No compiled SDK tests discovered');
    const code = await run(['--test', ...(serial ? ['--test-concurrency=1'] : []), ...tests]);
    if (!stopping) console.log(code === 0 ? '[sdk-test] tests passed' : '[sdk-test] tests failed');
    return code;
  } finally {
    rmSync(output, { recursive: true, force: true });
  }
}

async function main() {
  if (!watch) {
    const code = await cycle(null);
    if (!stopping) process.exitCode = code;
    return;
  }
  let previous = null;
  while (!stopping) {
    try {
      const current = snapshot();
      if (current !== previous) {
        previous = current;
        await cycle(current);
      }
    } catch (error) {
      // A file may disappear between enumeration and reading during an edit.
      // Retry on the next poll; all other failures are fatal.
      if (error.code !== 'ENOENT') throw error;
      previous = null;
    }
    if (!stopping) await delay(300);
  }
}
main().catch(error => {
  console.error(error);
  if (!stopping) process.exitCode = 1;
});
