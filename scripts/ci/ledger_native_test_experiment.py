#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Prepare a source-bound, disposable native ledger test experiment."""
import hashlib
import json
from pathlib import Path
import re
import sys

INVENTORY = {
    "src/__tests__/smoke.test.cjs": ("0fb30690ece1263cefcb40823d57602e2f34eca1", 1, 1),
    "src/__tests__/wave4.test.cjs": ("e1748400227321431e0baf12f1c7b4489692294d", 9, 12),
    "src/__tests__/mcp-websocket.test.cjs": ("5822053925d8e0b3660d8c45e25cb57416d1f7a1", 2, 2),
    "src/mcp/mcp-service.test.cjs": ("dc05cbf5b6dd61fc99a82b68bd0b7198663192db", 2, 2),
    "src/mcp/mcp-rate-limit.test.ts": ("fb9512e21c5bff1bbfd16111f2e3cd8c1135c874", 7, 36),
}


def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected exactly one occurrence of {old!r}")
    return text.replace(old, new, 1)


def names(text):
    return re.findall(r"\bit\('([^']+)'", text)


def migrate(path, before):
    after = before
    if path.suffix == ".cjs":
        after = replace_once(after, "// SPDX-License-Identifier: Apache-2.0\n",
            "// SPDX-License-Identifier: Apache-2.0\n"
            "const assert = require('node:assert/strict');\n"
            "const { describe, it } = require('node:test');\n")
    else:
        after = replace_once(after, "import winston from 'winston';",
            "import assert from 'node:assert/strict';\n"
            "import { beforeEach, describe, it } from 'node:test';\n"
            "import winston from 'winston';")
        for name in ("sliding-window-rate-limiter", "jcs-validator"):
            after = replace_once(after, f"from './{name}';", f"from './{name}.js';")
        after = replace_once(after, """  beforeEach(() => {
    jest.useFakeTimers();
    jest.setSystemTime(new Date('2026-07-22T12:00:00.000Z'));
  });

  afterEach(() => {
    jest.useRealTimers();
  });""", """  let now: number;
  beforeEach(() => {
    now = Date.parse('2026-07-22T12:00:00.000Z');
  });""")
        if after.count("new SlidingWindowRateLimiter(() => Date.now())") != 4:
            raise ValueError("Unexpected injected clock inventory")
        after = after.replace("new SlidingWindowRateLimiter(() => Date.now())",
                              "new SlidingWindowRateLimiter(() => now)")
        after, n = re.subn(r"jest\.advanceTimersByTime\(([\d_]+)\);", r"now += \1;", after)
        if n != 3:
            raise ValueError("Unexpected time advancement inventory")
    if path.name == "wave4.test.cjs":
        after = replace_once(after, """      expect(
        buildUpdateCapsuleWhere('hash-1', { tid: 'tenant-a', sub: 'u1', email: 'a@t.com' })
      ).toEqual({ hash: 'hash-1', tenantId: 'tenant-a' });""",
            """      assert.deepStrictEqual(
        buildUpdateCapsuleWhere('hash-1', { tid: 'tenant-a', sub: 'u1', email: 'a@t.com' }),
        { hash: 'hash-1', tenantId: 'tenant-a' }
      );""")
    if path.name == "mcp-websocket.test.cjs":
        # Preserve the real network upgrade and ready-message assertion.
        # Use native async test cleanup, including when the assertion fails.
        after = replace_once(after, "const http = require('http');",
                             "const http = require('http');\nconst { once } = require('node:events');")
        start = after.index("  it('accepts a WebSocket upgrade")
        end = after.index("\n  });", start) + len("\n  });")
        if after[start:end].count("expect(") != 1 or "server.close(() => done())" not in after[start:end]:
            raise ValueError("Unexpected WebSocket original")
        after = after[:start] + """  it('accepts a WebSocket upgrade on /mcp/ws', { timeout: 5000 }, async (t) => {
    const { WebSocketServer, WebSocket } = require('ws');
    const server = http.createServer();
    const wss = new WebSocketServer({ server, path: '/mcp/ws' });
    let client;
    t.after(async () => {
      if (client && client.readyState !== WebSocket.CLOSED) client.terminate();
      for (const peer of wss.clients) peer.terminate();
      await new Promise((resolve, reject) => wss.close(err => err ? reject(err) : resolve()));
      if (server.listening) {
        await new Promise((resolve, reject) => server.close(err => err ? reject(err) : resolve()));
      }
    });
    wss.on('connection', (ws) => {
      ws.send(JSON.stringify({ type: 'ready' }));
      ws.close();
    });
    server.listen(0, '127.0.0.1');
    await once(server, 'listening');
    const addr = server.address();
    if (!addr || typeof addr === 'string') throw new Error('no listen port');
    client = new WebSocket('ws://127.0.0.1:' + addr.port + '/mcp/ws');
    const [data] = await once(client, 'message');
    const msg = JSON.parse(data.toString());
    assert.strictEqual(msg.type, 'ready');
  });""" + after[end:]
    transforms = (
        (r"expect\((.+)\)\.toBe\((.+)\);", r"assert.strictEqual(\1, \2);"),
        (r"expect\((.+)\)\.toEqual\((.+)\);", r"assert.deepStrictEqual(\1, \2);"),
        (r"expect\((.+)\)\.toBeDefined\(\);", r"assert.notStrictEqual(\1, undefined);"),
        (r"expect\((.+)\)\.toBeUndefined\(\);", r"assert.strictEqual(\1, undefined);"),
        (r"expect\((.+)\)\.not\.toBeNull\(\);", r"assert.notStrictEqual(\1, null);"),
        # Jest toBeCloseTo(expected), default precision=2, strict half-unit threshold.
        (r"expect\((.+)\)\.toBeCloseTo\((.+)\);", r"assert.ok(Math.abs((\1) - (\2)) < 0.005);"),
    )
    for pattern, replacement in transforms:
        after = re.sub(pattern, replacement, after)
    if re.search(r"\b(?:expect|jest)\s*[.(]", after):
        raise ValueError(f"Unconverted Jest dependency: {path}")
    return after


def main():
    root = Path(sys.argv[1]).resolve()
    if root.name != "ledger" or (root / ".git").exists() or (root / "node_modules").exists():
        raise ValueError("Expected a disposable, uninstalled ledger archive")
    actual = {p.relative_to(root).as_posix() for p in (root / "src").rglob("*")
              if p.is_file() and p.name.endswith((".test.cjs", ".test.ts"))}
    if actual != set(INVENTORY):
        raise ValueError(f"Unexpected test inventory: {actual}")
    prepared = {}
    report = []
    for relative, (sha, case_count, assertion_count) in INVENTORY.items():
        path = root / relative
        data = path.read_bytes()
        before = data.decode("utf-8")
        if blob(data) != sha or len(names(before)) != case_count or len(re.findall(r"\bexpect\(", before)) != assertion_count:
            raise ValueError(f"Unexpected baseline identity: {relative}")
        after = migrate(path, before)
        if names(after) != names(before) or len(re.findall(r"\bassert\.(?:strictEqual|notStrictEqual|deepStrictEqual|ok)\(", after)) != assertion_count:
            raise ValueError(f"Lost case or assertion in {relative}")
        prepared[path] = after
        report.append({"path": relative, "cases": names(before), "assertions": assertion_count,
                       "before_blob": sha, "after_blob": blob(after.encode("utf-8"))})
    if sum(len(r["cases"]) for r in report) != 21 or sum(r["assertions"] for r in report) != 53:
        raise ValueError("Unexpected aggregate inventory")
    manifest = root / "package.json"
    original = manifest.read_bytes()
    if blob(original) != "0405da417dd5cab09dc2b8f194edd5670e7de579":
        raise ValueError("Unexpected ledger manifest")
    pkg = json.loads(original)
    for dep in ("jest", "ts-jest", "@types/jest"):
        del pkg["devDependencies"][dep]
    pkg["scripts"]["test"] = "node scripts/native-test.mjs"
    config = {
        "compilerOptions": {
            "target": "ES2020", "module": "NodeNext", "moduleResolution": "NodeNext",
            "rootDir": "./src", "outDir": "./.test-dist", "strict": True,
            "esModuleInterop": True, "skipLibCheck": True,
            "forceConsistentCasingInFileNames": True, "noEmitOnError": True,
            "types": ["node"],
        },
        "include": ["src/mcp/mcp-rate-limit.test.ts"],
    }
    for path, content in prepared.items():
        path.write_text(content, encoding="utf-8")
    manifest.write_text(json.dumps(pkg, indent=2) + "\n", encoding="utf-8")
    (root / "jest.config.cjs").unlink()
    (root / "tsconfig.native-test.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
