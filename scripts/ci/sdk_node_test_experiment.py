# SPDX-License-Identifier: Apache-2.0
"""Prepare a disposable SDK node:test candidate; never modify tracked inputs."""
import json
import re
import sys
from pathlib import Path


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"expected exactly one occurrence: {old!r}")
    return text.replace(old, new, 1)


def migrate(path, expected_cases, expected_assertions):
    before = path.read_text(encoding="utf-8")
    cases = re.findall(r"\bit\('([^']+)'", before)
    if len(cases) != expected_cases or len(re.findall(r"\bexpect\(", before)) != expected_assertions:
        raise ValueError(f"unexpected original test inventory: {path}")
    after = before
    if path.name == "client.test.ts":
        after = replace_once(after, """await expect(client.getStatus()).rejects.toMatchObject({
          code: 'NOT_CONNECTED',
        });""", """await assert.rejects(client.getStatus(), {
          code: 'NOT_CONNECTED',
        });""")
        after = replace_once(after, "await expect(client.connect()).rejects.toBeInstanceOf(ProvabilityFabricError);",
                             "await assert.rejects(client.connect(), ProvabilityFabricError);")
        after = replace_once(after, """await expect(client.request('POST', '/usage', { n: 1 })).rejects.toMatchObject({
          statusCode: 503,
        });""", """await assert.rejects(client.request('POST', '/usage', { n: 1 }), {
          statusCode: 503,
        });""")
        after = replace_once(after, """await expect(
      retry('POST', async () => {
        posts += 1;
        throw new ProvabilityFabricError('fail', 'HTTP_ERROR', 503);
      })
    ).rejects.toMatchObject({ statusCode: 503 });""", """await assert.rejects(
      retry('POST', async () => {
        posts += 1;
        throw new ProvabilityFabricError('fail', 'HTTP_ERROR', 503);
      }),
      { statusCode: 503 }
    );""")
        after = replace_once(after, "await expect(a('GET', async () => 1)).resolves.toBe(1);",
                             "assert.strictEqual(await a('GET', async () => 1), 1);")
        after = replace_once(after, "await expect(b('HEAD', async () => 2)).resolves.toBe(2);",
                             "assert.strictEqual(await b('HEAD', async () => 2), 2);")
        after = replace_once(after, "expect(status.service).toContain('Ledger');",
                             "assert.ok(typeof status.service === 'string' && status.service.includes('Ledger'));")
        after = replace_once(after, "expect(client).toBeInstanceOf(ProvabilityFabricClient);",
                             "assert.ok(client instanceof ProvabilityFabricClient);")
    if path.name == "verifyTrace.test.ts":
        after = replace_once(after, "expect(result.reason).toMatch(/trust root/i);",
                             "assert.match(result.reason ?? '', /trust root/i);")
    after = re.sub(r"expect\((.+)\)\.toBe\((.+)\);", r"assert.strictEqual(\1, \2);", after)
    if "expect(" in after or len(re.findall(r"\bassert\.(?:strictEqual|ok|rejects|match)\(", after)) != expected_assertions:
        raise ValueError(f"unconverted or lost assertions: {path}")
    if re.findall(r"\bit\('([^']+)'", after) != cases:
        raise ValueError(f"changed test names: {path}")
    imports = "import assert from 'node:assert/strict';\nimport { describe, it"
    if path.name == "verifyTrace.test.ts":
        imports += ", afterEach"
    imports += " } from 'node:test';\n"
    after = replace_once(after, "// SPDX-License-Identifier: Apache-2.0\n",
                         "// SPDX-License-Identifier: Apache-2.0\n" + imports)
    path.write_text(after, encoding="utf-8")
    return {"file": path.name, "cases": cases, "assertions": expected_assertions}


def main():
    root = Path(sys.argv[1]).resolve()
    if (root / ".git").exists() or root.name != "typescript":
        raise ValueError("expected a disposable SDK archive")
    manifest = root / "package.json"
    pkg = json.loads(manifest.read_text(encoding="utf-8"))
    if pkg["name"] != "@provability-fabric/core-sdk-typescript":
        raise ValueError("unexpected package")
    tests = root / "src" / "__tests__"
    inventory = {"client.test.ts": (7, 21), "smoke.test.ts": (1, 1), "verifyTrace.test.ts": (6, 9)}
    if {p.name for p in tests.glob("*.test.ts")} != set(inventory):
        raise ValueError("unexpected SDK test files")
    report = [migrate(tests / name, *counts) for name, counts in inventory.items()]
    for dep in ("jest", "ts-jest", "@types/jest"):
        del pkg["devDependencies"][dep]
    pkg["scripts"]["test"] = "tsc -p tsconfig.test-experiment.json && node --test .test-dist/__tests__/*.test.js"
    # Watch-mode and callers using Jest-specific flags are outside this experiment.
    del pkg["scripts"]["test:watch"]
    manifest.write_text(json.dumps(pkg, indent=2) + "\n", encoding="utf-8")
    (root / "jest.config.js").unlink()
    config = {
        "extends": "./tsconfig.json",
        "compilerOptions": {"outDir": "./.test-dist", "declaration": False,
                            "declarationMap": False, "noEmitOnError": True},
        "include": ["src/**/*"],
        "exclude": ["node_modules", "dist", ".test-dist"],
    }
    (root / "tsconfig.test-experiment.json").write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
