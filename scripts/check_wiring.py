#!/usr/bin/env python3
"""Assert local compose wiring matches code/docs port defaults (Wave E2).

Checks docker-compose.yml published ports and env against the canonical local
contract in docs/dev/local-workflows.md:

  sidecar / kernel :8006
  ledger           :4000

Exit 0 on success; print findings and exit 1 on mismatch.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
COMPOSE = ROOT / "docker-compose.yml"

# (label, path relative to ROOT, regex that must match)
CODE_DEFAULTS: list[tuple[str, str, str]] = [
    (
        "ledger MCP sidecar default",
        "runtime/ledger/src/mcp/mcp-proxy.ts",
        r"DEFAULT_SIDECAR_URL\s*=\s*'http://localhost:8006'",
    ),
    (
        "ledger production SIDECAR_URL fallback",
        "runtime/ledger/src/profiles/production.ts",
        r"SIDECAR_URL\s*\|\|\s*'http://localhost:8006'",
    ),
    (
        "broker requires socket endpoint",
        "runtime/tool-broker/src/approval_transport.rs",
        r'var_os\("PF_KERNEL_APPROVAL_SOCKET"\)\.context\(',
    ),
    (
        "broker requires issuer UID",
        "runtime/tool-broker/src/approval_transport.rs",
        r'var\("PF_KERNEL_APPROVAL_UID"\)\.context\(',
    ),
]

# (label, regex against compose file)
COMPOSE_EXPECTATIONS: list[tuple[str, str]] = [
    ("sidecar host port 8006", r'"8006:8006"'),
    ("ledger host port 4000", r'"4000:4000"'),
    ("ledger PROFILE=dev", r"PROFILE=dev"),
    ("ledger SIDECAR_URL → sidecar:8006", r"SIDECAR_URL=http://runtime-sidecar:8006"),
]


def broker_wiring_errors(compose_text: str, main_source: str, dockerfile: str) -> list[str]:
    """Contain the unsupported broker deployment and reject legacy wiring.

    This static guard complements native protocol tests. It is not a
    demonstration of an installed issuer or production workload mediation.
    """
    errors: list[str] = []
    if re.search(r"(?m)^  (?:tool-broker|['\"]tool-broker['\"]):", compose_text):
        errors.append("compose: unprovisioned tool-broker must not be a service")
    if re.search(r"\bKERNEL_URL\b", compose_text):
        errors.append("compose: obsolete broker HTTP authority configuration")
    if re.search(r"\bKERNEL_URL\b", dockerfile):
        errors.append("broker image: obsolete HTTP authority default")
    if re.search(r'\bKERNEL_URL\b|\.post\s*\(', main_source):
        errors.append("broker: obsolete HTTP submission path")
    for name in ("PF_BROKER_PLAN_FILE", "PF_BROKER_RESERVATION_DIR", "PF_BROKER_RESERVATION_ID"):
        if not re.search(r'var(?:_os)?\("' + name + r'"\)\.context\(', main_source):
            errors.append(f"broker: missing required configuration {name}")
    return errors


def liveness_wiring_errors(compose_text: str, watcher_source: str) -> list[str]:
    """Reject obsolete usage-publisher wiring; this is a static regression guard."""
    errors: list[str] = []
    block = re.search(
        r"(?ms)^  runtime-sidecar:\n(.*?)(?=^  [a-z0-9-]+:|\Z)",
        compose_text,
    )
    if not block:
        errors.append("compose: missing runtime-sidecar service")
    elif re.search(r"\bLEDGER_URL\b", block.group(1)):
        errors.append("compose: retired sidecar LEDGER_URL wiring")
    for name in ("LEDGER_URL", "UsageEvent", "cpu_usage_ms", "network_bytes"):
        if re.search(r"\b" + re.escape(name) + r"\b", watcher_source):
            errors.append(f"watcher: retired usage-publisher symbol {name}")
    return errors


def main() -> int:
    errors: list[str] = []

    if not COMPOSE.is_file():
        print(f"FAIL: missing {COMPOSE}", file=sys.stderr)
        return 1

    compose_text = COMPOSE.read_text(encoding="utf-8")
    for label, pattern in COMPOSE_EXPECTATIONS:
        if not re.search(pattern, compose_text):
            errors.append(f"compose: missing {label} (/{pattern}/)")

    # Dead redis deps on ledger/sidecar (should not reappear until a consumer exists)
    for svc in ("runtime-sidecar", "ledger"):
        m = re.search(
            rf"(?ms)^  {re.escape(svc)}:\n(.*?)(?=^  [a-z0-9-]+:|\Z)",
            compose_text,
        )
        if not m:
            errors.append(f"compose: could not locate service block for {svc}")
            continue
        block = m.group(1)
        if "REDIS_URL" in block:
            errors.append(f"compose: {svc} still sets REDIS_URL (unused)")
        if re.search(r"depends_on:[\s\S]*?\bredis:", block):
            errors.append(f"compose: {svc} still depends_on redis")

    for label, rel, pattern in CODE_DEFAULTS:
        path = ROOT / rel
        if not path.is_file():
            errors.append(f"missing file for {label}: {rel}")
            continue
        text = path.read_text(encoding="utf-8")
        if not re.search(pattern, text, re.DOTALL):
            errors.append(f"code: {label} not found in {rel} (/{pattern}/)")

    broker_main = ROOT / "runtime" / "tool-broker" / "src" / "main.rs"
    broker_image = ROOT / "runtime" / "tool-broker" / "Dockerfile"
    if not broker_main.is_file() or not broker_image.is_file():
        errors.append("missing broker executable source or image definition")
    else:
        errors.extend(broker_wiring_errors(
            compose_text, broker_main.read_text(encoding="utf-8"),
            broker_image.read_text(encoding="utf-8"),
        ))

    watcher = ROOT / "runtime/sidecar-watcher/src/main.rs"
    if not watcher.is_file():
        errors.append("missing sidecar watcher source")
    else:
        errors.extend(liveness_wiring_errors(compose_text, watcher.read_text(encoding="utf-8")))

    schema = ROOT / "schemas" / "pf-env.schema.json"
    if not schema.is_file():
        errors.append("missing schemas/pf-env.schema.json")

    if errors:
        print("check_wiring: FAILED", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    print("check_wiring: OK (compose <-> code defaults for :8006 / :4000)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
