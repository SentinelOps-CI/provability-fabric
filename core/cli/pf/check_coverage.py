# SPDX-License-Identifier: Apache-2.0
"""Combine Go set profiles by source block and gate the exact statement ratio."""

import os
from pathlib import Path
import re
import sys


def coverage(paths: list[Path]) -> tuple[int, int]:
    """Count overlapping package and subprocess blocks once, including misses."""
    blocks = {}
    for path in paths:
        lines = path.read_text(encoding="utf-8").splitlines()
        if len(lines) < 2 or lines[0] != "mode: set":
            raise ValueError(f"{path}: missing or invalid set profile")
        for line in lines[1:]:
            match = re.fullmatch(r"(.+:[0-9]+\.[0-9]+,[0-9]+\.[0-9]+) ([0-9]+) ([01])", line)
            if not match:
                raise ValueError(f"{path}: invalid coverage record {line!r}")
            block, size, hit = match.groups()
            previous, covered = blocks.get(block, (int(size), False))
            if previous != int(size):
                raise ValueError(f"inconsistent statement count for {block}")
            blocks[block] = (previous, covered or hit == "1")
    total = sum(size for size, _ in blocks.values())
    if not total:
        raise ValueError("no statements measured")
    return sum(size for size, hit in blocks.values() if hit), total


def check(paths: list[Path], enforce: str) -> int:
    if enforce not in {"true", "false"}:
        raise ValueError("ENFORCE_COVERAGE must be true or false")
    hits, total = coverage(paths)
    print(f"Go CLI coverage: {hits}/{total} statements ({100 * hits / total:.4f}%)")
    if hits * 10 < 9 * total:
        print(f"Below 90% threshold (enforcement: {enforce})")
        return int(enforce == "true")
    return 0


if __name__ == "__main__":
    sys.exit(check([Path(arg) for arg in sys.argv[1:]], os.environ["ENFORCE_COVERAGE"]))
