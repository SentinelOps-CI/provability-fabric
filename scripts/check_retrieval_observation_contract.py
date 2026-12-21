#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare the live verifier's projected predicate with Lean-generated rows."""
from __future__ import annotations

import itertools
import sys
from pathlib import Path

from retrieval_observation_contract import accepts_projection, document_mask


def main(path: Path) -> None:
    if not __debug__:
        raise RuntimeError("qualification requires Python assertions enabled")
    expected = set(itertools.product(range(5), (0, 200, 400, 403, 500), range(9), (0, 1)))
    seen = set()
    accepted = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("OBS,"):
            continue
        fields = tuple(map(int, line.split(",")[1:]))
        assert len(fields) == 5 and fields[4] in (0, 1), line
        case, status, mask, receipt, verdict = fields
        key = fields[:4]
        assert key in expected and key not in seen, line
        assert accepts_projection(case, status, mask, bool(receipt)) == bool(verdict), line
        seen.add(key)
        accepted += verdict
    assert seen == expected and accepted == 4
    assert document_mask(["a-public", "a-public-two"]) == 3
    assert document_mask(["b-public"]) == 4 and document_mask([]) == 0
    for ids in (["a-public", "a-public"], ["unknown"]):
        try:
            document_mask(ids)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid document list accepted")
    assert not accepts_projection(0, 200, 3, 1)
    assert not accepts_projection(-1, 200, 3, True)
    print(f"PASS {len(seen)} exact Lean/Python projection comparisons; {accepted} accepted rows")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
