# SPDX-License-Identifier: Apache-2.0
"""Finite projection of the disposable retrieval observation contract.

The caller independently validates identity, request shape, label containment,
result commitments, signatures, and exact receipt fields. This projection
only describes status, returned document identities and verified-receipt flag.
"""
from __future__ import annotations

_BITS = {"a-public": 1, "a-public-two": 2, "b-public": 4}
_EXPECTED = ((200, 3, True), (200, 4, True), (403, 0, False), (200, 3, True))


def document_mask(ids: list[str]) -> int:
    """Reject unknown or duplicate identities before representing a set."""
    mask = 0
    for identity in ids:
        bit = _BITS.get(identity)
        if bit is None or mask & bit:
            raise ValueError("unknown or duplicate document identity")
        mask |= bit
    return mask


def accepts_projection(case: int, status: int, mask: int, receipt_verified: bool) -> bool:
    """Exact finite fixture verdict; never infer receipt verification from HTTP."""
    if (type(case) is not int or type(status) is not int or type(mask) is not int
            or type(receipt_verified) is not bool or not 0 <= case < len(_EXPECTED)):
        return False
    return (status, mask, receipt_verified) == _EXPECTED[case]
