# SPDX-License-Identifier: Apache-2.0
"""Bounded reference protocol; shared symmetric keys are not independent PKI."""
import hashlib
import hmac
import json
import re

MAX_MESSAGE = 8192
ID = re.compile(r"[A-Za-z0-9_-]{1,128}\Z")
FIELDS = {"tenant", "subject", "operation", "amount", "spam_ppm", "assumption"}


def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True,
                      allow_nan=False).encode("ascii")


def decode(raw):
    if len(raw) > MAX_MESSAGE:
        raise ValueError("oversized message")

    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("duplicate field")
            result[key] = value
        return result

    return json.loads(raw, object_pairs_hook=unique)


def valid_request(obj):
    return (isinstance(obj, dict) and set(obj) == FIELDS
            and all(isinstance(obj[k], str) and ID.fullmatch(obj[k])
                    for k in ("tenant", "subject", "operation", "assumption"))
            and type(obj["amount"]) is int and 1 <= obj["amount"] <= 10**12
            and type(obj["spam_ppm"]) is int and 0 <= obj["spam_ppm"] <= 1000000)


def digest(obj):
    return hashlib.sha256(canonical(obj)).hexdigest()


def seal(key, domain, payload):
    if not isinstance(key, bytes) or len(key) != 32:
        raise ValueError("32-byte provisioned key required")
    tag = hmac.digest(key, domain + b"\0" + canonical(payload), "sha256").hex()
    return {"payload": payload, "mac": tag}


def open_seal(key, domain, envelope):
    if not isinstance(envelope, dict) or set(envelope) != {"payload", "mac"}:
        raise ValueError("invalid envelope")
    expected = seal(key, domain, envelope["payload"])["mac"]
    actual = envelope["mac"]
    if not isinstance(actual, str) or not re.fullmatch("[0-9a-f]{64}", actual):
        raise ValueError("invalid authenticator")
    if not hmac.compare_digest(expected, actual):
        raise ValueError("invalid authenticator")
    return envelope["payload"]
