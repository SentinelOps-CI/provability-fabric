# SPDX-License-Identifier: Apache-2.0
"""Exact signed observations for a separately provisioned live admission monitor."""
import re
import secrets
import time

from .effect_protocol import ID, digest
from .signed_protocol import SNAPSHOT_OBSERVATION, verify

HEX = re.compile(r"[0-9a-f]{64}\Z")
FIELDS = {"authority", "grant_digest", "role", "nonce", "config_digest",
          "state_digest", "epoch", "source_time", "issued_at", "admitted_count", "limit"}


def monitor_binding(authority):
    if "monitor_public" not in authority:
        return {}
    return {"monitor_public": bytes.fromhex(authority["monitor_public"]),
            "monitor_config_digest": authority["monitor_config_digest"]}


def validate_config(config):
    if (type(config) is not dict or set(config) != {"epoch", "max_age_seconds", "window_seconds", "limit"}
            or type(config["epoch"]) is not str or not ID.fullmatch(config["epoch"])
            or type(config["max_age_seconds"]) is not int or not 1 <= config["max_age_seconds"] <= 60
            or type(config["window_seconds"]) is not int or not 1 <= config["window_seconds"] <= 3600
            or type(config["limit"]) is not int or not 1 <= config["limit"] <= 128):
        raise ValueError("invalid monitor configuration")
    return config


def verify_observation(authority, grant, role, observation, *, nonce=None, now=None):
    payload = verify(bytes.fromhex(authority["monitor_public"]), SNAPSHOT_OBSERVATION, observation)
    if (type(payload) is not dict or set(payload) != FIELDS
            or payload["authority"] != digest(authority) or payload["grant_digest"] != digest(grant)
            or payload["role"] != role or role not in ("coordinator", "actuator")
            or payload["config_digest"] != authority["monitor_config_digest"]
            or not all(type(payload[k]) is str and HEX.fullmatch(payload[k]) for k in ("nonce","state_digest"))
            or type(payload["epoch"]) is not str or not ID.fullmatch(payload["epoch"])
            or not all(type(payload[k]) is int for k in ("source_time","issued_at","admitted_count","limit"))
            or not 1 <= payload["admitted_count"] <= payload["limit"] <= 128
            or not 0 <= payload["issued_at"] - payload["source_time"] <= 60):
        raise ValueError("invalid live observation")
    if nonce is not None:
        if payload["nonce"] != nonce or type(now) is not int or not 0 <= now - payload["issued_at"] <= 5:
            raise PermissionError("stale or unrelated monitor response")
    return observation


def obtain(authority, grant, envelope, role, transport):
    nonce = secrets.token_hex(32)
    start = time.monotonic()
    observation = transport(envelope, nonce)
    if time.monotonic() - start > 5:
        raise TimeoutError("monitor observation deadline")
    return verify_observation(authority, grant, role, observation, nonce=nonce, now=int(time.time()))
