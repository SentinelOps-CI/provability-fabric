# SPDX-License-Identifier: Apache-2.0
"""Acknowledgment contract shared by the independent ledger and coordinator."""
from .effect_protocol import digest
from .signed_protocol import SNAPSHOT_LEDGER_ACK, verify


def ack_payload(authority, grant, receipt, cost, *, observation=None):
    if type(cost) is not int or not 1 <= cost <= 10**12:
        raise ValueError("invalid ledger cost")
    if ("monitor_public" in authority) != (observation is not None):
        raise ValueError("ledger acknowledgment observation mismatch")
    payload = {"authority": digest(authority), "grant_digest": digest(grant),
               "receipt_digest": digest(receipt), "cost": cost,
               "status": "snapshot_ledger_committed"}
    if observation is not None:
        payload["coordinator_observation_digest"] = digest(observation)
    return payload


def verify_ack(authority, grant, receipt, cost, acknowledgment, *, observation=None):
    expected = ack_payload(authority, grant, receipt, cost, observation=observation)
    if verify(bytes.fromhex(authority["ledger_public"]), SNAPSHOT_LEDGER_ACK,
              acknowledgment) != expected:
        raise ValueError("wrong snapshot ledger acknowledgment")
    return acknowledgment
