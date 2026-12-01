# SPDX-License-Identifier: Apache-2.0
"""Explicit policy denials, distinct from transport, integrity and storage faults."""

REASONS = frozenset({"credential", "scope", "static_assumption", "static_spam",
                     "budget", "live_unhealthy", "live_epoch", "live_stale", "live_rate"})
LIVE_REASONS = frozenset({"live_unhealthy", "live_epoch", "live_stale", "live_rate"})


class PolicyRefusal(PermissionError):
    def __init__(self, reason, proof=None):
        if reason not in REASONS or (proof is not None and reason not in LIVE_REASONS):
            raise ValueError("invalid policy refusal")
        self.reason = reason
        self.proof = proof
        super().__init__(reason)
