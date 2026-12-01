# SPDX-License-Identifier: Apache-2.0
"""Explicit policy denials, distinct from transport, integrity and storage faults."""

REASONS = frozenset({"credential", "scope", "static_assumption", "static_spam",
                     "budget", "live_unhealthy", "live_epoch", "live_stale", "live_rate"})
LIVE_REASONS = frozenset({"live_unhealthy", "live_epoch", "live_stale", "live_rate"})


class PolicyRefusal(PermissionError):
    def __init__(self, reason):
        if reason not in REASONS:
            raise ValueError("unknown policy refusal reason")
        self.reason = reason
        super().__init__(reason)
