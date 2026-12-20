# SPDX-License-Identifier: Apache-2.0
"""Immutable operator-provisioned policy facts for the snapshot reference.

Costs and risk facts are not client inputs. This does not implement a live
spam classifier or assumption monitor. The policy digest binds both roles
and their stores to one static policy version.
"""
from .effect_protocol import ID, digest
from .snapshot_refusal import PolicyRefusal

MAX_BUDGET = 10**12
MAX_SPAM = 1_000_000
SCOPE_FIELDS = ("tenant", "subject", "resource", "sha256")


def _integer(value, low, high):
    return type(value) is int and low <= value <= high


def _identifier(value):
    return type(value) is str and ID.fullmatch(value) is not None


def validate_policy(policy, allowed):
    if type(policy) is not dict or set(policy) != {"accounts", "facts"}:
        raise ValueError("invalid snapshot policy")
    accounts, facts = policy["accounts"], policy["facts"]
    if (type(accounts) is not list or not 1 <= len(accounts) <= 128
            or type(facts) is not list or not 1 <= len(facts) <= 128):
        raise ValueError("unbounded or missing snapshot policy")
    limits = {}
    for row in accounts:
        if (type(row) is not dict or set(row) != {"tenant", "budget", "spam_limit_ppm", "assumption_epoch"}
                or not _identifier(row["tenant"]) or not _identifier(row["assumption_epoch"])
                or not _integer(row["budget"], 0, MAX_BUDGET)
                or not _integer(row["spam_limit_ppm"], 0, MAX_SPAM)
                or row["tenant"] in limits):
            raise ValueError("invalid or duplicate snapshot account")
        limits[row["tenant"]] = row
    observations = {}
    allowed = set(allowed)
    for row in facts:
        if (type(row) is not dict
                or set(row) != set(SCOPE_FIELDS) | {"cost", "spam_ppm", "assumption_epoch", "assumption_ok"}
                or not all(type(row[k]) is str for k in SCOPE_FIELDS)
                or not _integer(row["cost"], 1, MAX_BUDGET)
                or not _integer(row["spam_ppm"], 0, MAX_SPAM)
                or not _identifier(row["assumption_epoch"])
                or type(row["assumption_ok"]) is not bool):
            raise ValueError("invalid snapshot policy fact")
        key = tuple(row[k] for k in SCOPE_FIELDS)
        if key not in allowed or key in observations or row["tenant"] not in limits:
            raise ValueError("unscoped or duplicate snapshot fact")
        observations[key] = row
    if set(observations) != allowed or set(limits) != {key[0] for key in allowed}:
        raise ValueError("incomplete snapshot policy coverage")
    return limits, observations


def decision(policy, allowed, request, expected_digest):
    if expected_digest is None:
        if policy is not None:
            raise ValueError("policy supplied without pinned identity")
        return None
    limits, facts = validate_policy(policy, allowed)
    if digest(policy) != expected_digest:
        raise PermissionError("snapshot policy digest mismatch")
    account = limits[request["tenant"]]
    fact = facts[tuple(request[k] for k in SCOPE_FIELDS)]
    if not fact["assumption_ok"] or fact["assumption_epoch"] != account["assumption_epoch"]:
        raise PolicyRefusal("static_assumption")
    if fact["spam_ppm"] > account["spam_limit_ppm"]:
        raise PolicyRefusal("static_spam")
    return fact["cost"], account["budget"]


def charge(db, key, decision, *, existing):
    """Called inside BEGIN IMMEDIATE; reservation and snapshot row are atomic.

    Coordinator charges pending and committed requests. Actuator charges
    committed snapshots independently. No automatic refund of uncertain effects.
    """
    row = db.execute("SELECT cost FROM policy_charges WHERE tenant=? AND operation=?", key).fetchone()
    if decision is None:
        if row is not None:
            raise ValueError("unexpected policy charge")
        return
    cost, budget = decision
    used = db.execute("SELECT COALESCE(SUM(cost),0) FROM policy_charges WHERE tenant=?", (key[0],)).fetchone()[0]
    if type(used) is not int or not 0 <= used <= budget:
        raise ValueError("inconsistent snapshot budget")
    if existing:
        if row != (cost,):
            raise ValueError("missing or inconsistent snapshot charge")
        return
    if row is not None:
        raise ValueError("orphan snapshot charge")
    if cost > budget - used:
        raise PolicyRefusal("budget")
    db.execute("INSERT INTO policy_charges VALUES(?,?,?)", (*key, cost))
