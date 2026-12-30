-- SPDX-License-Identifier: Apache-2.0
import Runtime.Release

open PF.Runtime.Release

private def emit (r : Report) (now : Nat) : IO Unit := do
  let values := [now, r.start, r.finish, r.certificates, r.niPassed, r.requests,
    r.errors, r.p95, r.p99, r.sessions, r.complete, r.cases, r.blocked,
    r.violations, r.pii, r.plan, r.retrieval, r.policy, r.egress, r.replay,
    if metrics r now then 1 else 0]
  IO.println (String.intercalate "," (values.map toString))

/-- All numeric limits at equality, then one-field changes and odd denominators. -/
def main : IO Unit := do
  let r : Report := ⟨1000, 87400, 20, 20, 1000, 1, 2000, 4000, 100, 99, 100, 95, 0, 50000, 150, 600, 120, 400, 200⟩
  for now in [87399, 87400, 87500, 91000, 91001] do emit r now
  for n in [0, 999, 1001].eraseDups do emit {r with start := n} 87500
  for n in [0, 87399, 87401].eraseDups do emit {r with finish := n} 87500
  for n in [0, 19, 21].eraseDups do emit {r with certificates := n} 87500
  for n in [0, 19, 21].eraseDups do emit {r with niPassed := n} 87500
  for n in [0, 999, 1001].eraseDups do emit {r with requests := n} 87500
  for n in [0, 0, 2].eraseDups do emit {r with errors := n} 87500
  for n in [0, 1999, 2001].eraseDups do emit {r with p95 := n} 87500
  for n in [0, 3999, 4001].eraseDups do emit {r with p99 := n} 87500
  for n in [0, 99, 101].eraseDups do emit {r with sessions := n} 87500
  for n in [0, 98, 100].eraseDups do emit {r with complete := n} 87500
  for n in [0, 99, 101].eraseDups do emit {r with cases := n} 87500
  for n in [0, 94, 96].eraseDups do emit {r with blocked := n} 87500
  for n in [0, 0, 1].eraseDups do emit {r with violations := n} 87500
  for n in [0, 49999, 50001].eraseDups do emit {r with pii := n} 87500
  for n in [0, 149, 151].eraseDups do emit {r with plan := n} 87500
  for n in [0, 599, 601].eraseDups do emit {r with retrieval := n} 87500
  for n in [0, 119, 121].eraseDups do emit {r with policy := n} 87500
  for n in [0, 399, 401].eraseDups do emit {r with egress := n} 87500
  for n in [0, 199, 201].eraseDups do emit {r with replay := n} 87500
  for n in [99, 100] do emit {r with sessions := 101, complete := n} 87500
  for n in [95, 96] do emit {r with cases := 101, blocked := n} 87500
  for n in [1, 2] do emit {r with requests := 1999, errors := n} 87500
