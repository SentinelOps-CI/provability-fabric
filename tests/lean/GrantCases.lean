-- SPDX-License-Identifier: Apache-2.0
import Runtime.GrantLedger

open PF.Runtime.GrantLedger

/-- Each distinct timestamp selects one deterministic fixture token. Units are
nanoseconds. The case order matters: capacity and duplicate denial advance
the ledger clock, whereas stale and future requests do not. -/
def main : IO Unit := do
  let mut s : Ledger := ⟨0, []⟩
  let cases : List (Int × Int) := [
    (100,101), (99,99), (100,99), (99,99), (101,101),
    (window+98,99), (window+99,99), (window+99,100),
    (window+100,100), (window+100,window+100), (101,101),
    (2*window+99,window+100), (2*window+100,2*window+100)]
  for (now, issued) in cases do
    let r := reserve 1 s now ⟨issued.toNat, issued⟩
    s := r.1
    IO.println s!"{now} {issued} {if r.2 then 1 else 0} {s.clock} {s.rows.length}"
