-- SPDX-License-Identifier: Apache-2.0
import Runtime.BoundedFIFO

open PF.Runtime.BoundedFIFO

/-- All 10-bit histories in the Rust differential test. Each response records
the returned item (or a sentinel) and the post-operation occupancy. -/
def main : IO Unit := do
  for (requested, slots) in [(0,1), (1,1), (2,2), (3,4), (5,8), (8,8)] do
    for history in [:1024] do
      let mut s : State Nat := empty
      let mut row := s!"{requested},{slots},{history}"
      for i in [:10] do
        let op : Op Nat := if history / (2 ^ i) % 2 == 0 then .push i else .pop
        let next := step (slots - 1) s op
        let reply := match op with
          | .push x => if next.pending.length == s.pending.length then s!"R{x}" else "A"
          | .pop => match s.pending with
            | [] => "E"
            | x :: _ => s!"P{x}"
        row := row ++ s!",{reply}:{next.pending.length}"
        s := next
      IO.println row
