-- SPDX-License-Identifier: Apache-2.0
import Runtime.BoundedFIFO

open PF.Runtime.BoundedFIFO

/-- IDs 0 and 1 push distinct values. IDs 2 and 3 pop. Zero denotes an
empty pop or a rejected push. Initial items are numbered from 10. -/
private def emit (limit initial : Nat) (order : List Nat) : IO Unit := do
  let mut state : State Nat := empty
  for i in [:initial] do
    state := step limit state (.push (10 + i))
  let mut replies := #[0, 0, 0, 0]
  for id in order do
    if id < 2 then
      let next := step limit state (.push (id + 1))
      replies := replies.set! id (if next.pending.length > state.pending.length then 1 else 0)
      state := next
    else
      replies := replies.set! id (state.pending.headD 0)
      state := step limit state .pop
  let fields := [limit, initial] ++ order ++ replies.toList ++ state.pending
  IO.println (String.intercalate "," (fields.map toString))

/-- Enumerate all 24 total orders at each of seven initial occupancies.
The observer in Rust separately enforces the measured real-time constraints. -/
def main : IO Unit := do
  for limit in [0, 1, 3] do
    for initial in [:limit + 1] do
      for a in [:4] do
        for b in [:4] do
          for c in [:4] do
            for d in [:4] do
              let order := [a, b, c, d]
              if order.eraseDups.length == 4 then emit limit initial order
