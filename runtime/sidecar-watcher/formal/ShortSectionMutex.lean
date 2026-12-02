/-
SPDX-License-Identifier: Apache-2.0
Finite abstract transition model for three contenders sharing an atomic lock.
This model assumes indivisible acquire/release and valid owner-only release.
It is not a model of Rust's weak memory semantics, backoff or scheduling.
-/
namespace PF.Sidecar.ShortSectionMutex

structure State where
  locked : Bool
  a : Bool
  b : Bool
  c : Bool

inductive Action where
  | acquireA | acquireB | acquireC
  | releaseA | releaseB | releaseC
  | observe

def initialState : State := ⟨false, false, false, false⟩

def valid (s : State) : Bool :=
  (s.locked == (s.a || s.b || s.c)) &&
  !(s.a && s.b) && !(s.a && s.c) && !(s.b && s.c)

/-- Failed acquisition and invalid release leave the abstract state unchanged.
The ownership bits are independent of the shared lock word. -/
def step (s : State) (op : Action) : State :=
  match op with
  | .acquireA => if s.locked then s else { s with locked := true, a := true }
  | .acquireB => if s.locked then s else { s with locked := true, b := true }
  | .acquireC => if s.locked then s else { s with locked := true, c := true }
  | .releaseA => if s.a then { s with locked := false, a := false } else s
  | .releaseB => if s.b then { s with locked := false, b := false } else s
  | .releaseC => if s.c then { s with locked := false, c := false } else s
  | .observe => s

set_option maxHeartbeats 1000000 in
theorem step_preserves (s : State) (op : Action) :
    valid s = true → valid (step s op) = true := by
  cases s with
  | mk l a b c =>
    cases l <;> cases a <;> cases b <;> cases c <;> cases op <;> decide

inductive Reachable : State → Prop where
  | start : Reachable initialState
  | next {s : State} : Reachable s → (op : Action) → Reachable (step s op)

theorem reachable_valid {s : State} (h : Reachable s) : valid s = true := by
  induction h with
  | start => decide
  | next _ op ih => exact step_preserves _ op ih

theorem exclusive (s : State) :
    valid s = true →
    (s.a && s.b) = false ∧ (s.a && s.c) = false ∧ (s.b && s.c) = false := by
  cases s with
  | mk l a b c =>
    cases l <;> cases a <;> cases b <;> cases c <;> decide

theorem reachable_exclusive {s : State} (h : Reachable s) :
    (s.a && s.b) = false ∧ (s.a && s.c) = false ∧ (s.b && s.c) = false :=
  exclusive s (reachable_valid h)

/-- Negative control: bypassing the atomic acquisition guard admits two owners. -/
def invalidAcquireB (s : State) : State := { s with locked := true, b := true }

theorem invalid_acquisition_detected :
    valid (invalidAcquireB (step initialState .acquireA)) = false := by decide

#print axioms PF.Sidecar.ShortSectionMutex.reachable_exclusive
#print axioms PF.Sidecar.ShortSectionMutex.invalid_acquisition_detected

end PF.Sidecar.ShortSectionMutex
