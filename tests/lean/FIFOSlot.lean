-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
Slot protocol obligations for the sidecar FIFO. Observations here are in
modification order for one atomic flag. A successful exchange creates one
guard, each guard releases once, and only a guard can release. We assume
these library contracts. This file does not translate Rust into Lean.
-/
namespace PF.FIFOSlot

structure State where
  held : Bool
  wins : Nat
  drops : Nat

def Valid (s : State) : Prop :=
  s.wins = s.drops + (if s.held then 1 else 0)

/-- An exchange always writes true. Its old value decides who won. -/
def attempt (s : State) : State :=
  ⟨true, if s.held then s.wins else s.wins + 1, s.drops⟩

def release (s : State) : State := ⟨false, s.wins, s.drops + 1⟩

inductive Reachable : State → Prop where
  | start : Reachable ⟨false, 0, 0⟩
  | swap {s} : Reachable s → Reachable (attempt s)
  | unlock {s} : Reachable s → s.held = true → Reachable (release s)

theorem conservation {s : State} (h : Reachable s) : Valid s := by
  induction h with
  | start => rfl
  | @swap s _ ih =>
    cases he : s.held <;> simp [Valid, attempt, he] at ih ⊢ <;> omega
  | @unlock s _ held ih =>
    simp [Valid, release, held] at ih ⊢
    exact ih

/-- In particular, two joined, balanced callers cannot leave the bit set. -/
theorem balanced_unlocked {s : State} (h : Reachable s)
    (balanced : s.wins = s.drops) : s.held = false := by
  have inv := conservation h
  cases he : s.held <;> simp [Valid, he] at inv ⊢
  omega

/-- One producer paused on the tail slot before publication. Other producers
retrying that same slot can perform any number of exchanges without a win.
This is a counterexample to unconditional system-wide lock freedom. -/
theorem stalled_owner (n : Nat) :
    Nat.repeat attempt n (attempt ⟨false, 0, 0⟩) = ⟨true, 1, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.repeat, ih]
    rfl

theorem next_wins_after_release (s : State) :
    (attempt (release s)).wins = s.wins + 1 := rfl

/-- Unbounded logical cursor indices name individual stores. The word value
wraps modulo width. For each earlier advance from the protected slot, its
cursor store precedes guard release. The later guard acquire and read must
observe at least that store by happens-before and write-read coherence.
This is the explicit visibility premise below. No wall-time bound follows. -/
theorem recheck_current (slots width snapshot seen current : Nat)
    (divides : slots ∣ width)
    (notFuture : seen ≤ current)
    (recheck : seen % width = snapshot % width)
    (visible : ∀ i, i < current → i % slots = (snapshot % width) % slots → i < seen) :
    seen = current := by
  have same : seen % slots = (snapshot % width) % slots := by
    rw [← recheck, Nat.mod_mod_of_dvd _ divides]
  have no : ¬seen < current := fun lt => Nat.lt_irrefl _ (visible seen lt same)
  omega

end PF.FIFOSlot
