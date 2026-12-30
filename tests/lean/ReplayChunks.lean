/-
SPDX-License-Identifier: Apache-2.0
Model of successful replay.rs buffer operations. Event identities are arbitrary
and their sizes are supplied in bytes. Serialization, allocation, timing and
the separately computed export boundaries are outside this model.
-/
namespace ReplayChunks
variable {α : Type}

inductive Op (α : Type) where
  | add (event : α) (timerDue : Bool)
  | flush

/-- Ghost groups record the events delimited by each flush. A zero-byte
group emits no physical chunk and does not advance the Rust sequence number. -/
structure State (α : Type) where
  groups : List (List α)
  pending : List α

def bytes (size : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => size x + bytes size xs

def flush (s : State α) : State α := ⟨s.groups ++ [s.pending], []⟩

def finish (size : α → Nat) (target : Nat) (due : Bool) (s : State α) : State α :=
  if target ≤ bytes size s.pending ∨ due = true then flush s else s

/-- Nat subtraction models saturating_sub. Overflowing the remaining space
flushes the prior buffer before the whole event is appended. -/
def step (size : α → Nat) (target : Nat) (s : State α) : Op α → State α
  | .flush => flush s
  | .add x due =>
    let prior := if size x > target - bytes size s.pending then flush s else s
    finish size target due ⟨prior.groups, prior.pending ++ [x]⟩

def run (size : α → Nat) (target : Nat) (ops : List (Op α)) : State α :=
  ops.foldl (step size target) ⟨[], []⟩

def events : List (Op α) → List α
  | [] => []
  | .flush :: ops => events ops
  | .add x _ :: ops => x :: events ops

variable (size : α → Nat) (target : Nat)

private theorem bytes_append (xs ys : List α) :
    bytes size (xs ++ ys) = bytes size xs + bytes size ys := by
  induction xs with
  | nil => simp [bytes]
  | cons x xs ih => simp [bytes, ih, Nat.add_assoc]

private theorem join_one (groups : List (List α)) (xs : List α) :
    (groups ++ [xs]).join = groups.join ++ xs := by
  induction groups with
  | nil => simp
  | cons x xs ih => simp [ih, List.append_assoc]

def history (s : State α) := s.groups.join ++ s.pending

private theorem flush_history (s : State α) : history (flush s) = history s := by
  simp [history, flush, join_one]

private theorem add_history (s : State α) (x : α) (due : Bool) :
    history (step size target s (.add x due)) = history s ++ [x] := by
  have finish_history (a : State α) : history (finish size target due a) = history a := by
    unfold finish
    split
    · exact flush_history a
    · rfl
  rw [step]
  simp only [finish_history]
  split <;> simp [history, flush, join_one, List.append_assoc]

private theorem run_history (ops : List (Op α)) (s : State α) :
    history (ops.foldl (step size target) s) = history s ++ events ops := by
  induction ops generalizing s with
  | nil => simp [events]
  | cons op ops ih =>
    cases op with
    | flush => simp only [List.foldl, ih, step, flush_history, events]
    | add x due => simp [List.foldl, ih, add_history, events, List.append_assoc]

/-- Every input event appears whole in its original position, including
events of equal or zero size and events larger than the target. -/
theorem events_intact (ops : List (Op α)) :
    history (run size target ops) = events ops := by
  rw [run, run_history]
  simp [history]

theorem bytes_conserved (ops : List (Op α)) :
    bytes size (run size target ops).groups.join + bytes size (run size target ops).pending =
      bytes size (events ops) := by
  rw [← bytes_append, ← events_intact size target ops]
  rfl

def Safe (xs : List α) : Prop :=
  target < bytes size xs → ∃ x, xs = [x] ∧ target < size x

def Valid (s : State α) : Prop :=
  bytes size s.pending < target ∧ ∀ xs ∈ s.groups, Safe size target xs

private theorem flush_valid (pos : 0 < target) (s : State α)
    (closed : ∀ xs ∈ s.groups, Safe size target xs)
    (pending : Safe size target s.pending) : Valid size target (flush s) := by
  refine ⟨pos, ?_⟩
  change ∀ xs ∈ s.groups ++ [s.pending], Safe size target xs
  generalize s.groups = groups at closed ⊢
  induction groups with
  | nil => simpa using pending
  | cons g gs ih =>
    intro xs mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact closed _ (.head _)
    · exact ih (fun c hc => closed c (.tail _ hc)) xs h

private theorem finish_valid (pos : 0 < target) (due : Bool) (s : State α)
    (closed : ∀ xs ∈ s.groups, Safe size target xs)
    (pending : Safe size target s.pending) : Valid size target (finish size target due s) := by
  unfold finish
  split
  · exact flush_valid size target pos s closed pending
  · exact ⟨by omega, closed⟩

private theorem step_valid (pos : 0 < target) (s : State α) (op : Op α)
    (h : Valid size target s) : Valid size target (step size target s op) := by
  obtain ⟨bound, closed⟩ := h
  have flushed := flush_valid size target pos s closed (fun bad => by omega)
  cases op with
  | flush => exact flushed
  | add x due =>
    simp only [step]
    split
    · apply finish_valid size target pos due
      · exact flushed.2
      intro bad
      exact ⟨x, rfl, by simpa [flush, bytes] using bad⟩
    · apply finish_valid size target pos due
      · exact closed
      intro bad
      simp only [bytes_append, bytes, Nat.add_zero] at bad
      omega

private theorem run_valid (pos : 0 < target) (ops : List (Op α)) :
    Valid size target (run size target ops) := by
  have aux (s : State α) (h : Valid size target s) :
      Valid size target (ops.foldl (step size target) s) := by
    induction ops generalizing s with
    | nil => exact h
    | cons op _ ih => exact ih _ (step_valid size target pos s op h)
  exact aux ⟨[], []⟩ ⟨pos, fun _ mem => nomatch mem⟩

theorem open_bounded (pos : 0 < target) (ops : List (Op α)) :
    bytes size (run size target ops).pending < target :=
  (run_valid size target pos ops).1

theorem oversize_singleton (pos : 0 < target) (ops : List (Op α))
    (xs : List α) (mem : xs ∈ (run size target ops).groups) (big : target < bytes size xs) :
    ∃ x, xs = [x] ∧ target < size x :=
  (run_valid size target pos ops).2 xs mem big

end ReplayChunks
