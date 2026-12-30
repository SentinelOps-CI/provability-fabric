-- SPDX-License-Identifier: Apache-2.0
import Lean

/-!
Sequential specification of the watcher ring after capacity rounding.
The trace is a linearization order. A proof that a concurrent implementation
admits such an order is a separate obligation. Items need not be distinct.
-/
namespace PF.Runtime.BoundedFIFO

inductive Op (α : Type) where
  | push (x : α)
  | pop

/-- Only pending is physical state. The other fields are ghost histories. -/
structure State (α : Type) where
  accepted : List α
  delivered : List α
  pending : List α

variable {α : Type}

def empty : State α := ⟨[], [], []⟩

def step (limit : Nat) (s : State α) : Op α → State α
  | .push x =>
    if s.pending.length < limit then
      {s with accepted := s.accepted ++ [x], pending := s.pending ++ [x]}
    else s
  | .pop =>
    match s.pending with
    | [] => s
    | x :: xs => {s with delivered := s.delivered ++ [x], pending := xs}

def Valid (limit : Nat) (s : State α) : Prop :=
  s.pending.length ≤ limit ∧ s.accepted = s.delivered ++ s.pending

theorem full_rejection (limit : Nat) (s : State α) (x : α)
    (h : limit ≤ s.pending.length) : step limit s (.push x) = s := by
  simp [step, Nat.not_lt.mpr h]

theorem step_valid (limit : Nat) (s : State α) (op : Op α)
    (h : Valid limit s) : Valid limit (step limit s op) := by
  obtain ⟨bound, eq⟩ := h
  cases op with
  | push x =>
    by_cases room : s.pending.length < limit
    · simp [Valid, step, room, eq, List.append_assoc]
      omega
    · simp [step, room, Valid, bound, eq]
  | pop =>
    cases he : s.pending with
    | nil => simp [step, he, Valid, eq]
    | cons x xs =>
      simp [he] at bound
      simp [Valid, step, he, eq, List.append_assoc]
      omega

theorem trace_valid (limit : Nat) (s : State α) (ops : List (Op α))
    (h : Valid limit s) : Valid limit (ops.foldl (step limit) s) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op _ ih => exact ih _ (step_valid limit s op h)

/-- Every accepted value is either already delivered in order or still
resident in order. This also covers zero usable slots and failed operations. -/
theorem conservation (slots : Nat) (ops : List (Op α)) :
    let s := ops.foldl (step (slots - 1)) empty
    s.accepted = s.delivered ++ s.pending ∧ s.pending.length ≤ slots - 1 := by
  have h := trace_valid (slots - 1) empty ops (by simp [Valid, empty])
  exact ⟨h.2, h.1⟩

/-- Functional progress under an explicit supply of pops, with no fairness
or elapsed-time assumption. -/
theorem drain (limit : Nat) (s : State α) :
    (List.replicate s.pending.length Op.pop).foldl (step limit) s =
      ⟨s.accepted, s.delivered ++ s.pending, []⟩ := by
  cases s with
  | mk a d q =>
    induction q generalizing d with
    | nil => simp
    | cons x xs ih =>
      change (List.replicate (xs.length + 1) Op.pop).foldl (step limit)
        ⟨a, d, x :: xs⟩ = _
      change (List.replicate xs.length Op.pop).foldl (step limit)
        ⟨a, d ++ [x], xs⟩ = _
      simpa [List.append_assoc] using ih (d ++ [x])

end PF.Runtime.BoundedFIFO
