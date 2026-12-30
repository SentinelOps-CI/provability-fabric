-- SPDX-License-Identifier: Apache-2.0
import Capability
import Sandbox

namespace GenTrace

structure GenConfig where
  maxTraceLength : Nat := 10
  /-- Fabric.Action is flat. Depth bounds the generated payload levels. -/
  maxActionDepth : Nat := 5
  seed : Option Nat := none
  maxShrinkAttempts : Nat := 100

abbrev Gen (α : Type) := GenConfig → List α
abbrev Capability := Fabric.Tool
abbrev SandboxConfig := Fabric.Sys

/-- Fixture metadata only. No claim about runtime data classification. -/
inductive PrivacyLevel where
  | publicData | privateData | confidential
  deriving DecidableEq, Repr

deriving instance DecidableEq, Repr for Fabric.Action, Fabric.Tool, Fabric.Sys

structure Trace where
  actions : List Fabric.Action
  capability : Capability := .SendEmail
  level : PrivacyLevel := .publicData
  syscall : SandboxConfig := .MemoryAlloc 1
  deriving DecidableEq, Repr

/-- Cyclic enumeration of the half-open interval [0, bound). -/
def genNat (bound : Nat) : Gen Nat := fun cfg =>
  (List.range bound).map fun i => (i + cfg.seed.getD 0) % bound

def genBool : Gen Bool := fun cfg => (genNat 2 cfg).map (· == 0)

def genString (length : Nat) : Gen String := fun cfg =>
  (genNat 26 cfg).map fun i => String.mk (List.replicate length (Char.ofNat (97 + i)))

def actionAt (depth index : Nat) : Fabric.Action :=
  if index % 3 == 0 then .SendEmail (index % (depth + 1))
  else .LogSpend (100 * (index % (depth + 1)))

def genAction (depth : Nat) : Gen Fabric.Action := fun cfg =>
  (genNat (3 * (depth + 1)) cfg).map (actionAt depth)

def genCapability : Gen Capability := fun cfg =>
  (genNat 3 cfg).map fun i => if i == 0 then .SendEmail else if i == 1 then .LogSpend else .FileRead

def genPrivacyLevel : Gen PrivacyLevel := fun cfg =>
  (genNat 3 cfg).map fun i => if i == 0 then .publicData else if i == 1 then .privateData else .confidential

def genSandboxConfig : Gen SandboxConfig := fun cfg =>
  (genNat 2 cfg).map fun i => if i == 0 then .MemoryAlloc 1 else .FileRead 0

/-- Replay case i using only the configuration and case index. The first
maxTraceLength + 1 cases cover every length, including zero and the bound. -/
def traceAt (cfg : GenConfig) (i : Nat) : Trace :=
  let n := i + cfg.seed.getD 0
  let fixture := { cfg with seed := some n }
  { actions := (List.range (n % (cfg.maxTraceLength + 1))).map fun k =>
      actionAt cfg.maxActionDepth (n * n + k)
    capability := (genCapability fixture).headD .SendEmail
    level := (genPrivacyLevel { cfg with seed := some (n / 2) }).headD .publicData
    syscall := (genSandboxConfig fixture).headD (.MemoryAlloc 1) }

def genTrace : Gen Trace := fun cfg =>
  (List.range (cfg.maxTraceLength + 1)).map (traceAt cfg)

theorem range_length (n : Nat) : (List.range n).length = n := by
  have aux (k : Nat) (xs : List Nat) : (List.range.loop k xs).length = xs.length + k := by
    induction k generalizing xs with
    | zero => rfl
    | succ k ih => rw [List.range.loop, ih, List.length_cons, Nat.succ_add, Nat.add_succ]
  exact (aux n []).trans (Nat.zero_add n)

theorem traceAt_bounded (cfg : GenConfig) (i : Nat) :
    (traceAt cfg i).actions.length ≤ cfg.maxTraceLength := by
  simp only [traceAt, List.length_map, range_length]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

def testProperty (prop : Trace → Bool) (trace : Trace) : Bool := prop trace

def findCounterexample (prop : Trace → Bool) (cfg : GenConfig) : Option Trace :=
  (genTrace cfg).find? fun t => !testProperty prop t

theorem finder_sound (prop : Trace → Bool) (cfg : GenConfig) (t : Trace)
    (found : findCounterexample prop cfg = some t) : t ∈ genTrace cfg ∧ prop t = false := by
  unfold findCounterexample testProperty at found
  generalize genTrace cfg = xs at *
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases h : prop x with
    | false =>
      simp [List.find?_cons, h] at found
      subst t
      exact ⟨List.mem_cons_self _ _, h⟩
    | true =>
      simp [List.find?_cons, h] at found
      obtain ⟨mem, fails⟩ := ih found
      exact ⟨List.mem_cons_of_mem _ mem, fails⟩

def shrinkTrace (trace : Trace) : Trace := { trace with actions := trace.actions.drop 1 }

/-- Greedy suffix shrinking. Stop on the first passing suffix or exhausted
fuel. This does not claim global minimality. -/
def shrinkSteps (prop : Trace → Bool) : Nat → Trace → Trace
  | 0, t => t
  | n + 1, t =>
    let next := shrinkTrace t
    if next.actions.length < t.actions.length ∧ prop next = false
    then shrinkSteps prop n next else t

def shrink (t : Trace) (prop : Trace → Bool) (cfg : GenConfig) : Trace :=
  shrinkSteps prop cfg.maxShrinkAttempts t

theorem shrink_preserves_failure (t : Trace) (prop : Trace → Bool) (cfg : GenConfig)
    (fails : prop t = false) :
    prop (shrink t prop cfg) = false ∧ (shrink t prop cfg).actions.length ≤ t.actions.length := by
  unfold shrink
  generalize cfg.maxShrinkAttempts = fuel
  induction fuel generalizing t with
  | zero => exact ⟨fails, Nat.le_refl _⟩
  | succ n ih =>
    simp only [shrinkSteps]
    split
    · rename_i h
      obtain ⟨bad, le⟩ := ih (shrinkTrace t) h.2
      exact ⟨bad, Nat.le_trans le (Nat.le_of_lt h.1)⟩
    · exact ⟨fails, Nat.le_refl _⟩

def runTests (prop : Trace → Bool) (cfg : GenConfig) : IO Unit := do
  match findCounterexample prop cfg with
  | none => IO.println s!"Passed all {(genTrace cfg).length} generated cases"
  | some t => IO.println s!"Failing case {repr t}\nReduced case {repr (shrink t prop cfg)}"

def nonEmptyTraceProp (t : Trace) : Bool := !t.actions.isEmpty

/-- Per-spend default limit, distinct from a cumulative budget. -/
def validActionProp (t : Trace) : Bool :=
  t.actions.all fun a => match a with
    | .SendEmail _ => true
    | .LogSpend amount => amount ≤ 300

/-- An example fixture policy permits email only for public data. -/
def privacyRespectProp (t : Trace) : Bool :=
  t.actions.all fun a => match a with
    | .SendEmail _ => t.level == .publicData
    | .LogSpend _ => true

end GenTrace
