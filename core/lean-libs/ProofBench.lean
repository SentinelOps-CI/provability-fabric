-- SPDX-License-Identifier: Apache-2.0
import Lean.Data.HashSet
import GenTrace
import Budget

namespace ProofBench

open GenTrace

structure BenchConfig where
  testCases : Nat := 10000
  maxTraceLength : Nat := 10
  maxActionDepth : Nat := 5
  seed : Option Nat := none
  maxShrinkAttempts : Nat := 100

def BenchConfig.generator (cfg : BenchConfig) : GenConfig :=
  ⟨cfg.maxTraceLength, cfg.maxActionDepth, cfg.seed, cfg.maxShrinkAttempts⟩

/-- Decode one action per digit. Rotate the action alphabet by position
so leading zero digits do not always give the same action. -/
private def actionsFor (base : Nat) : Nat → Nat → List Fabric.Action
  | 0, _ => []
  | n+1, rank =>
    let digit := (rank + n) % base
    let a := if digit % 2 == 0 then Fabric.Action.SendEmail (digit / 2)
      else Fabric.Action.LogSpend (100 * (digit / 2))
    a :: actionsFor base n (rank / base)

private theorem actionsFor_length (base n rank : Nat) : (actionsFor base n rank).length = n := by
  induction n generalizing rank <;> simp [actionsFor, *]

/-- Vary the three tools, three privacy levels and two syscalls independently
of action generation. Interleave lengths. After exhausting the words at a
shorter length, use the longest length and the full word index instead.
Small user-configured domains can still repeat, so report distinct counts. -/
def benchmarkCase (cfg : BenchConfig) (i : Nat) : Trace :=
  let index := cfg.seed.getD 0 + i
  let word := index / 18
  let base := 2 * (cfg.maxActionDepth + 1)
  let width := cfg.maxTraceLength + 1
  let len := word % width
  let rank := word / width
  let actions := if len < cfg.maxTraceLength && rank < base ^ len
    then actionsFor base len rank else actionsFor base cfg.maxTraceLength word
  { actions
    capability := match index % 3 with
      | 0 => .SendEmail
      | 1 => .LogSpend
      | _ => .FileRead
    level := match (index / 3) % 3 with
      | 0 => .publicData
      | 1 => .privateData
      | _ => .confidential
    syscall := if (index / 9) % 2 == 0 then .MemoryAlloc 1 else .FileRead 0 }

theorem benchmarkCase_bounded (cfg : BenchConfig) (i : Nat) :
    (benchmarkCase cfg i).actions.length ≤ cfg.maxTraceLength := by
  simp only [benchmarkCase]
  split <;> rw [actionsFor_length]
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  · exact Nat.le_refl _

deriving instance Hashable for Fabric.Action, Fabric.Tool, Fabric.Sys, PrivacyLevel, Trace

def distinctCount (cases : List Trace) : Nat :=
  ((Lean.mkHashSet : Lean.HashSet Trace).insertMany cases).size

/-- Cases are indexed, with possible repeats. Zero requests produce no evidence. -/
def casesFor (cfg : BenchConfig) : List Trace :=
  (List.range cfg.testCases).map (benchmarkCase cfg)

theorem cases_count (cfg : BenchConfig) : (casesFor cfg).length = cfg.testCases := by
  rw [casesFor, List.length_map, range_length]

def validActionProperty := validActionProp
def privacyProperty := privacyRespectProp

def resourceProperty (t : Trace) : Bool :=
  Fabric.total_spend t.actions ≤ Fabric.defaultBudgetCfg.dailyLimit

theorem resource_iff (t : Trace) :
    resourceProperty t = true ↔ Fabric.budget_ok Fabric.defaultBudgetCfg t.actions := by
  rw [Fabric.budget_ok_iff]
  simp [resourceProperty]

/-- Independently accumulate spend in forward order for a replay check. -/
def replay (spent : Nat) : List Fabric.Action → Nat
  | [] => spent
  | .SendEmail _ :: rest => replay spent rest
  | .LogSpend usd :: rest => replay (spent + usd) rest

def deterministicProperty (t : Trace) : Bool := replay 0 t.actions == Fabric.total_spend t.actions

theorem replay_eq (spent : Nat) (xs : List Fabric.Action) :
    replay spent xs = spent + Fabric.total_spend xs := by
  induction xs generalizing spent with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [replay, Fabric.total_spend, ih, Nat.add_assoc]

/-- Execute the same capability relation that the policy proofs use.
The benchmark does not declare any additional tools or grants. -/
private instance (tool : Fabric.Tool) (a : Fabric.Action) :
    Decidable (Fabric.CanUse tool a) := by
  cases tool <;> cases a <;> unfold Fabric.CanUse <;> infer_instance

def capabilityProperty (t : Trace) : Bool :=
  t.actions.all (fun action => decide (Fabric.CanUse t.capability action))

theorem capability_iff (t : Trace) :
    capabilityProperty t = true ↔ ∀ a ∈ t.actions, Fabric.CanUse t.capability a := by
  simp only [capabilityProperty, List.all_eq_true, decide_eq_true_eq]

def sandboxProperty (t : Trace) : Bool :=
  match t.syscall with
  | .MemoryAlloc _ | .MemoryFree _ => true
  | _ => false

theorem sandbox_iff (t : Trace) :
    sandboxProperty t = true ↔ Fabric.AllowedSyscall t.syscall := by
  unfold sandboxProperty
  cases t.syscall <;> simp [Fabric.AllowedSyscall]

def runPropertyTest (name : String) (prop : Trace → Bool) (cfg : BenchConfig) : IO Unit := do
  let cases := casesFor cfg
  let failed := cases.filter fun t => !prop t
  IO.println s!"{name} tested {cases.length}, failed {failed.length}"
  if let some t := failed.head? then
    IO.println s!"First failure {repr t}\nReduced failure {repr (shrink t prop cfg.generator)}"

def runAllTests (cfg : BenchConfig) : IO Unit := do
  IO.println s!"Seed {cfg.seed.getD 0}, length bound {cfg.maxTraceLength}, depth {cfg.maxActionDepth}"
  IO.println s!"Distinct fixtures {distinctCount (casesFor cfg)} of {cfg.testCases}"
  for (name, prop) in [("Per-spend limit", validActionProperty),
      ("Public email fixture", privacyProperty), ("Cumulative budget", resourceProperty),
      ("Spend replay", deterministicProperty), ("Tool permission", capabilityProperty),
      ("Syscall permission", sandboxProperty)] do
    runPropertyTest name prop cfg

def main : IO Unit := runAllTests {}

end ProofBench
