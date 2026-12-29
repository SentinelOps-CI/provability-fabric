/-
SPDX-License-Identifier: Apache-2.0
Check compiled declarations using the dependency traversal behind Lean 4.7's
#print axioms. Run in separate environments for packages sharing module names.
-/
import Lean.Elab.Print

open Lean Lean.Elab.Command

/-- Generated lemmas also count as theorem declarations. Require the central
results explicitly to detect deletion or replacement by an assumption. -/
private def required (name : Name) : List Name :=
  match name with
  | `Policy => [`Fabric.soundness, `Fabric.completeness, `Fabric.permitD_denied_iff,
      `Fabric.read_denied_without_grant, `Fabric.field_access_evidence]
  | `ActionDSL => [`Fabric.evaluatePermission_iff, `Fabric.forbid_wins, `Fabric.deny_without_allow]
  | `ActionDSL.Safety => [`Fabric.ActionDSL.readonly_denies_write, `Fabric.ActionDSL.call_requires_tenant]
  | `ActionDSL.Extended => [`PF.ActionDSL.isAllowed_iff, `PF.ActionDSL.forbid_wins,
      `PF.ActionDSL.deny_without_allow]
  | `Budget => [`Fabric.thm_budget_ok_implies_total_spend_le, `Fabric.budget_append_iff]
  | `Runtime.MicroInterp => [`PF.Runtime.dfa_semantics_match]
  | `Runtime.Refinement => [`PF.Runtime.micro_refine_complete, `PF.Runtime.rejected_continuation,
      `PF.Runtime.compositional_refinement]
  | `Runtime.ResponseBound => [`PF.Runtime.ResponseBound.collect_sound]
  | `Runtime.ExtendedAdapter => [`PF.Runtime.dfa_semantics_match_extended]
  | _ => []

/-- Check every theorem in the requested modules, including generated lemmas.
Missing imports and empty proof sets must never count as a successful check. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "expected Lean module names"
  initSearchPath (← findSysroot)
  let names := args.map String.toName
  let env ← importModules (names.toArray.map fun name => { module := name }) {}
  for name in names do
    let some idx := env.getModuleIdx? name
      | throw <| IO.userError s!"missing module {name}"
    let mut pending := required name
    let mut count := 0
    let mut state : CollectAxioms.State := {}
    for decl in env.header.moduleData[idx.toNat]!.constants do
      -- The compiler also emits internal declarations for specializations.
      -- Use the actual dependency graph of each theorem, as #print axioms does.
      if let .thmInfo _ := decl then
        pending := pending.erase decl.name
        count := count + 1
        let (_, next) := ((CollectAxioms.collect decl.name).run env).run state
        for ax in next.axioms do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throw <| IO.userError s!"{name}: {decl.name} depends on unexpected axiom {ax}"
        state := next
    unless pending.isEmpty do throw <| IO.userError s!"{name}: missing theorems {pending}"
    if count == 0 then throw <| IO.userError s!"no theorems in {name}"
    IO.println s!"{name}: checked {count} theorem declarations, axioms {state.axioms}"
