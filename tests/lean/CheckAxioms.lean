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
  | `RolePolicy.Types => [`Fabric.Label.le_refl, `Fabric.Label.le_trans, `Fabric.Label.custom_le_iff]
  | `SampleSpec => [`Spec.budget_ok_iff]
  | `ReplayChunks => [`ReplayChunks.open_bounded, `ReplayChunks.events_intact,
      `ReplayChunks.bytes_conserved, `ReplayChunks.oversize_singleton]
  | `AdapterPolicy => [`AdapterPolicy.allowed_iff, `AdapterPolicy.epoch_matches,
      `AdapterPolicy.field_evidence_required, `AdapterPolicy.revocation_denies,
      `AdapterPolicy.shadow_preserves_epoch]
  | `AdapterSyscalls => [`AdapterSyscalls.separated, `AdapterSyscalls.separate_rules,
      `AdapterSyscalls.file_excludes_network]
  | `NIPrefixChecks => [`NIPrefixChecks.threshold, `NIPrefixChecks.local_bounds, `NIPrefixChecks.coherence]
  | `NIFirstOutput => [`NIFirstOutput.scan_iff, `NIFirstOutput.check_eq, `NIFirstOutput.check_order_independent]
  | `Policy => [`Fabric.soundness, `Fabric.completeness, `Fabric.permitD_denied_iff,
      `Fabric.read_denied_without_grant, `Fabric.field_access_evidence,
      `Fabric.NIPrefix.within_bounds_iff, `Fabric.NIPrefix.all_inputs_flow, `Fabric.ni_bridge,
      `Fabric.NIMonitor.check_prefixes_iff, `Fabric.NIMonitor.check_prefixes_sound,
      `Fabric.NIMonitor.checked_inputs_flow]
  | `ActionDSL => [`Fabric.evaluatePermission_iff, `Fabric.forbid_wins, `Fabric.deny_without_allow]
  | `ActionDSL.Safety => [`Fabric.ActionDSL.readonly_denies_write, `Fabric.ActionDSL.call_requires_tenant]
  | `ActionDSL.Extended => [`PF.ActionDSL.isAllowed_iff, `PF.ActionDSL.forbid_wins,
      `PF.ActionDSL.deny_without_allow]
  | `Budget => [`Fabric.thm_budget_ok_implies_total_spend_le, `Fabric.budget_append_iff]
  | `Capability => [`Fabric.forbidden_cannot_use, `Fabric.thm_allowed_implies_no_forbidden,
      `Fabric.thm_test_agent_2_allowed]
  | `Sandbox => [`Fabric.allowed_syscall_iff_wasi, `Fabric.syscall_trace_network_silence,
      `Fabric.valid_adapter_trace_safe, `Fabric.nonempty_valid_adapter_witness]
  | `PolicyTrace => [`Spec.traceSatisfiesPolicy_iff_allEventsSatisfyP, `Spec.checker_implies_policy]
  | `trace_props => [`TraceProps.test_shared_budget_exceeded]
  | `capability_props => [`CapabilityProps.test_can_use_forbidden_pairs]
  | `Runtime.MicroInterp => [`PF.Runtime.dfa_semantics_match]
  | `Runtime.Refinement => [`PF.Runtime.micro_refine_complete, `PF.Runtime.rejected_continuation,
      `PF.Runtime.compositional_refinement]
  | `Runtime.ResponseBound => [`PF.Runtime.ResponseBound.collect_sound]
  | `Runtime.WasiImports => [`PF.Runtime.WasiImports.blocked_iff, `PF.Runtime.WasiImports.passes_iff]
  | `Runtime.ExtendedAdapter => [`PF.Runtime.dfa_semantics_match_extended]
  | _ => []

/-- Check every theorem in the requested modules, including generated lemmas.
Missing imports and empty proof sets must never count as a successful check. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "expected Lean module names"
  initSearchPath (← findSysroot)
  let names := (args.takeWhile (· != "require")).map String.toName
  let extra := ((args.dropWhile (· != "require")).drop 1).map String.toName
  if names.isEmpty || (args.contains "require" && (extra.isEmpty || names.length != 1)) then
    throw <| IO.userError "require needs one module and at least one theorem"
  let env ← importModules (names.toArray.map fun name => { module := name }) {}
  for name in names do
    let some idx := env.getModuleIdx? name
      | throw <| IO.userError s!"missing module {name}"
    let mut pending := required name ++ extra
    let mut count := 0
    let mut state : CollectAxioms.State := {}
    for decl in env.header.moduleData[idx.toNat]!.constants do
      -- Restrict roots to the logical environment. Lean also emits unsafe
      -- compiler specializations. No dependency of a proof is filtered out.
      if decl.isUnsafe || decl.isPartial then continue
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
