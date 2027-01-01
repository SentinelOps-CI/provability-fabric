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
  | `Plan => [`validatePlan_iff, `thm_plan_sound, `thm_plan_prefix_closed, `thm_cap_transitive,
      `thm_label_security]
  | `Privacy => [`Fabric.thm_eps_accounting_accurate, `Fabric.privacy_admission_iff,
      `Fabric.privacy_ok_prefix, `Fabric.cumulative_eps_at, `Fabric.thm_cumulative_eps_monotone,
      `Fabric.zero_spend_counterexample]
  | `Redaction => [`Fabric.hasMarker_iff, `Fabric.redact_clean, `Fabric.redact_preserves_clean,
      `Fabric.thm_redact_idempotent, `Fabric.thm_trace_egress_safe]
  | `Invariants => [`invariant_preservation, `plan_validation_preserves_invariants,
      `cross_tenant_isolation, `privacy_budget_additive, `system_safety,
      `EgressCert.check_certificate_iff, `EgressCert.certificate_generation_correct,
      `EgressCert.certificate_integrity, `EgressCert.non_interference_composition,
      `EgressCert.egress_firewall_sound, `EgressCert.allowed_foreign_tag_rejected,
      `EgressCert.certificate_decision_examples]
  | `ActionDSL.Windows => [`PF.ActionDSL.sliding_window_monotone_bound,
      `PF.ActionDSL.sliding_window_tolerance, `PF.ActionDSL.sliding_window_prefix_closed,
      `PF.ActionDSL.sliding_window_clock_skew_safe, `PF.ActionDSL.sliding_window_clean,
      `PF.ActionDSL.sliding_window_update_iff]
  | `Runtime.BoundedFIFO => [`PF.Runtime.BoundedFIFO.full_rejection,
      `PF.Runtime.BoundedFIFO.step_valid, `PF.Runtime.BoundedFIFO.trace_valid,
      `PF.Runtime.BoundedFIFO.conservation, `PF.Runtime.BoundedFIFO.drain]
  | `Runtime.GrantLedger => [`PF.Runtime.GrantLedger.prune_preserves, `PF.Runtime.GrantLedger.preserved,
      `PF.Runtime.GrantLedger.replay_denied, `PF.Runtime.GrantLedger.admitted,
      `PF.Runtime.GrantLedger.bounded, `PF.Runtime.GrantLedger.never_again,
      `PF.Runtime.GrantLedger.at_most_once, `PF.Runtime.GrantLedger.expiry_and_rollback]
  | `Runtime.Signing => [`PF.Runtime.Signing.binding, `PF.Runtime.Signing.dispatch_safe,
      `PF.Runtime.Signing.spent_persists, `PF.Runtime.Signing.dispatch_once,
      `PF.Runtime.Signing.stale_pin_denied, `PF.Runtime.Signing.publication_safe,
      `PF.Runtime.Signing.excluded, `PF.Runtime.Signing.history_unique, `PF.Runtime.Signing.cutover]
  | `Runtime.Release => [`PF.Runtime.Release.metrics_iff, `PF.Runtime.Release.eligible_iff,
      `PF.Runtime.Release.one_miss_blocks]
  | `FIFOSlot => [`PF.FIFOSlot.conservation, `PF.FIFOSlot.balanced_unlocked,
      `PF.FIFOSlot.stalled_owner, `PF.FIFOSlot.next_wins_after_release,
      `PF.FIFOSlot.recheck_current]
  | `TimingEvidence => [`PF.TimingEvidence.recorded_population, `PF.TimingEvidence.recorded_block,
      `PF.TimingEvidence.boundary]
  | `Runtime.Schedule => [`PF.Runtime.linearize_mem, `PF.Runtime.sgeq_linearization_preserves_order,
      `PF.Runtime.linearize_index_order, `PF.Runtime.linearize_stable,
      `PF.Runtime.scheduler_deterministic, `PF.Runtime.two_queue_fifo_preservation,
      `PF.Runtime.scheduler_session_filter]
  | `Delta.Typing => [`PF.Delta.declassification_preserves_security, `PF.Delta.public_cannot_downgrade,
      `PF.Delta.Chain.strict_downgrade, `PF.Delta.well_formed_lattice_no_cycles,
      `PF.Delta.Chain.permitted_of_transitive, `PF.Delta.sample_well_formed,
      `PF.Delta.sample_chain_without_shortcut]
  | `GenTrace => [`GenTrace.traceAt_bounded, `GenTrace.finder_sound, `GenTrace.shrink_preserves_failure]
  | `ProofBench => [`ProofBench.benchmarkCase_bounded, `ProofBench.cases_count, `ProofBench.resource_iff, `ProofBench.replay_eq,
      `ProofBench.capability_iff, `ProofBench.sandbox_iff]
  | `gentrace_spec => [`GenTraceSpec.seeded_case, `GenTraceSpec.per_action_not_cumulative]
  | `ART => [`Fabric.ARTChecks.admitted_iff, `Fabric.ARTChecks.thm_budget_ok,
      `Fabric.ARTChecks.thm_privacy_ok, `Fabric.ARTChecks.thm_capability_ok,
      `Fabric.ARTChecks.thm_composition_ok, `Fabric.ARTChecks.spam_bound,
      `Fabric.ARTChecks.separate_budgets_insufficient, `Fabric.ARTChecks.separate_charges_insufficient]
  | `LabelerGen => [`PF.LabelerGen.applyTaintRule_iff, `PF.LabelerGen.appended_rule,
      `PF.LabelerGen.visit_self, `PF.LabelerGen.visit_array_entry, `PF.LabelerGen.visit_object_entry,
      `PF.LabelerGen.validateLabelerConfig_iff, `PF.LabelerGen.labeler_preserves_path_structure,
      `PF.LabelerGen.labeler_deterministic]
  | `BucketMap => [`BucketMap.routed_lookup, `BucketMap.unique, `BucketMap.read_after_put,
      `BucketMap.read_after_erase, `BucketMap.collision_put, `BucketMap.collision_erase]
  | `CertWire => [`CertWire.size, `CertWire.bounded, `CertWire.roundtrip, `CertWire.fits]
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
