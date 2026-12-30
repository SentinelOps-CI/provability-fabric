-- SPDX-License-Identifier: Apache-2.0
import Plan
import Redaction

/- A trace records the actual tool, tenant, approval ID, declared outputs
and an exact charge in units of 1/20 epsilon. The relationship between
observations and a running service is a separate obligation. -/
abbrev Tenant := String

structure TraceAction where
  action_id : String
  tool : Tool
  input_data : List String := []
  output_data : List String := []
  privacy_epsilon : Nat := 0

def cap_allows_action (cap : Capability) (a : TraceAction) : Prop :=
  cap ∈ getRequiredCaps a.tool

inductive ActionTrace where
  | Empty
  | Cons (tenant : Tenant) (action : TraceAction) (rest : ActionTrace)

def tenant_of_trace : ActionTrace → List Tenant
  | .Empty => []
  | .Cons t _ rest => t :: tenant_of_trace rest

def actions_of_trace : ActionTrace → List TraceAction
  | .Empty => []
  | .Cons _ a rest => a :: actions_of_trace rest

def inputs_of_trace : ActionTrace → List String
  | .Empty => []
  | .Cons _ a rest => a.input_data ++ inputs_of_trace rest

def outputs_of_trace : ActionTrace → List String
  | .Empty => []
  | .Cons _ a rest => a.output_data ++ outputs_of_trace rest

def is_pii := Fabric.hasMarker

def emits (a : TraceAction) (d : String) : Bool := d ∈ a.output_data

private theorem mem_concat {α : Type} {x : α} (xs ys : List α)
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact .inr h
  | cons y rest ih =>
    cases List.mem_cons.mp h with
    | inl eq => exact .inl (List.mem_cons.mpr (.inl eq))
    | inr later =>
      exact (ih later).imp_left fun hx => List.mem_cons.mpr (.inr hx)

theorem mem_outputs_of_trace (trace : ActionTrace) (data : String)
    (h : data ∈ outputs_of_trace trace) :
    ∃ action ∈ actions_of_trace trace, emits action data = true := by
  induction trace with
  | Empty => contradiction
  | Cons t a rest ih =>
    rcases mem_concat a.output_data (outputs_of_trace rest) h with here | later
    · exact ⟨a, .head _, decide_eq_true here⟩
    · obtain ⟨b, hb, out⟩ := ih later
      exact ⟨b, .tail _ hb, out⟩

def eps_of_trace : ActionTrace → Nat
  | .Empty => 0
  | .Cons _ a rest => a.privacy_epsilon + eps_of_trace rest

/-- Single-tenant traces. This is a label invariant on a supplied trace. -/
def non_interference (trace : ActionTrace) : Prop :=
  ∀ x ∈ tenant_of_trace trace, ∀ y ∈ tenant_of_trace trace, x = y

def capability_soundness (trace : ActionTrace) (caps : List Capability) : Prop :=
  ∀ a ∈ actions_of_trace trace, ∀ c, cap_allows_action c a → c ∈ caps

def plan_separation (trace : ActionTrace) (approvals : List String) : Prop :=
  ∀ a ∈ actions_of_trace trace, a.action_id ∈ approvals

def pii_egress_protection (trace : ActionTrace) : Prop :=
  ∀ a ∈ actions_of_trace trace, ∀ d, emits a d → ¬ is_pii d

def dp_bound (trace : ActionTrace) (limit : Nat) : Prop := eps_of_trace trace ≤ limit

structure system_invariant (trace : ActionTrace) (caps : List Capability)
    (approvals : List String) (limit : Nat) : Prop where
  tenant : non_interference trace
  capabilities : capability_soundness trace caps
  approval : plan_separation trace approvals
  outputs : pii_egress_protection trace
  budget : dp_bound trace limit

theorem empty_trace_invariant (caps : List Capability) (approvals : List String) (limit : Nat) :
    system_invariant .Empty caps approvals limit := by
  constructor <;> simp [non_interference, capability_soundness, plan_separation,
    pii_egress_protection, dp_bound, eps_of_trace, actions_of_trace, tenant_of_trace]

variable {trace : ActionTrace} {caps : List Capability} {approvals : List String} {limit : Nat}

theorem invariant_preservation (a : TraceAction) (tenant : Tenant)
    (h : system_invariant trace caps approvals limit)
    (authorized : ∀ c, cap_allows_action c a → c ∈ caps)
    (approved : a.action_id ∈ approvals)
    (clean : ∀ d, emits a d → ¬ is_pii d)
    (budget : a.privacy_epsilon + eps_of_trace trace ≤ limit)
    (same : ∀ t ∈ tenant_of_trace trace, t = tenant) :
    system_invariant (.Cons tenant a trace) caps approvals limit := by
  have eq (t : Tenant) (ht : t ∈ tenant :: tenant_of_trace trace) : t = tenant :=
    (List.mem_cons.mp ht).elim id (same t)
  refine ⟨fun x hx y hy => (eq x hx).trans (eq y hy).symm, ?_, ?_, ?_, budget⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | tail
    · exact authorized
    · exact h.capabilities b tail
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | tail
    · exact approved
    · exact h.approval b tail
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | tail
    · exact clean
    · exact h.outputs b tail

/-- A validated plan supplies the intrinsic capability check for a recorded
step. The caller still supplies the approval, output, budget and tenant facts.
The result extends this trace by this event, including for nonempty histories. -/
theorem plan_validation_preserves_invariants (plan : Plan) (subject : Subject)
    (step : PlanStep) (a : TraceAction)
    (valid : validatePlan plan subject = .Valid) (member : step ∈ plan.steps)
    (tool : a.tool = step.tool) (binding : a.action_id = plan.plan_id)
    (approved : plan.plan_id ∈ approvals)
    (h : system_invariant trace subject.caps approvals limit)
    (clean : ∀ d, emits a d → ¬ is_pii d)
    (budget : a.privacy_epsilon + eps_of_trace trace ≤ limit)
    (same : ∀ t ∈ tenant_of_trace trace, t = plan.tenant) :
    system_invariant (.Cons plan.tenant a trace) subject.caps approvals limit := by
  apply invariant_preservation _ _ h _ (binding.symm ▸ approved) clean budget same
  have stepCaps := List.all_eq_true.mp ((validatePlan_iff _ _).mp valid).1 step member
  have required := (Bool.and_eq_true _ _).mp stepCaps
  intro c hc
  unfold cap_allows_action at hc
  rw [tool] at hc
  exact of_decide_eq_true (List.all_eq_true.mp required.2 c hc)

theorem cross_tenant_isolation (h : system_invariant trace caps approvals limit)
    {x y : Tenant} (mem : x ∈ tenant_of_trace trace) (ne : x ≠ y) : y ∉ tenant_of_trace trace :=
  fun hy => ne (h.tenant x mem y hy)

theorem capability_monotonic {larger : List Capability} (subset : ∀ c ∈ caps, c ∈ larger)
    (h : system_invariant trace caps approvals limit) :
    system_invariant trace larger approvals limit :=
  { h with capabilities := fun a ha c hc => subset c (h.capabilities a ha c hc) }

def append_traces : ActionTrace → ActionTrace → ActionTrace
  | .Empty, ys => ys
  | .Cons t a xs, ys => .Cons t a (append_traces xs ys)

theorem privacy_budget_additive (xs ys : ActionTrace) :
    eps_of_trace (append_traces xs ys) = eps_of_trace xs + eps_of_trace ys := by
  induction xs with
  | Empty => simp [append_traces, eps_of_trace]
  | Cons _ a _ ih => simp [append_traces, eps_of_trace, ih, Nat.add_assoc]

theorem system_safety (h : system_invariant trace caps approvals limit) :
    non_interference trace ∧
    (∀ d ∈ outputs_of_trace trace, ¬ Fabric.IsPII d) ∧ eps_of_trace trace ≤ limit := by
  refine ⟨h.tenant, ?_, h.budget⟩
  intro d hd
  obtain ⟨a, ha, out⟩ := mem_outputs_of_trace trace d hd
  exact fun found => h.outputs a ha d out ((Fabric.hasMarker_iff d).mpr found)

namespace EgressCert

/- This model checks recorded labels, plan identifiers and a caller-supplied
policy identifier. It assumes complete, accurate metadata. Neither issuer
authenticity nor information flow through unlabelled payloads is established. -/

inductive CertLabel where
  | tenant (name : String)
  | pii (kind : String)
  | confidential
  | public
  | internal
  deriving DecidableEq

structure CertPlan where
  plan_id : String
  tenant : String
  allowed_labels : List CertLabel
  input_labels : List CertLabel
  output_labels : List CertLabel
  deriving DecidableEq

structure Certificate where
  cert_id : String
  plan_id : String
  non_interference : String
  influencing_labels : List CertLabel
  policy_hash : String
  deriving DecidableEq

def label_containment (plan : CertPlan) : Prop :=
  ∀ label ∈ plan.output_labels, label ∈ plan.allowed_labels

/-- Only explicit tenant tags establish ownership in this model. -/
def tenant_scoped (tenant : String) (labels : List CertLabel) : Prop :=
  ∀ owner, CertLabel.tenant owner ∈ labels → owner = tenant

def tenant_isolation (plan : CertPlan) : Prop :=
  tenant_scoped plan.tenant plan.input_labels ∧ tenant_scoped plan.tenant plan.output_labels

def plan_binding (plan : CertPlan) (cert : Certificate) : Prop :=
  cert.plan_id = plan.plan_id ∧ cert.influencing_labels = plan.output_labels

def policy_consistency (cert : Certificate) (current : String) : Prop :=
  current ≠ "" ∧ cert.policy_hash = current ∧ cert.non_interference = "passed"

def non_interference_sound (plan : CertPlan) (cert : Certificate) : Prop :=
  (∀ label ∈ cert.influencing_labels, label ∈ plan.allowed_labels) ∧
  tenant_scoped plan.tenant cert.influencing_labels

def valid_plan (plan : CertPlan) : Prop :=
  plan.plan_id ≠ "" ∧ plan.tenant ≠ "" ∧ label_containment plan ∧ tenant_isolation plan

def check_scope (tenant : String) (labels : List CertLabel) : Bool :=
  labels.all fun label => match label with
    | .tenant owner => decide (owner = tenant)
    | _ => true

theorem check_scope_iff (tenant : String) (labels : List CertLabel) :
    check_scope tenant labels = true ↔ tenant_scoped tenant labels := by
  unfold check_scope
  rw [List.all_eq_true]
  constructor
  · intro h owner member
    exact of_decide_eq_true (h (.tenant owner) member)
  · intro h label member
    cases label with
    | tenant owner => exact decide_eq_true (h owner member)
    | _ => rfl

def check_plan (plan : CertPlan) : Bool :=
  decide (plan.plan_id ≠ "") && decide (plan.tenant ≠ "") &&
  plan.output_labels.all (fun l => decide (l ∈ plan.allowed_labels)) &&
  check_scope plan.tenant plan.input_labels && check_scope plan.tenant plan.output_labels

theorem check_plan_iff (plan : CertPlan) :
    check_plan plan = true ↔ valid_plan plan := by
  simp only [check_plan, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    check_scope_iff, valid_plan, label_containment, tenant_isolation, and_assoc]

/-- Compare the complete ordered output list, including any repeated labels. -/
def check_certificate (plan : CertPlan) (cert : Certificate) (current : String) : Bool :=
  check_plan plan && decide (cert.plan_id = plan.plan_id) &&
  decide (cert.influencing_labels = plan.output_labels) &&
  decide (current ≠ "") && decide (cert.policy_hash = current) &&
  decide (cert.non_interference = "passed")

theorem check_certificate_iff (plan : CertPlan) (cert : Certificate) (current : String) :
    check_certificate plan cert current = true ↔
      valid_plan plan ∧ plan_binding plan cert ∧ policy_consistency cert current := by
  simp only [check_certificate, Bool.and_eq_true, check_plan_iff, decide_eq_true_eq,
    plan_binding, policy_consistency, and_assoc]

def generated_certificate (plan : CertPlan) (current : String) : Certificate :=
  { cert_id := plan.plan_id ++ "-gen"
    plan_id := plan.plan_id
    non_interference := if check_plan plan && decide (current ≠ "") then "passed" else "failed"
    influencing_labels := plan.output_labels
    policy_hash := current }

theorem certificate_generation_correct (plan : CertPlan) (current : String) :
    check_certificate plan (generated_certificate plan current) current = true ↔
      valid_plan plan ∧ current ≠ "" := by
  rw [check_certificate_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.2.1⟩
  · rintro ⟨valid, nonempty⟩
    refine ⟨valid, ⟨rfl, rfl⟩, nonempty, rfl, ?_⟩
    simp [generated_certificate, (check_plan_iff plan).mpr valid, nonempty]

/-- Matching identifiers determine a unique plan only within a registry
that resolves each identifier to one authoritative record. -/
theorem certificate_integrity (lookup : String → Option CertPlan)
    (plan other : CertPlan) (cert : Certificate) (current : String)
    (registered : lookup plan.plan_id = some plan)
    (registered' : lookup other.plan_id = some other)
    (ok : check_certificate plan cert current = true)
    (ok' : check_certificate other cert current = true) : plan = other := by
  have id := ((check_certificate_iff _ _ _).mp ok).2.1.1
  have id' := ((check_certificate_iff _ _ _).mp ok').2.1.1
  rw [← id] at registered
  rw [← id'] at registered'
  exact Option.some.inj (registered.symm.trans registered')

/-- Allow-list membership alone cannot exclude a foreign tenant tag. -/
theorem label_containment_implies_tenant_isolation (plan : CertPlan)
    (inputs : tenant_scoped plan.tenant plan.input_labels)
    (allowed : tenant_scoped plan.tenant plan.allowed_labels)
    (contained : label_containment plan) : tenant_isolation plan := by
  exact ⟨inputs, fun owner h => allowed owner (contained _ h)⟩

theorem egress_certificate_sound (cert : Certificate) (plan : CertPlan) (current : String)
    (ok : check_certificate plan cert current = true) :
    label_containment plan ∧ tenant_isolation plan :=
  ((check_certificate_iff _ _ _).mp ok).1.2.2

theorem non_interference_main (plan : CertPlan) (cert : Certificate) (current : String)
    (ok : check_certificate plan cert current = true) : non_interference_sound plan cert := by
  have valid := (check_certificate_iff _ _ _).mp ok
  unfold non_interference_sound
  rw [valid.2.1.2]
  exact ⟨valid.1.2.2.1, valid.1.2.2.2.2⟩

theorem policy_hash_verification (plan : CertPlan) (cert : Certificate) (current : String)
    (changed : cert.policy_hash ≠ current) : check_certificate plan cert current = false := by
  simp [check_certificate, changed]

/-- Forwarding may remove labels. It must not introduce new labels, and
the receiver must accept the relevant upstream classifications. -/
def forwards (src dst : CertPlan) : Prop :=
  src.output_labels = dst.input_labels ∧
  (∀ l ∈ dst.output_labels, l ∈ dst.input_labels) ∧
  (∀ l ∈ src.allowed_labels, l ∈ dst.allowed_labels)

theorem label_flow_monotonicity (src dst : CertPlan) (flow : forwards src dst)
    (contained : label_containment src) : label_containment dst := by
  intro l out
  have input := flow.2.1 l out
  rw [← flow.1] at input
  exact flow.2.2 l (contained l input)

theorem transitive_non_interference (p q r : CertPlan)
    (pq : forwards p q) (qr : forwards q r)
    (contained : label_containment p) : label_containment r :=
  label_flow_monotonicity q r qr (label_flow_monotonicity p q pq contained)

/-- Two plans belonging to different tenants cannot share a tenant tag
between a certified output and a certified input. -/
theorem non_interference_composition (p q : CertPlan) (c d : Certificate) (current : String)
    (left : check_certificate p c current = true)
    (right : check_certificate q d current = true) (different : p.tenant ≠ q.tenant)
    (owner : String) (out : CertLabel.tenant owner ∈ c.influencing_labels) :
    CertLabel.tenant owner ∉ q.input_labels := by
  intro input
  have hp := (non_interference_main p c current left).2 owner out
  have hq := (egress_certificate_sound d q current right).2.1 owner input
  exact different (hp.symm.trans hq)

/-- The runtime must account for every actual output label. -/
theorem egress_firewall_sound (plan : CertPlan) (cert : Certificate) (current : String)
    (observed : List CertLabel) (ok : check_certificate plan cert current = true)
    (covered : ∀ l ∈ observed, l ∈ cert.influencing_labels) :
    (∀ l ∈ observed, l ∈ plan.allowed_labels) ∧ tenant_scoped plan.tenant observed := by
  have sound := non_interference_main plan cert current ok
  exact ⟨fun l h => sound.1 l (covered l h), fun owner h => sound.2 owner (covered _ h)⟩

/-- Omitting or adding output labels invalidates an otherwise matching verdict. -/
theorem label_containment_preservation (plan : CertPlan) (cert : Certificate) (current : String)
    (mismatch : cert.influencing_labels ≠ plan.output_labels) :
    check_certificate plan cert current = false := by
  simp [check_certificate, mismatch]

/-- A foreign tenant tag remains disallowed even if the allow-list includes it. -/
theorem allowed_foreign_tag_rejected :
    let plan : CertPlan := ⟨"p", "a", [.tenant "b"], [.tenant "a"], [.tenant "b"]⟩
    label_containment plan ∧ check_plan plan = false := by
  constructor
  · intro l h
    exact h
  · decide

/-- Exercise the executable check on a valid plan and three inconsistent records. -/
theorem certificate_decision_examples :
    let plan : CertPlan := ⟨"p", "a", [.tenant "a"], [.tenant "a"], [.tenant "a"]⟩
    let cert := generated_certificate plan "v1"
    check_certificate plan cert "v1" = true ∧
    check_certificate plan { cert with plan_id := "q" } "v1" = false ∧
    check_certificate plan { cert with influencing_labels := [] } "v1" = false ∧
    check_certificate plan cert "v2" = false := by
  decide

end EgressCert
