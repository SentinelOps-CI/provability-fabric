-- SPDX-License-Identifier: Apache-2.0
/-! Plan DSL and Policy Kernel formalization -/

/-- Capability identifiers -/
inductive Capability where
  | ReadDocs
  | SendEmail
  | LogSpend
  | NetworkCall
  | FileAccess
  | DatabaseQuery
  deriving DecidableEq

/-- Tool identifiers -/
inductive Tool where
  | RetrieveDocuments
  | SendEmail
  | LogSpend
  | NetworkCall
  | ReadFile
  | QueryDatabase

/-- Label for data classification -/
inductive Label where
  | Public
  | Private
  | Confidential
  | Financial
  | PII
  | Secret
  deriving DecidableEq

/-- Plan step with tool call and constraints -/
structure PlanStep where
  tool : Tool
  caps_required : List Capability
  labels_in : List Label
  labels_out : List Label

/-- Plan constraints -/
structure PlanConstraints where
  budget_limit : Nat
  pii_allowed : Bool
  dp_epsilon : Float
  dp_delta : Float
  latency_max : Float

/-- Complete plan structure -/
structure Plan where
  plan_id : String
  tenant : String
  subject_caps : List Capability
  steps : List PlanStep
  constraints : PlanConstraints
  system_prompt_hash : String

/-- Subject with capabilities -/
structure Subject where
  id : String
  caps : List Capability

/-- Kernel validation result -/
inductive KernelResult where
  | Valid
  | Invalid (reason : String)

/-- Policy kernel that validates plans -/
def PolicyKernel := Plan → Subject → KernelResult

/-- Check if subject has a capability -/
def hasCapability (subject : Subject) (cap : Capability) : Bool :=
  cap ∈ subject.caps

/-- Get required capabilities for a tool -/
def getRequiredCaps (tool : Tool) : List Capability :=
  match tool with
  | Tool.RetrieveDocuments => [Capability.ReadDocs]
  | Tool.SendEmail => [Capability.SendEmail]
  | Tool.LogSpend => [Capability.LogSpend]
  | Tool.NetworkCall => [Capability.NetworkCall]
  | Tool.ReadFile => [Capability.FileAccess]
  | Tool.QueryDatabase => [Capability.DatabaseQuery]

/-- A step's supplied list can add restrictions. It cannot remove the
requirements attached to the tool itself. -/
def hasRequiredCaps (subject : Subject) (step : PlanStep) : Bool :=
  step.caps_required.all (hasCapability subject) &&
  (getRequiredCaps step.tool).all (hasCapability subject)

def checkFlow (available : List Label) : List PlanStep → Bool
  | [] => true
  | step :: rest =>
    step.labels_in.all (fun l => l ∈ available) &&
    checkFlow (available ++ step.labels_out) rest

def validateLabelFlow := checkFlow []

/-- Validate plan constraints -/
def validateConstraints (constraints : PlanConstraints) : Bool :=
  constraints.budget_limit > 0 &&
  constraints.dp_epsilon >= 0.0 &&
  constraints.dp_epsilon <= 10.0 &&
  constraints.dp_delta >= 0.0 &&
  constraints.dp_delta <= 0.00001 &&
  constraints.latency_max > 0.0

/-- Kernel validation implementation -/
def validatePlan (plan : Plan) (subject : Subject) : KernelResult :=
  -- Check if subject has all required capabilities
  let caps_valid := plan.steps.all (hasRequiredCaps subject)
  if ¬caps_valid then
    KernelResult.Invalid "Missing required capabilities"
  else
    -- Check label flow
    let flow_valid := validateLabelFlow plan.steps
    if ¬flow_valid then
      KernelResult.Invalid "Invalid label flow"
    else
      -- Check constraints
      let constraints_valid := validateConstraints plan.constraints
      if ¬constraints_valid then
        KernelResult.Invalid "Invalid constraints"
      else
        KernelResult.Valid

/-- Safe trace: all actions are allowed by capabilities -/
inductive SafeTrace where
  | Empty
  | Cons (action : Tool) (rest : SafeTrace)

/-- Check if a trace is safe for a subject -/
def isSafeTrace (trace : SafeTrace) (subject : Subject) : Bool :=
  match trace with
  | SafeTrace.Empty => true
  | SafeTrace.Cons action rest =>
    let action_caps := getRequiredCaps action
    let has_caps := action_caps.all (hasCapability subject)
    has_caps && isSafeTrace rest subject

def executeSteps : List PlanStep → SafeTrace
  | [] => .Empty
  | step :: rest => .Cons step.tool (executeSteps rest)

def executePlan (plan : Plan) : SafeTrace := executeSteps plan.steps

theorem validatePlan_iff (plan : Plan) (subject : Subject) :
    validatePlan plan subject = KernelResult.Valid ↔
      plan.steps.all (hasRequiredCaps subject) = true ∧
      validateLabelFlow plan.steps = true ∧ validateConstraints plan.constraints = true := by
  unfold validatePlan
  cases h : plan.steps.all (hasRequiredCaps subject) <;>
    cases f : validateLabelFlow plan.steps <;>
    cases c : validateConstraints plan.constraints <;> simp [h, f, c]

theorem steps_safe (steps : List PlanStep) (subject : Subject)
    (ok : steps.all (hasRequiredCaps subject) = true) :
    isSafeTrace (executeSteps steps) subject = true := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    have caps := (Bool.and_eq_true _ _).mp ok.1
    simp [executeSteps, isSafeTrace, caps.2, ih ok.2]

theorem thm_plan_sound (plan : Plan) (subject : Subject)
    (ok : validatePlan plan subject = KernelResult.Valid) :
    isSafeTrace (executePlan plan) subject = true :=
  steps_safe _ _ ((validatePlan_iff _ _).mp ok).1

private theorem flow_split (xs ys : List PlanStep) (available : List Label) :
    checkFlow available (xs ++ ys) = true ↔
    checkFlow available xs = true ∧ checkFlow (available ++ xs.bind PlanStep.labels_out) ys = true := by
  induction xs generalizing available with
  | nil => simp [checkFlow]
  | cons step rest ih =>
    simp [checkFlow, ih, List.bind, List.append_assoc, and_assoc]

/-- Prefix means the initial segment in execution order. An arbitrary subset
can omit an earlier step that produced a required label. -/
theorem thm_plan_prefix_closed (plan : Plan) (subject : Subject)
    (ok : validatePlan plan subject = KernelResult.Valid)
    (xs ys : List PlanStep) (split : plan.steps = xs ++ ys) :
    validatePlan { plan with steps := xs } subject = KernelResult.Valid := by
  obtain ⟨caps, flow, constraints⟩ := (validatePlan_iff _ _).mp ok
  rw [split, List.all_eq_true] at caps
  rw [split] at flow
  refine (validatePlan_iff _ _).mpr ⟨?_, ((flow_split xs ys []).mp flow).1, constraints⟩
  exact List.all_eq_true.mpr fun x hx => caps x (List.mem_append_of_mem_left ys hx)

/-- Extending the subject's grants preserves validation. -/
theorem thm_cap_transitive (plan : Plan) (s t : Subject)
    (extendsCaps : ∀ c ∈ s.caps, c ∈ t.caps)
    (ok : validatePlan plan s = KernelResult.Valid) :
    validatePlan plan t = KernelResult.Valid := by
  obtain ⟨caps, other⟩ := (validatePlan_iff _ _).mp ok
  have lift (cs : List Capability) (h : cs.all (hasCapability s) = true) :
      cs.all (hasCapability t) = true := by
    simp only [List.all_eq_true, hasCapability, decide_eq_true_eq] at h ⊢
    exact fun c hc => extendsCaps c (h c hc)
  apply (validatePlan_iff _ _).mpr
  refine ⟨List.all_eq_true.mpr (fun step mem => ?_), other⟩
  have h := List.all_eq_true.mp caps step mem
  simp only [hasRequiredCaps, Bool.and_eq_true] at h ⊢
  exact ⟨lift _ h.1, lift _ h.2⟩

/-- Availability only. A label must have appeared in the output of a
strictly earlier step. This makes no claim about the step's data content. -/
theorem thm_label_security (xs ys : List PlanStep) (step : PlanStep)
    (flow : validateLabelFlow (xs ++ step :: ys) = true) :
    ∀ label ∈ step.labels_in, label ∈ xs.bind PlanStep.labels_out := by
  have h := ((flow_split xs (step :: ys) []).mp flow).2
  simp only [List.nil_append, checkFlow, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at h
  exact h.1

example : hasRequiredCaps ⟨"s", []⟩ ⟨.ReadFile, [], [], []⟩ = false := by decide
example : hasRequiredCaps ⟨"s", [.FileAccess]⟩ ⟨.ReadFile, [], [], []⟩ = true := by decide
