/-
SPDX-License-Identifier: Apache-2.0
Copyright 2025 Provability-Fabric Contributors
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import RolePolicy.Types

namespace Fabric

/-- This predicate currently implements label dominance only. There is no
attribute-based exception in the field policy. -/
def flowsOrDeclassified (user_label doc_label : Label) (attributes : List (String × String)) : Bool :=
  doc_label.flowsTo user_label

/-- Check if user can read a specific field -/
def CanReadField (u : Principal) (doc : DocId) (path : List String) (γ : Ctx) (world : World α) (w : α) : Prop :=
  match world.getMeta w doc with
  | some meta =>
    -- Check basic read permission
    (u.roles.contains "reader" ∨ u.roles.contains "admin" ∨
     (u.roles.contains "owner" && u.org == meta.owner.org)) ∧
    -- Check label flow
    match world.getFieldLabel w doc path with
    | some field_label => flowsOrDeclassified (Label.Internal) field_label γ.attributes
    | none => false
  | none => false

/-- Check if user can write to a specific field -/
def CanWriteField (u : Principal) (doc : DocId) (path : List String) (γ : Ctx) (world : World α) (w : α) : Prop :=
  match world.getMeta w doc with
  | some meta =>
    -- Check basic write permission
    (u.roles.contains "writer" ∨ u.roles.contains "admin" ∨
     (u.roles.contains "owner" && u.org == meta.owner.org)) ∧
    -- Check label flow for write
    match world.getFieldLabel w doc path with
    | some field_label => flowsOrDeclassified (Label.Internal) field_label γ.attributes
    | none => false
  | none => false

/-- Permission proposition -/
def Permit (u : Principal) (a : Action) (γ : Ctx) : Prop :=
  match a with
  | Action.Call tool =>
    -- Tool access control
    match tool with
    | Tool.SendEmail => u.roles.contains "email_user" ∨ u.roles.contains "admin"
    | Tool.LogSpend => u.roles.contains "finance_user" ∨ u.roles.contains "admin"
    | Tool.LogAction => u.roles.contains "logger" ∨ u.roles.contains "admin"
    | Tool.NetworkCall => u.roles.contains "network_user" ∨ u.roles.contains "admin"
    | Tool.FileRead => u.roles.contains "file_user" ∨ u.roles.contains "admin"
    | Tool.FileWrite => u.roles.contains "file_writer" ∨ u.roles.contains "admin"
    | Tool.Custom _ => u.roles.contains "admin"
  | Action.Read _ _ =>
    -- Parentheses match `permitD` (left-assoc `||` with grouped owner clause).
    (u.roles.contains "reader" ∨ u.roles.contains "admin") ∨
      (u.roles.contains "owner" ∧ u.org == "owner_org")
  | Action.Write _ _ =>
    (u.roles.contains "writer" ∨ u.roles.contains "admin") ∨
      (u.roles.contains "owner" ∧ u.org == "owner_org")
  | Action.Grant _ _ =>
    -- Grant permission (only admins can grant)
    u.roles.contains "admin"

/-- Executable permission decider -/
def permitD (u : Principal) (a : Action) (γ : Ctx) : Bool :=
  match a with
  | Action.Call tool =>
    match tool with
    | Tool.SendEmail => u.roles.contains "email_user" || u.roles.contains "admin"
    | Tool.LogSpend => u.roles.contains "finance_user" || u.roles.contains "admin"
    | Tool.LogAction => u.roles.contains "logger" || u.roles.contains "admin"
    | Tool.NetworkCall => u.roles.contains "network_user" || u.roles.contains "admin"
    | Tool.FileRead => u.roles.contains "file_user" || u.roles.contains "admin"
    | Tool.FileWrite => u.roles.contains "file_writer" || u.roles.contains "admin"
    | Tool.Custom _ => u.roles.contains "admin"
  | Action.Read _ _ =>
    (u.roles.contains "reader" || u.roles.contains "admin") ||
      (u.roles.contains "owner" && u.org == "owner_org")
  | Action.Write _ _ =>
    (u.roles.contains "writer" || u.roles.contains "admin") ||
      (u.roles.contains "owner" && u.org == "owner_org")
  | Action.Grant _ _ =>
    u.roles.contains "admin"

/-- Check if a prefix violates non-interference -/
def NIPrefix.violates_ni (pfx : NIPrefix) : Prop :=
  (∃ (event : NIEvent), List.Mem event pfx.events ∧
    ∃ (input_label : Label), List.Mem input_label event.input_labels ∧
      ¬input_label.le pfx.input_label) ∨
  (∃ (event : NIEvent), List.Mem event pfx.events ∧
    ∃ (output_label : Label), List.Mem output_label event.output_labels ∧
      ¬pfx.output_label.le output_label)

/-- Executable check of both event bounds for one prefix. -/
def NIPrefix.within_bounds (pfx : NIPrefix) : Bool :=
  pfx.events.all fun event =>
    event.input_labels.all (fun input => input.flowsTo pfx.input_label) &&
    event.output_labels.all (fun output => pfx.output_label.flowsTo output)

theorem NIPrefix.within_bounds_iff (pfx : NIPrefix) :
    pfx.within_bounds = true ↔ ¬pfx.violates_ni := by
  simp only [within_bounds, List.all_eq_true, Bool.and_eq_true]
  constructor
  · intro valid h
    rcases h with ⟨event, he, input, hi, hbad⟩ | ⟨event, he, output, ho, hbad⟩
    · exact hbad ((valid event he).1 input hi)
    · exact hbad ((valid event he).2 output ho)
  · intro valid event he
    constructor
    · intro input hi
      exact Decidable.byContradiction fun h => valid (.inl ⟨event, he, input, hi, h⟩)
    · intro output ho
      exact Decidable.byContradiction fun h => valid (.inr ⟨event, he, output, ho, h⟩)

/-- Ordered prefix bounds and the absence of a local violation imply that
every recorded input flows to every recorded output, even across events.
The bound ordering is a separate premise of this result. -/
theorem NIPrefix.all_inputs_flow (pfx : NIPrefix)
    (ordered : pfx.input_label.le pfx.output_label)
    (valid : ¬pfx.violates_ni)
    {src dst : NIEvent} (hsrc : src ∈ pfx.events) (hdst : dst ∈ pfx.events)
    {input output : Label} (hin : input ∈ src.input_labels) (hout : output ∈ dst.output_labels) :
    input.le output := by
  have bounds := pfx.within_bounds_iff.mpr valid
  simp only [within_bounds, List.all_eq_true, Bool.and_eq_true] at bounds
  have lower : input.le pfx.input_label := (bounds src hsrc).1 input hin
  have upper : pfx.output_label.le output := (bounds dst hdst).2 output hout
  exact Label.le_trans lower (Label.le_trans ordered upper)

/-- Non-interference monitor accepts a prefix -/
def NIMonitor.accepts_prefix (monitor : NIMonitor) (pfx : NIPrefix) : Prop :=
  -- Monitor must be active
  monitor.active_sessions.length > 0 ∧
  -- Prefix must not violate non-interference
  ¬pfx.violates_ni ∧
  -- Monitor must not have exceeded violation threshold
  monitor.violation_count < 1000

/-- Global non-interference property -/
def GlobalNonInterference (monitor : NIMonitor) (prefixes : List NIPrefix) : Prop :=
  (∀ (pfx : NIPrefix), List.Mem pfx prefixes → monitor.accepts_prefix pfx) ∧
  (∀ (pfx1 pfx2 : NIPrefix),
    List.Mem pfx1 prefixes → List.Mem pfx2 prefixes →
    pfx1.input_label = pfx2.input_label →
    pfx1.output_label = pfx2.output_label)

/-- Reference check on the supplied snapshot. Inspect every pair of prefix
bounds for coherence, independently of event order or prefix identifiers. -/
def NIMonitor.check_prefixes (monitor : NIMonitor) (prefixes : List NIPrefix) : Bool :=
  decide (monitor.active_sessions.length > 0) &&
  decide (monitor.violation_count < 1000) &&
  prefixes.all (fun p => p.input_label.flowsTo p.output_label && p.within_bounds) &&
  prefixes.all (fun p => prefixes.all fun q =>
    decide (p.input_label = q.input_label → p.output_label = q.output_label))

/-- Exact specification. The active-session and count checks apply even to
an empty snapshot. The additional ordering assumption rules out downward flow
within a prefix even when its recorded events meet both local bounds. -/
theorem NIMonitor.check_prefixes_iff (monitor : NIMonitor) (prefixes : List NIPrefix) :
    monitor.check_prefixes prefixes = true ↔
      monitor.active_sessions.length > 0 ∧ monitor.violation_count < 1000 ∧
      (∀ p ∈ prefixes, p.input_label.le p.output_label) ∧
      GlobalNonInterference monitor prefixes := by
  simp only [check_prefixes, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, NIPrefix.within_bounds_iff]
  constructor
  · rintro ⟨⟨⟨active, count⟩, bounds⟩, coherent⟩
    exact ⟨active, count, fun p hp => (bounds p hp).1,
      fun p hp => ⟨active, (bounds p hp).2, count⟩,
      fun p q hp hq => coherent p hp q hq⟩
  · rintro ⟨active, count, ordered, accepts, coherent⟩
    exact ⟨⟨⟨active, count⟩, fun p hp => ⟨ordered p hp, (accepts p hp).2.1⟩⟩,
      fun p hp q hq => coherent p q hp hq⟩

/-- The executable check discharges both conjuncts, including coherence. -/
theorem NIMonitor.check_prefixes_sound (monitor : NIMonitor) (prefixes : List NIPrefix)
    (h : monitor.check_prefixes prefixes = true) :
    GlobalNonInterference monitor prefixes :=
  ((monitor.check_prefixes_iff prefixes).mp h).2.2.2

/-- On acceptance every recorded input flows to every recorded output of
the same prefix, with no further assumption on the prefix bounds. -/
theorem NIMonitor.checked_inputs_flow (monitor : NIMonitor) (prefixes : List NIPrefix)
    (h : monitor.check_prefixes prefixes = true)
    {p : NIPrefix} (hp : p ∈ prefixes)
    {src dst : NIEvent} (hsrc : src ∈ p.events) (hdst : dst ∈ p.events)
    {input output : Label} (hin : input ∈ src.input_labels) (hout : output ∈ dst.output_labels) :
    input.le output := by
  obtain ⟨_, _, ordered, accepts, _⟩ := (monitor.check_prefixes_iff prefixes).mp h
  exact p.all_inputs_flow (ordered p hp) (accepts p hp).2.1 hsrc hdst hin hout

/-- Soundness theorem: if permitD returns true, then Permit holds -/
theorem soundness : ∀ (u : Principal) (a : Action) (γ : Ctx),
  permitD u a γ = true → Permit u a γ := by
  intro u a γ h
  cases a with
  | Call tool =>
    cases tool <;> simpa [Permit, permitD] using h
  | Read doc path =>
    simpa [Permit, permitD] using h
  | Write doc path =>
    simpa [Permit, permitD] using h
  | Grant target action =>
    simpa [Permit, permitD] using h

/-- Completeness theorem: if Permit holds, then permitD returns true -/
theorem completeness : ∀ (u : Principal) (a : Action) (γ : Ctx),
  Permit u a γ → permitD u a γ = true := by
  intro u a γ h
  cases a with
  | Call tool =>
    cases tool <;> simpa [Permit, permitD] using h
  | Read doc path =>
    simpa [Permit, permitD] using h
  | Write doc path =>
    simpa [Permit, permitD] using h
  | Grant target action =>
    simpa [Permit, permitD] using h

/-- A negative decision characterizes precisely the complement of the role policy. -/
theorem permitD_denied_iff (u : Principal) (a : Action) (γ : Ctx) :
    permitD u a γ = false ↔ ¬Permit u a γ :=
  Bool.eq_false_iff.trans (not_congr ⟨soundness u a γ, completeness u a γ⟩)

/-- The role check needs no assumptions about a document store. -/
theorem read_denied_without_grant (u : Principal) (doc : DocId) (path : List String) (γ : Ctx)
    (hadmin : ¬u.roles.contains "admin") (hreader : ¬u.roles.contains "reader")
    (howner : ¬(u.roles.contains "owner" ∧ u.org == "owner_org")) :
    permitD u (.Read doc path) γ = false := by
  apply (permitD_denied_iff ..).mpr
  change ¬((_ ∨ _) ∨ _)
  rintro ((hr | ha) | ho)
  · exact hreader hr
  · exact hadmin ha
  · exact howner ho

/-- Field-level authorization always has both pieces of evidence, for reads and
writes alike. Unlike the role-only decider, these predicates use the given world. -/
theorem field_access_evidence {α : Type} (u : Principal) (doc : DocId) (path : List String)
    (γ : Ctx) (world : World α) (w : α)
    (h : CanReadField u doc path γ world w ∨ CanWriteField u doc path γ world w) :
    (∃ meta, world.getMeta w doc = some meta) ∧
    ∃ label, world.getFieldLabel w doc path = some label ∧
      flowsOrDeclassified .Internal label γ.attributes = true := by
  cases hm : world.getMeta w doc with
  | none => simp [CanReadField, CanWriteField, hm] at h
  | some meta =>
    refine ⟨⟨meta, rfl⟩, ?_⟩
    cases hf : world.getFieldLabel w doc path with
    | none => simp [CanReadField, CanWriteField, hm, hf] at h
    | some label =>
      refine ⟨label, rfl, ?_⟩
      simp only [CanReadField, CanWriteField, hm, hf] at h
      exact h.elim And.right And.right

/-- Property: without role-based read grants, label flow would gate read access.
    `permitD` for `Read` currently checks roles only; this lemma isolates the IFC
    precondition needed once label flow is wired into the decider. -/
theorem read_requires_label_flow : ∀ (u : Principal) (doc : DocId) (path : List String) (γ : Ctx),
  ¬u.roles.contains "admin" ∧
  ¬u.roles.contains "reader" ∧
  ¬(u.roles.contains "owner" ∧ u.org == "owner_org") ∧
  (∀ (α : Type) (world : World α) (w : α),
     match world.getLabel w doc with
     | some doc_label =>
         let user_label := Label.Internal
         ¬flowsOrDeclassified user_label doc_label γ.attributes
     | none => False) →
  permitD u (Action.Read doc path) γ = false := by
  intro u doc path γ ⟨hadmin, hreader, howner, _⟩
  exact read_denied_without_grant u doc path γ hadmin hreader howner

/-- Monitor acceptance alone yields the first conjunct of global NI.
    Label-coherence across prefixes requires an explicit policy invariant (not yet
    derivable from `permitD` alone). -/
theorem ni_monitor_acceptance
    (monitor : NIMonitor) (prefixes : List NIPrefix)
    (h : ∀ (pfx : NIPrefix), List.Mem pfx prefixes → monitor.accepts_prefix pfx) :
    ∀ (pfx : NIPrefix), List.Mem pfx prefixes → monitor.accepts_prefix pfx :=
  h

/-- Global NI packages monitor acceptance and an independent assumption of
cross-prefix label coherence. The role check alone implies neither premise. -/
theorem ni_bridge : ∀ (u : Principal) (a : Action) (γ : Ctx) (monitor : NIMonitor) (prefixes : List NIPrefix),
  permitD u a γ = true →
  (∀ (pfx : NIPrefix), List.Mem pfx prefixes → monitor.accepts_prefix pfx) →
  (∀ (pfx1 pfx2 : NIPrefix),
    List.Mem pfx1 prefixes → List.Mem pfx2 prefixes →
    pfx1.input_label = pfx2.input_label → pfx1.output_label = pfx2.output_label) →
  GlobalNonInterference monitor prefixes := by
  intro u a γ monitor prefixes _ h_monitor h_coherent
  exact ⟨h_monitor, h_coherent⟩

/-- Helper function to check if a role is in a list -/
def hasRole (roles : List String) (role : String) : Bool :=
  roles.contains role

/-- Helper function to check if two strings are equal -/
def stringEq (s1 s2 : String) : Bool :=
  s1 == s2

/-- Unit test examples -/
def testPrincipal : Principal :=
  { id := "test-user", roles := ["email_user", "reader"], org := "test-org", attributes := [] }

def testCtx : Ctx :=
  { session := "session-1", epoch := 1, attributes := [], tenant := "test-tenant", timestamp := 1234567890 }

def testDocId : DocId :=
  { uri := "test://doc1", version := 1 }

/-- Example: test-user can send emails -/
example : permitD testPrincipal (Action.Call Tool.SendEmail) testCtx = true := by
  decide

/-- Example: test-user cannot make network calls -/
example : permitD testPrincipal (Action.Call Tool.NetworkCall) testCtx = false := by
  decide

/-- Example: test-user can read documents -/
example : permitD testPrincipal (Action.Read testDocId []) testCtx = true := by
  decide

/-- Test NI monitor acceptance -/
def testMonitor : NIMonitor :=
  { prefixes := [], active_sessions := ["session1"], violation_count := 0, last_audit := 1234567890 }

def testPrefix : NIPrefix :=
  { prefix_id := "test-prefix", events := [], input_label := Label.Internal,
    output_label := Label.Public, created_at := 1234567890, last_updated := 1234567890 }

/-- Example: monitor accepts valid prefix -/
example : testMonitor.accepts_prefix testPrefix := by
  refine ⟨?_, ?_, ?_⟩
  · simp [testMonitor]
  · intro h
    rcases h with h | h <;> rcases h with ⟨_, mem, _⟩ <;> cases mem
  · simp [testMonitor]

end Fabric
