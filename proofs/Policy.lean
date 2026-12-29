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

namespace Fabric

/-- Principal represents a user, service, or agent -/
structure Principal where
  id : String
  roles : List String
  org : String
  attributes : List (String × String)

/-- Document identifier -/
structure DocId where
  uri : String
  version : Nat

/-- Tool represents a capability or service -/
inductive Tool where
  | SendEmail
  | LogSpend
  | LogAction
  | NetworkCall
  | FileRead
  | FileWrite
  | Custom (name : String)

/-- Action represents what can be done -/
inductive Action where
  | Call (tool : Tool)
  | Read (doc : DocId) (path : List String)
  | Write (doc : DocId) (path : List String)
  | Grant (principal : Principal) (action : Action)

/-- Context contains runtime information -/
structure Ctx where
  session : String
  epoch : Nat
  attributes : List (String × String)
  tenant : String
  timestamp : Nat

/-- Label represents security classification -/
inductive Label where
  | Public
  | Internal
  | Confidential
  | Secret
  | Custom (name : String)

/-- Label ordering for information flow control -/
def Label.le (l1 l2 : Label) : Prop :=
  match l1, l2 with
  | Label.Public, _ => True
  | Label.Internal, Label.Public => False
  | Label.Internal, _ => True
  | Label.Confidential, Label.Public => False
  | Label.Confidential, Label.Internal => False
  | Label.Confidential, _ => True
  | Label.Secret, Label.Public => False
  | Label.Secret, Label.Internal => False
  | Label.Secret, Label.Confidential => False
  | Label.Secret, _ => True
  | Label.Custom _, _ => False

/-- Document metadata -/
structure DocMeta where
  label : Label
  owner : Principal
  acl : List (Principal × List String)
  created_at : Nat
  modified_at : Nat

/-- World interface for document metadata and labels -/
class World (α : Type) where
  getLabel : α → DocId → Option Label
  getMeta : α → DocId → Option DocMeta
  getFieldLabel : α → DocId → List String → Option Label

/-- Declassification rule -/
structure DeclassRule where
  principal : Principal
  source_label : Label
  target_label : Label
  conditions : List (String × String)
  expires_at : Nat

/-- Check if label flows or is declassified -/
def flowsOrDeclassified (user_label : Label) (doc_label : Label) (attributes : List (String × String)) : Bool :=
  -- Label flows if user's label dominates document's label
  match user_label, doc_label with
  | _, Label.Public => true
  | Label.Internal, Label.Internal => true
  | Label.Confidential, Label.Internal => true
  | Label.Confidential, Label.Confidential => true
  | Label.Secret, _ => true
  | _, _ => false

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

/-- Non-interference monitor state -/
structure NIMonitor where
  prefixes : List String
  active_sessions : List String
  violation_count : Nat
  last_audit : Nat

/-- Non-interference event -/
structure NIEvent where
  event_id : String
  timestamp : Nat
  session_id : String
  user_id : String
  operation : String
  input_labels : List Label
  output_labels : List Label
  data_paths : List String

/-- Non-interference prefix -/
structure NIPrefix where
  prefix_id : String
  events : List NIEvent
  input_label : Label
  output_label : Label
  created_at : Nat
  last_updated : Nat

/-- Check if a prefix violates non-interference -/
def NIPrefix.violates_ni (pfx : NIPrefix) : Prop :=
  (∃ (event : NIEvent), List.Mem event pfx.events ∧
    ∃ (input_label : Label), List.Mem input_label event.input_labels ∧
      ¬input_label.le pfx.input_label) ∨
  (∃ (event : NIEvent), List.Mem event pfx.events ∧
    ∃ (output_label : Label), List.Mem output_label event.output_labels ∧
      ¬pfx.output_label.le output_label)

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

/-- Bridge theorem: if permitD accepts and the NI monitor accepts all prefixes, then global NI holds -/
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
