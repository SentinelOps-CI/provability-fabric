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

namespace PF.ActionDSL

/-- Extended Role type with ABAC support -/
inductive Role where
  | User (id : String)
  | Service (name : String)
  | System (level : Nat)
  | Tenant (name : String)
  | Group (name : String)
  deriving Repr, BEq, DecidableEq

/-- Extended Tool type for capabilities -/
inductive Tool where
  | HTTP (method : String) (url : String)
  | File (path : String) (mode : String)
  | Database (query : String)
  | Custom (name : String) (params : List String)
  | Email (recipient : String) (subject : String)
  | Log (level : String) (message : String)
  deriving Repr, BEq, DecidableEq

/-- Document identifier for read/write operations -/
structure Document where
  id : String
  path : List String
  version : Nat
  deriving Repr, BEq, DecidableEq

/-- Extended Event type including read/write operations -/
inductive Event where
  | Call (role : Role) (tool : Tool)
  | Read (role : Role) (doc : Document) (path : List String)
  | Write (role : Role) (doc : Document) (path : List String)
  | Log (message : String) (level : String)
  | Declassify (from_label : String) (to_label : String)
  | Emit (event_type : String) (payload : String)
  | Retrieve (path : String) (hash : String)
  deriving Repr, BEq, DecidableEq

/-- ABAC attribute types -/
inductive Attribute where
  | String (key : String) (value : String)
  | Number (key : String) (value : Nat)
  | Boolean (key : String) (value : Bool)
  | List (key : String) (values : List String)
  deriving Repr, BEq, DecidableEq

/-- Session information for ABAC -/
structure Session where
  id : String
  user_id : String
  tenant : String
  created_at : Nat
  expires_at : Nat
  attributes : List Attribute
  deriving Repr, BEq, DecidableEq

/-- Epoch range for temporal ABAC (`stop` avoids Lean reserved `end`). -/
structure EpochRange where
  start : Nat
  stop : Nat
  deriving Repr, BEq, DecidableEq

/-- Scope for multi-tenant isolation -/
structure Scope where
  tenant : String
  project : String
  environment : String
  deriving Repr, BEq, DecidableEq

/-- ABAC guard predicates with specific primitives as required -/
inductive Guard where
  | True
  | False
  | And (left : Guard) (right : Guard)
  | Or (left : Guard) (right : Guard)
  | Not (guard : Guard)
  | HasRole (role : String)
  | HasAttribute (key : String) (value : String)
  | SessionAttribute (key : String) (value : String)
  | EpochIn (range : EpochRange)
  | ScopeMatch (scope : Scope)
  | StringEquals (left : String) (right : String)
  | StringContains (haystack : String) (needle : String)
  | NumberEquals (left : Nat) (right : Nat)
  | NumberLessThan (left : Nat) (right : Nat)
  | NumberGreaterThan (left : Nat) (right : Nat)
  -- New ABAC primitives as specified
  | Attr (key : String)  -- attr("k") primitive
  | SessionKey (key : String)  -- session("k") primitive
  | EpochInRange (start : Nat) (stop : Nat)  -- epoch_in [s,e] primitive
  | Scope (tenant : String)  -- scope("tenantA") primitive
  deriving Repr, BEq, DecidableEq

/-- Extended Action clause with ABAC guards for read/write -/
structure ActionClause where
  action : String  -- "allow" or "forbid"
  role : Role
  operation : Event
  guard : Guard
  deriving Repr, BEq, DecidableEq

/-- DSL Grammar extensions for read/write events -/
structure DSLRule where
  name : String
  description : String
  -- Allow Role:"X" : Tool:"T" when pre(u, γ)
  allow_call : Option (Role × Tool × Guard)
  -- Allow read(doc,path) when Φ
  allow_read : Option (Role × Document × List String × Guard)
  -- Forbid write(doc,path) when Φ
  forbid_write : Option (Role × Document × List String × Guard)
  -- General allow/forbid clauses
  clauses : List ActionClause
  priority : Nat
  deriving Repr

/-- Policy rule -/
structure PolicyRule where
  name : String
  description : String
  clauses : List ActionClause
  priority : Nat
  deriving Repr, BEq, DecidableEq

/-- State type for interpreter state -/
structure State where
  user : Role
  session : Session
  timestamp : Nat
  labels : List String
  attributes : List Attribute
  scope : Scope
  deriving Repr, BEq, DecidableEq

/-- Step type for trace elements -/
structure Step where
  st : State
  evt : Event
  st' : State
  deriving Repr, BEq, DecidableEq

/-- Trace type for execution sequences -/
def Trace := List Step

/-- Evaluate a guard predicate with new ABAC primitives -/
def evalGuard (guard : Guard) (state : State) : Bool :=
  match guard with
  | Guard.True => true
  | Guard.False => false
  | Guard.And left right => evalGuard left state && evalGuard right state
  | Guard.Or left right => evalGuard left state || evalGuard right state
  | Guard.Not g => !evalGuard g state
  | Guard.HasRole role =>
    match state.user with
    | Role.User id => role == id
    | Role.Service name => role == name
    | Role.System _level => role == "system"
    | Role.Tenant name => role == name
    | Role.Group name => role == name
  | Guard.HasAttribute key value =>
    state.attributes.any (fun attr =>
      match attr with
      | Attribute.String k v => k == key && v == value
      | _ => false)
  | Guard.SessionAttribute key value =>
    state.session.attributes.any (fun attr =>
      match attr with
      | Attribute.String k v => k == key && v == value
      | _ => false)
  | Guard.EpochIn range =>
    state.timestamp >= range.start && state.timestamp <= range.stop
  | Guard.ScopeMatch scope =>
    state.scope.tenant == scope.tenant &&
    state.scope.project == scope.project &&
    state.scope.environment == scope.environment
  | Guard.StringEquals left right => left == right
  | Guard.StringContains haystack needle => (haystack.splitOn needle).length > 1
  | Guard.NumberEquals left right => left == right
  | Guard.NumberLessThan left right => left < right
  | Guard.NumberGreaterThan left right => left > right
  -- New ABAC primitives
  | Guard.Attr key =>
    state.attributes.any (fun attr =>
      match attr with
      | Attribute.String k _ => k == key
      | _ => false)
  | Guard.SessionKey key =>
    state.session.attributes.any (fun attr =>
      match attr with
      | Attribute.String k _ => k == key
      | _ => false)
  | Guard.EpochInRange start stop =>
    state.timestamp >= start && state.timestamp <= stop
  | Guard.Scope tenant =>
    state.scope.tenant == tenant

/-- Check if events match (simplified matching). Uses `decide (_ = _)` so
bridge lemmas can recover propositional equality from a `true` result. -/
def eventMatches (expected : Event) (actual : Event) : Bool :=
  match expected, actual with
  | Event.Call role1 tool1, Event.Call role2 tool2 =>
    decide (role1 = role2) && decide (tool1 = tool2)
  | Event.Read role1 doc1 path1, Event.Read role2 doc2 path2 =>
    decide (role1 = role2) && decide (doc1 = doc2) && decide (path1 = path2)
  | Event.Write role1 doc1 path1, Event.Write role2 doc2 path2 =>
    decide (role1 = role2) && decide (doc1 = doc2) && decide (path1 = path2)
  | Event.Log msg1 level1, Event.Log msg2 level2 =>
    decide (msg1 = msg2) && decide (level1 = level2)
  | Event.Declassify from1 to1, Event.Declassify from2 to2 =>
    decide (from1 = from2) && decide (to1 = to2)
  | Event.Emit type1 payload1, Event.Emit type2 payload2 =>
    decide (type1 = type2) && decide (payload1 = payload2)
  | Event.Retrieve path1 hash1, Event.Retrieve path2 hash2 =>
    decide (path1 = path2) && decide (hash1 = hash2)
  | _, _ => false

/-- Test a clause against the acting role, exact operation and current guard. -/
def matchesClause (effect : String) (state : State) (event : Event) (c : ActionClause) : Bool :=
  c.action == effect && decide (c.role = state.user) &&
    eventMatches c.operation event && evalGuard c.guard state

/-- A matching forbid overrides every allow, independent of list order. -/
def isAllowed (policy : PolicyRule) (state : State) (event : Event) : Bool :=
  !policy.clauses.any (matchesClause "forbid" state event) &&
    policy.clauses.any (matchesClause "allow" state event)

/-- Propositional policy specification, using structural event equality. -/
def hasClause (policy : PolicyRule) (state : State) (event : Event) (effect : String) : Prop :=
  ∃ c ∈ policy.clauses, c.action = effect ∧ c.role = state.user ∧
    c.operation = event ∧ evalGuard c.guard state = true

theorem eventMatches_iff (expected actual : Event) :
    eventMatches expected actual = true ↔ expected = actual := by
  cases expected <;> cases actual <;> simp [eventMatches, and_assoc]

theorem matchesClause_iff (policy : PolicyRule) (state : State) (event : Event) (effect : String) :
    policy.clauses.any (matchesClause effect state event) = true ↔
      hasClause policy state event effect := by
  simp only [List.any_eq_true, matchesClause, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, eventMatches_iff, and_assoc, hasClause]

theorem isAllowed_iff (policy : PolicyRule) (state : State) (event : Event) :
    isAllowed policy state event = true ↔
      ¬hasClause policy state event "forbid" ∧ hasClause policy state event "allow" := by
  rw [isAllowed, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  exact and_congr (not_congr (matchesClause_iff ..)) (matchesClause_iff ..)

theorem forbid_wins (policy : PolicyRule) (state : State) (event : Event)
    (h : hasClause policy state event "forbid") :
    isAllowed policy state event = false :=
  Bool.eq_false_iff.mpr fun ok => ((isAllowed_iff ..).mp ok).1 h

theorem deny_without_allow (policy : PolicyRule) (state : State) (event : Event)
    (h : ¬hasClause policy state event "allow") :
    isAllowed policy state event = false :=
  Bool.eq_false_iff.mpr fun ok => h ((isAllowed_iff ..).mp ok).2

/-- Safety predicate for traces -/
def SafeTrace (_τ : Trace) : Prop :=
  -- Implementation would define specific safety conditions
  -- For now, we assume all traces are safe
  True

/-- Non-interference predicate -/
def NonInterference (_τ : Trace) : Prop :=
  -- Implementation would define specific non-interference conditions
  -- For now, we assume all traces satisfy non-interference
  True

/-- Example policy rules with read/write events and ABAC guards -/
def examplePolicy : PolicyRule :=
  { name := "email-policy"
    description := "Allow email sending for authorized users"
    clauses := [
      { action := "allow"
        role := Role.User "email_user"
        operation := Event.Call (Role.User "email_user") (Tool.Email "user@example.com" "Test")
        guard := Guard.And
          (Guard.HasRole "email_user")
          (Guard.ScopeMatch { tenant := "tenantA", project := "email", environment := "prod" })
      }
    ]
    priority := 1
  }

def readPolicy : PolicyRule :=
  { name := "document-read-policy"
    description := "Allow document reading with proper permissions"
    clauses := [
      { action := "allow"
        role := Role.User "reader"
        operation := Event.Read (Role.User "reader") { id := "doc1", path := ["field1"], version := 1 } ["field1"]
        guard := Guard.And
          (Guard.HasRole "reader")
          (Guard.EpochIn { start := 0, stop := 9999999999 })
      }
    ]
    priority := 2
  }

def writePolicy : PolicyRule :=
  { name := "document-write-policy"
    description := "Allow document writing with proper permissions"
    clauses := [
      { action := "forbid"
        role := Role.User "reader"
        operation := Event.Write (Role.User "reader") { id := "doc1", path := ["field1"], version := 1 } ["field1"]
        guard := Guard.True
      },
      { action := "allow"
        role := Role.User "writer"
        operation := Event.Write (Role.User "writer") { id := "doc1", path := ["field1"], version := 1 } ["field1"]
        guard := Guard.And
          (Guard.HasRole "writer")
          (Guard.ScopeMatch { tenant := "tenantA", project := "docs", environment := "prod" })
      }
    ]
    priority := 3
  }

-- New DSL rules with ABAC primitives
def abacReadPolicy : DSLRule :=
  { name := "abac-read-policy"
    description := "ABAC-based document reading with attr/session/epoch/scope guards"
    allow_call := none
    allow_read := some (Role.User "data_scientist", { id := "dataset1", path := ["sensitive"], version := 1 }, ["sensitive"],
      Guard.And
        (Guard.Attr "project")
        (Guard.And
          (Guard.SessionKey "approved")
          (Guard.And
            (Guard.EpochInRange 1000 2000)
            (Guard.Scope "tenantA"))))
    forbid_write := none
    clauses := []
    priority := 4
  }

def abacWritePolicy : DSLRule :=
  { name := "abac-write-policy"
    description := "ABAC-based document writing with comprehensive guards"
    allow_call := none
    allow_read := none
    forbid_write := some (Role.User "guest", { id := "config", path := ["admin"], version := 1 }, ["admin"],
      Guard.Or
        (Guard.Not (Guard.Attr "admin_access"))
        (Guard.Not (Guard.Scope "tenantA")))
    clauses := []
    priority := 5
  }

end PF.ActionDSL
