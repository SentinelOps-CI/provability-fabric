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
  deriving DecidableEq

/-- Flow order shared by the field checks and recorded-event predicates.
Public flows to every label. Other built-in levels form a chain, and a
custom source can only flow to the same custom label. -/
def Label.flowsTo : Label → Label → Bool
  | .Public, _ => true
  | .Internal, .Internal | .Internal, .Confidential | .Internal, .Secret => true
  | .Confidential, .Confidential | .Confidential, .Secret => true
  | .Secret, .Secret => true
  | .Custom x, .Custom y => x == y
  | _, _ => false

def Label.le (source target : Label) : Prop :=
  source.flowsTo target = true

theorem Label.le_refl (a : Label) : a.le a := by
  cases a <;> simp [le, flowsTo]

theorem Label.le_trans {a b c : Label} (hab : a.le b) (hbc : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp [le, flowsTo] at *
  exact hab.trans hbc

theorem Label.custom_le_iff (name : String) (target : Label) :
    (Label.Custom name).le target ↔ target = .Custom name := by
  cases target <;> simp [le, flowsTo]
  exact eq_comm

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

end Fabric
