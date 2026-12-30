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

import Lean.Data.Json
import Lean.Data.HashMap

open Lean

namespace PF.LabelerGen

/-- JSON path representation -/
inductive JsonPath where
  | Root : JsonPath
  | Field (parent : JsonPath) (name : String) : JsonPath
  | Index (parent : JsonPath) (idx : Nat) : JsonPath
  deriving DecidableEq

/-- Use dotted names for ordinary fields. Quote delimiters, empty names and
other non-identifier fields so a literal key remains a single component. -/
def JsonPath.render : JsonPath → String
  | .Root => "$"
  | .Field parent name =>
    if !name.isEmpty && name.toList.all (fun c => c.isAlphanum || c == '_') then
      parent.render ++ "." ++ name
    else parent.render ++ "[" ++ (Json.str name).compress ++ "]"
  | .Index parent i => parent.render ++ "[" ++ toString i ++ "]"

instance : ToString JsonPath := ⟨JsonPath.render⟩

/-- Taint rule for labeling -/
structure TaintRule where
  (path : JsonPath)
  (label : String)
  (condition : String)

/-- Labeler configuration -/
structure LabelerConfig where
  (rules : List TaintRule)
  (default_label : String)
  (unknown_fields_mode : Bool) -- exported metadata for consumers

/-- Labeler state -/
structure LabelerState where
  (current_path : JsonPath)
  (labels : HashMap String String)
  (witnesses : List String)

/-- Preserve the schema parameter for callers. This tool labels by path only.
It does not interpret schema constraints or evaluate condition strings. -/
def generateLabeler (_schema : Json) (rules : List TaintRule) : LabelerConfig :=
  {
    rules := rules
    default_label := "untrusted"
    unknown_fields_mode := true
  }

/-- Apply taint rule to JSON path -/
def applyTaintRule (rule : TaintRule) (path : JsonPath) (_value : Json) : Option String :=
  if rule.path = path then
    some rule.label
  else
    none

theorem applyTaintRule_iff (rule : TaintRule) (path : JsonPath) (value : Json) (label : String) :
    applyTaintRule rule path value = some label ↔ rule.path = path ∧ rule.label = label := by
  by_cases h : rule.path = path <;> simp [applyTaintRule, h]

private def fallback (defaultLabel : String) : Json → String
  | .arr _ => "array"
  | .obj _ => "object"
  | .str s => if s.contains '{' && s.contains '}' then "data" else defaultLabel
  | _ => defaultLabel

/-- Later exact path bindings override earlier ones. No suffix matching. -/
def labelAt (config : LabelerConfig) (path : JsonPath) (value : Json) : String :=
  let bindings := config.rules.map (fun r => (r.path, r.label))
  bindings.foldl (fun prior rule => if rule.1 = path then rule.2 else prior)
    (fallback config.default_label value)

theorem appended_rule (config : LabelerConfig) (rule : TaintRule) (path : JsonPath) (value : Json) :
    labelAt { config with rules := config.rules ++ [rule] } path value =
      (applyTaintRule rule path value).getD (labelAt config path value) := by
  by_cases h : rule.path = path <;>
    simp [labelAt, List.foldl_append, applyTaintRule, h]

/- Collect paths before updating the state. Siblings always receive the
same parent path, and array positions start at zero for every array. -/
mutual
  def visit (path : JsonPath) : Json → List (JsonPath × Json)
    | .arr ⟨xs⟩ => (path, .arr ⟨xs⟩) :: visitArray path 0 xs
    | .obj tree => (path, .obj tree) :: visitObject path tree
    | value => [(path, value)]

  def visitArray (path : JsonPath) (i : Nat) : List Json → List (JsonPath × Json)
    | [] => []
    | x :: xs => visit (.Index path i) x ++ visitArray path (i+1) xs

  def visitObject (path : JsonPath) : RBNode String (fun _ => Json) → List (JsonPath × Json)
    | .leaf => []
    | .node _ left key x right =>
      visitObject path left ++ visit (.Field path key) x ++ visitObject path right
end

theorem visit_self (path : JsonPath) (value : Json) :
    (path, value) ∈ visit path value := by
  cases value with
  | arr elems => cases elems <;> simp [visit]
  | _ => simp [visit]

/-- Every occurrence, including repeated values, has its own array index. -/
theorem visit_array_entry (path : JsonPath) (values : List Json) (base i : Nat)
    {value : Json} (h : values.get? i = some value) :
    (JsonPath.Index path (base + i), value) ∈ visitArray path base values := by
  induction values generalizing base i with
  | nil => simp at h
  | cons x xs ih =>
    rw [visitArray]
    cases i with
    | zero =>
      have eq : x = value := Option.some.inj h
      subst value
      exact List.mem_append_of_mem_left _ (visit_self _ _)
    | succ i =>
      rw [show base + (i + 1) = base + 1 + i from by omega]
      exact List.mem_append_of_mem_right _ (ih (base+1) i h)

/-- A binding at any position in the JSON object's tree. -/
inductive HasField (name : String) (value : Json) : RBNode String (fun _ => Json) → Prop
  | here {c l r} : HasField name value (.node c l name value r)
  | left {c l k x r} : HasField name value l → HasField name value (.node c l k x r)
  | right {c l k x r} : HasField name value r → HasField name value (.node c l k x r)

theorem visit_object_entry (path : JsonPath) {tree : RBNode String (fun _ => Json)}
    {name : String} {value : Json} (h : HasField name value tree) :
    (JsonPath.Field path name, value) ∈ visitObject path tree := by
  induction h with
  | here =>
    rw [visitObject]
    exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_right _ (visit_self _ _))
  | left _ ih =>
    rw [visitObject]
    exact List.mem_append_of_mem_left _ (List.mem_append_of_mem_left _ ih)
  | right _ ih =>
    rw [visitObject]
    exact List.mem_append_of_mem_right _ ih

def labelJsonValue (config : LabelerConfig) (state : LabelerState) (value : Json) :
    LabelerState × String :=
  let labels := (visit state.current_path value).foldl (fun acc entry =>
    acc.insert entry.1.render (labelAt config entry.1 entry.2)) state.labels
  ({ state with labels := labels }, labelAt config state.current_path value)

/-- Legacy name. Returns the decimal rendering of Lean's deterministic
tool hash. No cryptographic guarantee is intended. -/
def hexHash (s : String) : String :=
  toString (hash s)

/-- Pair consecutive leaf hashes (odd last leaf is doubled). -/
def pairLeaves : List String → List String
  | [] => []
  | [x] => [hexHash (x ++ "|" ++ x)]
  | x :: y :: rest => hexHash (x ++ "|" ++ y) :: pairLeaves rest

private theorem pairLeaves_le : ∀ xs, (pairLeaves xs).length ≤ xs.length
  | [] => by simp [pairLeaves]
  | [_] => by simp [pairLeaves]
  | _ :: _ :: xs => by
    have ih := pairLeaves_le xs
    simp [pairLeaves]
    omega

/-- Pairwise reduction terminates because each nontrivial layer shrinks. -/
def merkleRoot : List String → String
  | [] => hexHash "merkle:empty"
  | [h] => h
  | a :: b :: xs => merkleRoot (pairLeaves (a :: b :: xs))
termination_by xs => xs.length
decreasing_by
  simp_wf
  simp only [pairLeaves, List.length_cons]
  exact Nat.succ_lt_succ (Nat.lt_succ_of_le (pairLeaves_le _))

/-- Sorted (path, label) entries from labeler state. -/
def sortedLabelEntries (state : LabelerState) : List (String × String) :=
  let pairs := state.labels.fold (fun acc k v => (k, v) :: acc) []
  (pairs.toArray.qsort (fun a b => decide (a.1 < b.1))).toList

/-- Generate Merkle witness for labeled paths (deterministic over labels + prior witnesses). -/
def generateMerkleWitness (state : LabelerState) : String :=
  let leaves :=
    (sortedLabelEntries state).map (fun (k, v) => hexHash (k ++ "=" ++ v)) ++
    state.witnesses.map hexHash
  "merkle:" ++ merkleRoot leaves

/-- 64-bit bloom-style fingerprint over labeled paths (deterministic OR of hashes). -/
def generateBloomWitness (state : LabelerState) : String :=
  let mix (acc : UInt64) (s : String) : UInt64 :=
    acc ||| (hash s)
  let fromLabels :=
    (sortedLabelEntries state).foldl
      (fun acc (k, v) => mix acc (k ++ ":" ++ v)) (0 : UInt64)
  let bits := state.witnesses.foldl mix fromLabels
  "bloom:" ++ toString bits

/-- Export the metadata without evaluating condition strings. -/
def exportLabeler (config : LabelerConfig) : Json :=
  Json.mkObj [
    ("rules", Json.arr (config.rules.map (fun rule => Json.mkObj [
      ("path", .str rule.path.render), ("label", .str rule.label),
      ("condition", .str rule.condition)])).toArray),
    ("default_label", .str config.default_label),
    ("unknown_fields_mode", .bool config.unknown_fields_mode)]

def validateLabelerConfig (config : LabelerConfig) : Bool :=
  config.rules.all fun r => decide (r.path ≠ .Root ∧ r.label ≠ "" ∧ r.condition ≠ "")

theorem validateLabelerConfig_iff (config : LabelerConfig) :
    validateLabelerConfig config = true ↔
      ∀ r ∈ config.rules, r.path ≠ .Root ∧ r.label ≠ "" ∧ r.condition ≠ "" := by
  simp [validateLabelerConfig, List.all_eq_true]

theorem labeler_preserves_path_structure (config : LabelerConfig) (state : LabelerState)
    (value : Json) : (labelJsonValue config state value).1.current_path = state.current_path := rfl

/-- Results depend only on bindings and the default label. Metadata is opaque. -/
theorem labeler_deterministic (a b : LabelerConfig) (state : LabelerState) (value : Json)
    (bindings : a.rules.map (fun r => (r.path, r.label)) = b.rules.map (fun r => (r.path, r.label)))
    (defaults : a.default_label = b.default_label) :
    labelJsonValue a state value = labelJsonValue b state value := by
  simp only [labelJsonValue, labelAt, bindings, defaults]

/- Executable controls for nested arrays, sibling fields, duplicate rules
and literal delimiters in field names. -/
private def fixture : LabelerState :=
  let base := JsonPath.Field .Root "ctx"
  let path := JsonPath.Index (.Field base "items") 1
  let rules := [TaintRule.mk path "previous" "opaque", TaintRule.mk path "chosen" "opaque"]
  let state : LabelerState := ⟨base, {}, ["prior"]⟩
  let value := Json.mkObj [("items", .arr #[.null, .str "x"]),
    ("items[1]", .str "literal"), ("next", .str "{}")]
  (labelJsonValue (generateLabeler .null rules) state value).1

#guard fixture.current_path.render == "$.ctx"
#guard fixture.labels.find? "$.ctx.items[0]" == some "untrusted"
#guard fixture.labels.find? "$.ctx.items[1]" == some "chosen"
#guard fixture.labels.find? "$.ctx[\"items[1]\"]" == some "untrusted"
#guard fixture.labels.find? "$.ctx.next" == some "data"
#guard fixture.witnesses == ["prior"]
#guard merkleRoot ["a", "b", "c"] == hexHash (hexHash "a|b" ++ "|" ++ hexHash "c|c")

end PF.LabelerGen
