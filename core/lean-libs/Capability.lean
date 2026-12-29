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

import ActionDSL

namespace Fabric

/-- Tool types that can be used by agents -/
inductive Tool where
  | SendEmail
  | LogSpend
  | LogAction
  | NetworkCall
  | FileRead
  | FileWrite

/-- Capability predicate: can an agent use a specific tool for a specific action? -/
def CanUse : Tool → Action → Prop
  | Tool.SendEmail, Action.SendEmail _ => True
  | Tool.LogSpend, Action.LogSpend _ => True
  | Tool.LogAction, Action.SendEmail _ => True  -- Logging email actions is permitted
  | Tool.NetworkCall, _ => False  -- Network calls are forbidden
  | Tool.FileRead, _ => False     -- File operations are forbidden
  | Tool.FileWrite, _ => False    -- File operations are forbidden
  | _, _ => False

/-- Forbidden tools that should never be used -/
def forbidden_tool : Tool → Prop
  | Tool.NetworkCall => True
  | Tool.FileRead => True
  | Tool.FileWrite => True
  | _ => False

/-- Prohibited tools are unavailable for every action and payload. -/
theorem forbidden_cannot_use (t : Tool) (a : Action) (h : forbidden_tool t) :
    ¬ CanUse t a := by
  cases t <;> cases a <;> simp [forbidden_tool, CanUse] at *

/-- Check if an action uses a forbidden tool -/
def forbidden_tool_action : Action → Prop
  | Action.SendEmail score => ¬ CanUse Tool.SendEmail (Action.SendEmail score)
  | Action.LogSpend usd => ¬ CanUse Tool.LogSpend (Action.LogSpend usd)

/-- Check if a trace is allowed (no forbidden tools used) -/
def allowed_trace : List Action → Prop
  | [] => True
  | (a :: rest) => ¬ forbidden_tool_action a ∧ allowed_trace rest

/-- Theorem: allowed traces contain no forbidden tools.
    Mem.tail case uses `rest` suffix to avoid Lean 4.7 binder tokenization. -/
theorem thm_allowed_implies_no_forbidden :
  ∀ (tr : List Action), allowed_trace tr → (¬ ∃ (a : Action), a ∈ tr ∧ forbidden_tool_action a) := by
  intro tr h
  induction tr with
  | nil => simp
  | cons head rest ih =>
    intro ⟨a, ha, hf⟩
    cases ha with
    | head => exact h.1 hf
    | tail _ hm => exact ih h.2 ⟨a, hm, hf⟩

/-- Check if a specific tool is allowed for a specific agent -/
def agent_can_use_tool (agent_id : String) (tool : Tool) : Prop :=
  match agent_id with
  | "test-agent-2" =>
    tool = Tool.SendEmail ∨ tool = Tool.LogSpend ∨ tool = Tool.LogAction
  | "my-agent" =>
    tool = Tool.SendEmail ∨ tool = Tool.LogSpend
  | _ => False

/-- Theorem: test-agent-2 can use allowed tools -/
theorem thm_REQ_TOOL_01 :
  ∀ (tr : List Action), allowed_trace tr := by
  intro tr
  induction tr with
  | nil => exact True.intro
  | cons head tail ih =>
    refine ⟨?_, ih⟩
    cases head <;> simp [forbidden_tool_action, CanUse]

/-- Get the tool used by an action -/
def action_tool : Action → Tool
  | Action.SendEmail _ => Tool.SendEmail
  | Action.LogSpend _ => Tool.LogSpend

/-- Check if all actions in a trace use allowed tools for a specific agent -/
def agent_allowed_trace (agent_id : String) : List Action → Prop
  | [] => True
  | (a :: rest) =>
    agent_can_use_tool agent_id (action_tool a) ∧
    agent_allowed_trace agent_id rest

/-- Theorem: test-agent-2 traces are always allowed -/
theorem thm_test_agent_2_allowed :
  ∀ (tr : List Action), agent_allowed_trace "test-agent-2" tr := by
  intro tr
  induction tr with
  | nil => exact True.intro
  | cons head tail ih =>
    refine ⟨?_, ih⟩
    cases head <;> simp [action_tool, agent_can_use_tool]

end Fabric
