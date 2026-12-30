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

/-!
The default action trace is empty. General results below quantify over arbitrary
syscall lists and adapter witnesses. These are properties of the Lean model,
conditional on the supplied trace, with no runtime correspondence assumption.
-/

namespace Fabric

/-- System call types that can be made by WASM modules -/
inductive Sys where
  | FileOpen (path : String)
  | FileRead (fd : Nat)
  | FileWrite (fd : Nat)
  | NetworkConnect (host : String) (port : Nat)
  | NetworkSend (fd : Nat)
  | NetworkRecv (fd : Nat)
  | ProcessSpawn (cmd : String)
  | MemoryAlloc (size : Nat)
  | MemoryFree (ptr : Nat)

/-- Check if a system call is allowed -/
def AllowedSyscall : Sys → Prop
  | Sys.FileOpen _ => False  -- No file operations allowed
  | Sys.FileRead _ => False
  | Sys.FileWrite _ => False
  | Sys.NetworkConnect _ _ => False  -- No network operations allowed
  | Sys.NetworkSend _ => False
  | Sys.NetworkRecv _ => False
  | Sys.ProcessSpawn _ => False  -- No process spawning allowed
  | Sys.MemoryAlloc _ => True   -- Memory allocation is allowed
  | Sys.MemoryFree _ => True    -- Memory deallocation is allowed

/-- The two basic actions have no modeled syscalls. -/
def syscall_trace : Action → List Sys
  | Action.SendEmail _ => []
  | Action.LogSpend _ => []

/-- Check if all syscalls in a trace are allowed -/
def syscall_trace_allowed : List Sys → Prop
  | [] => True
  | (s :: rest) => AllowedSyscall s ∧ syscall_trace_allowed rest

/-- The recursive check is equivalent to permission for every member. -/
theorem syscall_trace_allowed_iff (tr : List Sys) :
    syscall_trace_allowed tr ↔ ∀ s ∈ tr, AllowedSyscall s := by
  induction tr with
  | nil =>
    exact ⟨fun _ s hs => False.elim (List.not_mem_nil s hs), fun _ => True.intro⟩
  | cons head tail ih =>
    constructor
    · intro h s hs
      cases hs with
      | head => exact h.1
      | tail _ ht => exact ih.mp h.2 s ht
    · intro h
      exact ⟨h head (List.mem_cons_self head tail),
        ih.mpr (fun s hs => h s (List.mem_cons_of_mem head hs))⟩

/-- Concatenation is accepted exactly when both component traces are accepted. -/
theorem syscall_trace_allowed_append (xs ys : List Sys) :
    syscall_trace_allowed (xs ++ ys) ↔
      syscall_trace_allowed xs ∧ syscall_trace_allowed ys := by
  induction xs with
  | nil => exact ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩
  | cons head tail ih =>
    constructor
    · intro h
      obtain ⟨ht, hy⟩ := ih.mp h.2
      exact ⟨⟨h.1, ht⟩, hy⟩
    · intro h
      exact ⟨h.1.1, ih.mpr ⟨h.1.2, h.2⟩⟩

/-- WASM capabilities for the default action trace. -/
theorem thm_wasm_caps :
    ∀ (a : Action), (∀ (s : Sys), s ∈ syscall_trace a → AllowedSyscall s) := by
  intro a s hs
  cases a <;> exact False.elim (List.not_mem_nil s hs)

def Sys.isNetworkCall : Sys → Prop
  | .NetworkConnect _ _ => True
  | .NetworkSend _ => True
  | .NetworkRecv _ => True
  | _ => False

theorem allowed_syscall_not_network (s : Sys) :
    AllowedSyscall s → ¬ s.isNetworkCall := by
  cases s <;> intro allowed network <;> first | exact allowed | exact network

/-- No network call occurs anywhere in any allowed finite syscall trace. -/
theorem syscall_trace_network_silence (tr : List Sys) (h : syscall_trace_allowed tr) :
    ∀ s ∈ tr, ¬ s.isNetworkCall :=
  fun s hs => allowed_syscall_not_network s ((syscall_trace_allowed_iff tr).mp h s hs)

/-- Check if a trace has no network syscalls. -/
def no_net_syscalls : List Action → Prop
  | [] => True
  | (a :: rest) =>
    (∀ (s : Sys), s ∈ syscall_trace a → ¬ s.isNetworkCall) ∧
    no_net_syscalls rest

/-- The original action-level statement follows from the arbitrary-trace result. -/
theorem thm_network_silence :
    ∀ (tr : List Action),
      (∀ (a : Action), a ∈ tr → (∀ (s : Sys), s ∈ syscall_trace a → AllowedSyscall s)) →
        no_net_syscalls tr := by
  intro tr
  induction tr with
  | nil => exact fun _ => True.intro
  | cons head tail ih =>
    intro h
    exact ⟨syscall_trace_network_silence _
      ((syscall_trace_allowed_iff _).mpr (h head (List.mem_cons_self head tail))),
      ih (fun a ha => h a (List.mem_cons_of_mem head ha))⟩

/-- WASI capability model -/
inductive WASICap where
  | FileRead (path : String)
  | FileWrite (path : String)
  | Network (host : String)
  | Process (cmd : String)
  | Memory

/-- Check if a WASI capability is allowed -/
def AllowedWASICap : WASICap → Prop
  | WASICap.FileRead _ => False  -- No file access
  | WASICap.FileWrite _ => False
  | WASICap.Network _ => False   -- No network access
  | WASICap.Process _ => False   -- No process access
  | WASICap.Memory => True       -- Memory access allowed

/-- Descriptors carry no path in this model. The marker is never resolved or
used to grant access. All file capabilities are denied regardless of the path. -/
def unknownDescriptorPath : String := "<unknown-fd-path>"

/-- Map system calls to WASI capabilities. -/
def syscall_to_wasi : Sys → Option WASICap
  | Sys.FileOpen path => some (WASICap.FileRead path)
  | Sys.FileRead _ => some (WASICap.FileRead unknownDescriptorPath)
  | Sys.FileWrite _ => some (WASICap.FileWrite unknownDescriptorPath)
  | Sys.NetworkConnect host _ => some (WASICap.Network host)
  | Sys.NetworkSend _ => some (WASICap.Network "")
  | Sys.NetworkRecv _ => some (WASICap.Network "")
  | Sys.ProcessSpawn cmd => some (WASICap.Process cmd)
  | Sys.MemoryAlloc _ => some WASICap.Memory
  | Sys.MemoryFree _ => some WASICap.Memory

/-- Unmapped calls do not confer permission. -/
def syscall_respects_wasi (s : Sys) : Prop :=
  match syscall_to_wasi s with
  | none => False
  | some cap => AllowedWASICap cap

/-- Even without a path, descriptor operations retain their file-access mode. -/
theorem descriptor_capabilities (fd : Nat) :
    syscall_to_wasi (.FileRead fd) = some (.FileRead unknownDescriptorPath) ∧
    syscall_to_wasi (.FileWrite fd) = some (.FileWrite unknownDescriptorPath) ∧
    ¬syscall_respects_wasi (.FileRead fd) ∧ ¬syscall_respects_wasi (.FileWrite fd) :=
  ⟨rfl, rfl, fun h => h, fun h => h⟩

/-- The two independently defined allowlists agree in both directions. -/
theorem allowed_syscall_iff_wasi (s : Sys) :
    AllowedSyscall s ↔ syscall_respects_wasi s := by
  cases s <;> exact Iff.rfl

/-- Every permitted syscall has an actual permitted capability, and conversely. -/
theorem allowed_syscall_iff_capability (s : Sys) :
    AllowedSyscall s ↔ ∃ cap, syscall_to_wasi s = some cap ∧ AllowedWASICap cap := by
  constructor
  · intro h
    cases s <;> exact ⟨_, rfl, h⟩
  · rintro ⟨cap, hmap, hcap⟩
    apply (allowed_syscall_iff_wasi s).mpr
    unfold syscall_respects_wasi
    rw [hmap]
    exact hcap

theorem thm_syscall_respects_wasi :
    ∀ (s : Sys), AllowedSyscall s → syscall_respects_wasi s :=
  fun s => (allowed_syscall_iff_wasi s).mp

/-- Capability checking characterizes acceptance of arbitrary finite traces. -/
theorem syscall_trace_allowed_iff_wasi (tr : List Sys) :
    syscall_trace_allowed tr ↔ ∀ s ∈ tr, syscall_respects_wasi s := by
  apply (syscall_trace_allowed_iff tr).trans
  exact ⟨fun h s hs => (allowed_syscall_iff_wasi s).mp (h s hs),
    fun h s hs => (allowed_syscall_iff_wasi s).mpr (h s hs)⟩

/-- Adapter witness function type -/
def AdapterWitness := Action → List Sys

/-- Check if an adapter witness is valid -/
def valid_adapter_witness (witness : AdapterWitness) : Prop :=
  ∀ (a : Action), ∀ (s : Sys), s ∈ witness a → AllowedSyscall s

/-- Concatenate the witness traces in action order. -/
def adapter_trace (witness : AdapterWitness) : List Action → List Sys
  | [] => []
  | a :: rest => witness a ++ adapter_trace witness rest

/-- A witness is valid precisely when every sequence of its traces is allowed. -/
theorem valid_adapter_witness_iff_traces (witness : AdapterWitness) :
    valid_adapter_witness witness ↔ ∀ actions, syscall_trace_allowed (adapter_trace witness actions) := by
  constructor
  · intro valid actions
    induction actions with
    | nil => exact True.intro
    | cons a rest ih =>
      exact (syscall_trace_allowed_append _ _).mpr
        ⟨(syscall_trace_allowed_iff _).mpr (valid a), ih⟩
  · intro allTraces a
    exact (syscall_trace_allowed_iff _).mp
      ((syscall_trace_allowed_append (witness a) []).mp (allTraces [a])).1

/-- An arbitrary valid adapter yields only permitted capabilities and no networking.
This result does not require the witness to equal the empty default action trace. -/
theorem valid_adapter_trace_safe (witness : AdapterWitness)
    (valid : valid_adapter_witness witness) (actions : List Action) :
    ∀ s ∈ adapter_trace witness actions, syscall_respects_wasi s ∧ ¬ s.isNetworkCall := by
  have allowed := (valid_adapter_witness_iff_traces witness).mp valid actions
  exact fun s hs => ⟨(syscall_trace_allowed_iff_wasi _).mp allowed s hs,
    syscall_trace_network_silence _ allowed s hs⟩

/-- A concrete nonempty witness for the syscall allowlist, without claiming
that the default action interpreter emits such calls or that memory is live. -/
def memory_witness (size ptr : Nat) : AdapterWitness :=
  fun _ => [.MemoryAlloc size, .MemoryFree ptr]

theorem nonempty_valid_adapter_witness (size ptr : Nat) :
    valid_adapter_witness (memory_witness size ptr) ∧
      ∀ a, memory_witness size ptr a ≠ [] := by
  constructor
  · intro a
    exact (syscall_trace_allowed_iff _).mp ⟨True.intro, True.intro, True.intro⟩
  · intro a h
    cases h

/-- Example adapter witness for hello-world. -/
def hello_world_witness : AdapterWitness
  | Action.SendEmail _ => []
  | Action.LogSpend _ => []

theorem thm_hello_world_witness_valid :
    valid_adapter_witness hello_world_witness := by
  intro a s hs
  cases a <;> exact False.elim (List.not_mem_nil s hs)

/-- Check if an adapter is sandbox-safe. -/
def adapter_sandbox_safe (witness : AdapterWitness) : Prop :=
  valid_adapter_witness witness ∧
  (∀ (a : Action), syscall_trace a = witness a)

theorem thm_hello_world_sandbox_safe :
    adapter_sandbox_safe hello_world_witness := by
  exact ⟨thm_hello_world_witness_valid, fun a => by cases a <;> rfl⟩

end Fabric
