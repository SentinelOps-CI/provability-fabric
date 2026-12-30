/-
SPDX-License-Identifier: Apache-2.0
-/

/-!
The sandbox checks the import table before instantiating the guest. The
filter is independent of the host capabilities configured in the linker.
Passing this filter alone does not imply a module will link or execute.
-/
namespace PF.Runtime.WasiImports

abbrev Key := String × String

def descriptorNames : List String :=
  ["path_open", "path_filestat_get", "path_symlink", "fd_write", "fd_read",
   "fd_seek", "fd_filestat_get", "fd_close", "fd_fdstat_get"]

def socketNames : List String :=
  ["sock_send", "sock_recv", "sock_connect", "sock_accept"]

/-- Restrict only these two namespaces, retaining exact pairs of names. -/
def expand (names : List String) : List Key :=
  names.map (fun op => ("wasi_snapshot_preview1", op)) ++ names.map (fun op => ("env", op))

def blocked (network fs : Bool) : List Key :=
  (if fs then [] else expand descriptorNames) ++
  (if network then [] else expand socketNames)

/-- Declarative import policy for one entry. -/
def prohibited (network fs : Bool) (k : Key) : Prop :=
  (k.1 = "wasi_snapshot_preview1" ∨ k.1 = "env") ∧
  ((fs = false ∧ k.2 ∈ descriptorNames) ∨ (network = false ∧ k.2 ∈ socketNames))

private theorem mem_concat {α : Type} (x : α) (xs ys : List α) :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append, List.mem_cons, ih, or_assoc]

private theorem mem_expand (k : Key) (xs : List String) :
    k ∈ expand xs ↔ (k.1 = "wasi_snapshot_preview1" ∨ k.1 = "env") ∧ k.2 ∈ xs := by
  rcases k with ⟨ns, op⟩
  simp only [expand, mem_concat, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (⟨_, h, rfl, rfl⟩ | ⟨_, h, rfl, rfl⟩)
    · exact ⟨Or.inl rfl, h⟩
    · exact ⟨Or.inr rfl, h⟩
  · rintro ⟨h | h, mem⟩
    · exact Or.inl ⟨op, mem, h.symm, rfl⟩
    · exact Or.inr ⟨op, mem, h.symm, rfl⟩

/-- The finite table contains exactly the prohibited pairs for arbitrary
module and operation strings, with independent descriptor and socket flags. -/
theorem blocked_iff (network fs : Bool) (k : Key) :
    k ∈ blocked network fs ↔ prohibited network fs k := by
  unfold blocked prohibited
  rw [mem_concat]
  cases network <;> cases fs <;> simp [mem_expand]
  constructor
  · rintro (⟨ns, hd⟩ | ⟨ns, hs⟩)
    · exact ⟨ns, Or.inl hd⟩
    · exact ⟨ns, Or.inr hs⟩
  · rintro ⟨ns, hd | hs⟩
    · exact Or.inl ⟨ns, hd⟩
    · exact Or.inr ⟨ns, hs⟩

def passes (network fs : Bool) (imports : List Key) : Bool :=
  imports.all fun k => decide (k ∉ blocked network fs)

/-- A successful filter pass excludes every forbidden entry, regardless of
the order, length or multiplicity of the module's imports. -/
theorem passes_iff (network fs : Bool) (imports : List Key) :
    passes network fs imports = true ↔ ∀ k ∈ imports, ¬ prohibited network fs k := by
  simp [passes, List.all_eq_true, blocked_iff]

end PF.Runtime.WasiImports
