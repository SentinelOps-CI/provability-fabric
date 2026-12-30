/-
SPDX-License-Identifier: Apache-2.0
Unsigned CBOR arguments and one reference certificate. No signature semantics.
-/
import Lean

namespace CertWire

def bytes : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => bytes w (n / 256) ++ [n % 256]

def read (bs : List Nat) := bs.foldl (fun acc b => acc * 256 + b) 0

theorem size (w n : Nat) : (bytes w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [bytes, ih]

private theorem snoc {a b : Nat} {xs : List Nat} (h : b ∈ xs ++ [a]) :
    b ∈ xs ∨ b = a := by
  induction xs with
  | nil => simp_all
  | cons x xs ih =>
    simp [List.mem_cons] at h ⊢
    rcases h with eq | tail
    · exact Or.inl (Or.inl eq)
    · exact (ih tail).imp_left Or.inr

theorem bounded (w n b : Nat) (h : b ∈ bytes w n) : b < 256 := by
  induction w generalizing n with
  | zero => simp [bytes] at h
  | succ w ih =>
    simp [bytes] at h
    rcases snoc h with h | rfl
    · exact ih _ h
    · exact Nat.mod_lt _ (by decide)

theorem roundtrip (w n : Nat) (h : n < 256 ^ w) : read (bytes w n) = n := by
  induction w generalizing n with
  | zero => simp at h; simp [bytes, read]; omega
  | succ w ih =>
    have h' : n / 256 < 256 ^ w :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (by simpa [Nat.pow_succ] using h)
    unfold read at *
    rw [bytes, List.foldl_append, ih _ h']
    simp [Nat.mul_comm, Nat.div_add_mod]

def width (n : Nat) : Nat :=
  if n < 24 then 0 else if n < 256 then 1 else if n < 65536 then 2
  else if n < 4294967296 then 4 else 8

theorem fits (n : Nat) (lo : 24 ≤ n) (hi : n < 18446744073709551616) :
    n < 256 ^ width n := by
  unfold width
  split
  · omega
  split
  · assumption
  split
  · assumption
  split
  · assumption
  · exact hi

def head (major n : Nat) : List Nat :=
  let w := width n
  let tag := match w with
    | 0 => n | 1 => 24 | 2 => 25 | 4 => 26 | _ => 27
  (major * 32 + tag) :: bytes w n

def text (s : String) : List Nat :=
  let bs := s.toUTF8.data.toList.map UInt8.toNat
  head 3 bs.length ++ bs

def header := head 5 2 ++ text "alg" ++ text "EdDSA" ++ text "typ" ++ text "cose-sign1"

def payload := head 5 5 ++ text "content_hash" ++ head 4 32 ++
  (List.range 32).bind (head 0) ++ text "timestamp" ++ head 0 4294967296 ++
  text "issuer" ++ text "café" ++ text "subject" ++ text "" ++
  text "request_id" ++ text (String.mk (List.replicate 24 'a'))

end CertWire

def main : IO Unit := IO.println (Lean.Json.mkObj [
  ("header", Lean.toJson CertWire.header), ("payload", Lean.toJson CertWire.payload)]).compress
