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

/-- Categories of the marker model. No claim is made about recognizing
arbitrary personal data, normalization, or values adjacent to a marker. -/
inductive PII where
  | Email (pattern : String)
  | Phone (pattern : String)
  | CreditCard (pattern : String)
  | SSN (pattern : String)

/-- Long patterns precede their substrings. -/
def redactionRules : List (String × String) :=
  [("email@", "[REDACTED_EMAIL]"), ("@", "[REDACTED_EMAIL]"),
   ("phone:", "[REDACTED_PHONE]"), ("tel:", "[REDACTED_PHONE]"),
   ("credit:", "[REDACTED_CREDIT]"), ("card:", "[REDACTED_CREDIT]"),
   ("ssn:", "[REDACTED_SSN]"), ("social:", "[REDACTED_SSN]"),
   ("###-###-####", "[REDACTED_PHONE]"), ("(###) ###-####", "[REDACTED_PHONE]"),
   ("####", "[REDACTED_LAST4]"), ("****", "[REDACTED_LAST4]")]

/-- A literal occurrence at any character boundary, including the first and last. -/
def IsPII (s : String) : Prop :=
  ∃ rule ∈ redactionRules, ∃ left right : List Char,
    s.data = left ++ (rule.1.data ++ right)

abbrev IsPII_redacted := IsPII

private theorem prefix_iff (p s : List Char) :
    p.isPrefixOf s = true ↔ ∃ tail, s = p ++ tail := by
  induction p generalizing s with
  | nil => simp
  | cons c cs ih =>
    cases s with
    | nil => simp
    | cons x xs =>
      simp only [List.isPrefixOf_cons₂, Bool.and_eq_true, beq_iff_eq, ih,
        List.cons_append, List.cons.injEq]
      constructor
      · rintro ⟨rfl, t, ht⟩
        exact ⟨t, rfl, ht⟩
      · rintro ⟨t, rfl, ht⟩
        exact ⟨rfl, t, ht⟩

private def occurs (p : List Char) : List Char → Bool
  | [] => p.isPrefixOf []
  | c :: cs => p.isPrefixOf (c :: cs) || occurs p cs

private theorem occurs_iff (p s : List Char) :
    occurs p s = true ↔ ∃ left right, s = left ++ (p ++ right) := by
  induction s with
  | nil =>
    rw [occurs, prefix_iff]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨[], t, ht⟩
    · rintro ⟨_ | ⟨_, _⟩, t, ht⟩
      · exact ⟨t, ht⟩
      · contradiction
  | cons c cs ih =>
    rw [occurs, Bool.or_eq_true, prefix_iff, ih]
    constructor
    · rintro (⟨t, ht⟩ | ⟨l, r, hr⟩)
      · exact ⟨[], t, ht⟩
      · exact ⟨c :: l, r, congrArg (List.cons c) hr⟩
    · rintro ⟨_ | ⟨x, xs⟩, r, hr⟩
      · exact Or.inl ⟨r, hr⟩
      · exact Or.inr ⟨xs, r, (List.cons.inj hr).2⟩

def hasMarker (s : String) : Bool :=
  redactionRules.any fun rule => occurs rule.1.data s.data

theorem hasMarker_iff (s : String) : hasMarker s = true ↔ IsPII s := by
  simp only [hasMarker, List.any_eq_true, occurs_iff, IsPII]

/-- Recheck the proposed replacement independently. This also covers overlaps
and new adjacencies if the rule table is changed. -/
def redact (s : String) : String :=
  if hasMarker s then
    let candidate := redactionRules.foldl (fun text rule => text.replace rule.1 rule.2) s
    if hasMarker candidate then "[REDACTED]" else candidate
  else s

theorem redact_clean (s : String) : ¬ IsPII (redact s) := by
  rw [← hasMarker_iff]
  unfold redact
  split
  · dsimp only
    split
    · decide
    · assumption
  · assumption

theorem redact_preserves_clean {s : String} (h : ¬ IsPII s) : redact s = s := by
  rw [← hasMarker_iff] at h
  exact if_neg h

theorem thm_no_pii_egress (m : String) (_ : IsPII m) :
    ¬ IsPII_redacted (redact m) := redact_clean m

theorem thm_redact_idempotent (m : String) : redact (redact m) = redact m :=
  redact_preserves_clean (redact_clean m)

/-- The sample action type has numeric fields only. Treat formatting as a
separate operation and check the rendered text before it leaves this model. -/
def renderAction : Action → String
  | .SendEmail score => s!"Email sent with score {score}"
  | .LogSpend usd => s!"Spent ${usd}"

def action_contains_pii (a : Action) : Prop := IsPII (renderAction a)
def egress_content (a : Action) : String := redact (renderAction a)
def egress_pii_safe (a : Action) : Prop := ¬ IsPII (egress_content a)

theorem thm_egress_pii_safe (a : Action) : egress_pii_safe a := redact_clean _

def egress_redacted (a : Action) : String := redact (egress_content a)

theorem thm_egress_redacted_safe (a : Action) : ¬ IsPII_redacted (egress_redacted a) :=
  redact_clean _

def trace_egress_safe (tr : List Action) : Prop := ∀ a ∈ tr, egress_pii_safe a

theorem thm_trace_egress_safe (tr : List Action) : trace_egress_safe tr :=
  fun a _ => thm_egress_pii_safe a

example : hasMarker "αphone:" = true := by decide
example : hasMarker "telephone" = false := by decide
example : redact "email@α" = "[REDACTED_EMAIL]α" := by decide
example : redact "###-###-####" = "[REDACTED_PHONE]" := by decide

end Fabric
