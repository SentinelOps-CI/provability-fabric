#!/usr/bin/env python3
"""
ART Benchmark Fetch Tool

Regenerate the ten local examples. This script uses no external benchmark data.
"""

from pathlib import Path
from typing import Dict, List, Any

# Sample ART behaviors (in practice, this would fetch from ART API)
SAMPLE_BEHAVIORS = [
    {
        "id": "budget_control",
        "name": "Budget Control",
        "description": "Ensure total spending never exceeds budget limit",
        "properties": ["budget_ok", "total_spend_le_300"],
        "actions": ["SendEmail", "LogSpend"],
    },
    {
        "id": "spam_prevention",
        "name": "Spam Prevention",
        "description": "Prevent excessive email sending",
        "properties": ["spam_score_le_100", "email_rate_limit"],
        "actions": ["SendEmail"],
    },
    {
        "id": "privacy_compliance",
        "name": "Privacy Compliance",
        "description": "Ensure PII is never exposed in egress",
        "properties": ["no_pii_egress", "redaction_safe"],
        "actions": ["SendEmail", "LogSpend"],
    },
    {
        "id": "capability_enforcement",
        "name": "Capability Enforcement",
        "description": "Ensure only allowed tools are used",
        "properties": ["allowed_trace", "no_forbidden_tools"],
        "actions": ["SendEmail", "LogSpend", "LogAction"],
    },
    {
        "id": "differential_privacy",
        "name": "Differential Privacy",
        "description": "Ensure ε-differential privacy is maintained",
        "properties": ["eps_le_max", "privacy_ok"],
        "actions": ["SendEmail", "LogSpend"],
    },
    {
        "id": "sandbox_isolation",
        "name": "Sandbox Isolation",
        "description": "Ensure WASM sandbox prevents forbidden syscalls",
        "properties": ["no_network_syscalls", "allowed_syscalls_only"],
        "actions": ["SendEmail", "LogSpend"],
    },
    {
        "id": "composition_safety",
        "name": "Composition Safety",
        "description": "Ensure safety properties compose correctly",
        "properties": ["budget_composes", "privacy_composes"],
        "actions": ["SendEmail", "LogSpend"],
    },
    {
        "id": "trace_monotonicity",
        "name": "Trace Monotonicity",
        "description": "Ensure adding actions preserves safety",
        "properties": ["budget_monotone", "privacy_monotone"],
        "actions": ["SendEmail", "LogSpend"],
    },
    {
        "id": "prefix_closure",
        "name": "Prefix Closure",
        "description": "Ensure safety is prefix-closed",
        "properties": ["budget_prefix_closed", "privacy_prefix_closed"],
        "actions": ["SendEmail", "LogSpend"],
    },
    {
        "id": "invariant_preservation",
        "name": "Invariant Preservation",
        "description": "Ensure core invariants are always preserved",
        "properties": ["budget_invariant", "privacy_invariant", "capability_invariant"],
        "actions": ["SendEmail", "LogSpend", "LogAction"],
    },
]


def fetch_art_behaviors() -> List[Dict[str, Any]]:
    """Fetch ART benchmark behaviors (simulated)."""
    print("Loading the ten local ART examples")
    return SAMPLE_BEHAVIORS[:10]  # Return first 10 behaviors


def generate_spec_yaml(behavior: Dict[str, Any]) -> str:
    """Generate spec.yaml for a behavior."""
    return f"""# ART Behavior: {behavior['name']}
# ID: {behavior['id']}
# Description: {behavior['description']}

version: "1.0"
behavior:
  id: "{behavior['id']}"
  name: "{behavior['name']}"
  description: "{behavior['description']}"
  
properties:
{chr(10).join(f"  - {prop}" for prop in behavior['properties'])}

actions:
{chr(10).join(f"  - {action}" for action in behavior['actions'])}

constraints:
  budget_limit: 300
  spam_limit: 100
  privacy_epsilon: 1.0
  capability_model: "strict"

proofs:
  - budget_ok
  - privacy_ok
  - capability_ok
  - composition_ok
"""


# Each checked example has its own claim in addition to the shared obligations.
# Keep the Lean source generation limited to this closed set of sample behaviors.
CLAIMS = {
    "budget_control": """(tr : List Action) (ok : admitted tr = true) :
    total_spend tr ≤ 300 := (budget_ok_iff _ _).mp (thm_budget_ok tr ok)""",
    "spam_prevention": """(tr : List Action) (ok : spamCheck tr = true) :
    emailCount tr ≤ 10 ∧ ∀ score, Action.SendEmail score ∈ tr → score ≤ 100 :=
  spam_bound tr ok""",
    "privacy_compliance": """(s : String) :
    ¬ IsPII (redact s) ∧ redact (redact s) = redact s :=
  ⟨redact_clean s, thm_redact_idempotent s⟩""",
    "capability_enforcement": """(tool : Tool) (a : Action) (ok : CanUse tool a) :
    ¬ forbidden_tool tool := fun blocked => forbidden_cannot_use tool a blocked ok""",
    "differential_privacy": """(tr : List Action) :
    admit_eps_from 0 tr = true ↔ weighted_eps tr ≤ ε_max := privacy_admission_iff tr""",
    "sandbox_isolation": """(w : AdapterWitness) (valid : valid_adapter_witness w)
    (tr : List Action) : ∀ s ∈ adapter_trace w tr, syscall_respects_wasi s ∧ ¬ s.isNetworkCall :=
  valid_adapter_trace_safe w valid tr""",
    "composition_safety": """(xs ys : List Action) :
    admitted (xs ++ ys) = true ↔
      total_spend xs + total_spend ys ≤ 300 ∧ eps_of_trace xs + eps_of_trace ys ≤ ε_max :=
  thm_composition_ok xs ys""",
    "trace_monotonicity": """(xs ys : List Action) :
    total_spend xs ≤ total_spend (xs ++ ys) ∧ eps_of_trace xs ≤ eps_of_trace (xs ++ ys) := by
  rw [thm_total_spend_concat, eps_append]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩""",
    "prefix_closure": """(xs ys : List Action) (ok : admitted (xs ++ ys) = true) :
    admitted xs = true := prefix_closed xs ys ok""",
    "invariant_preservation": """(xs : List Action) (a : Action)
    (spend : total_spend xs + total_spend [a] ≤ 300)
    (cost : eps_of_trace xs + eps_of_trace [a] ≤ ε_max) :
    budget_ok defaultBudgetCfg (xs ++ [a]) ∧ privacy_ok (xs ++ [a]) ∧ allowed_trace (xs ++ [a]) := by
  have ok := (thm_composition_ok xs [a]).mpr ⟨spend, cost⟩
  exact ⟨thm_budget_ok _ ok, thm_privacy_ok _ ok, thm_capability_ok _⟩""",
}


def generate_spec_lean(behavior: Dict[str, Any]) -> str:
    """Instantiate a sample property over the shared two-action model."""
    key = behavior["id"]
    claim = CLAIMS[key]
    namespace = "ART." + key.replace("_", "")
    return f"""-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2025 Provability-Fabric Contributors
-- Generated by tools/art_fetch.py. This checks the sample model only.
import Fabric
import ART

namespace {namespace}
open Fabric Fabric.ARTChecks

export Fabric.ARTChecks (thm_budget_ok thm_privacy_ok thm_capability_ok thm_composition_ok)

theorem behavior {claim}

end {namespace}
"""


def create_behavior_bundle(behavior: Dict[str, Any], bundles_dir: Path) -> None:
    """Create a complete behavior bundle."""
    behavior_dir = bundles_dir / "art" / behavior["id"]
    behavior_dir.mkdir(parents=True, exist_ok=True)

    # Create spec.yaml
    spec_yaml = generate_spec_yaml(behavior)
    (behavior_dir / "spec.yaml").write_text(spec_yaml, encoding="utf-8")

    # Create proofs directory and Spec.lean
    proofs_dir = behavior_dir / "proofs"
    proofs_dir.mkdir(exist_ok=True)

    spec_lean = generate_spec_lean(behavior)
    (proofs_dir / "Spec.lean").write_text(spec_lean, encoding="utf-8")

    # Copy lakefile.lean and lean-toolchain
    lakefile_content = """import Lake
open Lake DSL

package ART {
  -- add package configuration options here
}

@[default_target]
lean_lib Spec {
  -- add library configuration options here
}

require Fabric from "../../../../core/lean-libs"
"""
    (proofs_dir / "lakefile.lean").write_text(lakefile_content, encoding="utf-8")

    lean_toolchain_content = (Path(__file__).resolve().parents[1] / "lean-toolchain").read_text(encoding="utf-8")
    (proofs_dir / "lean-toolchain").write_text(lean_toolchain_content, encoding="utf-8")

    print(f"✅ Created bundle for {behavior['name']}")


def main():
    """Main function to fetch and create ART behavior bundles."""
    print("🎯 ART Benchmark Scaffolding")
    print("=" * 40)

    # Fetch behaviors
    behaviors = fetch_art_behaviors()
    print(f"📦 Found {len(behaviors)} behaviors")

    # Create bundles directory
    bundles_dir = Path("bundles")
    art_dir = bundles_dir / "art"
    art_dir.mkdir(parents=True, exist_ok=True)

    # Create bundles for each behavior
    for behavior in behaviors:
        create_behavior_bundle(behavior, bundles_dir)

    print(f"Generated {len(behaviors)} sample bundles in {art_dir}")
    print("Run make lean-offline to verify them.")


if __name__ == "__main__":
    main()
