import Lake
open Lake DSL

package spec

-- The policy and sample use Lean's standard library. Read their shared
-- definitions directly without pulling in the DSL's Mathlib dependency.
lean_lib PolicyTypes where
  srcDir := "../core/lean-libs"
  roots := #[`RolePolicy.Types, `SampleSpec]

@[default_target]
lean_lib Spec where
  roots := #[`Spec, `Policy]
