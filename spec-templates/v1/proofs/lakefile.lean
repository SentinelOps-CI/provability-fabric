import Lake
open Lake DSL

package spec {
  -- add package configuration options here
}

@[default_target]
lean_lib Spec {
  roots := #[`Spec, `PolicyTrace]
}

-- Use vendored mathlib instead of fetching from git
require mathlib from "../../../vendor/mathlib"
require Fabric from "../../../core/lean-libs"
