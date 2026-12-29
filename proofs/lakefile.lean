import Lake
open Lake DSL

package spec {
  -- add package configuration options here
}

@[default_target]
lean_lib Spec {
  -- add library configuration options here
  roots := #[`Spec, `Policy]
}
