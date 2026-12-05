import Lake
open Lake DSL

package «fmm-fsi-lean» where
  version := v!"0.1.0"

@[default_target]
lean_lib «FmmFsiTheorems» where
  roots := #[`FmmFsiTheorems]
