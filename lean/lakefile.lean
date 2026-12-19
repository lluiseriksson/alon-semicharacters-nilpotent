import Lake
open Lake DSL

package alonSemicharacters where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib AlonSemicharacters where
  roots := #[`AlonSemicharacters]
