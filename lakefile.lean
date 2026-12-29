import Lake
open Lake DSL

package «Teorema640CotaF2MenorWPosI» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema640CotaF2MenorWPosI» where

lean_lib «Teorema640CotaF2MenorWPosIVerificado» where
