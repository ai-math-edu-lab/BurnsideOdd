import BurnsideOdd.Prop719ActB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719a

open Ind RankR S71d Final

variable {m n τ k : ℕ}

section Frame

variable (T : TowerFull m n τ 0 (k : ℕ∞))

def Through (A B : Wd m) (κ : ℚ) : Prop :=
  ∃ c ∈ (ctxR T).Root, ∃ xa xb : Wd m, xa <:+ (T.dec k A B).A' ∧ xb <+: (T.dec k A B).B' ∧
    FracPower c (xa ++ (T.dec k A B).D₃ ++ xb) ∧
    κ * c.length < ((xa ++ (T.dec k A B).D₃ ++ xb).length : ℚ)

end Frame

end P719a

end BurnsideOdd
