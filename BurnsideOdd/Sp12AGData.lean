import BurnsideOdd.Sp12AGStretch
import BurnsideOdd.Sp12ED

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AG

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12E

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def Guards (A'' E B'' V L X : Wd m) (s₀ s₃ pp qq : ℕ) : Prop :=
  RightGd T (tieCR T) X pp qq s₃ (q0 T dec A'' E B'' L + τ * V.length) ∧
    LeftGd T (tieCR T) X pp s₀ (q0 T dec A'' E B'' L)

end Defs

end BurnsideOdd.Sp12AG
