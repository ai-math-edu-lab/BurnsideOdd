import BurnsideOdd.Sp12AOStretch
import BurnsideOdd.Sp12AGData

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12E

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def GuardsS (A'' E B'' V L X L₀ : Wd m) (s₀ s₃ pp qq : ℕ) : Prop :=
  Sp12AG.Guards T dec A'' E B'' V L X s₀ s₃ pp qq ∧ LeftSp T (tieCR T) X L₀ pp qq

end Defs

end BurnsideOdd.Sp12AO
