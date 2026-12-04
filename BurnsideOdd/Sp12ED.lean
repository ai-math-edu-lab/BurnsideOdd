import BurnsideOdd.Sp12CB
import BurnsideOdd.LemH12XG
import BurnsideOdd.Sp12EB
import BurnsideOdd.Sp12EC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12E

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def ProdWinE (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ) (X L₀ M R₀ : Wd m)
    (s₀ s₃ pp qq : ℕ) (S₀ S₁ : Wd m) : Prop :=
  ProdWin T A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ ∧
  EditL T (tieCR T) X L₀ (Cw T (T.dec k) A'' E B'') s₀ pp S₀ ∧
  EditR T (tieCR T) X L₀ M (Cw T (T.dec k) A'' E B'') s₃ qq S₁ ∧
  (Prep T A'' E B'' → SeamE T A'' E B'' X L₀ M R₀)

end Defs

end BurnsideOdd.Sp12E
