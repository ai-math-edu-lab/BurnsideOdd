import BurnsideOdd.GapLongG
import BurnsideOdd.RunImg

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Inputs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def CanRwWinv (κ : ℚ) : Prop :=
  ∀ X : Wd m, X ∈ S47.SCan (RankR.ctxR T) κ →
    winv (RankR.ctxR T).inv X ∈ S47.SCan (RankR.ctxR T) κ ∧
    RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X) =
      winv (RankR.ctxR T).inv (RankR.canRw T (RankR.tieCR T) X)

end Inputs

end GapMid

end BurnsideOdd
