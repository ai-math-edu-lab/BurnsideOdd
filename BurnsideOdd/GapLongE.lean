import BurnsideOdd.GapLongC
import BurnsideOdd.CanAlt

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

noncomputable abbrev labsX (X : Wd m) : List ℕ := (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels

noncomputable abbrev turnedX (X : Wd m) : List ℕ :=
  (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X) X

def AltDec (X : Wd m) (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) : Prop :=
  RankR.canRw T (RankR.tieCR T) X = CanAlt.altWord X q₀ Bk (turnedX T X).length ∧
    ∀ j, j < (turnedX T X).length →
      CanAlt.BlkOK (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) (Bk j)

end Defs

end GapMid

end BurnsideOdd
