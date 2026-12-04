import BurnsideOdd.Sp12AGStretch

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

section Alt
open RankCtx Ind S71 S71b S71c S71d L510 CanAlt GapMid WinLow Align CoreWider Sp12E

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

def LeftSp (X L₀ : Wd m) (pp qq : ℕ) : Prop :=
  pp < L₀.length → pp < qq → ∃ (lbl : ℕ) (b : Blk (Fin m × Bool)),
    lbl ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X ∧
    BlkOK (RankR.ctxR T) (5 * τ + 3) X lbl b ∧ b.p = pp

variable (dec : Wd m → Wd m → Dec10 m)

end Alt

end BurnsideOdd.Sp12AO
