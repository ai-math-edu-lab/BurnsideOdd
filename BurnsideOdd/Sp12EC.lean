import BurnsideOdd.CoreWiderA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12E

section Alt
open RankCtx Ind S71 S71b S71c S71d L510 CanAlt GapMid WinLow Align CoreWider

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

def EditL (X L₀ C : Wd m) (s₀ pp : ℕ) (S₀ : Wd m) : Prop :=
  (S₀ = [] ∧ pp ≤ L₀.length ∧ seg C 0 s₀ = seg X 0 pp) ∨
  (∃ (lbl : ℕ) (b : Blk (Fin m × Bool)) (U : Wd m),
    lbl ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X ∧
    BlkOK (RankR.ctxR T) (5 * τ + 3) X lbl b ∧ pp = b.p ∧ S₀ <+: b.E ∧
    C.take s₀ = U ++ b.D ++ b.v.take (keptR b))

def EditR (X L₀ M C : Wd m) (s₃ qq : ℕ) (S₁ : Wd m) : Prop :=
  (∃ (lbl : ℕ) (b : Blk (Fin m × Bool)) (W : Wd m),
    lbl ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X ∧
    BlkOK (RankR.ctxR T) (5 * τ + 3) X lbl b ∧ S₁ = b.D ∧ C.drop s₃ = b.v.take (keptR b) ++ W) ∨
  (S₁ = [] ∧ L₀.length + M.length ≤ qq ∧ C.drop s₃ = X.drop qq)

variable (dec : Wd m → Wd m → Dec10 m)

end Alt

end BurnsideOdd.Sp12E
