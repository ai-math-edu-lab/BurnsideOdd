import BurnsideOdd.Sp12EC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AG

section Alt
open RankCtx Ind S71 S71b S71c S71d L510 CanAlt GapMid WinLow Align CoreWider Sp12E

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

def RightGd (X : Wd m) (pp qq s₃ e : ℕ) : Prop :=
  (∃ P u S, Turned T tieW X P u S ∧
      (pp < P.length → qq ≤ P.length ∧ SideBit T (seg X qq P.length)) ∧
      (qq ≤ P.length ∨ (P.length ≤ qq ∧ qq ≤ P.length + u.length ∧
        ∃ c ∈ (RankR.ctxR T).Root, FracPower c (seg X P.length qq)))) ∨ e ≤ s₃

def LeftGd (X : Wd m) (pp s₀ q : ℕ) : Prop :=
  (∃ P u S E₂, Turned T tieW X P u S ∧ (RankR.ctxR T).Side E₂ ∧ S = E₂ ++ X.drop pp) ∨ s₀ ≤ q

variable (dec : Wd m → Wd m → Dec10 m)

end Alt

end BurnsideOdd.Sp12AG
