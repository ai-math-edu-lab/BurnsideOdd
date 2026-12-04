import BurnsideOdd.GapMidB
import BurnsideOdd.Prop719ActF

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open Ind S71d

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

def MidPieceBudget : Prop :=
  ∀ M : Wd m, P719a.MidForm (RankR.ctxR T) M → ∀ V : Wd m, NonRoot T V →
    ∀ (a₀ a₁ X₁ : Wd m) (kr mm : ℕ), R78Data T V a₀ a₁ X₁ kr mm →
    ∀ F : Wd m, F <:+: M → ¬ Pat (V.rotate kr) (pw (a₀ ++ a₁) mm ++ a₀) 3 <:+: F

end GapMid

end BurnsideOdd
