import BurnsideOdd.Rank2Q

set_option linter.unusedSectionVars false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind

variable {m n τ : ℕ}

theorem hcan1_assemble (hn1 : 1 ≤ n) (hτ2 : 2 ≤ τ) (T₀ : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞))
    (hT : T₀.toTower.RelSpecUpTo 0) (D : RankData m) (hD : D.can = (Final.DF T₀).can)
    (C : RankStep T₀ D) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) :
    ∀ X, (assemble hn1 hτ2 T₀ hT D C).can 1 X = can1 n X := by
  intro X
  show (setData T₀ D).can (0 + 1) X = can1 n X
  rw [setData_can_succ, hD]
  exact Low.can1_eq T₀ (T₀.dec 0) hτ hn hodd hT X

end Rank2

end BurnsideOdd
