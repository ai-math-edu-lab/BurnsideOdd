import BurnsideOdd.Section3
import BurnsideOdd.TowerFull

namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace TowerFull

theorem h7 (T : TowerFull m n τ δ R) : T.toTower.H7 := T.ih7

theorem h11 (T : TowerFull m n τ δ R) : T.toTower.H11 := T.ih11

theorem h12 (T : TowerFull m n τ δ R) : T.toTower.H12 δ := T.ih12

theorem ih12Suffix (T : TowerFull m n τ δ R) : T.IH12Suffix := by
  intro i hk A A₂ hA hs
  obtain ⟨E₂, E₃, A₂', tri, e1, e2⟩ := T.toTower.ih12_suffix T.h7 T.h12 hk hA hs
  exact ⟨A₂', E₂, E₃, tri, e1, e2⟩

end TowerFull

end BurnsideOdd
