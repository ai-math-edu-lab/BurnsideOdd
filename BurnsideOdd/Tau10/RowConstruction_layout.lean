import BurnsideOdd.Tau10.RowConstruction_classifier
import BurnsideOdd.Tau10.RowConstruction_alt
import BurnsideOdd.Tau10.RowConstruction_selection
import BurnsideOdd.Tau10.RowConstruction_grid

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E S47h

private theorem first_base {m n τ k : ℕ} {T : TowerFull m n τ 0 (k : ℕ∞)}
    {a P l d₁ d₂ d₃ v Y : Wd m} (h : (setData T (D0 T)).TurnP1 k a P l d₁ d₂ d₃ v Y) :
    T.TurnP1 k a P l d₁ d₂ d₃ v Y := by
  have tri := h.tri
  rw [(setData_extends T (D0 T)).tri_eq (by omega)] at tri
  have Z := h.hZ
  rw [setData_Can_of_le T _ le_rfl] at Z
  refine ⟨tri,h.hL,h.hv₀,h.hD₂,Z,?_⟩
  intro u R pref can
  rw [← setData_Can_of_le T (D0 T) le_rfl] at can
  have r := h.hZ3 u R pref can
  rwa [setData_Can_of_le T _ le_rfl,setData_can_of_le T _ le_rfl] at r

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

end BurnsideOdd.TenRows.RowConstruction
