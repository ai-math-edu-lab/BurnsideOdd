import BurnsideOdd.Tau11.LayoutPrepared_sat
import BurnsideOdd.Tau11.LayoutPrepared_t3w

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry

section
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

def ThreePlacement' (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) : Prop :=
  ∃ Y P u S b v D₁ D₃' E₃ Rt ρ : Wd m,
    TurnG (ctxR s.val) Y g.X P u S b v ∧ 11*b.length ≤ u.length ∧
    T3W.TurnT3W (setData s.val (D0 s.val)).toTower (k+1) b u P S v g.left D₁ D₃' E₃ Rt ∧
    Rt = ρ ++ S ∧ g.middle = D₃' ++ E₃ ++ ρ ∧
    GapMid.Pat (w.V.rotate w.kr) w.mark 2 <:+: g.middle

theorem noThree' (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (h : ThreePlacement' w g) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,t,big,three,forward,eq,pat⟩ := h
  exact T3W.space718_type3_cell floor w.pre t big three forward (eq ▸ pat)

def ThreeMarks (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  g.middle = W₁ ++ W₃ ++ W₄ → W₂ = [] → W₁ ≠ [] → W₃ ≠ [] → W₄ ≠ [] →
    Saturated w g W₁ W₂ W₃ W₄ → GapMid.Pat (w.V.rotate w.kr) w.mark 2 <:+: g.middle

end

end BurnsideOdd.CLPREP
