import BurnsideOdd.Tau11.LayoutPrepared_three
import BurnsideOdd.Tau11.LayoutPrepared_leaves
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankR RankCtx Ind Final GapMid RunCls Sp12C S71 S47h AssemblyGeometry

section Defs

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

def OrdinaryPlacement'' (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (A B : Wd m) : Prop :=
  ∃ P x t u S y r b v Y Q D₁ D₂ D₃ P₀ E₁ E₂ E₃ : Wd m,
    Sp12E.SeamEW s.val w.left w.side w.right g.X g.left g.middle g.right
      A B P x t u S y r b v Y Q ∧ u.length < n*b.length ∧
    (ctxR s.val).Type2 P S v g.left D₁ D₂ D₃ P₀ E₁ E₂ E₃ g.right ∧
    g.middle = D₃ ++ P₀ ++ E₃ ∧
    let raw := g.raw
    let atCut := fun h => raw + (h - g.pp)
    let l := g.left.length + (P719.lcp D₃ D₁).length
    let d := l + (P719.dM D₃ D₁ D₂).length
    let p := d + (P719.dQ D₃ D₁ D₂ ++ P₀ ++ P719.lcp E₃ E₁).length
    let e := p + (P719.dM E₃ E₁ E₂).length
    let z := fun j => w.q + w.kr % w.V.length + j * w.V.length
    let len := w.mark.length
    let splits := fun j h => z j < atCut h ∧ atCut h < z j + len
    let stop := w.q + 11*w.V.length
    let cl := raw < w.q ∧ w.q < atCut l
    let cr := atCut e < stop ∧ stop < g.rawEnd
    (w.q < g.s₀ ∨ cl) ∧ (g.s₃ < stop ∨ cr) ∧
    (EqualEnd cl (Sp12D.inside z len 10 (max raw w.q) (atCut l)).card ∧
      (cl → (Sp12D.inside z len 10 (max raw w.q) (atCut l)).card = 2 → ¬ LE w)) ∧
    (EqualEnd cr (Sp12D.inside z len 10 (atCut e) (min stop g.rawEnd)).card ∧
      (cr → (Sp12D.inside z len 10 (atCut e) (min stop g.rawEnd)).card = 2 →
        ¬ RE w ∧ ¬ (atCut e ≤ z 10 ∧ z 10 + len ≤ min stop g.rawEnd))) ∧
    ∃ j : ℕ, g.pp < l ∧ e < g.qq ∧ w.q ≤ z j ∧ z (j+4) + len ≤ stop ∧
      g.raw ≤ z j ∧ z (j+4) + len ≤ g.rawEnd ∧
      splits j l ∧ splits (j+1) d ∧ atCut d ≤ z (j+2) ∧ z (j+2)+len ≤ atCut p ∧
      splits (j+3) p ∧ splits (j+4) e

end Defs

def strongSat'' (m n : ℕ) : SatP m n :=
  fun _ _ w g => (∃ A B, OrdinaryPlacement'' w g A B) ∨ ThreePlacement' w g

end BurnsideOdd.CLPREP
