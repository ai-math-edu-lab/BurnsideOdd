import BurnsideOdd.Sp12UDecision
import BurnsideOdd.Sp12XTwoSep
import BurnsideOdd.Tau11.SelectedCells

namespace BurnsideOdd.LayoutStageNs
open RankCtx RankR S71c L510

variable {α : Type*} {C : RankCtx α}

theorem stream_shortUpper {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    (ax : (ctxR T).Axioms) {V G : Wd m} (prim : Primitive V) (nr : V ∉ (ctxR T).Root)
    (tight : RunCls.Tight T V) (j : ℕ) (text : FracPower (V.rotate j) G) :
    S47.Short (ctxR T) 13 G := by
  intro c hc h hG frac
  by_contra! big
  exact RunCls.not_tight_of_frac T ax prim nr j hc (S47.frac_sub text hG) frac big tight

end BurnsideOdd.LayoutStageNs
