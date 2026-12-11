import BurnsideOdd.Tau11.LayoutProtected_perarm
import BurnsideOdd.Tau11.LayoutProtected_finalR
import BurnsideOdd.Tau11.LayoutSaturated_sat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind GapMid RunCls Sp12C Sp12D Sp12E
open CLPREP (cntLD cntRD ClipLD ClipRD natArmsD natArms Slot recutL recut1 recut2 recut3 recutR
  dslot_recut SaturatedD)

theorem recutPerArm_of {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
    (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    {P wd S a v W₁ W₂ W₃ W₄ : Wd m} (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (two0 : natArms w g W₁ W₂ W₃ W₄ = 2)
    (cen : ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
      g.middle = W₁ ++ W₂ ++ W₃ → W₄ = [] →
      SaturatedD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [] →
      CenMark w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃)) :
    CLSAT2.RecutPerArm w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro D₁ D₂ E₁ E₂ ty hM3 h4 sat
  have cm := cen D₁ D₂ E₁ E₂ ty hM3 h4 sat
  subst h4
  obtain ⟨twoR, -, -, -, meq⟩ := sat
  obtain ⟨dec, -⟩ := dslot_recut floor slot ty hM3
  have hll : g.left.length ≤ (recutL g D₁ W₁).length := by
    simp only [recutL, List.length_append]; omega
  have lr : LRd (s := s) (recutL g D₁ W₁) := leftReadR w g floor slot two0 ty
  have rr : RRd (s := s) (recutR g E₁ E₂ W₃) := rightReadR w g floor slot two0 ty
  have az := CLK7.anchZeroR11_of odd floor w g slot two0 D₁ D₂ E₁ E₂ ty hM3 twoR
  have wp := wpos floor w
  refine ⟨fun nc => ?_, fun hl => ?_, fun nc => ?_, fun hr => ?_⟩
  · by_cases ha : ArmLD w g (recutL g D₁ W₁)
    · exact az.1 ha nc
    · exact Sp12D.inside_empty wp (not_lt.mp ha)
  · by_cases hr : ClipRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
    · by_cases big : 1 < nrG (pw w g slot.1.2.1) (EcG (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) [])
      · exact prot_clipLG w g odd floor slot two0 dec hll lr rr twoR hl (Or.inl big)
      · exact (weak_false w g odd floor slot two0 dec hll lr rr twoR hl hr (Or.inr (by omega)) cm meq).elim
    · by_cases t : TenLD w g (recutL g D₁ W₁)
      · exact tenLG w g odd floor slot two0 dec hll lr rr twoR hl hr t
      · exact prot_clipLG w g odd floor slot two0 dec hll lr rr twoR hl (Or.inr ⟨hr, t⟩)
  · by_cases ha : ArmRD w g (recutL g D₁ W₁) (recut1 D₁ D₂ W₁) (recut2 D₁ D₂ E₁ W₁ W₂ W₃) (recut3 E₁ E₂ W₃) []
    · exact az.2 ha nc
    · exact Sp12D.inside_empty wp (not_lt.mp ha)
  · by_cases hl : ClipLD w g (recutL g D₁ W₁)
    · by_cases big : 1 < nlG (pw w g slot.1.2.1) (recutL g D₁ W₁).length
      · exact prot_clipRG w g odd floor slot two0 dec hll lr rr twoR hr (Or.inl big)
      · exact (weak_false w g odd floor slot two0 dec hll lr rr twoR hl hr (Or.inl (by omega)) cm meq).elim
    · exact prot_clipRG w g odd floor slot two0 dec hll lr rr twoR hr (Or.inr hl)

end BurnsideOdd.CLPROT
