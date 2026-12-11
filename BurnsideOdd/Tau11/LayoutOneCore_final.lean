import BurnsideOdd.Tau11.LayoutOneCore_clipR

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLONE

open RankCtx RankR Ind S71 S71d GapMid RunCls Sp12C Sp12D Sp12E AssemblyGeometry CLPREP

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

def ClipLRes (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ClipL w g → CLPROT.LeftRead11 w g →
    ¬ g.s₃ < w.q + 11*w.V.length → ¬ w.q + 11*w.V.length < g.rawEnd →
    cntL w g ≤ 3 ∧ (cntL w g = 3 → CLPREP.LE w)

def ClipRRes (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ClipR w g W₁ W₂ W₃ W₄ → CLPROT.RightRead11 w g →
    ¬ w.q < g.s₀ → ¬ g.raw < w.q →
    cntR w g W₁ W₂ W₃ W₄ ≤ 3 ∧ (cntR w g W₁ W₂ W₃ W₄ = 3 → CLPREP.REx w g W₁ W₂ W₃ W₄)

theorem oneArmRes11_final (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (s1L : SeamS1L w g P wd S a v W₁ W₂ W₃ W₄) (s1R : SeamS1R w g P wd S a v W₁ W₂ W₃ W₄)
    (s2L : SeamS2L w g P wd S a v W₁ W₂ W₃ W₄)
    (rl : ClipLRes w g W₁ W₂ W₃ W₄) (rr : ClipRRes w g W₁ W₂ W₃ W₄) :
    CLPROT.OneArmRes11 w g W₁ W₂ W₃ W₄ := by
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have cAL : ClipL w g → ArmL w g := fun h => by
    unfold ClipL at h; unfold ArmL; omega
  have cAR : ClipR w g W₁ W₂ W₃ W₄ → ArmR w g W₁ W₂ W₃ W₄ := fun h => by
    unfold ClipR at h; unfold ArmR; omega
  refine oneArmRes11_main w g odd floor slot s1L s1R s2L ?_ ?_
  · intro oc cL
    have sh := shapeA_of_cond w g slot oc
    have rd := leftRead_x w g floor slot (oneSeamL_of w g floor slot s1L s2L oc (cAL cL)) (Or.inl sh)
    by_cases h1 : g.s₃ < w.q + 11*w.V.length
    · exact clipL_of w g odd floor slot oc cL rd (Or.inl h1)
    · by_cases h2 : w.q + 11*w.V.length < g.rawEnd
      · exact clipL_of w g odd floor slot oc cL rd (Or.inr h2)
      · exact rl oc cL rd h1 h2
  · intro oc cR
    have sh := shapeA_of_cond w g slot oc
    have rd := rightRead_y w g floor slot (oneSeamR_of w g floor slot s1R oc (cAR cR)) sh
    by_cases h1 : w.q < g.s₀
    · exact clipR_of w g odd floor slot oc cR rd (Or.inl h1)
    · by_cases h2 : g.raw < w.q
      · exact clipR_of w g odd floor slot oc cR rd (Or.inr h2)
      · exact rr oc cR rd h1 h2

end BurnsideOdd.CLONE
