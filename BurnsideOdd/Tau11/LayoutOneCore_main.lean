import BurnsideOdd.Tau11.LayoutOneCore_cases

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLONE

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E AssemblyGeometry CLPREP CLK7

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

def SeamS1L (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ArmL w g → W₄ = [] →
    ¬ cw11 w (c2 g W₁ W₂) < cw11 w (c3 g W₁ W₂ W₃) → OneSeam11 w g P wd S a v

def SeamS1R (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ArmR w g W₁ W₂ W₃ W₄ → W₄ = [] →
    ¬ cw11 w (c0 g) < cw11 w (c1 g W₁) → OneSeam11 w g P wd S a v

def SeamS2L (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  OneCond w g W₁ W₂ W₃ W₄ → ArmL w g → W₂ = [] → FracPower a W₄ →
    ¬ g.s₃ < w.q + 11*w.V.length → OneSeam11 w g P wd S a v

theorem per_W4 {W₁ W₂ W₃ W₄ : Wd m} (h2 : W₂ = []) (hp : 0 < natPeriodic w g W₁ W₂ W₃ W₄) :
    cw11 w (c3 g W₁ W₂ W₃) < cw11 w (c4 g W₁ W₂ W₃ W₄) := by
  subst h2
  unfold natPeriodic at hp
  have e : c2 g W₁ [] = c1 g W₁ := by simp [c1, c2]
  rw [e] at hp
  simp only [lt_irrefl, if_false, Nat.zero_add] at hp
  by_contra h
  simp only [h, if_false] at hp
  omega

theorem sides_W3 {W₁ W₂ W₃ : Wd m} (hs : 0 < natSides w g W₁ W₂ W₃)
    (h1 : ¬ cw11 w (c0 g) < cw11 w (c1 g W₁)) : cw11 w (c2 g W₁ W₂) < cw11 w (c3 g W₁ W₂ W₃) := by
  unfold natSides at hs
  simp only [h1, if_false, Nat.zero_add] at hs
  by_contra h
  simp only [h, if_false] at hs
  omega

theorem sides_pos {W₁ W₂ W₃ W₄ : Wd m} (oc : OneCond w g W₁ W₂ W₃ W₄) : 0 < natSides w g W₁ W₂ W₃ := by
  rcases oc.2 with ⟨-, -, h⟩ | ⟨h, -⟩ <;> omega

theorem oneSeamL_of (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (s1 : SeamS1L w g P wd S a v W₁ W₂ W₃ W₄) (s2 : SeamS2L w g P wd S a v W₁ W₂ W₃ W₄)
    (oc : OneCond w g W₁ W₂ W₃ W₄) (aL : ArmL w g) : OneSeam11 w g P wd S a v := by
  have naR := notR_of_one w g oc.1 aL
  have hp := per_pos w g oc
  have hs := sides_pos w g oc
  rcases shapeA_of_cond w g slot oc with ⟨-, -, -, -, -, h1, -, h3, -⟩ | ⟨-, -, -, -, -, -, h4⟩ |
      ⟨-, -, -, h2, -, -, -, f4, -⟩
  · rw [side_zero w g h1 h3] at hs; omega
  · by_cases v3 : cw11 w (c2 g W₁ W₂) < cw11 w (c3 g W₁ W₂ W₃)
    · exact seamL_side w g floor slot aL naR h4 v3
    · exact s1 oc aL h4 v3
  · by_cases hsr : g.s₃ < w.q + 11*w.V.length
    · exact seamL_rem w g floor slot aL naR h2 f4 (per_W4 w g h2 hp) hsr
    · exact s2 oc aL h2 f4 hsr

theorem oneSeamR_of (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄) (s1 : SeamS1R w g P wd S a v W₁ W₂ W₃ W₄)
    (oc : OneCond w g W₁ W₂ W₃ W₄) (aR : ArmR w g W₁ W₂ W₃ W₄) : OneSeam11 w g P wd S a v := by
  have naL := notL_of_one w g oc.1 aR
  have hs := sides_pos w g oc
  by_cases v1 : cw11 w (c0 g) < cw11 w (c1 g W₁)
  · exact seamR_side w g floor slot aR naL v1
  rcases shapeA_of_cond w g slot oc with ⟨-, -, -, -, -, h1, -, h3, -⟩ | ⟨-, -, -, -, -, -, h4⟩ |
      ⟨-, -, -, h2, -, -, -, f4, -⟩
  · rw [side_zero w g h1 h3] at hs; omega
  · exact s1 oc aR h4 v1
  · exact seamR_W3 w g floor slot aR naL h2 (sides_W3 w g hs v1)

theorem oneArmRes11_main (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (s1L : SeamS1L w g P wd S a v W₁ W₂ W₃ W₄) (s1R : SeamS1R w g P wd S a v W₁ W₂ W₃ W₄)
    (s2L : SeamS2L w g P wd S a v W₁ W₂ W₃ W₄)
    (cl : OneClipL11 w g W₁ W₂ W₃ W₄) (cr : OneClipR11 w g W₁ W₂ W₃ W₄) :
    CLPROT.OneArmRes11 w g W₁ W₂ W₃ W₄ := by
  intro few cond
  have oc : OneCond w g W₁ W₂ W₃ W₄ := ⟨few, cond⟩
  have hp := per_pos w g oc
  have sh := shapeA_of_cond w g slot oc
  refine ⟨fun aL => ⟨fun _ cL => anchZeroL_one w g odd floor slot hp
      (leftRead_x w g floor slot (oneSeamL_of w g floor slot s1L s2L oc aL) (Or.inl sh)) aL cL,
      fun cL => cl oc cL⟩,
    fun aR => ⟨fun _ cR => anchZeroR_one w g odd floor slot hp
      (rightRead_y w g floor slot (oneSeamR_of w g floor slot s1R oc aR) sh) aR cR,
      fun cR => cr oc cR⟩⟩

end BurnsideOdd.CLONE
