import BurnsideOdd.Tau11.LayoutProtected_clip02
import BurnsideOdd.Tau11.LayoutProtected_tenMid

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E S47h
open CLPREP.Sp11 (PWin)
open CLPREP (cntL cntR c0 c4 ArmL ArmR ClipL ClipR natArms natFlanks natClips natSides
  natPeriodic natMarks natCharge Slot ProtL ProtR OneArmProtect TwoArmProtect pair)

section Joint

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

theorem joint_of_prot (floor : 413 ≤ n) {W₁ W₂ W₃ W₄ : Wd m} (pl : ProtL w g)
    (pr : ProtR w g W₁ W₂ W₃ W₄) : natMarks w g W₁ W₂ W₃ W₄ ≤ 2 * natClips w g W₁ W₂ W₃ W₄ := by
  have wp := wpos floor w
  have noL : ¬ ArmL w g → cntL w g = 0 := fun h => Sp12D.inside_empty wp (not_lt.mp h)
  have noR : ¬ ArmR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ = 0 := fun h =>
    Sp12D.inside_empty wp (not_lt.mp h)
  obtain ⟨xC, yC, eC, hxC, hyC, iC, jC⟩ : ∃ x y, natClips w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g) ∧ (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄) := pair
  obtain ⟨xK, yK, eK, hxK, hyK, iK, jK⟩ : ∃ x y, natCharge w g W₁ W₂ W₃ W₄ = x + y ∧ x ≤ 1 ∧
      y ≤ 1 ∧ (x = 1 ↔ ClipL w g ∧ CLPREP.LE w ∧ 0 < cntL w g) ∧
      (y = 1 ↔ ClipR w g W₁ W₂ W₃ W₄ ∧ CLPREP.REx w g W₁ W₂ W₃ W₄ ∧ 0 < cntR w g W₁ W₂ W₃ W₄) := pair
  have eM : natMarks w g W₁ W₂ W₃ W₄ =
      cntL w g + cntR w g W₁ W₂ W₃ W₄ - natCharge w g W₁ W₂ W₃ W₄ := rfl
  have kL : xK ≤ cntL w g := by
    by_cases h : xK = 1
    · have := (iK.mp h).2.2; omega
    · omega
  have kR : yK ≤ cntR w g W₁ W₂ W₃ W₄ := by
    by_cases h : yK = 1
    · have := (jK.mp h).2.2; omega
    · omega
  have pL : cntL w g - xK ≤ 2*xC := by
    by_cases ha : ArmL w g
    · by_cases hc : ClipL w g
      · have c1 := iC.mpr hc
        obtain ⟨b3, e3⟩ := pl.2 hc
        by_cases h3 : cntL w g = 3
        · have := iK.mpr ⟨hc, e3 h3, by omega⟩; omega
        · omega
      · have := pl.1 ha hc
        omega
    · have := noL ha; omega
  have pR : cntR w g W₁ W₂ W₃ W₄ - yK ≤ 2*yC := by
    by_cases ha : ArmR w g W₁ W₂ W₃ W₄
    · by_cases hc : ClipR w g W₁ W₂ W₃ W₄
      · have c1 := jC.mpr hc
        obtain ⟨b3, e3⟩ := pr.2 hc
        by_cases h3 : cntR w g W₁ W₂ W₃ W₄ = 3
        · have := jK.mpr ⟨hc, e3 h3, by omega⟩; omega
        · omega
      · have := pr.1 ha hc
        omega
    · have := noR ha; omega
  omega

end Joint

section Res

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (t : Tight s.val w.V)

def AnchZero11 (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ = 2 →
    (ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) →
    (ArmL w g → ¬ ClipL w g → cntL w g = 0) ∧
    (ArmR w g W₁ W₂ W₃ W₄ → ¬ ClipR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ = 0)

def B3Trace11 (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ = 2 →
    ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ →
    ClipR w g W₁ W₂ W₃ W₄ → LossStageNs.RightTrace s.val (k+1+1) a wd S g.right

def OneArmRes11 (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ ≤ 1 →
    ((natFlanks w g + natClips w g W₁ W₂ W₃ W₄ = 2 ∧ 0 < natPeriodic w g W₁ W₂ W₃ W₄ ∧
        0 < natSides w g W₁ W₂ W₃) ∨
      (natSides w g W₁ W₂ W₃ = 2 ∧ natPeriodic w g W₁ W₂ W₃ W₄ = 1)) →
    (ArmL w g → ProtL w g) ∧ (ArmR w g W₁ W₂ W₃ W₄ → ProtR w g W₁ W₂ W₃ W₄)

end Res

section Main

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
variable (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)

theorem twoArmProtect_of (odd : n % 2 = 1) (floor : 413 ≤ n) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (az : AnchZero11 w g P wd S a v W₁ W₂ W₃ W₄) (rt : B3Trace11 w g P wd S a v W₁ W₂ W₃ W₄)
    :
    TwoArmProtect w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro two sh
  obtain ⟨zl, zr⟩ := az two sh
  have rsh : ClipR w g W₁ W₂ W₃ W₄ →
      (ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
        (ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∧
          LossStageNs.RightTrace s.val (k+1+1) a wd S g.right)) := fun hc => by
    rcases sh with hA | hB3
    · exact Or.inl hA
    · exact Or.inr ⟨hB3, rt two hB3 hc⟩
  by_cases both : ClipL w g ∧ ClipR w g W₁ W₂ W₃ W₄
  · by_cases weak : (pw w g slot.1.2.1).nl ≤ 1 ∨ (pw w g slot.1.2.1).nr ≤ 1
    · exact clip02 w g odd floor slot two sh (fun h => rt two h both.2) both.1 both.2 weak
    · have hl : 1 < (pw w g slot.1.2.1).nl := by omega
      have hr : 1 < (pw w g slot.1.2.1).nr := by omega
      exact joint_of_prot w g floor
        ⟨fun _ h => absurd both.1 h, fun hc => prot_clipL2 w g odd floor slot two sh hc (Or.inl hr)⟩
        ⟨fun _ h => absurd both.2 h,
          fun hc => prot_clipR2 w g odd floor slot two (rsh hc) hc (Or.inl hl)⟩
  · refine joint_of_prot w g floor ⟨zl, fun hc => ?_⟩ ⟨zr, fun hc => ?_⟩
    · have nr : ¬ ClipR w g W₁ W₂ W₃ W₄ := fun h => both ⟨hc, h⟩
      by_cases tMid : TenL w g
      · exact prot_ten w g odd floor slot two sh hc nr tMid
      · exact prot_clipL2 w g odd floor slot two sh hc (Or.inr ⟨nr, tMid⟩)
    · have nl : ¬ ClipL w g := fun h => both ⟨h, hc⟩
      exact prot_clipR2 w g odd floor slot two (rsh hc) hc (Or.inr nl)

theorem oneArmProtect_of (floor : 413 ≤ n) {W₁ W₂ W₃ W₄ : Wd m}
    (res : OneArmRes11 w g W₁ W₂ W₃ W₄) : OneArmProtect w g W₁ W₂ W₃ W₄ := by
  intro few cond
  obtain ⟨hl, hr⟩ := res few cond
  have vp : 0 < w.V.length := w.pre.2.1.1.length_pos
  have cAL : ClipL w g → ArmL w g := fun h => by
    unfold ClipL at h; unfold ArmL; omega
  have cAR : ClipR w g W₁ W₂ W₃ W₄ → ArmR w g W₁ W₂ W₃ W₄ := fun h => by
    unfold ClipR at h; unfold ArmR; omega
  apply joint_of_prot w g floor
  · by_cases ha : ArmL w g
    · exact hl ha
    · exact ⟨fun h => absurd h ha, fun h => absurd (cAL h) ha⟩
  · by_cases ha : ArmR w g W₁ W₂ W₃ W₄
    · exact hr ha
    · exact ⟨fun h => absurd h ha, fun h => absurd (cAR h) ha⟩

end Main

end BurnsideOdd.CLPROT
