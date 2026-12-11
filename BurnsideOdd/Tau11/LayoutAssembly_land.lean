import BurnsideOdd.Tau11.LayoutSaturated_high
import BurnsideOdd.Tau11.LayoutKernel_landed
import BurnsideOdd.Tau11.LayoutSeamLayout_main
import BurnsideOdd.Tau11.LayoutBlock_one

namespace BurnsideOdd.LayoutAssembly
open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry CLPREP CLPROT CLK7 CLB3 CLSAT2

set_option maxHeartbeats 1600000 in
theorem prepCaps11WithD_land {m n : ℕ} (odd : n % 2 = 1) (floor : 413 ≤ n) :
    PrepCaps11WithD m n (strongSat'' m n) := by
  classical
  intro k s w ne tight pass prep
  obtain ⟨g, P, wd, S, a, v, W₁, W₂, W₃, W₄, slot, tu, _, bd, lL, lR, _, _⟩ :=
    CLK7.b3Trace11_rebuiltL odd floor w ne tight prep
  have oneR : CLPROT.OneArmRes11 w g W₁ W₂ W₃ W₄ :=
    CLK7.oneArmRes11_land w g odd floor slot (CLSEAM.seamS1L_of w g floor slot)
      (CLSEAM.seamS1R_of w g floor slot) (CLB3.seamS2L_of_bound floor w g bd) lL lR
  have oneP := oneArmProtect_of w g floor oneR
  have two := twoArmProtect_final odd floor w g slot (fun _ hb => tu hb)
  have joint := twoArmJoint11 odd floor w g slot
  have hi := CLSAT2.highLiteralLeaf_of odd floor k s w g P wd S a v W₁ W₂ W₃ W₄ slot pass tu
  by_cases t2 : ∃ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right ∧
      g.middle = W₁ ++ W₂ ++ W₃ ∧ W₄ = [] ∧ natArms w g W₁ W₂ W₃ W₄ = 2
  · obtain ⟨D₁, D₂, E₁, E₂, ty, hM, h4, arms⟩ := t2
    have protR := twoArmProtectR_final odd floor w g slot arms
    have satR := satType2R_of odd floor slot arms hi
    subst h4
    have arR := arms_recut (D₁ := D₁) (D₂ := D₂) (E₁ := E₁) (E₂ := E₂) arms
    refine Or.inr ⟨g, _, _, _, _, _, _, dslot_recut floor slot ty hM, ?_, ?_, ?_⟩
    · intro few; omega
    · intro _; exact Or.inl (protR D₁ D₂ E₁ E₂ ty hM rfl arR)
    · intro a2 fe s2 j1 m2
      exact satR D₁ D₂ E₁ E₂ ty hM rfl ⟨a2, fe, s2, j1, m2⟩
  · have s2 : SatType2 (strongSat'' m n) w g P wd S a v W₁ W₂ W₃ W₄ := by
      intro D₁ D₂ E₁ E₂ ty hM h4 w1 w3 sat
      exact absurd ⟨D₁, D₂, E₁, E₂, ty, hM, h4, sat.1⟩ t2
    exact Or.inr ⟨g, g.left, W₁, W₂, W₃, W₄, g.right, dslot_of_slot slot,
      caps_at floor slot (unresCaps odd floor tight (slot_mid slot)) oneP two joint
        (saturation_of_split s2 (satType3''_of_marks floor slot (threeMarks_of odd floor tight slot)))⟩

theorem preparedGeometryWith_land {m n : ℕ} (odd : n % 2 = 1) (floor : 413 ≤ n) :
    PreparedGeometryWith m n (strongSat'' m n) :=
  preparedGeometryWith_of_capsD odd floor (prepCaps11WithD_land odd floor)

end BurnsideOdd.LayoutAssembly
