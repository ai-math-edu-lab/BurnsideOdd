import BurnsideOdd.Sp12WK

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12W

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P

theorem noflankAR {m n r : ℕ} (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (sh : ShapeA (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄) :
    (d.q ≤ d.c → d.b ≤ d.ev → d.nl + d.nr ≤ 2) ∧
    ((d.q ≤ d.c ↔ ¬ d.b ≤ d.ev) → d.nl + d.nr ≤ 2 + 2) ∧
    (¬ d.q ≤ d.c → ¬ d.b ≤ d.ev → d.nl + d.nr ≤ 2 + 4 ∧
      (d.nl + d.nr = 2 + 4 → d.leftEnd ∧ d.rightEnd)) := by
  obtain ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩ := slot.2.2.2.1
  obtain ⟨F, hF, sF⟩ := Sp12Q.lossR_of_shapeA d hn sh
  have lr := leftRead_of_shape hn seam vis (Or.inl sh)
  have p2L : ¬ 1 < d.nr ∨ d.nl ≤ d.ol + 1 := disj_of_imp (protect_leftR_two odd hn lr)
  have p1L : ¬ 0 < d.nr ∨ d.nl ≤ d.ol + 2 := disj_of_imp (protect_leftR_one odd hn vis lr)
  have pfL : ¬ d.b ≤ d.ev ∨ d.nl ≤ d.ol + 1 := disj_of_imp (protect_leftR_far odd hn vis lr)
  have p2R : ¬ 1 < d.nl ∨ d.nr ≤ d.orr + 1 := disj_of_imp (Sp12Q.protect_right d odd hn seam vis hF sF)
  have p1R : ¬ 0 < d.nl ∨ d.nr ≤ d.orr + 2 := disj_of_imp (protect_right_one (d := d) odd hn seam vis hF sF)
  have pfR : ¬ d.q ≤ d.c ∨ d.nr ≤ d.orr + 1 := disj_of_imp (protect_right_far (d := d) odd hn seam vis hF sF)
  have aL : ¬ d.q ≤ d.c ∨ d.nl ≤ 2 := disj_of_imp (fun h => Nat.le_of_not_gt (d.left_three_false odd hn h))
  have aR : ¬ d.b ≤ d.ev ∨ d.nr ≤ 2 := disj_of_imp (fun h => Nat.le_of_not_gt (d.right_three_false odd hn h))
  obtain ⟨oL, oR⟩ := d.ordinary odd hn
  have o2 : d.ol ≤ 2 := Sp12Q.outer_le _ _
  have o2' : d.orr ≤ 2 := Sp12Q.outer_le _ _
  have o0L : ¬ d.q ≤ d.c ∨ d.ol = 0 := disj_of_imp (fun h => Sp12Q.outer_zero _ (by omega))
  have o0R : ¬ d.b ≤ d.ev ∨ d.orr = 0 := disj_of_imp (fun h => Sp12Q.outer_zero _ (by omega))
  refine ⟨fun hA hB => by omega, fun h => ?_, fun hA hB => ?_⟩
  · by_cases hA : d.q ≤ d.c
    · have hB : ¬ d.b ≤ d.ev := h.mp hA
      omega
    · have hB : d.b ≤ d.ev := by by_contra nb; exact hA (h.mpr nb)
      omega
  · refine ⟨by omega, fun h6 => ?_⟩
    by_cases le : d.leftEnd
    · by_cases re : d.rightEnd
      · exact ⟨le, re⟩
      · have : d.orr ≤ 1 := Sp12Q.outer_le_one _ re
        omega
    · have : d.ol ≤ 1 := Sp12Q.outer_le_one _ le
      omega

theorem prepNoFlankA_proved {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) : Sp12Q.PrepNoFlankA m n := by
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot nfl nfr vis sh
  let d : Sp12P.Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  exact noflankAR d odd hn slot vis sh

end BurnsideOdd.Sp12W
