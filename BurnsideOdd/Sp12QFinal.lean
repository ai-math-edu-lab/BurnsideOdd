import BurnsideOdd.Sp12QSeam

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12Q

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U Sp12P

def PrepNoFlankAB (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    ¬ q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ →
    ¬ s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length →
    ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ → ∀ base : ℕ,
      ((ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧ base = 2) ∨
        (ShapeB3 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧ base = 4) ∨
        (ShapeB4 (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∧ base = 5)) →
      (AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
          armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ base) ∧
      ((AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ ↔
          ¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀) →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
          armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ base + 2) ∧
      (¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        ¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
            armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ base + 4 ∧
          (armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
              armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = base + 4 →
            LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm ∧
              RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr))

theorem prepNoFlank_of {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n)
    (hab : PrepNoFlankAB m n) (entry : PrepJointEntry m n) : PrepNoFlank m n 12 := by
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot nfl nfr
  let d : Sp12P.Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  obtain ⟨oL, oR⟩ := d.ordinary odd hn
  have l5 : d.nl ≤ 5 := by have : d.ol ≤ 2 := outer_le _ _; omega
  have r5 : d.nr ≤ 5 := by have : d.orr ≤ 2 := outer_le _ _; omega
  refine ⟨fun _ => l5, fun _ => r5, fun vis base hb => ?_⟩
  rcases hb with hb | hb | ⟨hBC, rfl⟩
  · exact hab r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ slot nfl nfr vis base (Or.inl hb)
  · exact hab r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ slot nfl nfr vis base (Or.inr (Or.inl hb))
  · rcases hBC with hB4 | hC
    · exact hab r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
        W₁ W₂ W₃ W₄ slot nfl nfr vis 5 (Or.inr (Or.inr ⟨hB4, rfl⟩))
    · obtain ⟨I0, I4, I6, IBase, n0, n1, n2, n3, n4, n5, n6, n7, n8, nBase, cnt, b0, b4, b6, bBase,
          c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, hlate, hins, ncl, ncr, w1, w2, w3, w4,
          hvis, hmid, vL, vR, eL, eR, two⟩ :=
        prep_count s.val (by norm_num) odd (by omega) (by omega) s.property.1 slot
      exact noflankC d odd hn entry slot hC vis two

end BurnsideOdd.Sp12Q
