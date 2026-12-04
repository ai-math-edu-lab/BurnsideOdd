import BurnsideOdd.Sp12QProtect
import BurnsideOdd.Sp12QFinal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12Q

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U Sp12P

theorem outer_zero {c : Prop} (mk : Prop) (h : ¬ c) : Sp12U.Window.outer c mk = 0 := by
  classical
  unfold Sp12U.Window.outer
  simp [h]

theorem short_mono {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)} {i j : ℕ} {p : Wd m} (h : i ≤ j)
    (sp : S47.Short (ctxR T) i p) : S47.Short (ctxR T) j p :=
  fun c hc x hx fx => lt_of_lt_of_le (sp c hc x hx fx) (Nat.mul_le_mul_right _ h)

theorem noflankB {m n r : ℕ} (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P w S a v W₁ W₂ W₃ W₄ p : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (loss : P = d.l₀ ++ p) (sp : S47.Short (ctxR d.T) 24 p)
    (two : d.leftEnd → d.rightEnd → False) :
    (d.q ≤ d.c → d.b ≤ d.ev → d.nl + d.nr ≤ 4) ∧
    ((d.q ≤ d.c ↔ ¬ d.b ≤ d.ev) → d.nl + d.nr ≤ 4 + 2) ∧
    (¬ d.q ≤ d.c → ¬ d.b ≤ d.ev → d.nl + d.nr ≤ 4 + 4 ∧
      (d.nl + d.nr = 4 + 4 → d.leftEnd ∧ d.rightEnd)) := by
  obtain ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩ := slot.2.2.2.1
  have prot : 1 < d.nr → d.nl ≤ d.ol + 1 := protect_left24 d odd hn seam vis loss sp
  have aL : d.q ≤ d.c → d.nl ≤ 2 := fun h => Nat.le_of_not_gt (d.left_three_false odd hn h)
  have aR : d.b ≤ d.ev → d.nr ≤ 2 := fun h => Nat.le_of_not_gt (d.right_three_false odd hn h)
  obtain ⟨oL, oR⟩ := d.ordinary odd hn
  have o2 : d.ol ≤ 2 := outer_le _ _
  have r5 : d.nr ≤ 5 := by have : d.orr ≤ 2 := outer_le _ _; omega
  have o0 : d.q ≤ d.c → d.ol = 0 := fun h => outer_zero _ (by omega)
  have o1 : ¬ d.leftEnd → d.ol ≤ 1 := fun h => outer_le_one _ h
  have r4 : ¬ d.rightEnd → d.nr ≤ 4 := fun h => by have : d.orr ≤ 1 := outer_le_one _ h; omega
  refine ⟨fun hA hB => by have := aL hA; have := aR hB; omega, fun h => ?_, fun hA hB => ?_⟩
  · by_cases hA : d.q ≤ d.c
    · have := aL hA; have := o0 hA
      by_cases h2 : 1 < d.nr
      · have := prot h2; omega
      · omega
    · have hB : d.b ≤ d.ev := by
        by_contra nb; exact hA (h.mpr nb)
      have := aR hB
      by_cases h2 : 1 < d.nr
      · have := prot h2; omega
      · omega
  · have seven : d.nl + d.nr ≤ 7 := by
      by_cases h2 : 1 < d.nr
      · have := prot h2
        by_cases hle : d.leftEnd
        · have := r4 (fun hre => two hle hre); omega
        · have := o1 hle; omega
      · omega
    exact ⟨by omega, fun h => absurd h (by omega)⟩

def PrepNoFlankA (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    ¬ q0 s.val (s.val.dec (k+1+1)) A'' E B'' L < s₀ →
    ¬ s₃ < q0 s.val (s.val.dec (k+1+1)) A'' E B'' L + 12 * V.length →
    ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
    ShapeA (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
      (AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
          armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 2) ∧
      ((AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ ↔
          ¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀) →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
          armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 2 + 2) ∧
      (¬ AnchL s.val (s.val.dec (k+1+1)) A'' E B'' L s₀ S₀ →
        ¬ AnchR s.val (s.val.dec (k+1+1)) A'' E B'' V L s₀ pp qq S₀ →
        armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
            armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ ≤ 2 + 4 ∧
          (armL s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ +
              armR s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 2 + 4 →
            LeftEnd s.val (s.val.dec (k+1+1)) A'' E B'' V a₀ a₁ L kr mm ∧
              RightEnd s.val (s.val.dec (k+1+1)) A'' E B'' V L kr))

theorem prepNoFlankAB_of {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n) (hA : PrepNoFlankA m n) :
    PrepNoFlankAB m n := by
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot nfl nfr vis base hb
  have ax : (ctxR s.val).Axioms := (hyps s.val (by omega) (by decide) (by omega)).1
  let d : Sp12P.Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  obtain ⟨I0, I4, I6, IBase, n0, n1, n2, n3, n4, n5, n6, n7, n8, nBase, cnt, b0, b4, b6, bBase,
      c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, hlate, hins, ncl, ncr, w1, w2, w3, w4,
      hvis, hmid, vL, vR, eL, eR, two⟩ :=
    prep_count s.val (by norm_num) odd (by omega) (by omega) s.property.1 slot
  rcases hb with ⟨hA', rfl⟩ | ⟨hB3, rfl⟩ | ⟨hB4, rfl⟩
  · exact hA r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ slot nfl nfr vis hA'
  · obtain ⟨p, D₂, D₃, t, E₁, E₂, hP, -, -, -, -, -, triD, -⟩ := hB3
    have sp : S47.Short (ctxR s.val) 24 p := short_mono (by change 12 ≤ 24; norm_num)
      (FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨p, ⟨p, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩))
    exact noflankB d odd hn slot vis hP sp two
  · obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP, -, -, -, -, -, -, triD, triE, hp, he'⟩ := hB4
    have se : S47.Short (ctxR s.val) 12 e' :=
      FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
    have sD : S47.Short (ctxR s.val) 12 D₁ :=
      FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩)
    have sp : S47.Short (ctxR s.val) 24 p := by rw [hp]; exact se.append sD
    obtain ⟨i1, i2, i3⟩ := noflankB d odd hn slot vis hP sp two
    change (d.q ≤ d.c → d.b ≤ d.ev → d.nl + d.nr ≤ 5) ∧
      ((d.q ≤ d.c ↔ ¬ d.b ≤ d.ev) → d.nl + d.nr ≤ 5 + 2) ∧
      (¬ d.q ≤ d.c → ¬ d.b ≤ d.ev → d.nl + d.nr ≤ 5 + 4 ∧
        (d.nl + d.nr = 5 + 4 → d.leftEnd ∧ d.rightEnd))
    refine ⟨fun hA hB => by have := i1 hA hB; omega, fun h => by have := i2 h; omega,
      fun hA hB => ?_⟩
    have := (i3 hA hB).1
    exact ⟨by omega, fun h => absurd h (by have := (i3 hA hB); omega)⟩

end BurnsideOdd.Sp12Q
