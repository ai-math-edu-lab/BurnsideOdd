import BurnsideOdd.Sp12PCancel

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12Q

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U Sp12P

def PrepJointEntry (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 12 (k+1+1)) (A B A'' E B'' V a₀ a₁ G L R : Wd m) (kr mm : ℕ)
    (X L₀ M R₀ : Wd m) (s₀ s₃ pp qq : ℕ) (S₀ S₁ P w S a v W₁ W₂ W₃ W₄ : Wd m)
    (A₀ B₀ x t y u Y Q : Wd m),
    PrepSlot s.val A B A'' E B'' V a₀ a₁ G L R kr mm X L₀ M R₀ s₀ s₃ pp qq S₀ S₁ P w S a v
      W₁ W₂ W₃ W₄ →
    SeamEW s.val A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q →
    ShapeC (ctxR s.val) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ →
    ArmsVis s.val (s.val.dec (k+1+1)) A'' E B'' V L L₀ M s₀ pp qq S₀ →
    MarkedEntry (ctxR s.val) A₀ L₀ (w0 a₀ a₁ mm) →
    MarkedEntry (ctxR s.val) (winv (ctxR s.val).inv B₀) (winv (ctxR s.val).inv R₀)
      (winv (ctxR s.val).inv (w0 a₀ a₁ mm)) → False

theorem joint_window {m n r : ℕ} (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    (entry : PrepJointEntry m n) {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (hC : ShapeC (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (cL : Sp12P.Window.AtCapacity (d.q ≤ d.c) d.leftEnd d.nl)
    (cR : Sp12P.Window.AtCapacity (d.b ≤ d.ev) d.rightEnd d.nr) : False := by
  obtain ⟨A₀, B₀, x, t, y, u, Y, Q, seam⟩ := slot.2.2.2.1
  have nl2 : 1 < d.nl := by
    rcases cL with ⟨_, h⟩ | ⟨_, h | ⟨h, _⟩⟩ <;> omega
  have nr2 : 1 < d.nr := by
    rcases cR with ⟨_, h⟩ | ⟨_, h | ⟨h, _⟩⟩ <;> omega
  obtain ⟨cA, cB, -, -, -, pA, sB, -, -, eA, eB, lP, rS, -⟩ := id seam
  have la : d.l₀ <+: A₀ :=
    lP.trans (List.IsPrefix.trans ⟨x ++ t, by rw [eA, List.append_assoc]⟩ pA)
  have br : d.r₀ <:+ B₀ := rS.trans (List.IsSuffix.trans ⟨u ++ y, by rw [eB]⟩ sB)
  have eL := d.left_entry odd hn cL nr2 cA la
  have eR := d.right_entry odd hn cR nl2 cB br
  exact entry r d.stage d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
    d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄ A₀ B₀ x t y u Y Q
    slot seam hC vis eL eR

theorem prepJoint_of_entry {m n : ℕ} (odd : n % 2 = 1) (hn : 449 ≤ n)
    (entry : PrepJointEntry m n) : PrepJoint m n 12 := by
  intro r s A B left mid right V a₀ a₁ G L R kr mm X l₀ M r₀ s₀ s₃ pp qq S₀ S₁ P w S a v
    W₁ W₂ W₃ W₄ slot hC fl vis caps
  let d : Sp12P.Window m n r := ⟨s,A,B,left,mid,right,V,a₀,a₁,G,L,R,X,l₀,M,r₀,S₀,S₁,kr,mm,s₀,s₃,
    pp,qq,slot.1.1,slot.2.1⟩
  exact joint_window d odd hn entry slot hC vis caps.1 caps.2

theorem outer_le (c mk : Prop) : Sp12U.Window.outer c mk ≤ 2 := by
  classical
  unfold Sp12U.Window.outer
  split_ifs <;> omega

theorem outer_le_one (c : Prop) {mk : Prop} (h : ¬ mk) : Sp12U.Window.outer c mk ≤ 1 := by
  classical
  unfold Sp12U.Window.outer
  split_ifs <;> omega

theorem noflankC {m n r : ℕ} (d : Sp12P.Window m n r) (odd : n % 2 = 1) (hn : 449 ≤ n)
    (entry : PrepJointEntry m n) {P w S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : PrepSlot d.T d.A d.B d.left d.middle d.right d.V d.a₀ d.a₁ d.gap d.L d.R d.kr d.mm
      d.X d.l₀ d.mid d.r₀ d.s₀ d.s₃ d.pp d.qq d.S₀ d.S₁ P w S a v W₁ W₂ W₃ W₄)
    (hC : ShapeC (ctxR d.T) P d.l₀ d.mid d.r₀ w S a v W₁ W₂ W₃ W₄)
    (vis : ArmsVis d.T d.dec d.left d.middle d.right d.V d.L d.l₀ d.mid d.s₀ d.pp d.qq d.S₀)
    (two : d.leftEnd → d.rightEnd → False) :
    (d.q ≤ d.c → d.b ≤ d.ev → d.nl + d.nr ≤ 5) ∧
    ((d.q ≤ d.c ↔ ¬ d.b ≤ d.ev) → d.nl + d.nr ≤ 5 + 2) ∧
    (¬ d.q ≤ d.c → ¬ d.b ≤ d.ev → d.nl + d.nr ≤ 5 + 4 ∧
      (d.nl + d.nr = 5 + 4 → d.leftEnd ∧ d.rightEnd)) := by
  have aL : d.q ≤ d.c → d.nl ≤ 2 := fun h => Nat.le_of_not_gt (d.left_three_false odd hn h)
  have aR : d.b ≤ d.ev → d.nr ≤ 2 := fun h => Nat.le_of_not_gt (d.right_three_false odd hn h)
  obtain ⟨oL, oR⟩ := d.ordinary odd hn
  have l5 : d.nl ≤ 5 := by have : d.ol ≤ 2 := outer_le _ _; omega
  have r5 : d.nr ≤ 5 := by have : d.orr ≤ 2 := outer_le _ _; omega
  have l4 : ¬ d.leftEnd → d.nl ≤ 4 := fun h => by have : d.ol ≤ 1 := outer_le_one _ h; omega
  have r4 : ¬ d.rightEnd → d.nr ≤ 4 := fun h => by have : d.orr ≤ 1 := outer_le_one _ h; omega
  have joint := joint_window d odd hn entry slot hC vis
  have eight : ¬ d.q ≤ d.c → ¬ d.b ≤ d.ev → d.nl + d.nr ≤ 8 := by
    intro hA hB
    by_contra big
    by_cases hle : d.leftEnd <;> by_cases hre : d.rightEnd
    · exact two hle hre
    · have := r4 hre
      exact joint (Or.inr ⟨hA, Or.inl (by omega)⟩) (Or.inr ⟨hB, Or.inr ⟨by omega, hre⟩⟩)
    · have := l4 hle
      exact joint (Or.inr ⟨hA, Or.inr ⟨by omega, hle⟩⟩) (Or.inr ⟨hB, Or.inl (by omega)⟩)
    · have := l4 hle; have := r4 hre; omega
  refine ⟨fun hA hB => by have := aL hA; have := aR hB; omega, fun h => ?_, fun hA hB => ?_⟩
  · by_cases hA : d.q ≤ d.c
    · have := aL hA; omega
    · have hB : d.b ≤ d.ev := by
        by_contra nb; exact hA (h.mpr nb)
      have := aR hB; omega
  · have := eight hA hB
    exact ⟨by omega, fun h => absurd h (by omega)⟩

end BurnsideOdd.Sp12Q
