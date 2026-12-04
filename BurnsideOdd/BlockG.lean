import BurnsideOdd.BlockF

namespace BurnsideOdd

namespace Blk

open RankCtx L510 S71 S71b S71c

variable {α : Type*}

def RightEnd8 (X W : List α) (s a e : ℕ) : Prop :=
  ∃ x0, a ≤ x0 + X.length ∧ s ≤ x0 ∧ x0 + 8 * X.length = e ∧
    win W x0 (8 * X.length) = (List.replicate 8 X).flatten

section DecL

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool}

set_option maxHeartbeats 1000000 in
theorem decide_eqBL (hC : C.Axioms) (K₀ : TC.Std C)
    (hcan : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (hR7 : Right712AtL C θ lam m lo hi X) (hL7 : Left712AtL C θ lam m lo hi X)
    (htie : L510.TieAgree C θ lam m lo hi tieW) (TR : ThinR C θ lam m lo hi X tieW)
    (TL : ThinL C θ lam m lo hi X tieW)
    {W W' : List α} {s e s' a : ℕ} {u : List α}
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hw : win W s (e - s) = win W' s' (e - s)) (hs : s ≤ a) (hae : a + u.length ≤ e)
    (he : e ≤ W.length) (he' : s' + (e - s) ≤ W'.length)
    (hL : s < a ∨ (a = 0 ∧ s' = 0))
    (hR : a + u.length < e ∨ (e = W.length ∧ s' + (e - s) = W'.length))
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hLc : (s = 0 ∧ s' = 0) ∨ LeftEnd7 X W s a u.length)
    (hRc : (e = W.length ∧ s' + (e - s) = W'.length) ∨ RightEnd7 X W s a e)
    (hRc8 : (e = W.length ∧ s' + (e - s) = W'.length) ∨ RightEnd8 X W s a e)
    (hLc8 : (s = 0 ∧ s' = 0) ∨
      (s + 8 * X.length ≤ e ∧ win W s (8 * X.length) = (List.replicate 8 X).flatten))
    (hbR : (e = W.length ∧ s' + (e - s) = W'.length) ∨ TwoAfterW C θ W a e ∨ (s = 0 ∧ s' = 0))
    (hbL : (s = 0 ∧ s' = 0) ∨ TwoBeforeW C θ W' s' (s' + (a - s)) ∨
      (e = W.length ∧ s' + (e - s) = W'.length)) :
    (a ∈ C.canCfgW θ lam m (tieW W) W ↔ s' + (a - s) ∈ C.canCfgW θ lam m (tieW W') W') := by
  revert hbR hbL
  obtain ⟨b0, hb0, hfb0, hlo0, hhi0⟩ := hmeas
  have ho' := ho.transfer hw hs hae he he' hL hR
  have hu : win W a u.length = u := ho.win
  have hu' : win W' (s' + (a - s)) u.length = u := ho'.win
  have hcM := win_congr (j := 0) (m := a - s) hw (by omega) he' (by omega)
  have hcM' := win_congr (j := a + u.length - s) (m := e - (a + u.length)) hw (by omega) he'
    (by omega)
  simp only [Nat.add_zero] at hcM
  rw [show s + (a + u.length - s) = a + u.length by omega,
    show s' + (a + u.length - s) = s' + (a - s) + u.length by omega] at hcM'
  have dec : ∀ (V : List α) (t b : ℕ), win V b u.length = u → t ≤ b → b + u.length ≤ t + (e - s) →
      t + (e - s) ≤ V.length →
      V = V.take t ++ win V t (b - t) ++ u ++ (win V (b + u.length) (t + (e - s) - (b + u.length)) ++
        V.drop (t + (e - s))) := by
    intro V t b hub h1 h2 h3
    have e1 := take_win V t (b - t)
    rw [Nat.add_sub_cancel' h1] at e1
    have e2 := win_drop (W := V) (i := b + u.length) (l := t + (e - s) - (b + u.length)) (by omega)
    rw [Nat.add_sub_cancel' h2] at e2
    rw [e1, e2]
    have e3 := take_win_drop (W := V) (s := b) (e := b + u.length) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, hub] at e3
    exact e3
  have hWd := dec W s a hu hs (by omega) (by omega)
  have hW'd := dec W' s' (s' + (a - s)) hu' (by omega) (by omega) he'
  rw [show s' + (a - s) - s' = a - s by omega, ← hcM,
    show s' + (e - s) - (s' + (a - s) + u.length) = e - (a + u.length) by omega, ← hcM'] at hW'd
  rw [show s + (e - s) = e by omega] at hWd
  set L := W.take s with hLdef
  set M := win W s (a - s) with hMdef
  set M' := win W (a + u.length) (e - (a + u.length)) with hM'def
  set R := W.drop e with hRdef
  set L' := W'.take s' with hL'def
  set R' := W'.drop (s' + (e - s)) with hR'def
  have hLl : L.length = s := by rw [hLdef, List.length_take]; omega
  have hL'l : L'.length = s' := by rw [hL'def, List.length_take]; omega
  have hMl : M.length = a - s := win_length (by omega)
  have hM'l : M'.length = e - (a + u.length) := win_length (by omega)
  have hLM : (L ++ M).length = a := by rw [List.length_append, hLl, hMl]; omega
  have hL'M : (L' ++ M).length = s' + (a - s) := by rw [List.length_append, hL'l, hMl]
  have hX : (L ++ M ++ u ++ M').length = e := by
    simp only [List.length_append]; rw [hLl, hMl, hM'l]; omega
  have hlong : ∀ (V P Q : List α), V = P ++ u ++ Q → OccAt C θ V P.length u →
      C.LongOcc θ V P u Q := by
    intro V P Q hV hoV
    obtain ⟨P₁, Q₁, hl₁, hP₁⟩ := hoV
    have h1 : P₁ = P := by
      rw [← hl₁.prefix_eq, hP₁, hV, List.append_assoc, List.take_left' rfl]
    have h2 : Q₁ = Q := by
      have := hl₁.1.symm.trans hV
      rw [h1] at this
      simpa [List.append_assoc] using this
    rw [← h1, ← h2]
    exact hl₁
  have hlW := hlong W (L ++ M) (M' ++ R) (by rw [hWd]) (by rw [hLM]; exact ho)
  have hlW' := hlong W' (L' ++ M) (M' ++ R') (by rw [hW'd]) (by rw [hL'M]; exact ho')
  have HW : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) := by rw [← hWd]; exact H
  have HW' : C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) := by rw [← hW'd]; exact H'
  have hlW2 : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) := by
    rw [← hWd]; exact hlW
  have hlW2' : C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') := by
    rw [← hW'd]; exact hlW'
  have hMu : win W s (a + u.length - s) = M ++ u := by
    rw [show a + u.length - s = (a - s) + u.length by omega, win_add,
      show s + (a - s) = a by omega, hu]
  clear_value L M M' R L' R'
  have hLs : (s = 0 ∧ s' = 0) → L = [] ∧ L' = [] := fun ⟨h1, h2⟩ =>
    ⟨by rw [hLdef, h1, List.take_zero], by rw [hL'def, h2, List.take_zero]⟩
  have hRe : (e = W.length ∧ s' + (e - s) = W'.length) → R = [] ∧ R' = [] := fun ⟨h1, h2⟩ =>
    ⟨by rw [hRdef, h1, List.drop_length], by rw [hR'def, h2, List.drop_length]⟩
  have regL : LeftEnd7 X W s a u.length → ∃ Suf, (List.replicate 7 X).flatten ++ Suf = M ++ u := by
    rintro ⟨Suf, hSuf⟩
    rw [hMu] at hSuf
    exact ⟨Suf, hSuf⟩
  have regR : RightEnd7 X W s a e →
      (∃ Pre, Pre ++ (List.replicate 7 X).flatten = L ++ M ++ u ++ M' ∧
        (L ++ M).length ≤ Pre.length) ∧
      (∃ Pre, Pre ++ (List.replicate 7 X).flatten = L' ++ M ++ u ++ M' ∧
        (L' ++ M).length ≤ Pre.length) := by
    rintro ⟨x0, hax, hsx, hxe, hX8⟩
    have hPuM : (L ++ M) ++ u ++ M' = W.take e := by
      rw [hWd]
      rw [show L ++ M ++ u ++ (M' ++ R) = ((L ++ M) ++ u ++ M') ++ R by
        simp only [List.append_assoc]]
      rw [List.take_left' (by rw [hX])]
    have hPuM' : (L' ++ M) ++ u ++ M' = W'.take (s' + (e - s)) := by
      rw [hW'd]
      rw [show L' ++ M ++ u ++ (M' ++ R') = ((L' ++ M) ++ u ++ M') ++ R' by
        simp only [List.append_assoc]]
      rw [List.take_left' (by simp only [List.length_append]; rw [hL'l, hMl, hM'l]; omega)]
    have hX8' : win W' (s' + (x0 - s)) (7 * X.length) = (List.replicate 7 X).flatten := by
      rw [← hX8]
      have := win_congr (j := x0 - s) (m := 7 * X.length) hw (by omega) he' (by omega)
      rw [show s + (x0 - s) = x0 by omega] at this
      exact this.symm
    have hreg : W.take x0 ++ (List.replicate 7 X).flatten = (L ++ M) ++ u ++ M' := by
      rw [hPuM, ← hX8, take_win, hxe]
    have hreg' : W'.take (s' + (x0 - s)) ++ (List.replicate 7 X).flatten =
        (L' ++ M) ++ u ++ M' := by
      have hxe' : s' + (x0 - s) + 7 * X.length = s' + (e - s) := by omega
      have t := take_win W' (s' + (x0 - s)) (7 * X.length)
      rw [hX8', hxe'] at t
      rw [hPuM']; exact t
    have l1 : (W.take x0).length = x0 := by rw [List.length_take]; omega
    have l2 : (W'.take (s' + (x0 - s))).length = s' + (x0 - s) := by
      rw [List.length_take]; omega
    have l3 : (L ++ M).length ≤ (W.take x0).length := by rw [l1, hLM]; exact hax
    have l4 : (L' ++ M).length ≤ (W'.take (s' + (x0 - s))).length := by rw [l2, hL'M]; omega
    exact ⟨⟨W.take x0, hreg, l3⟩, ⟨W'.take (s' + (x0 - s)), hreg', l4⟩⟩
  have regR8 : RightEnd8 X W s a e →
      (∃ Pre, Pre ++ (List.replicate 8 X).flatten = L ++ M ++ u ++ M' ∧
        (L ++ M).length ≤ Pre.length + X.length) ∧
      (∃ Pre, Pre ++ (List.replicate 8 X).flatten = L' ++ M ++ u ++ M' ∧
        (L' ++ M).length ≤ Pre.length + X.length) := by
    rintro ⟨x0, hax, hsx, hxe, hX8⟩
    have hPuM : (L ++ M) ++ u ++ M' = W.take e := by
      rw [hWd]
      rw [show L ++ M ++ u ++ (M' ++ R) = ((L ++ M) ++ u ++ M') ++ R by
        simp only [List.append_assoc]]
      rw [List.take_left' (by rw [hX])]
    have hPuM' : (L' ++ M) ++ u ++ M' = W'.take (s' + (e - s)) := by
      rw [hW'd]
      rw [show L' ++ M ++ u ++ (M' ++ R') = ((L' ++ M) ++ u ++ M') ++ R' by
        simp only [List.append_assoc]]
      rw [List.take_left' (by simp only [List.length_append]; rw [hL'l, hMl, hM'l]; omega)]
    have hX8' : win W' (s' + (x0 - s)) (8 * X.length) = (List.replicate 8 X).flatten := by
      rw [← hX8]
      have := win_congr (j := x0 - s) (m := 8 * X.length) hw (by omega) he' (by omega)
      rw [show s + (x0 - s) = x0 by omega] at this
      exact this.symm
    have hreg : W.take x0 ++ (List.replicate 8 X).flatten = (L ++ M) ++ u ++ M' := by
      rw [hPuM, ← hX8, take_win, hxe]
    have hreg' : W'.take (s' + (x0 - s)) ++ (List.replicate 8 X).flatten =
        (L' ++ M) ++ u ++ M' := by
      have hxe' : s' + (x0 - s) + 8 * X.length = s' + (e - s) := by omega
      have t := take_win W' (s' + (x0 - s)) (8 * X.length)
      rw [hX8', hxe'] at t
      rw [hPuM']; exact t
    have l1 : (W.take x0).length = x0 := by rw [List.length_take]; omega
    have l2 : (W'.take (s' + (x0 - s))).length = s' + (x0 - s) := by
      rw [List.length_take]; omega
    have l3 : (L ++ M).length ≤ (W.take x0).length + X.length := by rw [l1, hLM]; exact hax
    have l4 : (L' ++ M).length ≤ (W'.take (s' + (x0 - s))).length + X.length := by
      rw [l2, hL'M]; omega
    exact ⟨⟨W.take x0, hreg, l3⟩, ⟨W'.take (s' + (x0 - s)), hreg', l4⟩⟩
  have hLctx : (L = [] ∧ L' = []) ∨ (LeftContext C θ lam m lo hi L M u (M' ++ R) ∧
      LeftContext C θ lam m lo hi L' M u (M' ++ R')) := by
    rcases hLc with h | h
    · exact Or.inl (hLs h)
    · rcases hLc8 with h8 | ⟨hse, h8⟩
      · exact Or.inl (hLs h8)
      · obtain ⟨Suf, hSuf⟩ := regL h
        have hd : M ++ u ++ (M' ++ R) = W.drop s := by
          rw [hWd, show L ++ M ++ u ++ (M' ++ R) = L ++ (M ++ u ++ (M' ++ R)) by
            simp only [List.append_assoc], ← hLl, List.drop_left]
        have hd' : M ++ u ++ (M' ++ R') = W'.drop s' := by
          rw [hW'd, show L' ++ M ++ u ++ (M' ++ R') = L' ++ (M ++ u ++ (M' ++ R')) by
            simp only [List.append_assoc], ← hL'l, List.drop_left]
        have h8' : win W' s' (8 * X.length) = (List.replicate 8 X).flatten := by
          rw [← h8]
          have := win_congr (j := 0) (m := 8 * X.length) hw (by omega) he' (by omega)
          simpa using this.symm
        have e1 : (List.replicate 8 X).flatten <+: M ++ u ++ (M' ++ R) := by
          rw [hd, ← h8]
          exact List.take_prefix _ _
        have e2 : (List.replicate 8 X).flatten <+: M ++ u ++ (M' ++ R') := by
          rw [hd', ← h8']
          exact List.take_prefix _ _
        exact Or.inr ⟨hL7 L M u (M' ++ R) Suf HW (by simpa only [List.append_assoc] using hlW2)
          ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hSuf (by simpa only [List.append_assoc] using e1),
          hL7 L' M u (M' ++ R') Suf HW' (by simpa only [List.append_assoc] using hlW2')
          ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hSuf (by simpa only [List.append_assoc] using e2)⟩
  have hRctx : (R = [] ∧ R' = []) ∨ (C.RightContext θ lam m lo hi (L ++ M) u M' R ∧
      C.RightContext θ lam m lo hi (L' ++ M) u M' R') := by
    rcases hRc8 with h | h
    · exact Or.inl (hRe h)
    · obtain ⟨⟨Pre, hreg, hpre⟩, ⟨Pre', hreg', hpre'⟩⟩ := regR8 h
      exact Or.inr ⟨hR7 _ u M' R _ HW hlW2 ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hreg hpre,
        hR7 _ u M' R' _ HW' hlW2' ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hreg' hpre'⟩
  have hTA : TwoAfterW C θ W a e → L510.TwoAfter C θ L M u M' R := by
    rintro ⟨q, j, hq, hj, v, S', hv, hlt⟩
    refine ⟨q, j, ?_, ?_, v, S', ?_, ?_⟩
    · rw [← hWd, hLM]; exact hq
    · rw [← hWd]; exact hj
    · rw [← hWd]; exact hv
    · rw [hX]; exact hlt
  have hTB : TwoBeforeW C θ W' s' (s' + (a - s)) → L510.TwoBefore C θ L' M u (M' ++ R') := by
    rintro ⟨p, p₂, hp, hp₂, hlt⟩
    have e : L' ++ M ++ u ++ (M' ++ R') = W' := hW'd.symm
    refine ⟨p, p₂, ?_, ?_, ?_⟩
    · rw [e, hL'M]; exact hp
    · rw [e]; exact hp₂
    · rw [hL'l]; exact hlt
  intro hbR hbL
  have key : (L ++ M).length ∈ C.canCfgW θ lam m (tieW (L ++ M ++ u ++ (M' ++ R)))
      (L ++ M ++ u ++ (M' ++ R)) ↔ (L' ++ M).length ∈ C.canCfgW θ lam m
        (tieW (L' ++ M ++ u ++ (M' ++ R'))) (L' ++ M ++ u ++ (M' ++ R')) := by
    by_cases hok : ((R = [] ∧ R' = []) ∨ L510.TwoAfter C θ L M u M' R) ∧
        ((L = [] ∧ L' = []) ∨ L510.TwoBefore C θ L' M u (M' ++ R'))
    · have ht := htie L M u M' R L' R' HW HW' hlW2 hlW2' hLctx hRctx hok
      refine L510.decide_local (lo := lo) (hi := hi) K₀ hcan htri HW HW' hlW2 hlW2' ?_ ?_ ht
      · rcases hok.1 with h | h
        · exact Or.inl h
        · rcases hRctx with h' | ⟨h1, -⟩
          · exact Or.inl h'
          · exact Or.inr ⟨h1, h⟩
      · rcases hok.2 with h | h
        · exact Or.inl h
        · rcases hLctx with h' | ⟨-, h2⟩
          · exact Or.inl h'
          · exact Or.inr ⟨h2, h⟩
    · rcases not_and_or.mp hok with hno | hno
      · obtain ⟨hne, hnT⟩ := not_or.mp hno
        have hL0 : L = [] ∧ L' = [] := by
          rcases hbR with h | h | h
          · exact absurd (hRe h) hne
          · exact absurd (hTA h) hnT
          · exact hLs h
        obtain ⟨r1, r2⟩ : C.RightContext θ lam m lo hi (L ++ M) u M' R ∧
            C.RightContext θ lam m lo hi (L' ++ M) u M' R' := by
          rcases hRctx with h | h
          · exact absurd h hne
          · exact h
        have hRE : RightEnd7 X W s a e := by
          rcases hRc with h | h
          · exact absurd (hRe h) hne
          · exact h
        obtain ⟨⟨Pre, hreg, hpre⟩, -⟩ := regR hRE
        exact TR L M u M' R L' R' Pre hL0.1 hL0.2 HW HW' hlW2 hlW2' r1 r2 hreg hpre hne hnT
          (sparseR_of hC HW hlW2 hreg hpre hnT)
      · obtain ⟨hne, hnT⟩ := not_or.mp hno
        have hR0 : R = [] ∧ R' = [] := by
          rcases hbL with h | h | h
          · exact absurd (hLs h) hne
          · exact absurd (hTB h) hnT
          · exact hRe h
        obtain ⟨l1, l2⟩ : LeftContext C θ lam m lo hi L M u (M' ++ R) ∧
            LeftContext C θ lam m lo hi L' M u (M' ++ R') := by
          rcases hLctx with h | h
          · exact absurd h hne
          · exact h
        have hLE : LeftEnd7 X W s a u.length := by
          rcases hLc with h | h
          · exact absurd (hLs h) hne
          · exact h
        obtain ⟨Suf, hSuf⟩ := regL hLE
        exact TL L M u M' R L' R' Suf hR0.1 hR0.2 HW HW' hlW2 hlW2' l1 l2 hSuf hne hnT
          (sparseL_of hC HW' hlW2' hSuf hnT)
  rw [← hWd, ← hW'd, hLM, hL'M] at key
  exact key

structure NamedBL (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α)
    (tieW : List α → ℕ → Bool) : Prop where
  std0 : TC.Std C
  can_inv : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y)
  tri_inv : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃)
  right712 : Right712AtL C θ lam m lo hi X
  left712 : Left712AtL C θ lam m lo hi X
  tie : L510.TieAgree C θ lam m lo hi tieW
  thinR : ThinR C θ lam m lo hi X tieW
  thinL : ThinL C θ lam m lo hi X tieW

set_option maxHeartbeats 1000000 in
theorem cor_7_16_wordBL (hC : C.Axioms) (K : Std C θ lam m X)
    (NB : NamedBL C θ lam m 0 (2 * C.n + 1) X tieW) {L₁ R₁ L₂ R₂ : List α} {S : ℕ}
    (hτ : 15 ≤ C.τ) (hS : C.τ ≤ S)
    (H₁ : C.WordHyp θ (L₁ ++ (List.replicate C.τ X).flatten ++ R₁))
    (H₂ : C.WordHyp θ (L₂ ++ (List.replicate C.τ X).flatten ++ R₂))
    (HY : C.WordHyp θ (L₁ ++ (List.replicate S X).flatten ++ R₂))
    (h₁ : C.canCfgW θ lam m (tieW (L₁ ++ (List.replicate C.τ X).flatten ++ R₁))
      (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) = [])
    (h₂ : C.canCfgW θ lam m (tieW (L₂ ++ (List.replicate C.τ X).flatten ++ R₂))
      (L₂ ++ (List.replicate C.τ X).flatten ++ R₂) = []) :
    C.canCfgW θ lam m (tieW (L₁ ++ (List.replicate S X).flatten ++ R₂))
        (L₁ ++ (List.replicate S X).flatten ++ R₂) = [] ∧
      C.canR θ lam m (tieW (L₁ ++ (List.replicate S X).flatten ++ R₂))
        (L₁ ++ (List.replicate S X).flatten ++ R₂) = L₁ ++ (List.replicate S X).flatten ++ R₂ := by
  have DB := fun {W W' : List α} {s e s' a : ℕ} {u : List α} =>
    @decide_eqBL α C θ lam m 0 (2 * C.n + 1) X tieW hC NB.std0 NB.can_inv NB.tri_inv NB.right712
      NB.left712 NB.tie NB.thinR NB.thinL W W' s e s' a u
  have hnil : C.canCfgW θ lam m (tieW (L₁ ++ (List.replicate S X).flatten ++ R₂))
      (L₁ ++ (List.replicate S X).flatten ++ R₂) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    have hXl := K.prim.length_pos
    obtain ⟨u, ho⟩ := OccAt.of_label hC HY (mem_labels_of_canCfg ha)
    have hmeas := meas_all hC HY ho
    have hYl := pow_len (W := L₁ ++ (List.replicate S X).flatten ++ R₂) rfl
    have h1l := pow_len (W := L₁ ++ (List.replicate C.τ X).flatten ++ R₁) rfl
    have h2l := pow_len (W := L₂ ++ (List.replicate C.τ X).flatten ++ R₂) rfl
    have hend := ho.end_le
    have hτS : C.τ * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hS
    classical
    have hex : ∃ j, a ≤ L₁.length + j * X.length :=
      ⟨a, by have := Nat.le_mul_of_pos_right a hXl; omega⟩
    set j := Nat.find hex with hjdef
    have hj : a ≤ L₁.length + j * X.length := Nat.find_spec hex
    have hjmin : ∀ i, i < j → L₁.length + i * X.length < a := by
      intro i hi
      have := Nat.find_min hex hi
      omega
    by_cases hP : j + 7 ≤ C.τ
    ·
      have e2 : (j + 2) * X.length = j * X.length + 2 * X.length := by ring
      have m2 : (j + 2) * X.length ≤ C.τ * X.length := Nat.mul_le_mul_right _ (by omega)
      have e7 : (C.τ - 7) * X.length + 7 * X.length = C.τ * X.length := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have m7 : j * X.length ≤ (C.τ - 7) * X.length := Nat.mul_le_mul_right _ (by omega)
      have hendu : a + u.length < L₁.length + j * X.length + 2 * X.length := by
        by_contra hc
        have := common_lt_two hC K rfl ho (p := max a L₁.length)
          (q := L₁.length + j * X.length + 2 * X.length) (le_max_left _ _) (le_max_right _ _)
          (by omega) (by omega) (by omega)
        omega
      have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂) 0
          ((L₁.length + C.τ * X.length) - 0) =
          win (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) 0
            ((L₁.length + C.τ * X.length) - 0) := by
        simp only [Nat.sub_zero]
        unfold win
        simp only [List.drop_zero]
        rw [pow_take rfl hS, pow_take rfl le_rfl]
      have hX7 : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
          (L₁.length + (C.τ - 7) * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
        pow_win rfl (by omega)
      have hX8 : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
          (L₁.length + (C.τ - 8) * X.length) (8 * X.length) = (List.replicate 8 X).flatten :=
        pow_win rfl (by omega)
      have f1 : (C.τ - 8) * X.length + X.length = (C.τ - 7) * X.length := by
        rw [← Nat.succ_mul]; congr 1; omega
      have f2 : (C.τ - 8) * X.length + 8 * X.length = C.τ * X.length := by
        rw [← Nat.add_mul]; congr 1; omega
      have key := DB HY H₁ ho hw (Nat.zero_le _) (by omega) (by omega) (by omega)
        (by rcases Nat.eq_zero_or_pos a with h | h
            · exact Or.inr ⟨h, rfl⟩
            · exact Or.inl h) (Or.inl (by omega)) hmeas (Or.inl ⟨rfl, rfl⟩)
        (Or.inr ⟨L₁.length + (C.τ - 7) * X.length, by omega, Nat.zero_le _, by omega, hX7⟩)
        (Or.inr ⟨L₁.length + (C.τ - 8) * X.length, by omega, Nat.zero_le _, by omega, hX8⟩)
        (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
      simp only [Nat.zero_add, Nat.sub_zero] at key
      rw [h₁] at key
      exact List.not_mem_nil (key.mp ha)
    · have hj1 := hjmin (j - 1) (by omega)
      set j' := Nat.findGreatest (fun i => L₁.length + i * X.length ≤ a + u.length) S with hj'def
      have hj'1 : L₁.length + j' * X.length ≤ a + u.length :=
        Nat.findGreatest_spec (P := fun i => L₁.length + i * X.length ≤ a + u.length)
          (Nat.zero_le S) (by omega)
      have hj'S : j' ≤ S := Nat.findGreatest_le S
      have hj'max : j' < S → a + u.length < L₁.length + (j' + 1) * X.length := by
        intro hlt
        have := Nat.findGreatest_is_greatest (P := fun i => L₁.length + i * X.length ≤ a + u.length)
          (n := S) (k := j' + 1) (by omega) (by omega)
        omega
      have hj'ge : min (j - 1) S ≤ j' :=
        Nat.le_findGreatest (min_le_right _ _) (by
          show L₁.length + min (j - 1) S * X.length ≤ a + u.length
          have : min (j - 1) S * X.length ≤ (j - 1) * X.length :=
            Nat.mul_le_mul_right _ (min_le_left _ _)
          omega)
      have hj'7 : 7 ≤ j' := by omega
      have hj'Sx : j' * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hj'S
      by_cases hSc : S - j' + 7 ≤ C.τ
      ·
        have e7 : (S - C.τ) * X.length + 7 * X.length = (S - C.τ + 7) * X.length := by ring
        have m7 : (S - C.τ + 7) * X.length ≤ j' * X.length := Nat.mul_le_mul_right _ (by omega)
        have eS : (S - C.τ) * X.length + C.τ * X.length = S * X.length := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hS]
        have hst : L₁.length + (S - C.τ) * X.length < a := by
          by_contra hc
          have := common_lt_two hC K rfl ho (p := max a L₁.length) (q := L₁.length + j' * X.length)
            (le_max_left _ _) (le_max_right _ _) (by omega) hj'1 (by omega)
          omega
        have hd1 : (L₁ ++ (List.replicate S X).flatten ++ R₂).drop
            (L₁.length + (S - C.τ) * X.length) = (List.replicate C.τ X).flatten ++ R₂ := by
          rw [pow_drop rfl (by omega), show S - (S - C.τ) = C.τ by omega]
        have hd2 : (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).drop L₂.length =
            (List.replicate C.τ X).flatten ++ R₂ := by
          rw [List.append_assoc, List.drop_left]
        have hle : L₂.length + ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
            (L₁.length + (S - C.τ) * X.length)) =
            (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).length := by omega
        have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length)
            ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length)) =
            win (L₂ ++ (List.replicate C.τ X).flatten ++ R₂) L₂.length
            ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length)) := by
          have hlen : (L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length) =
              (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).length - L₂.length := by omega
          rw [win_full, hlen, win_full, hd1, hd2]
        have hX7 : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
          pow_win rfl (by omega)
        have hLE : LeftEnd7 X (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length) a u.length := by
          refine ⟨win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length + 7 * X.length)
            (a + u.length - (L₁.length + (S - C.τ) * X.length) - 7 * X.length), ?_⟩
          rw [← hX7, ← win_add]
          congr 1
          omega
        have hX8r : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length) (8 * X.length) = (List.replicate 8 X).flatten :=
          pow_win rfl (by omega)
        have f3 : (S - C.τ) * X.length + 8 * X.length ≤ S * X.length := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have key := DB HY H₂ ho hw (by omega) (by omega) le_rfl (by omega) (Or.inl hst)
          (by
            rcases Nat.lt_or_ge (a + u.length) (L₁ ++ (List.replicate S X).flatten ++ R₂).length
              with h | h
            · exact Or.inl h
            · exact Or.inr ⟨by omega, hle⟩) hmeas (Or.inr hLE) (Or.inl ⟨rfl, hle⟩)
          (Or.inl ⟨rfl, hle⟩) (Or.inr ⟨by omega, hX8r⟩) (Or.inl ⟨rfl, hle⟩)
          (Or.inr (Or.inr ⟨rfl, hle⟩))
        rw [h₂] at key
        exact List.not_mem_nil (key.mp ha)
      ·
        have hj'lt : j' < S := by omega
        have hm := hj'max hj'lt
        have hjj : j ≤ j' + 1 := by
          have h3 : (j - 1) * X.length < (j' + 1) * X.length := by omega
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        have hjS : j + 7 ≤ S := by omega
        have e2 : (j + 2) * X.length = j * X.length + 2 * X.length := by ring
        have m2 : (j + 2) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ (by omega)
        have hendu : a + u.length < L₁.length + j * X.length + 2 * X.length := by
          by_contra hc
          have := common_lt_two hC K rfl ho (p := max a L₁.length)
            (q := L₁.length + j * X.length + 2 * X.length) (le_max_left _ _) (le_max_right _ _)
            (by omega) (by omega) (by omega)
          omega
        have hj'j : j' ≤ j + 1 := by
          have h3 : j' * X.length < (j + 2) * X.length := by omega
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        obtain ⟨w, hwdef⟩ : ∃ w, w = j + 7 - (j' - 7) := ⟨_, rfl⟩
        obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ = j + 6 - j' := ⟨_, rfl⟩
        have hw15 : w ≤ C.τ := by omega
        have ej1 : (j - 1) * X.length + X.length = j * X.length := by
          rw [← Nat.succ_mul, show (j - 1).succ = j by omega]
        have ej3 : (j - 1 + 3) * X.length = j * X.length + 2 * X.length := by
          rw [show j - 1 + 3 = j + 2 by omega]; ring
        have ej4 : (j + 1) * X.length = j * X.length + X.length := by ring
        have ejp : (j' - 7) * X.length + p₀ * X.length = (j - 1) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have ep1 : (p₀ - 1) * X.length + X.length = p₀ * X.length := by
          rw [← Nat.succ_mul, show (p₀ - 1).succ = p₀ by omega]
        have ep2 : (p₀ - 2) * X.length + X.length = (p₀ - 1) * X.length := by
          rw [← Nat.succ_mul, show (p₀ - 2).succ = p₀ - 1 by omega]
        have ejw : (j' - 7) * X.length + w * X.length = (j + 7) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have ej7 : (j + 7) * X.length = j * X.length + 7 * X.length := by ring
        have ej'7 : (j' - 7) * X.length + 7 * X.length = j' * X.length := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hj'7]
        have m7 : (j + 7) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hjS
        have mw : w * X.length ≤ C.τ * X.length := Nat.mul_le_mul_right _ hw15
        have sh := fun (p' : ℕ) (hp' : p' + 3 ≤ S) =>
          occ_shift (C := C) (θ := θ) (X := X) (W := L₁ ++ (List.replicate S X).flatten ++ R₂)
            (W' := L₁ ++ (List.replicate S X).flatten ++ R₂) (p := j - 1) (w := 3) (p' := p')
            rfl rfl ho (by omega) hp' (by omega) (by omega)
        have sh₁ := fun (p' : ℕ) (hp' : p' + 3 ≤ C.τ) =>
          occ_shift (C := C) (θ := θ) (X := X) (W := L₁ ++ (List.replicate S X).flatten ++ R₂)
            (W' := L₁ ++ (List.replicate C.τ X).flatten ++ R₁) (p := j - 1) (w := 3) (p' := p')
            rfl rfl ho (by omega) hp' (by omega) (by omega)
        have o1 := sh j (by omega)
        have o2 := sh (j + 1) (by omega)
        have c0 := sh₁ p₀ (by omega)
        have c1 := sh₁ (p₀ - 1) (by omega)
        have c2 := sh₁ (p₀ - 2) (by omega)
        rw [show L₁.length + j * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length by omega] at o1
        rw [show L₁.length + (j + 1) * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length + X.length by omega] at o2
        have ea : L₁.length + p₀ * X.length + (a - (L₁.length + (j - 1) * X.length)) =
            L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) := by omega
        rw [ea] at c0
        rw [show L₁.length + (p₀ - 1) * X.length + (a - (L₁.length + (j - 1) * X.length))
          = L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) - X.length
          by omega] at c1
        rw [show L₁.length + (p₀ - 2) * X.length + (a - (L₁.length + (j - 1) * X.length))
          = L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) - X.length
            - X.length by omega] at c2
        clear sh sh₁
        have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length)
            ((L₁.length + (j + 7) * X.length) - (L₁.length + (j' - 7) * X.length)) =
            win (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) (L₁.length + 0 * X.length)
            ((L₁.length + (j + 7) * X.length) - (L₁.length + (j' - 7) * X.length)) := by
          rw [show (L₁.length + (j + 7) * X.length) - (L₁.length + (j' - 7) * X.length) =
            w * X.length by omega, pow_win rfl (by omega), pow_win rfl (by omega)]
        have hX7l : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
          pow_win rfl (by omega)
        have hX7r : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + j * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
          pow_win rfl (by omega)
        have hLE : LeftEnd7 X (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length) a u.length := by
          refine ⟨win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length + 7 * X.length)
            (a + u.length - (L₁.length + (j' - 7) * X.length) - 7 * X.length), ?_⟩
          rw [← hX7l, ← win_add]
          congr 1
          omega
        have hp5 : 5 * X.length ≤ p₀ * X.length := Nat.mul_le_mul_right _ (by omega)
        have r1 : L₁.length + (j' - 7) * X.length ≤ L₁.length + j * X.length := by
          clear * - ejp ej1; omega
        have r2 : L₁.length + j * X.length + 7 * X.length = L₁.length + (j + 7) * X.length := by
          clear * - ej7; omega
        have r7 : L₁.length + (j' - 7) * X.length < a := by clear * - ejp hj1; omega
        have r3 : L₁.length + (j' - 7) * X.length ≤ a := le_of_lt r7
        have r8 : a + u.length < L₁.length + (j + 7) * X.length := by
          clear * - hendu ej7 hXl; omega
        have r4 : a + u.length ≤ L₁.length + (j + 7) * X.length := le_of_lt r8
        have r5 : L₁.length + (j + 7) * X.length ≤ (L₁ ++ (List.replicate S X).flatten ++ R₂).length
          := by clear * - m7 hYl; omega
        have r6 : L₁.length + 0 * X.length + ((L₁.length + (j + 7) * X.length) -
            (L₁.length + (j' - 7) * X.length)) ≤ (L₁ ++ (List.replicate C.τ X).flatten ++ R₁).length
          := by clear * - ejw mw h1l; omega
        have rBase : a + X.length + X.length + u.length < L₁.length + (j + 7) * X.length := by
          clear * - hendu ej7 hXl; omega
        have rMid : L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) - X.length
            - X.length < L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length))
              - X.length := by clear * - ejp hj1 hp5 hXl; omega
        have r11 : L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) - X.length
            < L₁.length + 0 * X.length + (a - (L₁.length + (j' - 7) * X.length)) := by
          clear * - ejp hj1 hp5 hXl; omega
        have r12 : L₁.length + 0 * X.length < L₁.length + 0 * X.length +
            (a - (L₁.length + (j' - 7) * X.length)) - X.length - X.length := by
          clear * - ejp hj1 hp5 hXl; omega
        have rUpper : a < a + X.length := by clear * - hXl; omega
        have rTop : a + X.length < a + X.length + X.length := by clear * - hXl; omega
        have hX8m : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j - 1) * X.length) (8 * X.length) = (List.replicate 8 X).flatten :=
          pow_win rfl (by omega)
        have hX8l : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j' - 7) * X.length) (8 * X.length) = (List.replicate 8 X).flatten :=
          pow_win rfl (by omega)
        have g1 : (j' - 7) * X.length + 8 * X.length = (j' + 1) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have g2 : (j' + 1) * X.length ≤ (j + 7) * X.length := Nat.mul_le_mul_right _ (by omega)
        have key := DB HY H₁ ho hw r3 r4 r5 r6 (Or.inl r7) (Or.inl r8) hmeas (Or.inr hLE)
          (Or.inr ⟨L₁.length + j * X.length, hj, r1, r2, hX7r⟩)
          (Or.inr ⟨L₁.length + (j - 1) * X.length, by clear * - hj ej1; omega,
            by clear * - ejp; omega, by clear * - ej1 ej7; omega, hX8m⟩)
          (Or.inr ⟨by clear * - g1 g2; omega, hX8l⟩)
          (Or.inr (Or.inl (twoAfter_of hC HY (occAt_mem hC HY ho) o1 o2 rUpper rTop rBase)))
          (Or.inr (Or.inl (twoBefore_of hC H₁ (occAt_mem hC H₁ c0) c1 c2 r11 rMid r12)))
        rw [h₁] at key
        exact List.not_mem_nil (key.mp ha)
  exact ⟨hnil, canR_of_nil hnil⟩

theorem cor_7_16BL (hC : C.Axioms) (hSτ : C.S = C.τ) (K : Std C (5 * C.τ + 3) lam m X)
    (NB : NamedBL C (5 * C.τ + 3) lam m 0 (2 * C.n + 1) X tieW)
    (hfix : NoTurnOfFixed C (5 * C.τ + 3) lam m tieW) (hτ : 15 ≤ C.τ) {κ : ℚ}
    (hκ : κ + ((7 * C.τ + 4 : ℕ) : ℚ) ≤ (C.n : ℚ)) (ih11 : IH11Prev C X)
    {L₁ R₁ L₂ R₂ : List α} {S : ℕ} (hS : C.τ ≤ S)
    (hX₁ : L₁ ++ (List.replicate C.τ X).flatten ++ R₁ ∈ S47.SCan C κ)
    (hX₂ : L₂ ++ (List.replicate C.τ X).flatten ++ R₂ ∈ S47.SCan C κ)
    (hf₁ : C.canR (5 * C.τ + 3) lam m (tieW (L₁ ++ (List.replicate C.τ X).flatten ++ R₁))
      (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) = L₁ ++ (List.replicate C.τ X).flatten ++ R₁)
    (hf₂ : C.canR (5 * C.τ + 3) lam m (tieW (L₂ ++ (List.replicate C.τ X).flatten ++ R₂))
      (L₂ ++ (List.replicate C.τ X).flatten ++ R₂) = L₂ ++ (List.replicate C.τ X).flatten ++ R₂) :
    L₁ ++ (List.replicate S X).flatten ++ R₂ ∈ S47.SCan C κ ∧
      C.canR (5 * C.τ + 3) lam m (tieW (L₁ ++ (List.replicate S X).flatten ++ R₂))
        (L₁ ++ (List.replicate S X).flatten ++ R₂) = L₁ ++ (List.replicate S X).flatten ++ R₂ := by
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := K.r78
  have hak : (List.replicate C.τ (a₀ ++ a₁)).flatten <:+: X.rotate kr := by
    rw [hrot]
    exact (pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
  have hY := lemma_7_17 hC (by omega) K.prim K.notRoot ha hak ih11 hX₁ hX₂ le_rfl le_rfl hS
  have H₁ := wordHyp_of_scan hSτ (by omega) hκ hX₁
  have H₂ := wordHyp_of_scan hSτ (by omega) hκ hX₂
  have HY := wordHyp_of_scan hSτ (by omega) hκ hY
  exact ⟨hY, (cor_7_16_wordBL hC K NB hτ hS H₁ H₂ HY (hfix _ H₁ hf₁) (hfix _ H₂ hf₂)).2⟩

end DecL

end Blk

end BurnsideOdd
