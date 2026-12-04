import BurnsideOdd.IH13B
import BurnsideOdd.FracShapeB
import BurnsideOdd.BlockD
import BurnsideOdd.Section71l
import BurnsideOdd.LowRankB
import BurnsideOdd.IH11Final

namespace BurnsideOdd

namespace Final

open S71 S71b S71c L510

set_option linter.unusedSectionVars false

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool}

theorem x8_left (X : List α) :
    (List.replicate 8 X).flatten = X ++ (List.replicate 7 X).flatten := rfl

theorem x8_right (X : List α) :
    (List.replicate 8 X).flatten = (List.replicate 7 X).flatten ++ X :=
  flatten_replicate_succ' 7 X

structure Named8 (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α)
    (tieW : List α → ℕ → Bool) : Prop where
  std0 : TC.Std C
  can_inv : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y)
  tri_inv : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃)
  right8 : Right712At C θ lam m lo hi X 8
  left8 : Left712At C θ lam m lo hi X 8
  tie : L510.TieAgree C θ lam m lo hi tieW
  thinR : ThinR C θ lam m lo hi X tieW
  thinL : ThinL C θ lam m lo hi X tieW

theorem right8_of (hC : C.Axioms) (hSτ : C.S ≤ C.τ) (K : Std C θ lam m X) :
    Right712At C θ lam m lo hi X 8 :=
  fun _ _ _ _ _ H hlong hmeas hreg hpre =>
    Blk.cor_7_12_done hC K.hm K.h21 K.hlam K.hgap K.hbbb K.hτ4 K.hθ4 H hlong hmeas hreg hpre
      le_rfl K.prim K.notRoot K.r78 hSτ

theorem decide_eqB8 (hC : C.Axioms) (K₀ : TC.Std C)
    (hcan : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (hR7 : Right712At C θ lam m lo hi X 8) (hL7 : Left712At C θ lam m lo hi X 8)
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
    (hLc : (s = 0 ∧ s' = 0) ∨ LeftEnd X W s a u.length)
    (hRc : (e = W.length ∧ s' + (e - s) = W'.length) ∨ RightEnd X W s a e)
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
  have regL : LeftEnd X W s a u.length → ∃ Suf, (List.replicate 8 X).flatten ++ Suf = M ++ u := by
    rintro ⟨Suf, hSuf⟩
    rw [hMu] at hSuf
    exact ⟨Suf, hSuf⟩
  have regR : RightEnd X W s a e →
      (∃ Pre, Pre ++ (List.replicate 8 X).flatten = L ++ M ++ u ++ M' ∧
        (L ++ M).length ≤ Pre.length) ∧
      (∃ Pre, Pre ++ (List.replicate 8 X).flatten = L' ++ M ++ u ++ M' ∧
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
    have l3 : (L ++ M).length ≤ (W.take x0).length := by rw [l1, hLM]; exact hax
    have l4 : (L' ++ M).length ≤ (W'.take (s' + (x0 - s))).length := by rw [l2, hL'M]; omega
    exact ⟨⟨W.take x0, hreg, l3⟩, ⟨W'.take (s' + (x0 - s)), hreg', l4⟩⟩
  have hLctx : (L = [] ∧ L' = []) ∨ (LeftContext C θ lam m lo hi L M u (M' ++ R) ∧
      LeftContext C θ lam m lo hi L' M u (M' ++ R')) := by
    rcases hLc with h | h
    · exact Or.inl (hLs h)
    · obtain ⟨Suf, hSuf⟩ := regL h
      exact Or.inr ⟨hL7 L M u (M' ++ R) Suf HW (by simpa only [List.append_assoc] using hlW2)
        ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hSuf,
        hL7 L' M u (M' ++ R') Suf HW' (by simpa only [List.append_assoc] using hlW2')
        ⟨b0, hb0, hfb0, hlo0, hhi0⟩ hSuf⟩
  have hRctx : (R = [] ∧ R' = []) ∨ (C.RightContext θ lam m lo hi (L ++ M) u M' R ∧
      C.RightContext θ lam m lo hi (L' ++ M) u M' R') := by
    rcases hRc with h | h
    · exact Or.inl (hRe h)
    · obtain ⟨⟨Pre, hreg, hpre⟩, ⟨Pre', hreg', hpre'⟩⟩ := regR h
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
        have hRE : RightEnd X W s a e := by
          rcases hRc with h | h
          · exact absurd (hRe h) hne
          · exact h
        obtain ⟨⟨Pre8, hreg8, hpre8⟩, -⟩ := regR hRE
        have hreg : (Pre8 ++ X) ++ (List.replicate 7 X).flatten = L ++ M ++ u ++ M' := by
          rw [← hreg8, x8_left, List.append_assoc]
        have hpre : (L ++ M).length ≤ (Pre8 ++ X).length :=
          le_trans hpre8 (List.prefix_append Pre8 X).length_le
        exact TR L M u M' R L' R' (Pre8 ++ X) hL0.1 hL0.2 HW HW' hlW2 hlW2' r1 r2 hreg hpre hne
          hnT (sparseR_of hC HW hlW2 hreg hpre hnT)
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
        have hLE : LeftEnd X W s a u.length := by
          rcases hLc with h | h
          · exact absurd (hLs h) hne
          · exact h
        obtain ⟨Suf8, hSuf8⟩ := regL hLE
        have hSuf : (List.replicate 7 X).flatten ++ (X ++ Suf8) = M ++ u := by
          rw [← hSuf8, x8_right, List.append_assoc]
        exact TL L M u M' R L' R' (X ++ Suf8) hR0.1 hR0.2 HW HW' hlW2 hlW2' l1 l2 hSuf hne hnT
          (sparseL_of hC HW' hlW2' hSuf hnT)
  rw [← hWd, ← hW'd, hLM, hL'M] at key
  exact key

theorem caseP8 (hC : C.Axioms) (K : Std C θ lam m X) (NB : Named8 C θ lam m lo hi X tieW)
    {W W' Lw Rw Rw' : List α} {S S' a j : ℕ} {u : List α}
    (hW : W = Lw ++ (List.replicate S X).flatten ++ Rw)
    (hW' : W' = Lw ++ (List.replicate S' X).flatten ++ Rw')
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hj : a ≤ Lw.length + j * X.length) (hjS : j + 8 ≤ S) (hjS' : j + 8 ≤ S') :
    OccAt C θ W' a u ∧
      (a ∈ C.canCfgW θ lam m (tieW W) W ↔ a ∈ C.canCfgW θ lam m (tieW W') W') := by
  have hXl := K.prim.length_pos
  have hWl := pow_len hW
  have hW'l := pow_len hW'
  have h8 : (j + 8) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hjS
  have h8' : (j + 8) * X.length ≤ S' * X.length := Nat.mul_le_mul_right _ hjS'
  have e8 : (j + 8) * X.length = j * X.length + 8 * X.length := by ring
  have hend : a + u.length < Lw.length + j * X.length + 2 * X.length := by
    by_contra hc
    have := common_lt_two hC K hW ho (p := max a Lw.length)
      (q := Lw.length + j * X.length + 2 * X.length) (le_max_left _ _) (le_max_right _ _)
      (by omega) (by omega) (by omega)
    omega
  set e := Lw.length + (j + 8) * X.length with he
  have hw : win W 0 (e - 0) = win W' 0 (e - 0) := by
    simp only [Nat.sub_zero]
    unfold win
    simp only [List.drop_zero]
    rw [he, pow_take hW hjS, pow_take hW' hjS']
  have hX8 : win W (Lw.length + j * X.length) (8 * X.length) = (List.replicate 8 X).flatten :=
    pow_win hW (by omega)
  have ho' := ho.transfer hw (Nat.zero_le _) (by omega) (by omega) (by omega)
    (by rcases Nat.eq_zero_or_pos a with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h) (Or.inl (by omega))
  simp only [Nat.zero_add, Nat.sub_zero] at ho'
  refine ⟨ho', ?_⟩
  have := decide_eqB8 hC NB.std0 NB.can_inv NB.tri_inv NB.right8 NB.left8 NB.tie NB.thinR
    NB.thinL H H' ho hw (Nat.zero_le _) (by omega) (by omega) (by omega)
    (by rcases Nat.eq_zero_or_pos a with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h) (Or.inl (by omega)) hmeas (Or.inl ⟨rfl, rfl⟩)
    (Or.inr ⟨Lw.length + j * X.length, hj, Nat.zero_le _, by omega, hX8⟩)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
  simpa using this

theorem caseS8 (hC : C.Axioms) (K : Std C θ lam m X) (NB : Named8 C θ lam m lo hi X tieW)
    {W W' Lw Lw' Rw : List α} {S S' a j' : ℕ} {u : List α}
    (hW : W = Lw ++ (List.replicate S X).flatten ++ Rw)
    (hW' : W' = Lw' ++ (List.replicate S' X).flatten ++ Rw)
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hj'1 : Lw.length + j' * X.length ≤ a + u.length) (hj'8 : 8 ≤ j') (hj'S : j' ≤ S)
    (hS' : S - j' + 8 ≤ S') :
    OccAt C θ W' (Lw'.length + (S' - (S - j' + 8)) * X.length +
        (a - (Lw.length + (j' - 8) * X.length))) u ∧
      (a ∈ C.canCfgW θ lam m (tieW W) W ↔ Lw'.length + (S' - (S - j' + 8)) * X.length +
        (a - (Lw.length + (j' - 8) * X.length)) ∈ C.canCfgW θ lam m (tieW W') W') := by
  have hXl := K.prim.length_pos
  have hWl := pow_len hW
  have hW'l := pow_len hW'
  set s := Lw.length + (j' - 8) * X.length with hs
  set s' := Lw'.length + (S' - (S - j' + 8)) * X.length with hs'
  have ej : j' * X.length = (j' - 8) * X.length + 8 * X.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj'8]
  have hSl : S * X.length = (j' - 8) * X.length + (S - j' + 8) * X.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hS'l : S' * X.length = (S' - (S - j' + 8)) * X.length + (S - j' + 8) * X.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hS']
  have hst : s < a := by
    by_contra hc
    have := common_lt_two hC K hW ho (p := max a Lw.length) (q := Lw.length + j' * X.length)
      (le_max_left _ _) (le_max_right _ _) (by omega) hj'1 (by
        have : j' * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hj'S
        omega)
    omega
  have hw : win W s (W.length - s) = win W' s' (W.length - s) := by
    have hlen : W.length - s = W'.length - s' := by omega
    rw [win_full, hlen, win_full, hs, hs', pow_drop hW (by omega), pow_drop hW' (by omega)]
    congr 3
    omega
  have hX8 : win W s (8 * X.length) = (List.replicate 8 X).flatten := pow_win hW (by omega)
  have hLE : LeftEnd X W s a u.length := by
    refine ⟨win W (s + 8 * X.length) (a + u.length - s - 8 * X.length), ?_⟩
    rw [← hX8, ← win_add]
    congr 1
    omega
  have hle : s' + (W.length - s) = W'.length := by omega
  have ho' := ho.transfer hw (by omega) (by have := ho.end_le; omega) le_rfl (by omega)
    (Or.inl hst) (by
      rcases Nat.lt_or_ge (a + u.length) W.length with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by have := ho.end_le; omega, hle⟩)
  refine ⟨ho', ?_⟩
  exact decide_eqB8 hC NB.std0 NB.can_inv NB.tri_inv NB.right8 NB.left8 NB.tie NB.thinR
    NB.thinL H H' ho hw (by omega) (by have := ho.end_le; omega) le_rfl (by omega)
    (Or.inl hst) (by
      rcases Nat.lt_or_ge (a + u.length) W.length with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by have := ho.end_le; omega, hle⟩) hmeas (Or.inr hLE)
    (Or.inl ⟨rfl, hle⟩) (Or.inl ⟨rfl, hle⟩) (Or.inr (Or.inr ⟨rfl, hle⟩))

theorem decLoc8 (hC : C.Axioms) (K : Std C θ lam m X)
    (NB : Named8 C θ lam m 0 (2 * C.n + 1) X tieW) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R)) :
    DecLoc C θ lam m tieW L X R N₁ where
  left := by
    intro N N' a j u hN hN' ho ha hjN hjN'
    exact caseP8 hC K NB (W := L ++ (List.replicate N X).flatten ++ R)
      (W' := L ++ (List.replicate N' X).flatten ++ R) (Lw := L) (Rw := R) (Rw' := R) (S := N)
      (S' := N') rfl rfl (HA N hN) (HA N' hN') ho (meas_all hC (HA N hN) ho) ha hjN hjN'
  right := by
    intro N N' a j u hN hN' ho ha hj8 hjN hNN'
    have h := caseS8 hC K NB (W := L ++ (List.replicate N X).flatten ++ R)
      (W' := L ++ (List.replicate N' X).flatten ++ R) (Lw := L) (Lw' := L) (Rw := R) (S := N)
      (S' := N') (j' := j) rfl rfl (HA N hN) (HA N' hN') ho (meas_all hC (HA N hN) ho)
      (by omega) hj8 hjN hNN'
    have e1 : (N' - (N - j + 8)) * X.length + (N - j + 8) * X.length = N' * X.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hNN']
    have e2 : (N - j + 8) * X.length + (j - 8) * X.length = N * X.length := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have e3 : (j - 8) * X.length + 8 * X.length = j * X.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hj8]
    have hpos : L.length + (N' - (N - j + 8)) * X.length + (a - (L.length + (j - 8) * X.length)) =
        a + N' * X.length - N * X.length := by omega
    rw [hpos] at h
    exact h

theorem cor_7_14_8 (hC : C.Axioms) (hSτ : C.S ≤ C.τ) (K : Std C θ lam m X)
    (NB : Named8 C θ lam m 0 (2 * C.n + 1) X tieW) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R)) :
    ∃ (γ N₂ : ℕ) (Lt Rt Y : List α), CjR C X Y ∧ ∀ N, N₂ ≤ N →
      C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R) = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt := by
  obtain ⟨γ, N₂, Lt, Rt, Y, hY⟩ := shapeXqLoc_holds hC NB.can_inv hSτ K L R N₁ HA
    (decLoc8 hC K NB HA)
  exact ⟨γ, N₂, Lt, Rt, Y, cjR_of_shape hC HA hY, hY⟩

end Generic

section Tower

open RankR Ind

variable {m n τ k : ℕ}

theorem named8_ctxR (T : TowerFull m n τ 0 (k : ℕ∞)) (hk : 2 ≤ k) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 16 ≤ n)
    {X : Wd m} (hp : Primitive X) (hc : CycRed X) {W : Wd m} (hW : W ∈ T.Can k)
    (hXW : (List.replicate τ X).flatten <:+: W)
    (hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j)
    (htop : (List.replicate n X).flatten ∉ relDef T) :
    Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq X ∧
      Named8 (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X (tieCR T) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hSτ : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have hr78 : k < 2 → ∀ X : Wd m, Primitive X → CycRed X →
      (∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) →
      (List.replicate n X).flatten ∉ relDef T → R78 (ctxR T) X := fun h => absurd h (by omega)
  have h78 := r78_of' T hr78 hC (by omega) (by omega) hp hc hW hXW hlow htop
  have K := std_of T (by omega) hn hp htop h78
  have Ki := std_inv T hr78 hC (by omega) hn hp hc hW hXW hlow htop
  have K₀ := ctxR_std T (by omega) (by omega)
  exact ⟨K, K₀, ctxR_can_winv T, ctxR_tri_winv T, right8_of hC hSτ K,
    L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) (right8_of hC hSτ Ki),
    L510.tieAgree_tieCR T (by omega) (by omega) 0 _, Thin.thinR_tower T hτ (by omega) K 0 _,
    Thin.thinL_tower T hτ (by omega) Ki 0 _⟩

theorem cor714_core8 (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (hk : 2 ≤ k)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) {κ : ℕ} (hκ : κ + (7 * τ + 4) ≤ n)
    (hbr : ∀ A, A ∈ S72c.SCanAt (setData T (rankData T (tieCR T) dec)).toTower κ k →
      (setData T (rankData T (tieCR T) dec)).can (k + 1) A = canRw T (tieCR T) A) :
    Cor714AtK (setData T (rankData T (tieCR T) dec)).toTower k κ := by
  intro L Rw X N₀ hp hcr hrel hscan
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hSτ : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j := by
    intro j hj1 hj
    have := hrel j hj1 (by omega)
    rwa [show (setData T (rankData T (tieCR T) dec)).toTower.Rel j = T.Rel j from
      setData_rel_of_le T _ hj] at this
  have htop : (List.replicate n X).flatten ∉ relDef T := by
    have := hrel (k + 1) (by omega) le_rfl
    rwa [show (setData T (rankData T (tieCR T) dec)).toTower.Rel (k + 1) = relDef T from
      setData_rel_succ T _] at this
  have hsc : ∀ N, N₀ ≤ N → L ++ (List.replicate N X).flatten ++ Rw ∈ S47.SCan (ctxR T) (κ : ℚ) :=
    fun N hN => scanAt_sub T (tieCR T) dec (hscan N hN)
  have HA : ∀ N, max N₀ 16 ≤ N →
      (ctxR T).WordHyp (5 * τ + 3) (L ++ (List.replicate N X).flatten ++ Rw) := by
    intro N hN
    refine wordHyp_of_scan rfl (by rw [ctxR_τ]; omega) ?_ (hsc N (by omega))
    rw [ctxR_τ, ctxR_n]
    exact_mod_cast hκ
  have hW : L ++ (List.replicate (N₀ + τ) X).flatten ++ Rw ∈ T.Can k := by
    have := (hsc (N₀ + τ) (by omega)).1; rwa [ctxR_Can] at this
  have hXW : (List.replicate τ X).flatten <:+: L ++ (List.replicate (N₀ + τ) X).flatten ++ Rw := by
    refine ⟨L ++ (List.replicate N₀ X).flatten, Rw, ?_⟩
    rw [flatten_replicate_add]
    simp only [List.append_assoc]
  obtain ⟨K, NB⟩ := named8_ctxR T hk hτ hn hp hcr hW hXW hlow htop
  obtain ⟨γ, N₂, Lt, Rt, Y, hcj, hY⟩ := cor_7_14_8 hC hSτ K NB (N₁ := max N₀ 16) HA
  refine ⟨γ, max N₂ (max N₀ 16), Lt, Rt, Y, fun N hN => ?_, conj_of_cjR T (tieCR T) dec hcj⟩
  rw [hbr _ (hscan N (by omega))]
  exact hY N (by omega)

theorem cor714AtK_ext8 (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (ctx6 T (tieCR T))) (L6 : Sec6.Lemma617Input (ctx6 T (tieCR T)))
    (tie_corr : TieCorrEx T (tieCR T)) (hk : 2 ≤ k)
    (hτ : 5 ≤ τ) (hn : 36 * τ + 16 ≤ n) :
    Cor714AtK (setData T (rankData T (tieCR T) dec)).toTower k (n - (9 * τ + 5)) :=
  cor714_core8 T dec hk hτ hn (by omega)
    (fun A hA => lemma622_at T (tieCR T) dec H L6 tie_corr (by omega) (by omega) hA)

end Tower

end Final

end BurnsideOdd
