import BurnsideOdd.ZoneS

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp

section Gen

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem span_parts (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hθ : C.S + C.τ + 1 ≤ θ)
    {W Q₁ D₁ v₁ E₁ R₁ a₁ Q₂ D₂ v₂ E₂ R₂ a₂ : List α} {ℓ₁ ℓ₂ : ℕ}
    (B1 : BlkF C W Q₁ D₁ v₁ E₁ R₁ a₁ ℓ₁) (B2 : BlkF C W Q₂ D₂ v₂ E₂ R₂ a₂ ℓ₂)
    {u ρ : List α} (hρ : ρ ∈ C.Root) (hfρ : FracPower ρ u) (hρl : ρ.length = a₁.length)
    {t₁ t₂ c : ℕ} (h₁ : OccAt C θ W t₁ u) (h₂ : OccAt C θ W t₂ u) (hc : OccAt C θ W c u)
    (ht₁ : t₁ ≤ Q₁.length + D₁.length)
    (hcov : Q₁.length + D₁.length + (C.τ + 1) * a₁.length ≤ t₁ + u.length)
    (ht₂ : t₂ ≤ Q₂.length + D₂.length)
    (h1c : t₁ < c) (hc2 : c < t₂) (hcQ : c < Q₂.length) :
    Q₁.length + D₁.length < c ∧
    Q₁.length + D₁.length + min (ℓ₁ - D₁.length) v₁.length ≤ t₁ + u.length ∧
    max c (Q₁.length + ℓ₁) < c + (C.S + C.τ + 1) * a₁.length ∧
    c + u.length < min (c + u.length) Q₂.length + (C.S + C.τ + 1) * a₁.length := by
  have hL := (hC.root_primitive a₁ B1.root).length_pos
  have hl1 := B1.len
  have hDl1 := B1.Dl
  have hvl1 := B1.vl
  have hl2 := B2.len
  have hDl2 := B2.Dl
  have hend := hc.end_le
  have hww : win W c u.length = u := hc.win
  obtain ⟨a, ha, hfa, hθa⟩ := hc.root
  have hap := (hC.root_primitive a ha).length_pos
  have hτa : (C.τ + 1) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ (by omega)
  have eaρ : ρ.length = a.length := hC.root_length_eq ha hρ hfa hfρ (by omega)
  have hθu : θ * a₁.length ≤ u.length := by rw [← hρl, eaρ]; exact hθa
  obtain ⟨sL, hsL⟩ : ∃ x, x = C.S * a₁.length := ⟨_, rfl⟩
  obtain ⟨tL, htL⟩ : ∃ x, x = C.τ * a₁.length := ⟨_, rfl⟩
  have e1 : (C.τ + 1) * a₁.length = tL + a₁.length := by rw [htL]; ring
  have e2 : (C.S + C.τ + 1) * a₁.length = sL + tL + a₁.length := by rw [hsL, htL]; ring
  have e3 : (C.S + C.τ + 1) * a₁.length ≤ θ * a₁.length := Nat.mul_le_mul_right _ hθ
  rw [e2] at e3
  rw [e1] at hDl1 hvl1 hcov
  rw [e2]
  have ov1 := h₁.overlap hC hc h1c hρ hfρ hρ hfρ
  have ov2 := hc.overlap hC h₂ hc2 hρ hfρ hρ hfρ
  rw [Nat.min_self, hρl, e1] at ov1 ov2
  have ha' : Q₁.length + D₁.length < c := by omega
  have hia := hC.root_inv a₁ B1.root
  have hcv := occ_cover hC h₁ hia B1.vk (by omega)
    (by rw [winv_length, e1]; omega)
  have hb : Q₁.length + D₁.length + min (ℓ₁ - D₁.length) v₁.length ≤ t₁ + u.length := hcv.2.1
  have wfrac : ∀ i l, c ≤ i → i + l ≤ c + u.length → FracPower ρ (win W i l) := by
    intro i l h1 h2
    apply S71.fracPower_infix hfρ
    have hsub := win_sub W (i := c) (l := u.length) h1 h2 hend
    rw [hww] at hsub
    exact hsub
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ = min (c + u.length) (Q₁.length + ℓ₁) -
      max c (Q₁.length + D₁.length + min (ℓ₁ - D₁.length) v₁.length) := ⟨_, rfl⟩
  have hE : l₀ < sL := by
    rcases Nat.eq_zero_or_pos l₀ with h0 | h0
    · rw [h0, hsL]; exact Nat.mul_pos (by omega) hL
    · have hℓ := B1.hℓ
      simp only [List.length_append] at hℓ
      have hin : win W (max c (Q₁.length + D₁.length + min (ℓ₁ - D₁.length) v₁.length)) l₀ <:+:
          E₁ := by
        rw [blk_win B1.word B1.hℓ (by omega)]
        exact win_in (show Q₁ ++ D₁ ++ v₁ ++ E₁ = (Q₁ ++ D₁ ++ v₁) ++ E₁ ++ [] by simp)
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      have := CanAlt.frac_in_side hC B1.sE hρ (wfrac _ _ (by omega) (by omega)) hin
      rw [win_length (by omega), hρl, ← hsL] at this
      exact this
  obtain ⟨l₁, hl₁⟩ : ∃ l₁, l₁ = min (c + u.length) (Q₂.length + D₂.length) - Q₂.length :=
    ⟨_, rfl⟩
  have hD : l₁ < sL := by
    rcases Nat.eq_zero_or_pos l₁ with h0 | h0
    · rw [h0, hsL]; exact Nat.mul_pos (by omega) hL
    · have hin : win W Q₂.length l₁ <:+: D₂ := by
        rw [blk_win B2.word B2.hℓ (by omega)]
        exact win_in (show Q₂ ++ D₂ ++ v₂ ++ E₂ = Q₂ ++ D₂ ++ (v₂ ++ E₂) by
          simp only [List.append_assoc]) le_rfl (by omega)
      have := CanAlt.frac_in_side hC B2.sD hρ (wfrac _ _ (by omega) (by omega)) hin
      rw [win_length (by omega), hρl, ← hsL] at this
      exact this
  refine ⟨ha', hb, ?_, ?_⟩
  · omega
  · omega

theorem rot_of_frac (hC : C.Axioms) {p q w : List α} (hp : p ∈ C.Root) (hq : q ∈ C.Root)
    (hfp : FracPower p w) (hfq : FracPower q w) (hlen : (C.τ + 1) * p.length ≤ w.length) :
    ∃ i j, q.rotate i = p.rotate j := by
  obtain ⟨K, s₁, t₁, h1⟩ := hfp
  obtain ⟨M, s₂, t₂, h2⟩ := hfq
  exact ⟨_, _, hC.rotate_eq_of_common hp hq ⟨t₁, h1⟩ ⟨t₂, h2⟩ hlen⟩

theorem rot_symm {p q : List α} (h : ∃ i j, q.rotate i = p.rotate j) :
    ∃ i j, p.rotate i = q.rotate j := by
  obtain ⟨i, j, e⟩ := h
  exact ⟨j, i, e.symm⟩

theorem rot_trans {a b c : List α} (hb : 0 < b.length) (h1 : ∃ i j, a.rotate i = b.rotate j)
    (h2 : ∃ i j, b.rotate i = c.rotate j) : ∃ i j, a.rotate i = c.rotate j := by
  obtain ⟨i₁, j₁, e₁⟩ := h1
  obtain ⟨i₂, j₂, e₂⟩ := h2
  obtain ⟨t, ht⟩ := rotate_combine (s := i₂) hb e₁.symm
  exact ⟨t, j₂, ht.symm.trans e₂⟩

theorem win_stretch {W Q K X R : List α} {p q : ℕ} (hW : W = Q ++ K ++ (CanAlt.wseg X p q ++ R))
    (hpq : p ≤ q) (hqX : q ≤ X.length) {i l : ℕ} (h1 : Q.length + K.length ≤ i)
    (h2 : i + l ≤ Q.length + K.length + (q - p)) :
    win W i l = win X (p + (i - (Q.length + K.length))) l := by
  have hGl : (CanAlt.wseg X p q).length = q - p := by
    unfold CanAlt.wseg; rw [List.length_take, List.length_drop]; omega
  have hW' : W = (Q ++ K) ++ CanAlt.wseg X p q ++ R := by rw [hW]; simp only [List.append_assoc]
  rw [win_mid hW' (by simp only [List.length_append]; omega)
    (by simp only [List.length_append]; omega)]
  unfold CanAlt.wseg win
  simp only [List.length_append]
  rw [List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

theorem split_win {X : List α} {i l : ℕ} :
    X = X.take i ++ win X i l ++ X.drop (i + l) := by
  unfold win
  conv_lhs => rw [← List.take_append_drop i X, ← List.take_append_drop l (X.drop i)]
  rw [List.drop_drop, List.append_assoc]

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem blk_vbigD (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {κ : ℚ} (hX : X ∈ S47.SCan (RankR.ctxR T) κ)
    {δ : ℕ} (hκ : κ + ((11 * τ + 6 + δ : ℕ) : ℚ) ≤ (n : ℚ)) {lbl : ℕ} {a : Wd m}
    {bk : CanAlt.Blk (Fin m × Bool)} (h : CanAlt.BlkA (RankR.ctxR T) (5 * τ + 3) X lbl a bk) :
    (7 * τ + 5 + δ) * a.length < bk.v.length := by
  obtain ⟨P0, x0, k, y, S, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', h0, ha, hab, hv, h1, h2, Ty,
    n1, n2, hD, hE, hf, -, -, -, -, -, -⟩ := h
  obtain ⟨-, hb0r, hfb0, hkb0⟩ := occAux_data _ _ _ h0
  obtain ⟨hl0, hlong⟩ := TState.ofWord_occ hC H h0
  obtain ⟨a₀, ha₀, hfa₀, hθa₀⟩ := hlong.2.2
  have ea₀ : a₀.length = b0.length := hC.root_length_eq hb0r ha₀ hfb0 hfa₀
    (by simp only [List.length_append]; omega)
  have hb := hX.2 a₀ ha₀ (x0 ++ k ++ y) (by rw [hlong.1]; exact ⟨P0, S, rfl⟩) hfa₀
  have h3 := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℚ) a₀.length)
  have h4 : (((x0 ++ k ++ y).length + (11 * τ + 6 + δ) * a₀.length : ℕ) : ℚ) ≤
      ((n * a₀.length : ℕ) : ℚ) := by
    push_cast at h3 ⊢
    linarith
  have h5 : (x0 ++ k ++ y).length + (11 * τ + 6 + δ) * a₀.length ≤ n * a₀.length := by
    exact_mod_cast h4
  rw [ea₀, ← hab] at h5
  obtain ⟨w, hw, hvw⟩ := hv
  have l1 := congrArg List.length hw
  have l2 := congrArg List.length Ty.hv
  rw [hvw, winv_length] at l2
  rw [List.length_append, length_flatten_replicate] at l1
  simp only [List.length_append] at l1 l2 h5 n1 h2
  simp only [RankR.ctxR_S, RankR.ctxR_τ] at n1 hD hE
  rw [RankR.ctxR_n] at l1
  have e1 : (11 * τ + 6 + δ) * a.length = 11 * (τ * a.length) + 6 * a.length + δ * a.length := by
    ring
  have e2 : (7 * τ + 5 + δ) * a.length = 7 * (τ * a.length) + 5 * a.length + δ * a.length := by
    ring
  have e3 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  omega

end Tower

end GapMid

end BurnsideOdd
