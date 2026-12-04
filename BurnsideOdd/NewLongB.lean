import BurnsideOdd.NewLong

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TurnProp

open S71 S71b S71c L510

variable {α : Type*}

section GenBlk

variable {C : RankCtx α} {θ : ℕ}

theorem win_take_eq {W Y : List α} {M : ℕ} (h : W.take M = Y.take M) {i L : ℕ}
    (hiL : i + L ≤ M) : win W i L = win Y i L := by
  have key : ∀ Z : List α, win Z i L = ((Z.take M).take (i + L)).drop i := by
    intro Z
    unfold win
    simp only [List.take_take, Nat.min_eq_left hiL, Nat.min_eq_right hiL, List.drop_take,
      Nat.add_sub_cancel_left]
  rw [key W, key Y, h]

theorem blk_win {W Q D v E R : List α} {ℓ : ℕ} (hW : W = Q ++ (D ++ v ++ E).take ℓ ++ R)
    (hℓ : ℓ ≤ (D ++ v ++ E).length) {i L : ℕ} (hiL : i + L ≤ Q.length + ℓ) :
    win W i L = win (Q ++ D ++ v ++ E) i L := by
  have hℓ' := hℓ
  simp only [List.length_append] at hℓ'
  apply win_take_eq (M := Q.length + ℓ) _ hiL
  rw [hW, List.take_left' (by simp only [List.length_append, List.length_take]; omega)]
  conv_rhs => rw [show Q ++ D ++ v ++ E = Q ++ (D ++ v ++ E) by simp only [List.append_assoc],
    List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]

structure BlkF (C : RankCtx α) (W Q D v E R a : List α) (ℓ : ℕ) : Prop where
  word : W = Q ++ (D ++ v ++ E).take ℓ ++ R
  hℓ : ℓ ≤ (D ++ v ++ E).length
  root : a ∈ C.Root
  sD : C.Side D
  sE : C.Side E
  fv : FracPower (winv C.inv a) v
  Dl : D.length + (C.τ + 1) * a.length ≤ ℓ
  vl : (C.τ + 1) * a.length ≤ v.length

variable {W Q D v E R a : List α} {ℓ : ℕ}

theorem BlkF.len (B : BlkF C W Q D v E R a ℓ) : Q.length + ℓ ≤ W.length := by
  have := B.hℓ
  rw [B.word]; simp only [List.length_append, List.length_take] at this ⊢; omega

theorem BlkF.vk (B : BlkF C W Q D v E R a ℓ) :
    FracPower (winv C.inv a) (win W (Q.length + D.length) (min (ℓ - D.length) v.length)) := by
  have hl := B.len
  have hDl := B.Dl
  rw [blk_win B.word B.hℓ (by omega)]
  apply S71.fracPower_infix B.fv
  exact win_in (show Q ++ D ++ v ++ E = (Q ++ D) ++ v ++ E by simp only [List.append_assoc])
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)

theorem region_vE (hC : C.Axioms) (hS1 : 1 ≤ C.S) (B : BlkF C W Q D v E R a ℓ)
    (hθ : C.S + 2 * (C.τ + 1) ≤ θ)
    {s₁ s₂ : ℕ} {w₁ w₂ : List α} (h₁ : OccAt C θ W s₁ w₁) (h₂ : OccAt C θ W s₂ w₂)
    (hs₁ : Q.length + D.length < s₁) (h12 : s₁ < s₂) (hs₂ : s₂ ≤ Q.length + ℓ) : False := by
  have hl := B.len
  have hDl := B.Dl
  have hvl := B.vl
  have hℓ := B.hℓ
  simp only [List.length_append] at hℓ
  have hia := hC.root_inv a B.root
  have hial : (winv C.inv a).length = a.length := winv_length _ _
  have hend₁ := h₁.end_le
  refine no_two_starts hC h₁ h₂ h12 (K := C.S + C.τ + 1) (by omega)
    (fun c hc hfw L hL0 hL hLw hf => ?_)
  have hcl := (hC.root_primitive c hc).length_pos
  have eS : (C.S + C.τ + 1) * c.length = C.S * c.length + (C.τ + 1) * c.length := by ring
  have hSc : 0 < C.S * c.length := Nat.mul_pos (by omega) hcl
  have hτc : 0 < (C.τ + 1) * c.length := Nat.mul_pos (by omega) hcl
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = min L (Q.length + D.length + v.length - s₁) := ⟨_, rfl⟩
  have hwv : FracPower c (win W s₁ L₁) := by
    apply S71.fracPower_infix hf
    exact win_sub W le_rfl (by omega) (by omega)
  have hL₁c : L₁ < (C.τ + 1) * c.length := by
    rcases Nat.eq_zero_or_pos L₁ with h0 | h0
    · omega
    have hva : FracPower (winv C.inv a) (win W s₁ L₁) := by
      rw [blk_win B.word B.hℓ (by omega)]
      apply S71.fracPower_infix B.fv
      exact win_in (show Q ++ D ++ v ++ E = (Q ++ D) ++ v ++ E by simp only [List.append_assoc])
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have hwl : (win W s₁ L₁).length = L₁ := win_length (by omega)
    rcases Nat.lt_or_ge L₁ ((C.τ + 1) * a.length) with hsm | hbg
    · have := frac_meet hC hia hc hva hwv (by rw [hwl, hial]; exact hsm)
      rwa [hwl] at this
    · exfalso
      have := occ_cover hC h₁ hia B.vk (by omega) (by rw [hial]; omega)
      omega
  rcases Nat.lt_or_ge L₁ L with hlt | hge
  ·
    have hfE : FracPower c (win W (s₁ + L₁) (L - L₁)) := by
      apply S71.fracPower_infix hf
      exact win_sub W (by omega) (by omega) (by omega)
    have hinE : win W (s₁ + L₁) (L - L₁) <:+: E := by
      rw [blk_win B.word B.hℓ (by omega)]
      exact win_in (show Q ++ D ++ v ++ E = (Q ++ D ++ v) ++ E ++ [] by simp)
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have := CanAlt.frac_in_side hC B.sE hc hfE hinE
    rw [win_length (by omega)] at this
    omega
  · omega

theorem cover_next (hC : C.Axioms) (hS1 : 1 ≤ C.S) (B : BlkF C W Q D v E R a ℓ)
    (hθ : C.S + 2 * (C.τ + 1) ≤ θ) {s : ℕ} {w c : List α} (h : OccAt C θ W s w)
    (hc : c ∈ C.Root) (hfc : FracPower c w) (hθc : θ * c.length ≤ w.length)
    (hs : s ≤ Q.length) (hpre : Q.length - s < (C.τ + 1) * c.length) :
    Q.length + D.length + min (ℓ - D.length) v.length ≤ s + w.length ∧
      ∃ c' ∈ C.Root, FracPower c' w ∧ c'.length = a.length := by
  have hl := B.len
  have hDl := B.Dl
  have hvl := B.vl
  have hℓ := B.hℓ
  simp only [List.length_append] at hℓ
  have hia := hC.root_inv a B.root
  have hial : (winv C.inv a).length = a.length := winv_length _ _
  have hend := h.end_le
  have hcl := (hC.root_primitive c hc).length_pos
  have hww : win W s w.length = w := h.win
  have hθ' : (C.S + 2 * (C.τ + 1)) * c.length ≤ θ * c.length := Nat.mul_le_mul_right _ hθ
  have e1 : (C.S + 2 * (C.τ + 1)) * c.length = C.S * c.length + 2 * ((C.τ + 1) * c.length) := by
    ring
  have hτc : 0 < (C.τ + 1) * c.length := Nat.mul_pos (by omega) hcl
  have wfrac : ∀ i L, s ≤ i → i + L ≤ s + w.length → FracPower c (win W i L) := by
    intro i L h1 h2
    apply S71.fracPower_infix hfc
    have hsub := win_sub W (i := s) (l := w.length) h1 h2 hend
    rw [hww] at hsub
    exact hsub
  have hDpart : min (s + w.length) (Q.length + D.length) - Q.length < C.S * c.length := by
    rcases Nat.eq_zero_or_pos (min (s + w.length) (Q.length + D.length) - Q.length) with h0 | h0
    · rw [h0]; exact Nat.mul_pos (by omega) hcl
    have hin : win W Q.length (min (s + w.length) (Q.length + D.length) - Q.length) <:+: D := by
      rw [blk_win B.word B.hℓ (by omega)]
      exact win_in (show Q ++ D ++ v ++ E = Q ++ D ++ (v ++ E) by simp only [List.append_assoc])
        le_rfl (by omega)
    have := CanAlt.frac_in_side hC B.sD hc (wfrac _ _ hs (by omega)) hin
    rwa [win_length (by omega)] at this
  rcases Nat.lt_or_ge (min (s + w.length) (Q.length + D.length + min (ℓ - D.length) v.length) -
      max s (Q.length + D.length)) ((C.τ + 1) * a.length) with hsm | hbg
  · exfalso
    rcases Nat.lt_or_ge (s + w.length) (Q.length + D.length + min (ℓ - D.length) v.length + 1)
      with he | he
    · rcases Nat.lt_or_ge (Q.length + D.length) (s + w.length) with hD | hD
      · have hva : FracPower (winv C.inv a)
            (win W (Q.length + D.length) (s + w.length - (Q.length + D.length))) := by
          apply S71.fracPower_infix B.vk
          exact win_sub W le_rfl (by omega) (by omega)
        have hwc := wfrac (Q.length + D.length) (s + w.length - (Q.length + D.length))
          (by omega) (by omega)
        have hwl : (win W (Q.length + D.length) (s + w.length - (Q.length + D.length))).length =
            s + w.length - (Q.length + D.length) := win_length (by omega)
        have := frac_meet hC hia hc hva hwc (by rw [hwl, hial]; omega)
        rw [hwl] at this
        omega
      · omega
    · omega
  · have := occ_cover hC h hia B.vk (by omega) (by rw [hial]; exact hbg)
    obtain ⟨c', h1, h2, h3⟩ := this.2.2
    exact ⟨this.2.1, c', h1, h2, by rw [h3, hial]⟩

end GenBlk

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem blk_vbig (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {κ : ℚ} (hX : X ∈ S47.SCan (RankR.ctxR T) κ)
    (hκ : κ + ((11 * τ + 6 : ℕ) : ℚ) ≤ (n : ℚ)) {lbl : ℕ} {a : Wd m}
    {b : CanAlt.Blk (Fin m × Bool)} (h : CanAlt.BlkA (RankR.ctxR T) (5 * τ + 3) X lbl a b) :
    (3 * τ + 2) * a.length ≤ b.v.length := by
  obtain ⟨P0, x0, k, y, S, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', h0, ha, hab, hv, h1, h2, Ty,
    n1, n2, hD, hE, hf, -, -, -, -, -, -⟩ := h
  obtain ⟨-, hb0r, hfb0, hkb0⟩ := occAux_data _ _ _ h0
  obtain ⟨hl0, hlong⟩ := TState.ofWord_occ hC H h0
  obtain ⟨a₀, ha₀, hfa₀, hθa₀⟩ := hlong.2.2
  have ea₀ : a₀.length = b0.length := hC.root_length_eq hb0r ha₀ hfb0 hfa₀
    (by simp only [List.length_append]; omega)
  have hb := hX.2 a₀ ha₀ (x0 ++ k ++ y) (by rw [hlong.1]; exact ⟨P0, S, rfl⟩) hfa₀
  have h3 := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℚ) a₀.length)
  have h4 : (((x0 ++ k ++ y).length + (11 * τ + 6) * a₀.length : ℕ) : ℚ) ≤
      ((n * a₀.length : ℕ) : ℚ) := by
    push_cast at h3 ⊢
    linarith
  have h5 : (x0 ++ k ++ y).length + (11 * τ + 6) * a₀.length ≤ n * a₀.length := by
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
  have e1 : (11 * τ + 6) * a.length = 11 * (τ * a.length) + 6 * a.length := by ring
  have e2 : (3 * τ + 2) * a.length = 3 * (τ * a.length) + 2 * a.length := by ring
  have e3 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  omega

theorem blkF_of (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {κ : ℚ} (hX : X ∈ S47.SCan (RankR.ctxR T) κ)
    (hκ : κ + ((11 * τ + 6 : ℕ) : ℚ) ≤ (n : ℚ)) {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hAD : GapMid.AltDec T X q₀ Bk) {j : ℕ} (hj : j < (GapMid.turnedX T X).length) :
    ∃ a, BlkF (RankR.ctxR T) (RankR.canRw T (RankR.tieCR T) X) (CanAlt.altWord X q₀ Bk j)
      (Bk j).D (Bk j).v (Bk j).E
      (CanAlt.wseg X (Bk j).p (Bk j).q ++ ((List.range ((GapMid.turnedX T X).length - (j + 1))).map
        (fun r => (Bk (j + 1 + r)).word X)).flatten) a (Bk j).ℓ ∧
      (Bk j).p ≤ (Bk j).q ∧ (Bk j).q ≤ X.length := by
  obtain ⟨a, hA⟩ := hAD.2 j hj
  have hvb := blk_vbig T hC H hX hκ hA
  obtain ⟨u, -, -, -, hsD, hsE, hfv, ha⟩ := CanAlt.blkA_facts hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDv, hℓ,
    -, -, hpq, hqX⟩ := hA
  rw [RankR.ctxR_S, RankR.ctxR_τ] at hDv
  have e1 : (τ + τ + 1) * a.length = τ * a.length + (τ + 1) * a.length := by ring
  have e2 : (3 * τ + 2) * a.length = τ * a.length + 2 * ((τ + 1) * a.length) := by ring
  refine ⟨a, ⟨?_, hℓ, ha, hsD, hsE, hfv, ?_, ?_⟩, hpq, hqX⟩
  · rw [hAD.1, CanAlt.altWord_split X q₀ Bk hj]
    simp only [CanAlt.Blk.word, List.append_assoc]
  · rw [RankR.ctxR_τ]; omega
  · rw [RankR.ctxR_τ]; omega

end Tower

end TurnProp

end BurnsideOdd
