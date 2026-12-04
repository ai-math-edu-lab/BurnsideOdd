import BurnsideOdd.GapMidD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open Ind S71d

section Help

variable {α : Type*}

theorem seg_shift {C U W U' : List α} (h : C = U ++ W ++ U') {r l : ℕ} (hrl : r + l ≤ W.length) :
    seg C (U.length + r) (U.length + r + l) = seg W r (r + l) := by
  have hW := split3 W (i := r) (j := r + l) (by omega) hrl
  have e : C = (U ++ W.take r) ++ seg W r (r + l) ++ (W.drop (r + l) ++ U') := by
    rw [h]
    conv_lhs => rw [hW]
    simp only [List.append_assoc]
  have h2 := seg_eq e
  rwa [List.length_append, List.length_take, Nat.min_eq_left (by omega),
    length_seg W (by omega) hrl, show r + l - r = l by omega] at h2

variable [DecidableEq α]

theorem pre_off {C A P : List α} (h1 : P <+: C) (h2 : P <+: A) :
    P.length ≤ (P719.lcp C A).length :=
  (P719.prefix_lcp P C A h1 h2).length_le

theorem suf_dQ {C A B X : List α} (hX : X <:+ C) (hXB : X <:+ B) (hM : P719.dM C A B ≠ []) :
    X.length ≤ (P719.dQ C A B).length := by
  have hR : P719.dR C A <:+ C := List.drop_suffix _ _
  have hRMQ := P719.R_eq_MQ C A B
  by_cases hl : X.length ≤ (P719.dR C A).length
  · have h1 : X <:+ P719.dR C A := List.suffix_of_suffix_length_le hX hR hl
    exact (P719.suffix_lcs h1 hXB).length_le
  · exfalso
    have h1 : P719.dR C A <:+ X := List.suffix_of_suffix_length_le hR hX (by omega)
    have h2 : P719.dR C A <:+ P719.dQ C A B := P719.suffix_lcs (List.suffix_refl _) (h1.trans hXB)
    have h3 := h2.length_le
    rw [hRMQ, List.length_append] at h3
    exact hM (List.eq_nil_of_length_eq_zero (by omega))

end Help

section Flank

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem flank (hC : (RankR.ctxR T).Axioms) {C V a c : Wd m} {kr N q s e : ℕ}
    (hVp : Primitive V) (hVR : V ∉ (RankR.ctxR T).Root) (ha : a ∈ (RankR.ctxR T).Root)
    (hak : pw a τ <:+: V.rotate kr) (hN : 2 ≤ N) (hτa : τ * a.length ≤ V.length)
    (hW : seg C q (q + N * V.length) = pw V N) (hq₁ : q + N * V.length ≤ C.length)
    (hL : ¬ LongIn T C q (q + N * V.length))
    (hc : c ∈ (RankR.ctxR T).Root) (hse : s ≤ e) (he : e ≤ C.length)
    (hf : FracPower c (seg C s e)) (hlong : (5 * τ + 3) * c.length ≤ e - s)
    (hm1 : s < q + N * V.length) (hm2 : q < e) :
    (e < q + (V.length + τ * a.length) ∧ FracPower c (seg C q e)) ∨
      (q + N * V.length < s + (V.length + τ * a.length) ∧
        FracPower c (seg C s (q + N * V.length))) := by
  have hVl := hVp.length_pos
  obtain ⟨i', j', hi', hj', hij', hjC, hmax⟩ := maxOcc_ext (RankR.ctxR T) C hse he ⟨c, hc, hf⟩
  obtain ⟨c', hc', hfc'⟩ := hmax.1
  have hsub : seg C s e <:+: seg C i' j' := seg_sub C hi' hj'
  have hlen : (seg C s e).length = e - s := length_seg C hse he
  have h52 : (τ + 2) * c.length ≤ (5 * τ + 3) * c.length := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨kk, hkk⟩ := root_ident hC hc hc' hf (S71.fracPower_infix hfc' hsub)
    (by rw [hlen]; show (τ + 2) * c.length ≤ e - s; omega)
  have hfy : FracPower c (seg C i' j') := frac_rotate kk (hkk ▸ hfc')
  have hwin : ∀ x y, q ≤ x → y ≤ q + N * V.length → FracPower V (seg C x y) :=
    fun x y h1 h3 => ⟨N, by have := seg_sub C h1 h3; rw [hW] at this; exact this⟩
  have hfw : ∀ x y, q ≤ x → x ≤ y → y ≤ q + N * V.length → i' ≤ x → y ≤ j' →
      y - x < V.length + τ * a.length := by
    intro x y h1 h2 h3 h4 h5
    have := S71b.frac_window_lt hC hVp hVR ha hak hc (hwin x y h1 h3)
      (S71.fracPower_infix hfy (seg_sub C h4 h5))
    rwa [length_seg C h2 (by omega)] at this
  have hNV : 2 * V.length ≤ N * V.length := Nat.mul_le_mul_right _ hN
  by_cases h1 : q < i'
  · by_cases h2 : j' < q + N * V.length
    · exfalso
      apply hL
      refine ⟨C.take i', seg C i' j', C.drop j', c, split3 C hij' hjC, hmax, hc, hfy, ?_, ?_, ?_⟩
      · rw [length_seg C hij' hjC]; omega
      · rw [List.length_take]; omega
      · rw [List.length_take, length_seg C hij' hjC]; omega
    · right
      have := hfw i' (q + N * V.length) (by omega) (by omega) le_rfl le_rfl (by omega)
      exact ⟨by omega, S71.fracPower_infix hfy (seg_sub C hi' (by omega))⟩
  · by_cases h2 : j' < q + N * V.length
    · left
      have := hfw q j' le_rfl (by omega) (by omega) (by omega) le_rfl
      exact ⟨by omega, S71.fracPower_infix hfy (seg_sub C (by omega) hj')⟩
    · exfalso
      have := hfw q (q + N * V.length) le_rfl (by omega) le_rfl (by omega) (by omega)
      omega

theorem copies_in_space (hC : (RankR.ctxR T).Axioms) {C V a₀ a₁ X₁ U₀ U₀' : Wd m}
    {kr mm N q mL mR : ℕ} (hτ : 4 ≤ τ)
    (hVp : Primitive V) (hVR : V ∉ (RankR.ctxR T).Root) (ha : a₀ ++ a₁ ∈ (RankR.ctxR T).Root)
    (ha₁ : a₁ ≠ []) (hmm : τ ≤ mm) (hrot : V.rotate kr = pw (a₀ ++ a₁) mm ++ a₀ ++ X₁)
    (hmax : X₁ = [] ∨ MaxIn (FracPower (a₀ ++ a₁)) X₁ (pw (a₀ ++ a₁) mm ++ a₀) X₁)
    (hN : 6 ≤ N) (hCW : C = U₀ ++ pw V N ++ U₀') (hU₀ : U₀.length = q)
    (h1 : q ≤ mL) (h2 : mL ≤ mR) (h3 : mR ≤ q + N * V.length) (h4 : mL ≤ q + 2 * V.length)
    (hu : mL = q ∨ ∃ B ∈ (RankR.ctxR T).Root, FracPower B (seg C q mL))
    (hz : mR = q + N * V.length ∨
      ∃ B ∈ (RankR.ctxR T).Root, FracPower B (seg C mR (q + N * V.length))) :
    ∃ J₀, J₀ ≤ 3 ∧ ∀ j, J₀ ≤ j → j < J₀ + (N - 4) →
      mL ≤ q + kr % V.length + j * V.length ∧
      q + kr % V.length + j * V.length + (pw (a₀ ++ a₁) mm ++ a₀).length ≤ mR := by
  have hVl := hVp.length_pos
  have hd := Nat.mod_lt kr hVl
  have hYl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have hYw : V.length = (pw (a₀ ++ a₁) mm ++ a₀).length + X₁.length := by
    rw [← hYl, hrot, List.length_append]
  have hℓpos : 0 < (pw (a₀ ++ a₁) mm ++ a₀).length := by
    have := (pw_infix_of_le (a₀ ++ a₁) hmm a₀).length_le
    rw [length_pw] at this
    have : 0 < (a₀ ++ a₁).length := by
      simp only [List.length_append]; have := List.length_pos_of_ne_nil ha₁; omega
    have : 1 * (a₀ ++ a₁).length ≤ τ * (a₀ ++ a₁).length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hCl := congrArg List.length hCW
  simp only [List.length_append, length_pw] at hCl
  have hWin : seg C q (q + N * V.length) = pw V N := by
    have := seg_eq hCW; rwa [hU₀, length_pw] at this
  have hq₁ : q + N * V.length ≤ C.length := by omega
  have e3 : pw V N = seg C q mL ++ seg C mL mR ++ seg C mR (q + N * V.length) := by
    rw [← hWin, seg_append C h1 h2 (by omega), seg_append C (by omega) h3 hq₁]
  have hfr : ∀ x, x = [] → FracPower (a₀ ++ a₁) x := fun x hx => ⟨0, by rw [hx]; exact List.nil_infix⟩
  obtain ⟨B, hB, hBu⟩ : ∃ B ∈ (RankR.ctxR T).Root, FracPower B (seg C q mL) := by
    rcases hu with h | h
    · exact ⟨a₀ ++ a₁, ha, hfr _ (by rw [h]; exact seg_empty C le_rfl)⟩
    · exact h
  obtain ⟨B', hB', hBz⟩ : ∃ B ∈ (RankR.ctxR T).Root,
      FracPower B (seg C mR (q + N * V.length)) := by
    rcases hz with h | h
    · exact ⟨a₀ ++ a₁, ha, hfr _ (by rw [h]; exact seg_empty C le_rfl)⟩
    · exact h
  obtain ⟨S, T', hM⟩ := S71b.lemma_7_9_block hC hτ hVp hVR ha ha₁ hmm hrot hmax hB hBu hB' hBz
    (by rw [← e3]) (by omega)
  obtain ⟨l, hl⟩ : ∃ l, N - 5 = 1 + l := ⟨N - 6, by omega⟩
  have hblk : (List.replicate (N - 5) ((List.replicate mm (a₀ ++ a₁)).flatten ++ a₀ ++ X₁)).flatten ++
      ((List.replicate mm (a₀ ++ a₁)).flatten ++ a₀) =
      V.rotate kr ++ (pw (V.rotate kr) l ++ (pw (a₀ ++ a₁) mm ++ a₀)) := by
    show pw (pw (a₀ ++ a₁) mm ++ a₀ ++ X₁) (N - 5) ++ (pw (a₀ ++ a₁) mm ++ a₀) = _
    rw [← hrot, hl, pw_add]
    all_goals simp [pw, List.append_assoc]
  rw [hblk] at hM
  generalize hw0 : pw (a₀ ++ a₁) mm ++ a₀ = w₀ at hM hℓpos hYw ⊢
  have hMl := congrArg List.length hM
  rw [length_seg C h2 (by omega)] at hMl
  simp only [List.length_append, length_pw, hYl] at hMl
  have hs1 := seg_split C S (V.rotate kr ++ (pw (V.rotate kr) l ++ w₀) ++ T')
    h2 (by omega) (by rw [hM]; simp only [List.append_assoc])
  have hs2 := seg_split C (V.rotate kr) ((pw (V.rotate kr) l ++ w₀) ++ T')
    (s := mL + S.length) (e := mR) (by omega) (by omega) (by rw [hs1.2]; simp only [List.append_assoc])
  have hY := hs2.1
  rw [hYl] at hY
  have hsh := seg_shift hCW (r := mL + S.length - q) (l := V.length)
    (by rw [length_pw]; omega)
  rw [hU₀, show q + (mL + S.length - q) = mL + S.length by omega] at hsh
  rw [hsh] at hY
  have hal := align hVp (N := N) (r := mL + S.length - q) (kr := kr) (by omega) hY
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ = (mL + S.length - q) / V.length := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (mL + S.length - q) V.length
  rw [← hj₀, hal, Nat.mul_comm] at hdm
  have hNl : N * V.length = (1 + l) * V.length + 5 * V.length := by
    rw [← Nat.add_mul]; congr 1; omega
  have hj4 : j₀ ≤ 4 := by
    by_contra h'
    have : 5 * V.length ≤ j₀ * V.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hNl
    omega
  refine ⟨min j₀ 3, by omega, fun j hj1 hj2 => ⟨?_, ?_⟩⟩
  · by_cases hj : j₀ ≤ 3
    · have : j₀ * V.length ≤ j * V.length := Nat.mul_le_mul_right _ (by omega)
      omega
    · have : 3 * V.length ≤ j * V.length := Nat.mul_le_mul_right _ (by omega)
      omega
  · have hjj : j * V.length ≤ (j₀ + (1 + l)) * V.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hjj
    omega

end Flank

end GapMid

end BurnsideOdd
