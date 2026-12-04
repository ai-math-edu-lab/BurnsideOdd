import BurnsideOdd.TurnPropB
import BurnsideOdd.GapLongH

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TurnProp

open S71 S71b S71c L510

variable {α : Type*}

section Gen

variable {C : RankCtx α} {θ : ℕ}

theorem win_get {W : List α} {i L k : ℕ} (hk : k < L) : (win W i L)[k]? = W[i + k]? := by
  unfold win
  rw [List.getElem?_take, if_pos hk, List.getElem?_drop]

theorem frac_meet (hC : C.Axioms) {b c p : List α} (hb : b ∈ C.Root) (hc : c ∈ C.Root)
    (hpb : FracPower b p) (hpc : FracPower c p) (h : p.length < (C.τ + 1) * b.length) :
    p.length < (C.τ + 1) * c.length := by
  by_contra hcon
  push Not at hcon
  have e := hC.root_length_eq hc hb hpc hpb hcon
  rw [← e] at hcon
  omega

theorem occ_cover (hC : C.Axioms) {W w : List α} {s : ℕ} (ho : OccAt C θ W s w)
    {b : List α} (hb : b ∈ C.Root) {i L : ℕ} (hv : FracPower b (win W i L))
    (hiL : i + L ≤ W.length)
    (hov : (C.τ + 1) * b.length ≤ min (s + w.length) (i + L) - max s i) :
    s ≤ i ∧ i + L ≤ s + w.length ∧ (∃ c ∈ C.Root, FracPower c w ∧ c.length = b.length) := by
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hend := ho.end_le
  have hbl := (hC.root_primitive b hb).length_pos
  have hcl := (hC.root_primitive c hc).length_pos
  have hww : win W s w.length = w := ho.win
  have h1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have hO : FracPower b (win W (max s i) (min (s + w.length) (i + L) - max s i)) ∧
      FracPower c (win W (max s i) (min (s + w.length) (i + L) - max s i)) := by
    constructor
    · apply S71.fracPower_infix hv
      exact win_sub W (le_max_right _ _) (by omega) hiL
    · apply S71.fracPower_infix hfc
      have hsub := win_sub W (i := s) (l := w.length) (le_max_left _ _)
        (show max s i + (min (s + w.length) (i + L) - max s i) ≤ s + w.length by omega) hend
      rw [hww] at hsub
      exact hsub
  have hcb : c.length = b.length := hC.root_length_eq hb hc hO.1 hO.2
    (by rw [win_length (by omega)]; exact hov)
  refine ⟨?_, ?_, c, hc, hfc, hcb⟩
  ·
    by_contra hsi
    push Not at hsi
    obtain ⟨rv, hrv⟩ := hv.letters
    obtain ⟨rw, hrw⟩ := hfc.letters
    have hvl : (win W i L).length = L := win_length hiL
    have vper : ∀ q, i ≤ q → q + b.length < i + L → W[q]? = W[q + b.length]? := by
      intro q h1q h2q
      rw [← Nat.add_sub_cancel' h1q, ← win_get (L := L) (by omega), hrv _ (by rw [hvl]; omega),
        show i + (q - i) + b.length = i + (q - i + b.length) by omega, ← win_get (L := L) (by omega),
        hrv _ (by rw [hvl]; omega), ← Nat.add_assoc, pw_add_length]
    have wget : ∀ k, k < w.length → W[s + k]? = w[k]? := by
      intro k hk
      rw [← win_get hk, hww]
    have hfr : FracPower c (win W (s - 1) (w.length + 1)) := by
      apply fracPower_of_readsAt (r := rw + c.length - 1) hcl
      intro k hk
      rw [win_length (by omega)] at hk
      rw [win_get hk]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [Nat.add_zero, Nat.add_zero, vper (s - 1) (by omega) (by omega),
          show s - 1 + b.length = s + (c.length - 1) by omega, wget _ (by omega),
          hrw _ (by omega)]
        congr 1
        omega
      · rw [show s - 1 + k = s + (k - 1) by omega, wget _ (by omega), hrw _ (by omega),
          show rw + c.length - 1 + k = rw + (k - 1) + c.length by omega, pw_add_length]
    obtain ⟨P, S, hl, hP⟩ := ho
    have hWd : W.drop (s - 1) = P.drop (s - 1) ++ w ++ S := by
      rw [hl.1, List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
    have hpd : (P.drop (s - 1)).length = 1 := by rw [List.length_drop]; omega
    have hwin : win W (s - 1) (w.length + 1) = P.drop (s - 1) ++ w := by
      unfold win
      rw [hWd, List.take_left' (by simp only [List.length_append, hpd]; omega)]
    rw [hwin] at hfr
    have := hl.2.1.2 (P.drop (s - 1)) [] (P.take (s - 1)) S (List.take_append_drop _ _).symm
      (by simp) ⟨c, hc, by rw [List.append_nil]; exact hfr⟩
    rw [this.1] at hpd
    simp at hpd
  ·
    by_contra hsi
    push Not at hsi
    obtain ⟨rv, hrv⟩ := hv.letters
    obtain ⟨rw, hrw⟩ := hfc.letters
    have vper : ∀ q, i ≤ q → q + b.length < i + L → W[q]? = W[q + b.length]? := by
      intro q h1q h2q
      rw [← Nat.add_sub_cancel' h1q, ← win_get (L := L) (by omega), hrv _ (by rw [win_length hiL]; omega),
        show i + (q - i) + b.length = i + (q - i + b.length) by omega, ← win_get (L := L) (by omega),
        hrv _ (by rw [win_length hiL]; omega), ← Nat.add_assoc, pw_add_length]
    have wget : ∀ k, k < w.length → W[s + k]? = w[k]? := by
      intro k hk
      rw [← win_get hk, hww]
    have hwl : b.length ≤ w.length := by omega
    have hfr : FracPower c (win W s (w.length + 1)) := by
      apply fracPower_of_readsAt (r := rw) hcl
      intro k hk
      rw [win_length (by omega)] at hk
      rw [win_get hk]
      rcases Nat.lt_or_ge k w.length with hkw | hkw
      · rw [wget _ hkw, hrw _ hkw]
      · have hk' : k = w.length := by omega
        subst hk'
        have e1 := vper (s + (w.length - b.length)) (by omega) (by omega)
        rw [show s + (w.length - b.length) + b.length = s + w.length by omega] at e1
        rw [← e1, wget _ (by omega), hrw _ (by omega),
          show rw + w.length = rw + (w.length - b.length) + c.length by omega, pw_add_length]
    obtain ⟨P, S, hl, hP⟩ := ho
    have hSne : S ≠ [] := by
      intro h
      have := congrArg List.length hl.1
      simp only [h, List.length_append, List.length_nil] at this
      omega
    have hWd : W.drop s = w ++ S := by
      rw [hl.1, List.append_assoc, ← hP, List.drop_left]
    have hwin : win W s (w.length + 1) = w ++ S.take 1 := by
      unfold win
      rw [hWd, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    rw [hwin] at hfr
    have := hl.2.1.2 [] (S.take 1) P (S.drop 1) (by simp) (List.take_append_drop 1 S).symm
      ⟨c, hc, by simpa using hfr⟩
    have h2 := this.2
    rw [List.take_eq_nil_iff] at h2
    rcases h2 with h2 | h2
    · omega
    · exact hSne h2

theorem no_two_starts (hC : C.Axioms) {W w₁ w₂ : List α} {s₁ s₂ K : ℕ}
    (h₁ : OccAt C θ W s₁ w₁) (h₂ : OccAt C θ W s₂ w₂) (hlt : s₁ < s₂)
    (hK : K + C.τ + 1 ≤ θ)
    (hreg : ∀ c ∈ C.Root, FracPower c w₁ → ∀ L, 0 < L → L ≤ s₂ - s₁ → L ≤ w₁.length →
      FracPower c (win W s₁ L) → L < K * c.length) : False := by
  obtain ⟨c₁, hc₁, hf₁, hθ₁⟩ := h₁.root
  obtain ⟨c₂, hc₂, hf₂, -⟩ := h₂.root
  have ov := h₁.overlap hC h₂ hlt hc₁ hf₁ hc₂ hf₂
  have hcl := (hC.root_primitive c₁ hc₁).length_pos
  have hm : (C.τ + 1) * min c₁.length c₂.length ≤ (C.τ + 1) * c₁.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have hθ' : (K + C.τ + 1) * c₁.length ≤ θ * c₁.length := Nat.mul_le_mul_right _ hK
  have e : (K + C.τ + 1) * c₁.length = K * c₁.length + (C.τ + 1) * c₁.length := by ring
  have hpos : 0 < (C.τ + 1) * c₁.length := Nat.mul_pos (by omega) hcl
  have hww : win W s₁ w₁.length = w₁ := h₁.win
  have hL : 0 < min w₁.length (s₂ - s₁) := by omega
  have hf : FracPower c₁ (win W s₁ (min w₁.length (s₂ - s₁))) := by
    apply S71.fracPower_infix hf₁
    have hsub := win_sub W (i := s₁) (l := w₁.length) le_rfl
      (show s₁ + min w₁.length (s₂ - s₁) ≤ s₁ + w₁.length by omega) h₁.end_le
    rw [hww] at hsub
    exact hsub
  have h := hreg c₁ hc₁ hf₁ _ hL (Nat.min_le_right _ _) (Nat.min_le_left _ _) hf
  omega

end Gen

end TurnProp

end BurnsideOdd
