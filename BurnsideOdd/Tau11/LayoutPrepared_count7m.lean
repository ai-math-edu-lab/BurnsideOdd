import BurnsideOdd.Sp12EG

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D

theorem count7m {z : ℕ → ℕ} {qv v ℓ τ s₀ c s₁ s₂ b s₃ ω : ℕ} {PL PR : Prop}
    (hτ : 11 ≤ τ) (hz : ∀ j, z (j+1) = z j + v) (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v)
    (zin : ∀ j, j ≤ τ - 2 → qv ≤ z j ∧ z j + ℓ ≤ qv + τ * v)
    (o1 : s₀ ≤ c) (o2 : c ≤ s₁) (o3 : s₁ ≤ s₂) (o4 : s₂ ≤ b) (o5 : b ≤ s₃)
    (lF : s₀ ≤ qv + 2 * v) (h2v : 2 * v ≤ τ * v)
    (nS0 : ∀ j, j ≤ τ - 2 → s₀ ≤ z j → z j + ℓ ≤ c → False)
    (nE3 : ∀ j, j + 2 ≤ τ - 2 → s₁ ≤ z j → z (j+2) + ℓ ≤ s₂ → False)
    (nS1 : ∀ j, j ≤ τ - 2 → b ≤ z j → z j + ℓ ≤ s₃ → False)
    (fL : qv < s₀ → ∀ i, i + 1 ≤ τ - 2 → qv ≤ z i → z (i+1) + ℓ ≤ s₀ → False)
    (fR : s₃ < qv + τ * v → ∀ i, i + 1 ≤ τ - 2 → s₃ ≤ z i → z (i+1) + ℓ ≤ qv + τ * v → False)
    (hPL : qv < s₀ → z 0 + ℓ ≤ s₀ → PL) (hPR : s₃ < qv + τ * v → s₃ ≤ z (τ - 2) → PR)
    (two : PL → PR → False)
    (hω : ω = (inside z ℓ (τ-2) (clamp qv (qv + τ * v) c) (clamp qv (qv + τ * v) s₁)).card +
      (inside z ℓ (τ-2) (clamp qv (qv + τ * v) s₂) (clamp qv (qv + τ * v) b)).card) :
    ∃ I0 I3 I6 st1 st2 st3 st4 st5 st6 : ℕ,
      τ - 1 ≤ I0 + ω + I3 + I6 + (st1 + st2 + st3 + st4 + st5 + st6) ∧ I3 ≤ 2 ∧
      I0 ≤ 1 ∧ I6 ≤ 1 ∧ st1 ≤ 1 ∧ st2 ≤ 1 ∧ st3 ≤ 1 ∧ st4 ≤ 1 ∧ st5 ≤ 1 ∧ st6 ≤ 1 ∧
      (¬ qv < s₀ → I0 = 0 ∧ st1 = 0) ∧ (¬ s₃ < qv + τ * v → I6 = 0 ∧ st6 = 0) ∧
      (c ≤ qv → st2 = 0) ∧ (qv + τ * v ≤ b → st5 = 0) ∧
      (qv < s₀ → qv ≤ c) ∧ (s₃ < qv + τ * v → b ≤ qv + τ * v) ∧
      (1 ≤ I0 → PL) ∧ (1 ≤ I6 → PR) ∧ (PL → PR → False) := by
  obtain ⟨ev, hev⟩ : ∃ ev, ev = qv + τ * v := ⟨_, rfl⟩
  rw [← hev] at zin fR hPR hω ⊢
  have qe : qv ≤ ev := by omega
  obtain ⟨tc, htc⟩ : ∃ tc : ℕ → ℕ, tc = cuts7 qv (clamp qv ev s₀) (clamp qv ev c)
      (clamp qv ev s₁) (clamp qv ev s₂) (clamp qv ev b) (clamp qv ev s₃) ev := ⟨_, rfl⟩
  have tmono : ∀ i, i < 7 → tc i ≤ tc (i+1) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [htc, cuts7]
    · exact le_clamp qe
    · exact clamp_mono o1
    · exact clamp_mono o2
    · exact clamp_mono o3
    · exact clamp_mono o4
    · exact clamp_mono o5
    · exact clamp_le
  have TC := tile_count (z := z) (v := v) (ℓ := ℓ) (N := τ - 2) (K := 7) (t := tc) hz
    hℓ hℓv tmono (by simp only [htc, cuts7]; exact (zin 0 (by omega)).1)
    (by simp only [htc, cuts7]; exact (zin (τ-2) le_rfl).2)
  have SL := straddled_le (z := z) (ℓ := ℓ) (N := τ - 2) (K := 7) (t := tc) (q := qv) (e := ev)
    zin
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, htc, cuts7] at TC SL
  simp only [lt_self_iff_false, false_and, if_false, Nat.zero_add] at SL
  have unc : ∀ j, j ≤ τ - 2 → ∀ x y, clamp qv ev x ≤ z j → z j + ℓ ≤ clamp qv ev y →
      x ≤ z j ∧ z j + ℓ ≤ y := fun j hj x y h1 h2 =>
    unclamp (zin j hj).1 (zin j hj).2 hℓ h1 h2
  have I1 : (inside z ℓ (τ-2) (clamp qv ev s₀) (clamp qv ev c)).card = 0 :=
    inside_card_zero (fun j hj h1 h2 => by
      obtain ⟨u1, u2⟩ := unc j hj _ _ h1 h2
      exact nS0 j hj u1 u2)
  have I3 : (inside z ℓ (τ-2) (clamp qv ev s₁) (clamp qv ev s₂)).card ≤ 2 :=
    inside_card_le (K := 2) hz (fun j hj h1 h2 => by
      have m := z_mono hz (show j ≤ j+2 by omega)
      obtain ⟨u1, u2⟩ := unc (j+2) hj _ _ (le_trans h1 m) h2
      have u0 := (unc j (by omega) _ _ h1 (le_trans (by have := z_mono hz (show j ≤ j+2 by omega); omega) h2)).1
      exact nE3 j hj u0 u2)
  have I5 : (inside z ℓ (τ-2) (clamp qv ev b) (clamp qv ev s₃)).card = 0 :=
    inside_card_zero (fun j hj h1 h2 => by
      obtain ⟨u1, u2⟩ := unc j hj _ _ h1 h2
      exact nS1 j hj u1 u2)
  have I0le : (inside z ℓ (τ-2) qv (clamp qv ev s₀)).card ≤ 1 :=
    inside_card_le_one hz (fun j hj h1 h2 => by
      by_cases late : qv < s₀
      · exact fL late j hj h1 (by simp only [clamp] at h2; omega)
      · have := (zin (j+1) (by omega)).1; simp only [clamp] at h2; omega)
  have I6le : (inside z ℓ (τ-2) (clamp qv ev s₃) ev).card ≤ 1 :=
    inside_card_le_one hz (fun j hj h1 h2 => by
      by_cases ins : s₃ < ev
      · exact fR ins j hj (by simp only [clamp] at h1; omega) h2
      · have := (zin j (by omega)).2; simp only [clamp] at h1; omega)
  refine ⟨(inside z ℓ (τ-2) qv (clamp qv ev s₀)).card,
    (inside z ℓ (τ-2) (clamp qv ev s₁) (clamp qv ev s₂)).card,
    (inside z ℓ (τ-2) (clamp qv ev s₃) ev).card,
    if qv < clamp qv ev s₀ ∧ clamp qv ev s₀ < ev then 1 else 0,
    if qv < clamp qv ev c ∧ clamp qv ev c < ev then 1 else 0,
    if qv < clamp qv ev s₁ ∧ clamp qv ev s₁ < ev then 1 else 0,
    if qv < clamp qv ev s₂ ∧ clamp qv ev s₂ < ev then 1 else 0,
    if qv < clamp qv ev b ∧ clamp qv ev b < ev then 1 else 0,
    if qv < clamp qv ev s₃ ∧ clamp qv ev s₃ < ev then 1 else 0, ?_, I3, I0le, I6le,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, ?_, ?_, ?_, ?_,
    fun h => by omega, fun h => by omega, ?_, ?_, two⟩
  · rw [hω]
    omega
  · intro h
    refine ⟨inside_empty hℓ (by simp only [clamp]; omega), ?_⟩
    rw [if_neg]
    rintro ⟨g1, g2⟩
    simp only [clamp] at g1 g2
    omega
  · intro h
    refine ⟨inside_empty hℓ (by simp only [clamp]; omega), ?_⟩
    rw [if_neg]
    rintro ⟨g1, g2⟩
    simp only [clamp] at g1 g2
    omega
  · intro h
    rw [if_neg]
    rintro ⟨g1, g2⟩
    simp only [clamp] at g1 g2
    omega
  · intro h
    rw [if_neg]
    rintro ⟨g1, g2⟩
    simp only [clamp] at g1 g2
    omega
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by omega : 0 < (inside z ℓ (τ-2) qv (clamp qv ev s₀)).card)
    simp only [inside, Finset.mem_filter, Finset.mem_range] at hj
    have late : qv < s₀ := by
      by_contra hh; simp only [clamp] at hj; have := (zin j (by omega)).1; omega
    have zj := z_mono hz (Nat.zero_le j)
    simp only [clamp] at hj
    exact hPL late (by omega)
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp
      (by omega : 0 < (inside z ℓ (τ-2) (clamp qv ev s₃) ev).card)
    simp only [inside, Finset.mem_filter, Finset.mem_range] at hj
    have ins : s₃ < ev := by
      by_contra hh; simp only [clamp] at hj; have := (zin j (by omega)).2; omega
    have zj := z_mono hz (show j ≤ τ - 2 by omega)
    simp only [clamp] at hj
    exact hPR ins (by omega)

end BurnsideOdd.CLPREP
