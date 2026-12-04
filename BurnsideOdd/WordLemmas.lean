import BurnsideOdd.Periodic
import BurnsideOdd.Intrusion

namespace BurnsideOdd

variable {α : Type*}

theorem lemma_5_14 (inv : α → α) (W : ℕ → α) (L m s : ℕ)
    (hinv : ∀ i, i < 2 * L → inv (W i) ≠ W i)
    (hLm : L ≤ 2 * m) (hmL : m ≤ L) (hm : 0 < m)
    (hper : ∀ i, i < L → W (i + L) = W i)
    (hred : ∀ i, i + 1 < 2 * L → W (i + 1) ≠ inv (W i))
    (hs : s + m ≤ 2 * L)
    (hocc : ∀ i, i < m → W (s + i) = inv (W (m - 1 - i))) : False := by
  rcases Nat.lt_or_ge s m with hsm | hsm
  ·
    obtain ⟨j, hj | hj⟩ : ∃ j, s + m - 1 = 2 * j ∨ s + m - 1 = 2 * j + 1 :=
      ⟨(s + m - 1) / 2, by omega⟩
    · have h := hocc (j - s) (by omega)
      rw [show s + (j - s) = j by omega, show m - 1 - (j - s) = j by omega] at h
      exact hinv j (by omega) h.symm
    · have h := hocc (j + 1 - s) (by omega)
      rw [show s + (j + 1 - s) = j + 1 by omega, show m - 1 - (j + 1 - s) = j by omega] at h
      exact hred j (by omega) h
  · rcases Nat.eq_or_lt_of_le hsm with hseq | hslt
    ·
      have h := hocc 0 hm
      rw [show s + 0 = m - 1 + 1 by omega, show m - 1 - 0 = m - 1 by omega] at h
      exact hred (m - 1) (by omega) h
    ·
      have hocc' : ∀ i, i < m → W (s + i) = inv (W (L + m - 1 - i)) := by
        intro i hi
        rw [hocc i hi, ← hper (m - 1 - i) (by omega)]
        rw [show m - 1 - i + L = L + m - 1 - i by omega]
      obtain ⟨j, hj | hj⟩ : ∃ j, s + m - 1 + L = 2 * j ∨ s + m - 1 + L + 1 = 2 * j :=
        ⟨(s + m - 1 + L + 1) / 2, by omega⟩
      · have h := hocc' (j - s) (by omega)
        rw [show s + (j - s) = j by omega, show L + m - 1 - (j - s) = j by omega] at h
        exact hinv j (by omega) h.symm
      · have h := hocc' (j - s) (by omega)
        rw [show s + (j - s) = j - 1 + 1 by omega,
          show L + m - 1 - (j - s) = j - 1 by omega] at h
        exact hred (j - 1) (by omega) h

theorem lemma_7_7 {x β γ : ℕ → α} {p s t s₁ s₂ d : ℕ}
    (hp : 0 < p) (hx : ∀ i, x (i + p) = x i)
    (hmin : ∀ e, 0 < e → e < p → ¬ ∀ i, x (i + e) = x i)
    (hs : 3 ≤ s) (hts : t ≤ s + 1)
    (hs₁0 : 0 < s₁) (hs₁ : s₁ < p) (hs₂ : s₂ < p)
    (hβ : ∀ i, β (i + (s * p + s₁)) = β i) (hβ0 : ∀ i, i < s * p + s₁ → β i = x i)
    (hγ : ∀ i, γ (i + (t * p + s₂)) = γ i) (hγ0 : ∀ i, i < t * p + s₂ → γ i = x i)
    (hBC : s * p + s₁ < t * p + s₂)
    (hD : ∀ i, i < d → β i = γ i) : d < t * p + s₂ + p := by
  by_contra hcon
  have hd : t * p + s₂ + p ≤ d := by omega
  have hsp : 3 * p ≤ s * p := Nat.mul_le_mul_right p hs
  have htp : t * p ≤ s * p + p := by
    have := Nat.mul_le_mul_right p hts
    rw [show (s + 1) * p = s * p + p by ring] at this
    exact this
  obtain ⟨δ, hδ⟩ : ∃ δ, t * p + s₂ = s * p + s₁ + δ := ⟨t * p + s₂ - (s * p + s₁), by omega⟩
  have hδ0 : 0 < δ := by omega
  have hδ2 : δ < 2 * p := by omega
  have R2 : ∀ i, i < p → x i = x (i + δ) := by
    intro i hi
    have a := hD (t * p + s₂ + i) (by omega)
    have b : γ (t * p + s₂ + i) = x i := by
      rw [show t * p + s₂ + i = i + (t * p + s₂) by omega, hγ]
      exact hγ0 i (by omega)
    have c : β (t * p + s₂ + i) = x (i + δ) := by
      rw [show t * p + s₂ + i = (i + δ) + (s * p + s₁) by omega, hβ]
      exact hβ0 _ (by omega)
    rw [← b, ← c, a]
  by_cases hmod : δ % p = 0
  ·
    have hδp : δ = p := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      rcases Nat.lt_or_ge k 1 with h | h
      · have hk0 : k = 0 := by omega
        subst hk0
        omega
      · rcases Nat.lt_or_ge k 2 with h' | h'
        · have hk1 : k = 1 := by omega
          subst hk1
          omega
        · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p h'
          omega
    have R1 : ∀ i, i < p → x i = x (i + s₁) := by
      intro i hi
      have a := hD (s * p + s₁ + i) (by omega)
      have b : β (s * p + s₁ + i) = x i := by
        rw [show s * p + s₁ + i = i + (s * p + s₁) by omega, hβ]
        exact hβ0 i (by omega)
      have c : γ (s * p + s₁ + i) = x (i + s₁) := by
        rw [hγ0 _ (by omega), show s * p + s₁ + i = (i + s₁) + s * p by omega]
        exact periodic_add_mul hx _ _
      rw [← b, ← c, a]
    exact hmin s₁ hs₁0 hs₁ (eq_of_shift_agree hp hx R1)
  · have R3 : ∀ i, i < p → x i = x (i + δ % p) := by
      intro i hi
      rw [R2 i hi]
      have e : i + δ = (i + δ % p) + (δ / p) * p := by
        have := Nat.mod_add_div δ p
        rw [Nat.mul_comm] at this
        omega
      rw [e]
      exact periodic_add_mul hx _ _
    exact hmin (δ % p) (Nat.pos_of_ne_zero hmod) (Nat.mod_lt δ hp) (eq_of_shift_agree hp hx R3)

theorem lemma_7_6_1 {p c q m v : ℕ} (hm : v + 1 ≤ m)
    (h49 : m * p + c < q + p) (h46 : q < (v + 1) * p) :
    m = v + 1 ∧ ∃ s₂, q = v * p + s₂ ∧ c < s₂ ∧ s₂ < p := by
  have e1 : (v + 1) * p = v * p + p := by ring
  have e2 : (v + 1 + 1) * p = v * p + p + p := by ring
  have hlt : m * p < (v + 1 + 1) * p := by omega
  have hm' : m < v + 1 + 1 := Nat.lt_of_mul_lt_mul_right hlt
  have hmv : m = v + 1 := by omega
  subst hmv
  exact ⟨rfl, q - v * p, by omega, by omega, by omega⟩

end BurnsideOdd
