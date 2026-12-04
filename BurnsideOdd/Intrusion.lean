import BurnsideOdd.Periodic

namespace BurnsideOdd

variable {α : Type*}

theorem intrusion_le {x T : ℕ → α} {p c s₂ u V ι : ℕ}
    (hp : 0 < p) (hx : ∀ i, x (i + p) = x i)
    (hmin : ∀ d, 0 < d → d < p → ¬ ∀ i, x (i + d) = x i)
    (hu : 1 ≤ u) (hs₂ : s₂ < p)
    (hw : ∀ i, i < (u + 1) * p + c → T i = x i)
    (hmax : T ((u + 1) * p + c) ≠ x ((u + 1) * p + c))
    (hV : (u + 1) * p + c < V)
    (hlast : T (V - 1) ≠ x (p - 1))
    (hnext : ∀ i, i < (u + 1) * p + c → T (V + i) = x i)
    (hper : ∀ i, i + (u * p + s₂) < V + ι → T i = T (i + (u * p + s₂)))
    (hndvd : V % (u * p + s₂) ≠ 0) :
    ι ≤ p + c := by
  by_contra hcon
  have hι : p + c < ι := by omega
  have hw_len : (u + 1) * p + c = u * p + p + c := by ring
  simp only [hw_len] at hw hmax hV hnext
  have hup : p ≤ u * p := Nat.le_mul_of_pos_left p (by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = u * p + s₂ := ⟨_, rfl⟩
  rw [← hq] at hper hndvd
  have hqpos : 0 < q := by omega
  have hperN : ∀ n i, i + n * q < V + ι → T i = T (i + n * q) := by
    intro n
    induction n with
    | zero => intro i _; simp
    | succ n ih =>
      intro i hi
      have e : i + (n + 1) * q = i + n * q + q := by ring
      rw [e] at hi ⊢
      rw [ih i (by omega)]
      exact hper _ hi
  obtain ⟨k, hk⟩ : ∃ k, k = V / q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = V % q := ⟨_, rfl⟩
  have hVkr : V = r + k * q := by
    have := Nat.mod_add_div V q
    rw [← hr, ← hk, Nat.mul_comm] at this
    omega
  have hrq : r < q := by rw [hr]; exact Nat.mod_lt V hqpos
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by rw [hr]; exact hndvd)
  have h1 : ∀ j, j < r → T (j + k * q) = x j := by
    intro j hj
    rw [← hperN k j (by omega)]
    exact hw j (by omega)
  have h2 : r % p ≠ 0 := by
    intro h0
    apply hlast
    have hV1 : V - 1 = (r - 1) + k * q := by omega
    rw [hV1, h1 (r - 1) (by omega)]
    obtain ⟨e', he'⟩ : ∃ e', r = e' * p := by
      refine ⟨r / p, ?_⟩
      have := Nat.mod_add_div r p
      rw [h0, Nat.mul_comm] at this
      omega
    obtain ⟨e'', rfl⟩ : ∃ e'', e' = e'' + 1 := by
      refine ⟨e' - 1, ?_⟩
      rcases Nat.eq_zero_or_pos e' with h | h
      · subst h; simp at he'; omega
      · omega
    have hr1 : r - 1 = (p - 1) + e'' * p := by
      have : (e'' + 1) * p = e'' * p + p := by ring
      omega
    rw [hr1]
    exact periodic_add_mul hx _ _
  have h3 : ∀ i, i < ι → r + i < u * p + p + c → x i = x (r + i) := by
    intro i hi hri
    have a := hnext i (by omega)
    have b := hperN k (r + i) (by omega)
    have e : r + i + k * q = V + i := by omega
    rw [e] at b
    rw [← a, ← b]
    exact hw (r + i) hri
  have h4 : u * p + c < r := by
    by_contra hlt
    have hall : ∀ i, i < p → x i = x (i + r % p) := by
      intro i hi
      rw [h3 i (by omega) (by omega)]
      have hr' : r + i = (i + r % p) + (r / p) * p := by
        have := Nat.mod_add_div r p
        rw [Nat.mul_comm] at this
        omega
      rw [hr']
      exact periodic_add_mul hx _ _
    exact hmin (r % p) (Nat.pos_of_ne_zero h2) (Nat.mod_lt r hp) (eq_of_shift_agree hp hx hall)
  obtain ⟨s', hs'⟩ : ∃ s', r = u * p + s' := ⟨r - u * p, by omega⟩
  have hs'1 : c + 1 ≤ s' := by omega
  have hs'2 : s' < s₂ := by omega
  have h5 : ∀ i, i + s' < p + c → x i = x (i + s') := by
    intro i hi
    rw [h3 i (by omega) (by omega)]
    have : r + i = (i + s') + u * p := by omega
    rw [this]
    exact periodic_add_mul hx _ _
  have h6 : T (u * p + p + c) = x (p + c - s₂ + s') := by
    have a := hper (p + c - s₂) (by omega)
    have e : p + c - s₂ + q = u * p + p + c := by omega
    rw [e] at a
    rw [← a, hw _ (by omega)]
    exact h5 _ (by omega)
  have h7 : x (p + c) = x (p + c - s₂ + s') := by
    have a := hnext (p + c) (by omega)
    have b := hperN k (r + (p + c)) (by omega)
    have e : r + (p + c) + k * q = V + (p + c) := by omega
    rw [e, a] at b
    have d := hper (p + c - s₂ + s') (by omega)
    have e2 : p + c - s₂ + s' + q = r + (p + c) := by omega
    rw [e2, b, hw _ (by omega)] at d
    exact d.symm
  apply hmax
  rw [h6, ← h7]
  have : u * p + p + c = (p + c) + u * p := by omega
  rw [this]
  exact (periodic_add_mul hx _ _).symm

end BurnsideOdd
