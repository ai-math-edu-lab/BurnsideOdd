import BurnsideOdd.Tau11.LayoutSaturated_count

namespace BurnsideOdd.CLSAT2

open Finset Sp12D

theorem split_uniq {z : ℕ → ℕ} {v ℓ x y c : ℕ} (hz : ∀ j, z (j+1) = z j + v) (hℓv : ℓ ≤ v)
    (h1 : z x < c ∧ c < z x + ℓ) (h2 : z y < c ∧ c < z y + ℓ) : x = y := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := z_gap hz h; omega
  · have := z_gap hz h; omega

theorem split_ord {z : ℕ → ℕ} {v ℓ x y c c' : ℕ} (hz : ∀ j, z (j+1) = z j + v) (hℓv : ℓ ≤ v)
    (h1 : z x < c ∧ c < z x + ℓ) (h2 : z y < c' ∧ c' < z y + ℓ) (hc : c ≤ c') : x ≤ y := by
  by_contra h
  have := z_gap hz (show y < x by omega)
  omega

theorem between_mem {z : ℕ → ℕ} {v ℓ N x y k c c' : ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓv : ℓ ≤ v) (hy : y ≤ N)
    (h1 : z x < c ∧ c < z x + ℓ) (h2 : z y < c' ∧ c' < z y + ℓ) (hk1 : x < k) (hk2 : k < y) :
    k ∈ inside z ℓ N c c' := by
  have a := z_gap hz hk1
  have b := z_gap hz hk2
  simp only [inside, mem_filter, mem_range]
  omega

theorem mem_between {z : ℕ → ℕ} {v ℓ N x y k c c' : ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓv : ℓ ≤ v) (h1 : z x < c ∧ c < z x + ℓ) (h2 : z y < c' ∧ c' < z y + ℓ)
    (hk : k ∈ inside z ℓ N c c') : x < k ∧ k < y := by
  simp only [inside, mem_filter, mem_range] at hk
  constructor
  · by_contra h
    have := z_mono hz (show k ≤ x by omega)
    omega
  · by_contra h
    have := z_mono hz (show y ≤ k by omega)
    omega

theorem five_of_first {z : ℕ → ℕ} {v ℓ N : ℕ} {t : ℕ → ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓv : ℓ ≤ v) (mono : ∀ i, i < 10 → t i ≤ t (i+1))
    (F3 : FirstC z ℓ N t 3) (F4 : FirstC z ℓ N t 4) (F5 : FirstC z ℓ N t 5) (F6 : FirstC z ℓ N t 6)
    (S3 : (inside z ℓ N (t 3) (t 4)).card = 0) (S5 : (inside z ℓ N (t 5) (t 6)).card = 0)
    (P4 : (inside z ℓ N (t 4) (t 5)).card = 1) :
    ∃ j, j + 4 ≤ N ∧ (z j < t 3 ∧ t 3 < z j + ℓ) ∧ (z (j+1) < t 4 ∧ t 4 < z (j+1) + ℓ) ∧
      t 4 ≤ z (j+2) ∧ z (j+2) + ℓ ≤ t 5 ∧ (z (j+3) < t 5 ∧ t 5 < z (j+3) + ℓ) ∧
      (z (j+4) < t 6 ∧ t 6 < z (j+4) + ℓ) ∧
      (∀ i', i' < 3 → ¬ (z j < t i' ∧ t i' < z j + ℓ)) ∧
      (∀ i', i' < 6 → ¬ (z (j+4) < t i' ∧ t i' < z (j+4) + ℓ)) := by
  obtain ⟨a, ha, a1, a2, fa⟩ := F3
  obtain ⟨b, hb, b1, b2, fb⟩ := F4
  obtain ⟨c, hc, c1, c2, fc⟩ := F5
  obtain ⟨d, hd, d1, d2, fd⟩ := F6
  have m34 := mono 3 (by omega)
  have m45 := mono 4 (by omega)
  have m56 := mono 5 (by omega)
  have ab : a < b := by
    have := split_ord hz hℓv ⟨a1, a2⟩ ⟨b1, b2⟩ m34
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact h
    · subst h; exact absurd ⟨a1, a2⟩ (fb 3 (by omega))
  have bc : b < c := by
    have := split_ord hz hℓv ⟨b1, b2⟩ ⟨c1, c2⟩ m45
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact h
    · subst h; exact absurd ⟨b1, b2⟩ (fc 4 (by omega))
  have cd : c < d := by
    have := split_ord hz hℓv ⟨c1, c2⟩ ⟨d1, d2⟩ m56
    rcases Nat.lt_or_eq_of_le this with h | h
    · exact h
    · subst h; exact absurd ⟨c1, c2⟩ (fd 5 (by omega))
  have eb : b = a + 1 := by
    by_contra h
    have hm := between_mem (N := N) (k := a+1) hz hℓv hb ⟨a1, a2⟩ ⟨b1, b2⟩ (by omega) (by omega)
    have := Finset.card_pos.mpr ⟨_, hm⟩
    omega
  have ed : d = c + 1 := by
    by_contra h
    have hm := between_mem (N := N) (k := c+1) hz hℓv hd ⟨c1, c2⟩ ⟨d1, d2⟩ (by omega) (by omega)
    have := Finset.card_pos.mpr ⟨_, hm⟩
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (inside z ℓ N (t 4) (t 5)).card by omega)
  have kb := mem_between hz hℓv ⟨b1, b2⟩ ⟨c1, c2⟩ hk
  have ec : c = b + 2 := by
    by_contra h
    have m1 := between_mem (N := N) (k := b+1) hz hℓv hc ⟨b1, b2⟩ ⟨c1, c2⟩ (by omega) (by omega)
    have m2 := between_mem (N := N) (k := b+2) hz hℓv hc ⟨b1, b2⟩ ⟨c1, c2⟩ (by omega) (by omega)
    have := Finset.one_lt_card.mpr ⟨_, m1, _, m2, by omega⟩
    omega
  have mid := between_mem (N := N) (k := b+1) hz hℓv hc ⟨b1, b2⟩ ⟨c1, c2⟩ (by omega) (by omega)
  simp only [inside, mem_filter, mem_range] at mid
  subst eb; subst ec; subst ed
  refine ⟨a, by omega, ⟨a1, a2⟩, ⟨b1, b2⟩, mid.2.1, mid.2.2, ⟨c1, c2⟩, ?_, fa, ?_⟩
  · exact ⟨d1, d2⟩
  · exact fd

end BurnsideOdd.CLSAT2
