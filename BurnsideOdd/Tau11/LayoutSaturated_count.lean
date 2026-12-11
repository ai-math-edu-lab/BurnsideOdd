import BurnsideOdd.Sp12EE

namespace BurnsideOdd.CLSAT2

open Finset Sp12D Classical

def FirstC (z : ℕ → ℕ) (ℓ N : ℕ) (t : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ j, j ≤ N ∧ z j < t i ∧ t i < z j + ℓ ∧ ∀ i', i' < i → ¬ (z j < t i' ∧ t i' < z j + ℓ)

theorem tile_count_first {z : ℕ → ℕ} {v ℓ N K : ℕ} {t : ℕ → ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v) (ht : ∀ i, i < K → t i ≤ t (i+1)) (h0 : t 0 ≤ z 0)
    (hK : z N + ℓ ≤ t K) :
    N + 1 ≤ (∑ i ∈ range K, (inside z ℓ N (t i) (t (i+1))).card) +
      ((Ioo 0 K).filter (FirstC z ℓ N t)).card := by
  classical
  have tmono : ∀ i j, i ≤ j → j ≤ K → t i ≤ t j := by
    intro i j hij hjK
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact (ih (by omega)).trans (ht j (by omega))
  let idx : ℕ → ℕ := fun j => Nat.findGreatest (fun i => t i ≤ z j) K
  have idx_spec : ∀ j, t (idx j) ≤ z j := fun j =>
    Nat.findGreatest_spec (P := fun i => t i ≤ z j) (Nat.zero_le K) (h0.trans (z_mono hz (Nat.zero_le j)))
  have idx_le : ∀ j, idx j ≤ K := fun j => Nat.findGreatest_le K
  have idx_max : ∀ j i, idx j < i → i ≤ K → ¬ t i ≤ z j := fun j i h1 h2 =>
    Nat.findGreatest_is_greatest (P := fun i => t i ≤ z j) h1 h2
  have idx_lt : ∀ j, j ≤ N → idx j < K := by
    intro j hj
    rcases Nat.lt_or_ge (idx j) K with h | h
    · exact h
    · have e : idx j = K := le_antisymm (idx_le j) h
      have := idx_spec j
      rw [e] at this
      have := z_mono hz hj
      omega
  set S := range (N+1)
  have split := card_filter_add_card_filter_not
    (s := S) (fun j => z j + ℓ ≤ t (idx j + 1))
  have hA : (S.filter (fun j => z j + ℓ ≤ t (idx j + 1))).card ≤
      ∑ i ∈ range K, (inside z ℓ N (t i) (t (i+1))).card := by
    refine (card_le_card ?_).trans card_biUnion_le
    intro j hj
    rw [mem_filter, mem_range] at hj
    rw [mem_biUnion]
    refine ⟨idx j, mem_range.mpr (idx_lt j (by omega)), ?_⟩
    rw [inside, mem_filter, mem_range]
    exact ⟨hj.1, idx_spec j, hj.2⟩
  have hB : (S.filter (fun j => ¬ z j + ℓ ≤ t (idx j + 1))).card ≤
      ((Ioo 0 K).filter (FirstC z ℓ N t)).card := by
    apply card_le_card_of_injOn (fun j => idx j + 1)
    · intro j hj
      simp only [coe_filter, Set.mem_setOf_eq, S, mem_range] at hj
      have hl := idx_lt j (by omega)
      have hne : idx j + 1 ≠ K := by
        intro e
        rw [e] at hj
        have := z_mono hz (show j ≤ N by omega)
        omega
      have hgt : z j < t (idx j + 1) := by
        by_contra hh
        exact idx_max j (idx j + 1) (by omega) (by omega) (by omega)
      simp only [FirstC, coe_filter, Set.mem_setOf_eq, mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, j, by omega, hgt, by omega, fun i' hi' ⟨b1, _⟩ => ?_⟩
      have := tmono i' (idx j) (by omega) (by omega)
      have := idx_spec j
      omega
    · intro j hj j' hj' e
      simp only [coe_filter, Set.mem_setOf_eq, S, mem_range] at hj hj'
      simp only at e
      have e' : idx j = idx j' := by omega
      have g1 : z j < t (idx j + 1) := by
        by_contra hh
        exact idx_max j (idx j + 1) (by omega) (by have := idx_lt j (by omega); omega) (by omega)
      have g2 : z j' < t (idx j' + 1) := by
        by_contra hh
        exact idx_max j' (idx j' + 1) (by omega) (by have := idx_lt j' (by omega); omega) (by omega)
      rw [← e'] at g2 hj'
      by_contra hjj
      rcases Nat.lt_or_gt_of_ne hjj with h | h
      · have := z_gap hz h; omega
      · have := z_gap hz h; omega
  have hS : S.card = N + 1 := card_range _
  omega

theorem Ioo_ten : (Ioo 0 10 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide

open Classical in
theorem countMidf {z : ℕ → ℕ} {v ℓ N q e : ℕ} {t : ℕ → ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v) (ht : ∀ i, i < 10 → t i ≤ t (i+1)) (ht0 : t 0 = q) (htMid : t 10 = e)
    (zin : ∀ j, j ≤ N → q ≤ z j ∧ z j + ℓ ≤ e)
    (nS : ∀ i, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 8) → ∀ j, j ≤ N → t i ≤ z j → z j + ℓ ≤ t (i+1) → False)
    (nP : ∀ i, (i = 0 ∨ i = 4 ∨ i = 6 ∨ i = 9) → ∀ j, j + 1 ≤ N → t i ≤ z j →
      z (j+1) + ℓ ≤ t (i+1) → False) :
    N + 1 ≤ (inside z ℓ N (t 0) (t 1)).card + (inside z ℓ N (t 2) (t 3)).card +
        (inside z ℓ N (t 4) (t 5)).card + (inside z ℓ N (t 6) (t 7)).card +
        (inside z ℓ N (t 7) (t 8)).card + (inside z ℓ N (t 9) (t 10)).card +
        ((if FirstC z ℓ N t 1 then 1 else 0) + (if FirstC z ℓ N t 2 then 1 else 0) +
          (if FirstC z ℓ N t 3 then 1 else 0) + (if FirstC z ℓ N t 4 then 1 else 0) +
          (if FirstC z ℓ N t 5 then 1 else 0) + (if FirstC z ℓ N t 6 then 1 else 0) +
          (if FirstC z ℓ N t 7 then 1 else 0) + (if FirstC z ℓ N t 8 then 1 else 0) +
          (if FirstC z ℓ N t 9 then 1 else 0)) ∧
      (inside z ℓ N (t 3) (t 4)).card = 0 ∧ (inside z ℓ N (t 5) (t 6)).card = 0 ∧
      (inside z ℓ N (t 0) (t 1)).card ≤ 1 ∧ (inside z ℓ N (t 4) (t 5)).card ≤ 1 ∧
      (inside z ℓ N (t 6) (t 7)).card ≤ 1 ∧ (inside z ℓ N (t 9) (t 10)).card ≤ 1 ∧
      (1 ≤ (inside z ℓ N (t 0) (t 1)).card → z 0 + ℓ ≤ t 1) ∧
      (1 ≤ (inside z ℓ N (t 9) (t 10)).card → t 9 ≤ z N) := by
  classical
  have h0 : t 0 ≤ z 0 := by rw [ht0]; exact (zin 0 (Nat.zero_le _)).1
  have hK : z N + ℓ ≤ t 10 := by rw [htMid]; exact (zin N le_rfl).2
  have TC := tile_count_first hz hℓ hℓv ht h0 hK
  rw [card_filter, Ioo_ten] at TC
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Finset.sum_insert,
    Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton] at TC
  norm_num at TC
  have S0 : ∀ i, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 8) → (inside z ℓ N (t i) (t (i+1))).card = 0 :=
    fun i hi => inside_card_zero (fun j hj h1 h2 => nS i hi j hj h1 h2)
  have P1 : ∀ i, (i = 0 ∨ i = 4 ∨ i = 6 ∨ i = 9) → (inside z ℓ N (t i) (t (i+1))).card ≤ 1 :=
    fun i hi => inside_card_le_one hz (fun j hj h1 h2 => nP i hi j hj h1 h2)
  have s1 : (inside z ℓ N (t 1) (t 2)).card = 0 := S0 1 (by omega)
  have s3 : (inside z ℓ N (t 3) (t 4)).card = 0 := S0 3 (by omega)
  have s5 : (inside z ℓ N (t 5) (t 6)).card = 0 := S0 5 (by omega)
  have s8 : (inside z ℓ N (t 8) (t 9)).card = 0 := S0 8 (by omega)
  refine ⟨by omega, s3, s5, P1 0 (by omega), P1 4 (by omega), P1 6 (by omega), P1 9 (by omega),
    ?_, ?_⟩
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (inside z ℓ N (t 0) (t 1)).card)
    simp only [inside, Finset.mem_filter, Finset.mem_range] at hj
    have := z_mono hz (Nat.zero_le j)
    omega
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (inside z ℓ N (t 9) (t 10)).card)
    simp only [inside, Finset.mem_filter, Finset.mem_range] at hj
    have := z_mono hz (show j ≤ N by omega)
    omega

end BurnsideOdd.CLSAT2
