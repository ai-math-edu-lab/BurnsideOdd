import BurnsideOdd.Sp12D

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12D

open Finset

def inside (z : ℕ → ℕ) (ℓ N a b : ℕ) : Finset ℕ :=
  (range (N+1)).filter (fun j => a ≤ z j ∧ z j + ℓ ≤ b)

def straddled (z : ℕ → ℕ) (ℓ N K : ℕ) (t : ℕ → ℕ) : Finset ℕ :=
  (Ioo 0 K).filter (fun i => ∃ j, j ≤ N ∧ z j < t i ∧ t i < z j + ℓ)

theorem z_mono {z : ℕ → ℕ} {v : ℕ} (hz : ∀ j, z (j+1) = z j + v) {i j : ℕ} (h : i ≤ j) :
    z i ≤ z j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [hz]; omega

theorem z_gap {z : ℕ → ℕ} {v : ℕ} (hz : ∀ j, z (j+1) = z j + v) {i j : ℕ} (h : i < j) :
    z i + v ≤ z j := by
  have := z_mono hz (show i + 1 ≤ j from h); rw [hz] at this; exact this

theorem tile_count {z : ℕ → ℕ} {v ℓ N K : ℕ} {t : ℕ → ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v) (ht : ∀ i, i < K → t i ≤ t (i+1)) (h0 : t 0 ≤ z 0)
    (hK : z N + ℓ ≤ t K) :
    N + 1 ≤ (∑ i ∈ range K, (inside z ℓ N (t i) (t (i+1))).card) +
      (straddled z ℓ N K t).card := by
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
  have hB : (S.filter (fun j => ¬ z j + ℓ ≤ t (idx j + 1))).card ≤ (straddled z ℓ N K t).card := by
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
      simp only [straddled, coe_filter, Set.mem_setOf_eq, mem_Ioo]
      exact ⟨⟨by omega, by omega⟩, j, by omega, hgt, by omega⟩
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

theorem inside_card_le_one {z : ℕ → ℕ} {v ℓ N a b : ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (h : ∀ j, j + 1 ≤ N → a ≤ z j → z (j+1) + ℓ ≤ b → False) :
    (inside z ℓ N a b).card ≤ 1 := by
  rw [card_le_one]
  intro j hj j' hj'
  simp only [inside, mem_filter, mem_range] at hj hj'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · exact h j (by omega) hj.2.1 (by have := z_mono hz (show j + 1 ≤ j' from hl); omega)
  · exact h j' (by omega) hj'.2.1 (by have := z_mono hz (show j' + 1 ≤ j from hl); omega)

theorem inside_card_zero {z : ℕ → ℕ} {ℓ N a b : ℕ}
    (h : ∀ j, j ≤ N → a ≤ z j → z j + ℓ ≤ b → False) :
    (inside z ℓ N a b).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro j hj
  simp only [inside, mem_filter, mem_range] at hj
  exact h j (by omega) hj.2.1 hj.2.2

theorem inside_empty {z : ℕ → ℕ} {ℓ N a b : ℕ} (hℓ : 0 < ℓ) (hab : b ≤ a) :
    (inside z ℓ N a b).card = 0 :=
  inside_card_zero (fun j _ h1 h2 => by omega)

end BurnsideOdd.Sp12D
