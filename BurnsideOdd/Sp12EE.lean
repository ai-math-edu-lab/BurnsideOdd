import BurnsideOdd.Sp12DC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12E

open Finset Sp12D

def straddledNE (z : ℕ → ℕ) (ℓ N K : ℕ) (t : ℕ → ℕ) : Finset ℕ :=
  (Ioo 0 K).filter (fun i => t (i-1) < t i ∧ ∃ j, j ≤ N ∧ z j < t i ∧ t i < z j + ℓ)

theorem tile_count_ne {z : ℕ → ℕ} {v ℓ N K : ℕ} {t : ℕ → ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v) (ht : ∀ i, i < K → t i ≤ t (i+1)) (h0 : t 0 ≤ z 0)
    (hK : z N + ℓ ≤ t K) :
    N + 1 ≤ (∑ i ∈ range K, (inside z ℓ N (t i) (t (i+1))).card) +
      (straddledNE z ℓ N K t).card := by
  classical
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
  have hB : (S.filter (fun j => ¬ z j + ℓ ≤ t (idx j + 1))).card ≤ (straddledNE z ℓ N K t).card := by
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
      have hsp := idx_spec j
      simp only [straddledNE, coe_filter, Set.mem_setOf_eq, mem_Ioo, Nat.add_sub_cancel]
      exact ⟨⟨by omega, by omega⟩, by omega, j, by omega, hgt, by omega⟩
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

theorem exists_step {K : ℕ} {t : ℕ → ℕ} (ht : ∀ i, i < K → t i ≤ t (i+1)) :
    ∀ d i, i + d = K → t i < t K → ∃ j, i ≤ j ∧ j < K ∧ t j < t (j+1) := by
  intro d
  induction d with
  | zero => intro i h hlt; rw [Nat.add_zero] at h; subst h; exact absurd hlt (lt_irrefl _)
  | succ d ih =>
    intro i h hlt
    by_cases hs : t i < t (i+1)
    · exact ⟨i, le_rfl, by omega, hs⟩
    · have he : t i = t (i+1) := le_antisymm (ht i (by omega)) (by omega)
      obtain ⟨j, hj1, hj2, hj3⟩ := ih (i+1) (by omega) (by rw [← he]; exact hlt)
      exact ⟨j, by omega, hj2, hj3⟩

theorem charge_le {K : ℕ} {t : ℕ → ℕ} (ht : ∀ i, i < K → t i ≤ t (i+1)) (h0K : t 0 < t K) :
    ((Ioo 0 K).filter (fun i => t (i-1) < t i ∧ t i < t K)).card + 1 ≤
      ((range K).filter (fun i => t i < t (i+1))).card := by
  classical
  set NE := (range K).filter (fun i => t i < t (i+1)) with hNE
  have hne : NE.Nonempty := by
    obtain ⟨j, -, hj2, hj3⟩ := exists_step ht K 0 (by omega) h0K
    exact ⟨j, by rw [hNE, mem_filter, mem_range]; exact ⟨hj2, hj3⟩⟩
  set L := NE.max' hne with hL
  have hLm : L ∈ NE := NE.max'_mem hne
  have hsub : ((Ioo 0 K).filter (fun i => t (i-1) < t i ∧ t i < t K)).card ≤ (NE.erase L).card := by
    apply card_le_card_of_injOn (fun i => i - 1)
    · intro i hi
      simp only [coe_filter, Set.mem_setOf_eq, mem_Ioo] at hi
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hi
      have hi1 : i - 1 + 1 = i := by omega
      simp only [coe_erase, Set.mem_diff, Set.mem_singleton_iff, mem_coe]
      refine ⟨?_, ?_⟩
      · rw [hNE, mem_filter, mem_range, hi1]; exact ⟨by omega, h3⟩
      · intro he
        obtain ⟨j, hj1, hj2, hj3⟩ := exists_step ht (K - i) i (by omega) h4
        have hjm : j ∈ NE := by rw [hNE, mem_filter, mem_range]; exact ⟨hj2, hj3⟩
        have := NE.le_max' j hjm
        rw [← hL] at this
        omega
    · intro i hi i' hi' e
      simp only [coe_filter, Set.mem_setOf_eq, mem_Ioo] at hi hi'
      simp only at e
      omega
  have hc := card_erase_of_mem hLm
  have hpos : 0 < NE.card := card_pos.mpr hne
  omega

theorem tile_count_tiles {z : ℕ → ℕ} {v ℓ N K : ℕ} {t : ℕ → ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v) (ht : ∀ i, i < K → t i ≤ t (i+1)) (h0 : t 0 ≤ z 0)
    (hK : z N + ℓ ≤ t K) :
    N + 2 ≤ (∑ i ∈ range K, (inside z ℓ N (t i) (t (i+1))).card) +
      ((range K).filter (fun i => t i < t (i+1))).card := by
  classical
  have TC := tile_count_ne hz hℓ hℓv ht h0 hK
  have h0K : t 0 < t K := by have := z_mono hz (Nat.zero_le N); omega
  have CL := charge_le ht h0K
  have hsub : (straddledNE z ℓ N K t).card ≤
      ((Ioo 0 K).filter (fun i => t (i-1) < t i ∧ t i < t K)).card := by
    apply card_le_card
    intro i hi
    simp only [straddledNE, mem_filter, mem_Ioo] at hi ⊢
    obtain ⟨hK', h1, j, hj, h2, h3⟩ := hi
    have := z_mono hz hj
    exact ⟨hK', h1, by omega⟩
  omega

theorem ind_facts (x y : ℕ) :
    ∃ nn : ℕ, nn = (if x < y then 1 else 0) ∧ nn ≤ 1 ∧ (x < y → nn = 1) ∧ (nn = 1 → x < y) := by
  by_cases h : x < y
  · exact ⟨1, by simp [h], le_rfl, fun _ => rfl, fun _ => h⟩
  · exact ⟨0, by simp [h], by omega, fun h' => absurd h' h, fun h' => absurd h' (by omega)⟩

theorem countMid {z : ℕ → ℕ} {v ℓ N q e : ℕ} {t : ℕ → ℕ} (hz : ∀ j, z (j+1) = z j + v)
    (hℓ : 0 < ℓ) (hℓv : ℓ ≤ v) (ht : ∀ i, i < 10 → t i ≤ t (i+1)) (ht0 : t 0 = q) (htMid : t 10 = e)
    (zin : ∀ j, j ≤ N → q ≤ z j ∧ z j + ℓ ≤ e)
    (nS : ∀ i, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 8) → ∀ j, j ≤ N → t i ≤ z j → z j + ℓ ≤ t (i+1) → False)
    (nP : ∀ i, (i = 0 ∨ i = 4 ∨ i = 6 ∨ i = 9) → ∀ j, j + 1 ≤ N → t i ≤ z j →
      z (j+1) + ℓ ≤ t (i+1) → False) :
    ∃ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase : ℕ,
      N + 2 ≤ I0 + (inside z ℓ N (t 2) (t 3)).card + I4 + I6 + (inside z ℓ N (t 7) (t 8)).card + IBase +
        (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + nBase) ∧
      I0 ≤ n0 ∧ I4 ≤ n4 ∧ I6 ≤ n6 ∧ IBase ≤ nBase ∧ I0 ≤ 1 ∧ I4 ≤ 1 ∧ I6 ≤ 1 ∧ IBase ≤ 1 ∧
      (n0 = 1 ↔ t 0 < t 1) ∧ (n1 = 1 ↔ t 1 < t 2) ∧ (n2 = 1 ↔ t 2 < t 3) ∧
      (n3 = 1 ↔ t 3 < t 4) ∧ (n4 = 1 ↔ t 4 < t 5) ∧ (n5 = 1 ↔ t 5 < t 6) ∧
      (n6 = 1 ↔ t 6 < t 7) ∧ (n7 = 1 ↔ t 7 < t 8) ∧ (n8 = 1 ↔ t 8 < t 9) ∧ (nBase = 1 ↔ t 9 < t 10) ∧
      n0 ≤ 1 ∧ n1 ≤ 1 ∧ n2 ≤ 1 ∧ n3 ≤ 1 ∧ n4 ≤ 1 ∧ n5 ≤ 1 ∧ n6 ≤ 1 ∧ n7 ≤ 1 ∧ n8 ≤ 1 ∧ nBase ≤ 1 ∧
      (1 ≤ I0 → z 0 + ℓ ≤ t 1) ∧ (1 ≤ IBase → t 9 ≤ z N) := by
  classical
  have h0 : t 0 ≤ z 0 := by rw [ht0]; exact (zin 0 (Nat.zero_le _)).1
  have hK : z N + ℓ ≤ t 10 := by rw [htMid]; exact (zin N le_rfl).2
  have TC := tile_count_tiles hz hℓ hℓv ht h0 hK
  rw [card_filter] at TC
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] at TC
  simp only [show (1:ℕ)+1 = 2 from rfl, show (2:ℕ)+1 = 3 from rfl, show (3:ℕ)+1 = 4 from rfl,
    show (4:ℕ)+1 = 5 from rfl, show (5:ℕ)+1 = 6 from rfl, show (6:ℕ)+1 = 7 from rfl,
    show (7:ℕ)+1 = 8 from rfl, show (8:ℕ)+1 = 9 from rfl, show (9:ℕ)+1 = 10 from rfl] at TC
  have empty0 : ∀ i, t (i+1) ≤ t i → (inside z ℓ N (t i) (t (i+1))).card = 0 :=
    fun i h => inside_empty hℓ h
  have S0 : ∀ i, (i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 8) → (inside z ℓ N (t i) (t (i+1))).card = 0 :=
    fun i hi => inside_card_zero (fun j hj h1 h2 => nS i hi j hj h1 h2)
  have P1 : ∀ i, (i = 0 ∨ i = 4 ∨ i = 6 ∨ i = 9) → (inside z ℓ N (t i) (t (i+1))).card ≤ 1 :=
    fun i hi => inside_card_le_one hz (fun j hj h1 h2 => nP i hi j hj h1 h2)
  have s1 : (inside z ℓ N (t 1) (t 2)).card = 0 := S0 1 (by omega)
  have s3 : (inside z ℓ N (t 3) (t 4)).card = 0 := S0 3 (by omega)
  have s5 : (inside z ℓ N (t 5) (t 6)).card = 0 := S0 5 (by omega)
  have s8 : (inside z ℓ N (t 8) (t 9)).card = 0 := S0 8 (by omega)
  have p0 : (inside z ℓ N (t 0) (t 1)).card ≤ 1 := P1 0 (by omega)
  have p4 : (inside z ℓ N (t 4) (t 5)).card ≤ 1 := P1 4 (by omega)
  have p6 : (inside z ℓ N (t 6) (t 7)).card ≤ 1 := P1 6 (by omega)
  have pBase : (inside z ℓ N (t 9) (t 10)).card ≤ 1 := P1 9 (by omega)
  have lt0 : ∀ i, (inside z ℓ N (t i) (t (i+1))).card ≤ 1 →
      (inside z ℓ N (t i) (t (i+1))).card ≤ (if t i < t (i+1) then 1 else 0) := by
    intro i h
    split_ifs with hh
    · exact h
    · rw [empty0 i (by omega)]
  have q0 : (inside z ℓ N (t 0) (t 1)).card ≤ (if t 0 < t 1 then 1 else 0) := lt0 0 p0
  have q4 : (inside z ℓ N (t 4) (t 5)).card ≤ (if t 4 < t 5 then 1 else 0) := lt0 4 p4
  have q6 : (inside z ℓ N (t 6) (t 7)).card ≤ (if t 6 < t 7 then 1 else 0) := lt0 6 p6
  have qBase : (inside z ℓ N (t 9) (t 10)).card ≤ (if t 9 < t 10 then 1 else 0) := lt0 9 pBase
  obtain ⟨n0, e0, b0, f0, g0⟩ := ind_facts (t 0) (t 1)
  obtain ⟨n1, e1, b1, f1, g1⟩ := ind_facts (t 1) (t 2)
  obtain ⟨n2, e2, b2, f2, g2⟩ := ind_facts (t 2) (t 3)
  obtain ⟨n3, e3, b3, f3, g3⟩ := ind_facts (t 3) (t 4)
  obtain ⟨n4, e4, b4, f4, g4⟩ := ind_facts (t 4) (t 5)
  obtain ⟨n5, e5, b5, f5, g5⟩ := ind_facts (t 5) (t 6)
  obtain ⟨n6, e6, b6, f6, g6⟩ := ind_facts (t 6) (t 7)
  obtain ⟨n7, e7, b7, f7, g7⟩ := ind_facts (t 7) (t 8)
  obtain ⟨n8, e8, b8, f8, g8⟩ := ind_facts (t 8) (t 9)
  obtain ⟨nBase, eBase, bBase, fBase, gBase⟩ := ind_facts (t 9) (t 10)
  rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← eBase] at TC
  rw [← e0] at q0; rw [← e4] at q4; rw [← e6] at q6; rw [← eBase] at qBase
  refine ⟨(inside z ℓ N (t 0) (t 1)).card, (inside z ℓ N (t 4) (t 5)).card,
    (inside z ℓ N (t 6) (t 7)).card, (inside z ℓ N (t 9) (t 10)).card,
    n0, n1, n2, n3, n4, n5, n6, n7, n8, nBase, ?_, q0, q4, q6, qBase, p0, p4, p6, pBase,
    ⟨g0, f0⟩, ⟨g1, f1⟩, ⟨g2, f2⟩, ⟨g3, f3⟩, ⟨g4, f4⟩, ⟨g5, f5⟩, ⟨g6, f6⟩, ⟨g7, f7⟩, ⟨g8, f8⟩,
    ⟨gBase, fBase⟩, b0, b1, b2, b3, b4, b5, b6, b7, b8, bBase, ?_, ?_⟩
  · omega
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

def PrepNums (τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re : ℕ) : Prop :=
  τ ≤ I0 + wL + I4 + I6 + wR + IBase + (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + nBase) ∧
  I0 ≤ n0 ∧ I4 ≤ n4 ∧ I6 ≤ n6 ∧ IBase ≤ nBase ∧
  n0 ≤ 1 ∧ n1 ≤ 1 ∧ n2 ≤ 1 ∧ n3 ≤ 1 ∧ n4 ≤ 1 ∧ n5 ≤ 1 ∧ n6 ≤ 1 ∧ n7 ≤ 1 ∧ n8 ≤ 1 ∧ nBase ≤ 1 ∧
  aL ≤ 1 ∧ aR ≤ 1 ∧ n0 ≤ aL ∧ n1 ≤ aL ∧ n8 ≤ aR ∧ nBase ≤ aR ∧
  wL ≤ 5 * n2 ∧ wR ≤ 5 * n7 ∧
  I0 ≤ le ∧ IBase ≤ re ∧ le + re ≤ 1 ∧
  wL + 2 * aL ≤ 5 ∧ wR + 2 * aR ≤ 5

theorem close_flank_A {τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re : ℕ}
    (hτ : 12 ≤ τ) (H : PrepNums τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re)
    (fl : 1 ≤ n0 + nBase) (sh : n6 = 0 ∨ n4 = 0)
    (cL : wL + 3 * aL ≤ 5 ∧ wL ≤ 4 + le) (cR : wR + 3 * aR ≤ 5 ∧ wR ≤ 4 + re)
    (pp : (n2 = 1 ∧ n7 = 1) ∨ (n3 = 1 ∧ n5 = 1 ∧ (n4 = 1 ∨ n6 = 1)) →
      (wL + 3 * aL ≤ 3 ∧ wL ≤ 2 + le) ∧ (wR + 3 * aR ≤ 3 ∧ wR ≤ 2 + re)) : False := by
  obtain ⟨cnt, b1, b2, b3, b4, c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, f1, f2, g0, g1, g8, gBase,
    vl, vr, e0, eBase, two, -, -⟩ := H
  by_cases hc : (n2 = 1 ∧ n7 = 1) ∨ (n3 = 1 ∧ n5 = 1 ∧ (n4 = 1 ∨ n6 = 1))
  · obtain ⟨⟨p1, p2⟩, p3, p4⟩ := pp hc
    omega
  · omega

theorem close_flank_B {τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re : ℕ}
    (hτ : 12 ≤ τ) (H : PrepNums τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re)
    (fl : 1 ≤ n0 + nBase) (sh : n4 = 0 ∧ n6 = 0)
    (cL : wL + 3 * aL ≤ 5 ∧ wL ≤ 4 + le) (cR : wR + 3 * aR ≤ 5 ∧ wR ≤ 4 + re)
    (pp : (n2 = 1 ∧ n7 = 1) ∨ (n3 = 1 ∧ n5 = 1 ∧ (n4 = 1 ∨ n6 = 1)) →
      wL + 3 * aL ≤ 3 ∧ wL ≤ 2 + le) : False := by
  obtain ⟨cnt, b1, b2, b3, b4, c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, f1, f2, g0, g1, g8, gBase,
    vl, vr, e0, eBase, two, -, -⟩ := H
  by_cases hc : (n2 = 1 ∧ n7 = 1) ∨ (n3 = 1 ∧ n5 = 1 ∧ (n4 = 1 ∨ n6 = 1))
  · obtain ⟨p1, p2⟩ := pp hc
    omega
  · omega

theorem close_flank_C {τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re : ℕ}
    (hτ : 12 ≤ τ) (H : PrepNums τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re)
    (fl : 1 ≤ n0 + nBase) (sh : n3 = 0 ∧ n4 = 0 ∧ n6 = 0)
    (cL : wL + 3 * aL ≤ 5 ∧ wL ≤ 4 + le) (cR : wR + 3 * aR ≤ 5 ∧ wR ≤ 4 + re)
    (pj : n2 = 1 → n7 = 1 →
      ¬ (((aL = 1 ∧ 2 ≤ wL) ∨ (aL = 0 ∧ (5 ≤ wL ∨ (4 ≤ wL ∧ le = 0)))) ∧
        ((aR = 1 ∧ 2 ≤ wR) ∨ (aR = 0 ∧ (5 ≤ wR ∨ (4 ≤ wR ∧ re = 0)))))) : False := by
  obtain ⟨cnt, b1, b2, b3, b4, c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, f1, f2, g0, g1, g8, gBase,
    vl, vr, e0, eBase, two, -, -⟩ := H
  by_cases h2 : n2 = 1
  · by_cases h7 : n7 = 1
    · have pj' := pj h2 h7
      rcases (by omega : aL = 0 ∨ aL = 1) with hL | hL <;>
        rcases (by omega : aR = 0 ∨ aR = 1) with hR | hR <;>
        rcases (by omega : le = 0 ∨ le = 1) with hl | hl <;>
        rcases (by omega : re = 0 ∨ re = 1) with hr | hr <;>
        · by_contra hh
          apply pj'
          omega
    · omega
  · omega

theorem close_noflank {τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re base : ℕ}
    (hτ : 12 ≤ τ) (H : PrepNums τ I0 I4 I6 IBase n0 n1 n2 n3 n4 n5 n6 n7 n8 nBase wL wR aL aR le re)
    (fl : n0 = 0 ∧ nBase = 0)
    (sh : (base = 2 ∧ (n6 = 0 ∨ n4 = 0)) ∨ (base = 4 ∧ n4 = 0 ∧ n6 = 0) ∨
      (base = 5 ∧ n3 = 0 ∧ n4 = 0 ∧ n6 = 0))
    (a3 : wL + 2 * aL ≤ 5 ∧ wR + 2 * aR ≤ 5)
    (pn : n2 = 1 → n7 = 1 → wL + wR + 2 * aL + 2 * aR ≤ base + 4 ∧
      (aL = 0 → aR = 0 → wL + wR ≤ base + 3)) : False := by
  obtain ⟨cnt, b1, b2, b3, b4, c0, c1, c2, c3, c4, c5, c6, c7, c8, cBase, f1, f2, g0, g1, g8, gBase,
    vl, vr, e0, eBase, two, -, -⟩ := H
  by_cases h2 : n2 = 1
  · by_cases h7 : n7 = 1
    · obtain ⟨p1, p2⟩ := pn h2 h7
      rcases (by omega : aL = 0 ∨ aL = 1) with hL | hL <;>
        rcases (by omega : aR = 0 ∨ aR = 1) with hR | hR <;> omega
    · omega
  · omega

end BurnsideOdd.Sp12E
