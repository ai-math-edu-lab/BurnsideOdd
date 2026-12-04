import BurnsideOdd.Tower

namespace BurnsideOdd

namespace Tower

variable {m n τ δ : ℕ}

theorem exists_argmin (g : ℕ → ℕ) : ∃ r, ∀ i, g r ≤ g i := by
  classical
  have h : ∃ v, ∃ i, g i = v := ⟨g 0, 0, rfl⟩
  obtain ⟨r, hr⟩ := Nat.find_spec h
  refine ⟨r, fun i => ?_⟩
  rw [hr]
  exact Nat.find_min' h ⟨i, rfl⟩

theorem lemma_8_1 (T : Tower m n τ δ ⊤) {A B : Wd m} (hA : ∀ i, A ∈ T.Can i)
    (hB : ∀ i, B ∈ T.Can i) :
    ∃ r₀, ∀ i, r₀ ≤ i → T.can i (A ++ B) = T.can r₀ (A ++ B) := by
  obtain ⟨A', D₁, D₂, D₃, B', X, hAe, hBe, hred, hcan, hstep⟩ : ∃ A' D₁ D₂ D₃ B' X : ℕ → Wd m,
      (∀ i, A = A' i ++ D₁ i ++ X i) ∧ (∀ i, B = FreeGroup.invRev (X i) ++ D₂ i ++ B' i) ∧
      (∀ i, FreeGroup.reduce (A ++ B) = (A' i ++ D₁ i) ++ (D₂ i ++ B' i)) ∧
      (∀ i, T.can i (A ++ B) = A' i ++ D₃ i ++ B' i) ∧
      (∀ i, A' (i + 1) <+: A' i ∧ B' (i + 1) <:+ B' i ∧
        (D₁ (i + 1) = D₁ i → D₂ (i + 1) = D₂ i → D₃ (i + 1) = D₃ i)) :=
    ⟨fun i => (T.dec i A B).A', fun i => (T.dec i A B).D₁, fun i => (T.dec i A B).D₂,
      fun i => (T.dec i A B).D₃, fun i => (T.dec i A B).B', fun i => (T.dec i A B).X,
      fun i => (T.ih10 i le_top A B (hA i) (hB i)).2.1,
      fun i => (T.ih10 i le_top A B (hA i) (hB i)).2.2.1,
      fun i => (T.ih10 i le_top A B (hA i) (hB i)).2.2.2.1,
      fun i => (T.ih10 i le_top A B (hA i) (hB i)).2.2.2.2,
      fun i => T.ih10_succ i le_top A B (hA (i + 1)) (hB (i + 1))⟩
  have hXl : ∀ i, 2 * (X i).length + (FreeGroup.reduce (A ++ B)).length =
      A.length + B.length := by
    intro i
    have h1 := congrArg List.length (hAe i)
    have h2 := congrArg List.length (hBe i)
    have h3 := congrArg List.length (hred i)
    simp only [List.length_append, FreeGroup.invRev_length] at h1 h2 h3
    omega
  have hX : ∀ i, X i = X 0 := by
    intro i
    have hl : (X i).length = (X 0).length := by
      have h1 := hXl i
      have h2 := hXl 0
      omega
    have h := (hAe i).symm.trans (hAe 0)
    exact (List.append_inj' h hl).2
  obtain ⟨r₀, hr₀⟩ := exists_argmin (fun i => (A' i).length + (B' i).length)
  have hall : ∀ k, A' (r₀ + k) = A' r₀ ∧ B' (r₀ + k) = B' r₀ ∧ D₁ (r₀ + k) = D₁ r₀ ∧
      D₂ (r₀ + k) = D₂ r₀ ∧ D₃ (r₀ + k) = D₃ r₀ := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨iA, iB, i1, i2, i3⟩ := ih
      obtain ⟨pA, pB, hD⟩ := hstep (r₀ + k)
      have hmin : (A' r₀).length + (B' r₀).length ≤
          (A' (r₀ + k + 1)).length + (B' (r₀ + k + 1)).length := hr₀ (r₀ + k + 1)
      rw [iA] at pA
      rw [iB] at pB
      have lA := pA.length_le
      have lB := pB.length_le
      have eA : A' (r₀ + k + 1) = A' r₀ := pA.eq_of_length (by omega)
      have eB : B' (r₀ + k + 1) = B' r₀ := pB.eq_of_length (by omega)
      have eX : X (r₀ + k + 1) = X r₀ := (hX _).trans (hX r₀).symm
      have h1 := (hAe (r₀ + k + 1)).symm.trans (hAe r₀)
      rw [eA, eX] at h1
      have eD1 : D₁ (r₀ + k + 1) = D₁ r₀ :=
        List.append_cancel_left (List.append_cancel_right h1)
      have h2 := (hBe (r₀ + k + 1)).symm.trans (hBe r₀)
      rw [eB, eX] at h2
      have eD2 : D₂ (r₀ + k + 1) = D₂ r₀ :=
        List.append_cancel_left (List.append_cancel_right h2)
      have eD3 : D₃ (r₀ + k + 1) = D₃ r₀ :=
        (hD (eD1.trans i1.symm) (eD2.trans i2.symm)).trans i3
      exact ⟨eA, eB, eD1, eD2, eD3⟩
  refine ⟨r₀, fun i hi => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = r₀ + k := ⟨i - r₀, by omega⟩
  obtain ⟨eA, eB, -, -, eD3⟩ := hall k
  rw [hcan (r₀ + k), hcan r₀, eA, eB, eD3]

def Stable (T : Tower m n τ δ ⊤) (A : Wd m) (r : ℕ) : Prop :=
  ∀ i, r ≤ i → T.can i A = T.can r A

theorem stable_mem (T : Tower m n τ δ ⊤) {A : Wd m} {r : ℕ} (h : T.Stable A r) :
    ∀ i, T.can r A ∈ T.Can i := by
  intro i
  rcases Nat.le_total r i with h1 | h1
  · rw [← h i h1]
    exact T.can_mem i le_top A
  · exact T.can_mono_mem h1 le_top (T.can_mem r le_top A)

theorem stable_of_can_mem (T : Tower m n τ δ ⊤) {A : Wd m} {r : ℕ}
    (h : ∀ i, T.can r A ∈ T.Can i) : T.Stable A r := by
  have key : ∀ k, T.can (r + k) A = T.can r A := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have e : T.can (r + k + 1) A = T.can (r + k + 1) (T.can (r + k) A) :=
        T.can_succ (r + k) le_top A
      rw [ih, T.ih6 (r + k + 1) le_top _ (h (r + k + 1))] at e
      exact e
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = r + k := ⟨i - r, by omega⟩
  exact key k

theorem cubeFree_of_length_lt {α : Type*} {w : List α} (h : w.length < 3) : CubeFree w := by
  intro u hu hin
  have h1 := hin.length_le
  have h2 : 0 < u.length := List.length_pos_iff.mpr hu
  simp only [List.length_append] at h1
  omega

theorem prop_8_2 (T : Tower m n τ δ ⊤) (hn : 10 * τ + 10 ≤ n) :
    ∀ A : Wd m, ∃ r, T.Stable A r := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    refine ⟨0, T.stable_of_can_mem (fun i => ?_)⟩
    rw [T.can_zero, FreeGroup.IsReduced.nil.reduce_eq]
    exact T.mem_can_of_cubeFree hn FreeGroup.IsReduced.nil
      (cubeFree_of_length_lt (by simp)) i le_top
  | append_singleton A x ih =>
    obtain ⟨s, hs⟩ := ih
    have hA1 := T.stable_mem hs
    have hx : ∀ i, [x] ∈ T.Can i := fun i =>
      T.mem_can_of_cubeFree hn FreeGroup.IsReduced.singleton (cubeFree_of_length_lt (by simp))
        i le_top
    obtain ⟨r₀, hr₀⟩ := T.lemma_8_1 hA1 hx
    have key : ∀ i, s ≤ i → T.can i (A ++ [x]) = T.can i (T.can s A ++ [x]) := by
      intro i hi
      rw [← T.can_append_left (rk_top i) A [x], hs i hi]
    refine ⟨max r₀ s, ?_⟩
    intro i hi
    rw [key i (by omega), key (max r₀ s) (Nat.le_max_right _ _), hr₀ i (by omega),
      hr₀ (max r₀ s) (Nat.le_max_left _ _)]

theorem mk_flatten_replicate (k : ℕ) (a : Wd m) :
    FreeGroup.mk (List.replicate k a).flatten = FreeGroup.mk a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, ih, pow_succ']

end Tower

end BurnsideOdd
