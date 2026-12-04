import BurnsideOdd.Corresponding

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem exists_maxOcc (C : RankCtx α) {y : List α} (hy : C.IsFrac y) (P S : List α) :
    ∃ P₀ x w S₀, P = P₀ ++ x ∧ S = w ++ S₀ ∧ C.MaxOcc P₀ (x ++ y ++ w) S₀ := by
  suffices H : ∀ k (P y S : List α), P.length + S.length = k → C.IsFrac y →
      ∃ P₀ x w S₀, P = P₀ ++ x ∧ S = w ++ S₀ ∧ C.MaxOcc P₀ (x ++ y ++ w) S₀ from
    H _ P y S rfl hy
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro P y S hk hy
    by_cases hmax : ∀ x w L₀ R₀, P = L₀ ++ x → S = w ++ R₀ → C.IsFrac (x ++ y ++ w) →
        x = [] ∧ w = []
    · refine ⟨P, [], [], S, by simp, by simp, ?_⟩
      have e : ([] : List α) ++ y ++ [] = y := by simp
      rw [e]
      exact ⟨hy, hmax⟩
    · have hex : ∃ x w L₀ R₀, P = L₀ ++ x ∧ S = w ++ R₀ ∧ C.IsFrac (x ++ y ++ w) ∧
          ¬ (x = [] ∧ w = []) := by
        by_contra hne
        apply hmax
        intro x w L₀ R₀ h1 h2 h3
        by_contra h4
        exact hne ⟨x, w, L₀, R₀, h1, h2, h3, h4⟩
      obtain ⟨x, w, L₀, R₀, h1, h2, h3, h4⟩ := hex
      have hlt : L₀.length + R₀.length < k := by
        have e1 := congrArg List.length h1
        have e2 := congrArg List.length h2
        rw [List.length_append] at e1 e2
        have h5 : 0 < x.length + w.length := by
          rcases Nat.eq_zero_or_pos (x.length + w.length) with h0 | h0
          · exfalso
            have hx0 : x.length = 0 := by omega
            have hw0 : w.length = 0 := by omega
            exact h4 ⟨List.eq_nil_of_length_eq_zero hx0, List.eq_nil_of_length_eq_zero hw0⟩
          · exact h0
        omega
      obtain ⟨P₀, x', w', S₀, e1, e2, hM⟩ := ih _ hlt L₀ (x ++ y ++ w) R₀ rfl h3
      refine ⟨P₀, x' ++ x, w ++ w', S₀, ?_, ?_, ?_⟩
      · rw [h1, e1, List.append_assoc]
      · rw [h2, e2, List.append_assoc]
      · have e : x' ++ x ++ y ++ (w ++ w') = x' ++ (x ++ y ++ w) ++ w' := by
          simp [List.append_assoc]
        rw [e]
        exact hM

theorem Axioms.maxOcc_unique_aux (hC : C.Axioms)
    {P₁ x₁ w₁ S₁ P₂ x₂ w₂ S₂ y b bs : List α}
    (h₁ : C.MaxOcc P₁ (x₁ ++ y ++ w₁) S₁) (h₂ : C.MaxOcc P₂ (x₂ ++ y ++ w₂) S₂)
    (hPb : P₁ = P₂ ++ bs) (hxb : x₂ = bs ++ x₁) (hS : w₁ ++ S₁ = w₂ ++ S₂)
    (hb : b ∈ C.Root) (hy : FracPower b y) (hlen : (C.τ + 1) * b.length ≤ y.length) :
    bs = [] := by
  rcases List.append_eq_append_iff.mp hS with ⟨cs, hw, hS₁⟩ | ⟨ds, hw, hS₂⟩
  ·
    have hfr : C.IsFrac (bs ++ (x₁ ++ y ++ w₁) ++ cs) := by
      have e : bs ++ (x₁ ++ y ++ w₁) ++ cs = x₂ ++ y ++ w₂ := by
        rw [hxb, hw]
        simp [List.append_assoc]
      rw [e]
      exact h₂.1
    exact (h₁.2 bs cs P₂ S₂ hPb hS₁ hfr).1
  · by_contra hbs
    by_cases hds : ds = []
    · have hfr : C.IsFrac (bs ++ (x₁ ++ y ++ w₁) ++ []) := by
        have e : bs ++ (x₁ ++ y ++ w₁) ++ [] = x₂ ++ y ++ w₂ := by
          rw [hxb, hw, hds]
          simp [List.append_assoc]
        rw [e]
        exact h₂.1
      have hS₁' : S₁ = [] ++ S₂ := by simp [hS₂, hds]
      exact hbs (h₁.2 bs [] P₂ S₂ hPb hS₁' hfr).1
    ·
      have e : x₁ ++ y ++ w₂ ++ ds = x₁ ++ y ++ w₁ := by
        rw [hw]
        simp [List.append_assoc]
      have h₁' : C.MaxOcc (P₂ ++ bs) ((x₁ ++ y ++ w₂) ++ ds) S₁ := by
        rw [e, ← hPb]
        exact h₁
      obtain ⟨a₁, ha₁, hf₁⟩ := h₁.1
      obtain ⟨a₂, ha₂, hf₂⟩ := h₂.1
      have hza : FracPower a₁ ((x₁ ++ y ++ w₂) ++ ds) := by
        rw [e]
        exact hf₁
      have hub : FracPower a₂ (bs ++ (x₁ ++ y ++ w₂)) := by
        have e2 : bs ++ (x₁ ++ y ++ w₂) = x₂ ++ y ++ w₂ := by
          rw [hxb]
          simp [List.append_assoc]
        rw [e2]
        exact hf₂
      have h3 := (hC.overlap_lt_left h₁' hbs ha₁ hza ha₂ hub).2
      have hya₁ : FracPower a₁ y := by
        obtain ⟨n₁, hn₁⟩ := hf₁
        have i1 : y <:+: x₁ ++ y ++ w₁ := ⟨x₁, w₁, rfl⟩
        exact ⟨n₁, i1.trans hn₁⟩
      have hla : a₁.length = b.length := hC.root_length_eq hb ha₁ hy hya₁ hlen
      have h4 : (C.τ + 1) * min a₁.length a₂.length ≤ (C.τ + 1) * a₁.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
      rw [hla] at h3 h4
      have hcl : (x₁ ++ y ++ w₂).length = x₁.length + y.length + w₂.length := by
        simp only [List.length_append]
      omega

theorem Axioms.maxOcc_unique (hC : C.Axioms) {P₁ x₁ w₁ S₁ P₂ x₂ w₂ S₂ y b : List α}
    (h₁ : C.MaxOcc P₁ (x₁ ++ y ++ w₁) S₁) (h₂ : C.MaxOcc P₂ (x₂ ++ y ++ w₂) S₂)
    (hP : P₁ ++ x₁ = P₂ ++ x₂) (hS : w₁ ++ S₁ = w₂ ++ S₂)
    (hb : b ∈ C.Root) (hy : FracPower b y) (hlen : (C.τ + 1) * b.length ≤ y.length) :
    x₁ = x₂ ∧ w₁ = w₂ := by
  have hx : x₁ = x₂ := by
    rcases List.append_eq_append_iff.mp hP with ⟨as, hP₂, hx₁⟩ | ⟨bs, hP₁, hx₂⟩
    · have h0 := hC.maxOcc_unique_aux h₂ h₁ hP₂ hx₁ hS.symm hb hy hlen
      simp [hx₁, h0]
    · have h0 := hC.maxOcc_unique_aux h₁ h₂ hP₁ hx₂ hS hb hy hlen
      simp [hx₂, h0]
  refine ⟨hx, ?_⟩
  rw [← hx] at h₂
  rcases List.append_eq_append_iff.mp hS with ⟨cs, hw, hS₁⟩ | ⟨ds, hw, hS₂⟩
  · have hfr : C.IsFrac ([] ++ (x₁ ++ y ++ w₁) ++ cs) := by
      have e : [] ++ (x₁ ++ y ++ w₁) ++ cs = x₁ ++ y ++ w₂ := by
        rw [hw]
        simp [List.append_assoc]
      rw [e]
      exact h₂.1
    have hP₁ : P₁ = P₁ ++ [] := by simp
    have h0 := (h₁.2 [] cs P₁ S₂ hP₁ hS₁ hfr).2
    simp [hw, h0]
  · have hfr : C.IsFrac ([] ++ (x₁ ++ y ++ w₂) ++ ds) := by
      have e : [] ++ (x₁ ++ y ++ w₂) ++ ds = x₁ ++ y ++ w₁ := by
        rw [hw]
        simp [List.append_assoc]
      rw [e]
      exact h₁.1
    have hP₂ : P₂ = P₂ ++ [] := by simp
    have h0 := (h₂.2 [] ds P₂ S₁ hP₂ hS₂ hfr).2
    simp [hw, h0]

end RankCtx

end BurnsideOdd
