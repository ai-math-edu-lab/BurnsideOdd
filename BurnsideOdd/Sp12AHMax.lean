import BurnsideOdd.Sp12VMatched

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AH

open RankCtx Sp12R Sp12V

variable {m : ℕ}

theorem glue {C : RankCtx (Fin m × Bool)} (hC : C.Axioms) {c X K Y : Wd m} (hc : c ∈ C.Root)
    (hK : FracPower c K) (hKl : (C.τ + 1) * c.length ≤ K.length)
    (h₁ : C.IsFrac (X ++ K)) (h₂ : C.IsFrac (K ++ Y)) : C.IsFrac (X ++ K ++ Y) := by
  obtain ⟨c₁, hc₁, f₁⟩ := h₁
  obtain ⟨c₂, hc₂, f₂⟩ := h₂
  have l₁ : c₁.length = c.length :=
    hC.root_length_eq hc hc₁ hK (S47.frac_sub f₁ (List.suffix_append X K).isInfix) hKl
  have l₂ : c₂.length = c.length :=
    hC.root_length_eq hc hc₂ hK (S47.frac_sub f₂ (List.prefix_append K Y).isInfix) hKl
  have hp := (hC.root_primitive c hc).length_pos
  have hKp : c.length ≤ K.length := by nlinarith
  obtain ⟨r₁, e₁⟩ := f₁.letters
  obtain ⟨r₂, e₂⟩ := f₂.letters
  obtain ⟨N, hN⟩ : ∃ N, N = c₂.length * X.length := ⟨_, rfl⟩
  have hNX : X.length ≤ N := by rw [hN, l₂]; exact Nat.le_mul_of_pos_left _ hp
  let F : ℕ → Option (Fin m × Bool) := fun t => pw c₁ (r₁ + t)
  let G : ℕ → Option (Fin m × Bool) := fun t => pw c₂ (r₂ + t + N - X.length)
  have hF : ∀ t, F (t + c.length) = F t := by
    intro t
    show pw c₁ (r₁ + (t + c.length)) = pw c₁ (r₁ + t)
    rw [← l₁, ← Nat.add_assoc, pw_add_length]
  have hG : ∀ t, G (t + c.length) = G t := by
    intro t
    show pw c₂ (r₂ + (t + c.length) + N - X.length) = pw c₂ (r₂ + t + N - X.length)
    rw [show r₂ + (t + c.length) + N - X.length = (r₂ + t + N - X.length) + c₂.length by
      rw [l₂]; omega, pw_add_length]
  have hGv : ∀ t, X.length ≤ t → G t = pw c₂ (r₂ + (t - X.length)) := by
    intro t ht
    show pw c₂ (r₂ + t + N - X.length) = _
    rw [show r₂ + t + N - X.length = r₂ + (t - X.length) + c₂.length * X.length by
      rw [← hN]; omega, pw_add_mul]
  have agree : ∀ t, F t = G t := by
    apply agree_all hF hG hp X.length
    intro t ht
    have a1 : F (X.length + t) = K[t]? := by
      show pw c₁ (r₁ + (X.length + t)) = K[t]?
      rw [← e₁ _ (by simp; omega), get_right]
    have a2 : G (X.length + t) = K[t]? := by
      rw [hGv _ (by omega), show X.length + t - X.length = t by omega, ← e₂ _ (by simp; omega),
        List.getElem?_append_left (by omega)]
    rw [a1, a2]
  refine isFrac_of_letters hC hc₁ r₁ (fun i hi => ?_)
  simp only [List.length_append] at hi
  rcases Nat.lt_or_ge i (X.length + K.length) with h | h
  · rw [List.getElem?_append_left (by simp; omega), e₁ _ (by simp; omega)]
  · obtain ⟨j, rfl⟩ : ∃ j, i = (X ++ K).length + j := ⟨i - (X ++ K).length, by simp; omega⟩
    rw [get_right]
    have e3 := e₂ (K.length + j) (by simp at hi ⊢; omega)
    rw [get_right] at e3
    rw [e3]
    have := agree ((X ++ K).length + j)
    simp only [F] at this
    rw [this, hGv _ (by simp; omega)]
    congr 1
    simp only [List.length_append]
    omega

theorem split3 {α : Type*} {P w S A K B : List α} (h : P ++ w ++ S = A ++ K ++ B)
    (h1 : P.length ≤ A.length) (h2 : A.length + K.length ≤ P.length + w.length) :
    ∃ A₁ B₁, A = P ++ A₁ ∧ w = A₁ ++ K ++ B₁ ∧ B = B₁ ++ S := by
  have tail : ∀ {a' : List α}, w ++ S = a' ++ K ++ B → a'.length + K.length ≤ w.length →
      ∃ B₁, w = a' ++ K ++ B₁ ∧ B = B₁ ++ S := by
    intro a' e hl
    rcases List.append_eq_append_iff.mp e with ⟨x, hx, hS⟩ | ⟨y, hy, hB⟩
    · have hx0 : x = [] := by
        have := congrArg List.length hx
        simp only [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hx0
      exact ⟨[], by simpa using hx.symm, by simpa using hS.symm⟩
    · exact ⟨y, hy, hB⟩
  have h' : P ++ (w ++ S) = A ++ (K ++ B) := by simpa [List.append_assoc] using h
  rcases List.append_eq_append_iff.mp h' with ⟨a', hA, hw⟩ | ⟨c', hP, hK⟩
  · have hl : a'.length + K.length ≤ w.length := by
      have := congrArg List.length hA
      simp only [List.length_append] at this
      omega
    obtain ⟨B₁, e1, e2⟩ := tail (a' := a') (by rw [hw, List.append_assoc]) hl
    exact ⟨a', B₁, hA, e1, e2⟩
  · have hc0 : c' = [] := by
      have := congrArg List.length hP
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hc0
    simp only [List.append_nil] at hP
    subst hP
    obtain ⟨B₁, e1, e2⟩ := tail (a' := []) (by simpa using hK.symm) (by simp; omega)
    exact ⟨[], B₁, by simp, e1, e2⟩

section Occ

variable {C : RankCtx (Fin m × Bool)} (hC : C.Axioms) {c K : Wd m} (hc : c ∈ C.Root)
  (hK : FracPower c K) (hKl : (C.τ + 1) * c.length ≤ K.length)

include hC hc hK hKl in
theorem start_le {A P w S P' w' S' A₁ A₁' B₁ B₁' : Wd m}
    (hM : C.MaxOcc P w S) (hM' : C.MaxOcc P' w' S')
    (hA : A = P ++ A₁) (hw : w = A₁ ++ K ++ B₁)
    (hA' : A = P' ++ A₁') (hw' : w' = A₁' ++ K ++ B₁') :
    P.length ≤ P'.length := by
  by_contra hlt
  push_neg at hlt
  rcases List.append_eq_append_iff.mp (hA.symm.trans hA') with ⟨x, hx, hA₁⟩ | ⟨x, hx, hA₁⟩
  · have := congrArg List.length hx
    simp only [List.length_append] at this
    omega
  ·
    have hx0 : x ≠ [] := by
      rintro rfl
      simp at hx
      rw [hx] at hlt
      omega
    have f1 : C.IsFrac (A₁' ++ K) := by
      rw [hw'] at hM'
      exact isFrac_infix hM'.1 ⟨[], B₁', by simp [List.append_assoc]⟩
    have f2 : C.IsFrac (K ++ B₁) := by
      rw [hw] at hM
      exact isFrac_infix hM.1 ⟨A₁, [], by simp [List.append_assoc]⟩
    have g := glue hC hc hK hKl f1 f2
    rw [hA₁] at g
    have g' : C.IsFrac (x ++ w ++ []) := by
      rw [hw]; simpa [List.append_assoc] using g
    exact hx0 (hM.2 x [] P' S hx (by simp) g').1

include hC hc hK hKl in
theorem end_le {B P w S P' w' S' A₁ A₁' B₁ B₁' : Wd m}
    (hM : C.MaxOcc P w S) (hM' : C.MaxOcc P' w' S')
    (hw : w = A₁ ++ K ++ B₁) (hB : B = B₁ ++ S)
    (hw' : w' = A₁' ++ K ++ B₁') (hB' : B = B₁' ++ S') :
    B₁'.length ≤ B₁.length := by
  by_contra hlt
  push_neg at hlt
  rcases List.append_eq_append_iff.mp (hB.symm.trans hB') with ⟨y, hy, hS⟩ | ⟨y, hy, hS⟩
  ·
    have hy0 : y ≠ [] := by
      rintro rfl
      simp at hy
      rw [hy] at hlt
      omega
    have f1 : C.IsFrac (A₁ ++ K) := by
      rw [hw] at hM
      exact isFrac_infix hM.1 ⟨[], B₁, by simp [List.append_assoc]⟩
    have f2 : C.IsFrac (K ++ B₁') := by
      rw [hw'] at hM'
      exact isFrac_infix hM'.1 ⟨A₁', [], by simp [List.append_assoc]⟩
    have g := glue hC hc hK hKl f1 f2
    rw [hy] at g
    have g' : C.IsFrac ([] ++ w ++ y) := by
      rw [hw]; simpa [List.append_assoc] using g
    exact hy0 (hM.2 [] y P S' (by simp) hS g').2
  · have := congrArg List.length hy
    simp only [List.length_append] at this
    omega

include hC hc hK hKl in
theorem four {A₀ A₁ B₀ B₁ : Wd m}
    {P₀₀ w₀₀ S₀₀ P₀₁ w₀₁ S₀₁ P₁₀ w₁₀ S₁₀ P₁₁ w₁₁ S₁₁ : Wd m}
    (M₀₀ : C.MaxOcc P₀₀ w₀₀ S₀₀) (M₀₁ : C.MaxOcc P₀₁ w₀₁ S₀₁)
    (M₁₀ : C.MaxOcc P₁₀ w₁₀ S₁₀) (M₁₁ : C.MaxOcc P₁₁ w₁₁ S₁₁)
    (W₀₀ : P₀₀ ++ w₀₀ ++ S₀₀ = A₀ ++ K ++ B₀) (W₀₁ : P₀₁ ++ w₀₁ ++ S₀₁ = A₀ ++ K ++ B₁)
    (W₁₀ : P₁₀ ++ w₁₀ ++ S₁₀ = A₁ ++ K ++ B₀) (W₁₁ : P₁₁ ++ w₁₁ ++ S₁₁ = A₁ ++ K ++ B₁)
    (a₀₀ : P₀₀.length ≤ A₀.length) (b₀₀ : A₀.length + K.length ≤ P₀₀.length + w₀₀.length)
    (a₀₁ : P₀₁.length ≤ A₀.length) (b₀₁ : A₀.length + K.length ≤ P₀₁.length + w₀₁.length)
    (a₁₀ : P₁₀.length ≤ A₁.length) (b₁₀ : A₁.length + K.length ≤ P₁₀.length + w₁₀.length)
    (a₁₁ : P₁₁.length ≤ A₁.length) (b₁₁ : A₁.length + K.length ≤ P₁₁.length + w₁₁.length) :
    (w₀₀ = w₁₀ ↔ w₀₁ = w₁₁) ∧ w₀₀.length + w₁₁.length = w₁₀.length + w₀₁.length := by
  obtain ⟨X₀₀, Y₀₀, hA₀₀, hw₀₀, hB₀₀⟩ := split3 W₀₀ a₀₀ b₀₀
  obtain ⟨X₀₁, Y₀₁, hA₀₁, hw₀₁, hB₀₁⟩ := split3 W₀₁ a₀₁ b₀₁
  obtain ⟨X₁₀, Y₁₀, hA₁₀, hw₁₀, hB₁₀⟩ := split3 W₁₀ a₁₀ b₁₀
  obtain ⟨X₁₁, Y₁₁, hA₁₁, hw₁₁, hB₁₁⟩ := split3 W₁₁ a₁₁ b₁₁
  have s0 : P₀₀.length = P₀₁.length :=
    le_antisymm (start_le hC hc hK hKl M₀₀ M₀₁ hA₀₀ hw₀₀ hA₀₁ hw₀₁)
      (start_le hC hc hK hKl M₀₁ M₀₀ hA₀₁ hw₀₁ hA₀₀ hw₀₀)
  have s1 : P₁₀.length = P₁₁.length :=
    le_antisymm (start_le hC hc hK hKl M₁₀ M₁₁ hA₁₀ hw₁₀ hA₁₁ hw₁₁)
      (start_le hC hc hK hKl M₁₁ M₁₀ hA₁₁ hw₁₁ hA₁₀ hw₁₀)
  have x0 : X₀₀ = X₀₁ := (List.append_inj (hA₀₀.symm.trans hA₀₁) s0).2
  have x1 : X₁₀ = X₁₁ := (List.append_inj (hA₁₀.symm.trans hA₁₁) s1).2
  have t0 : Y₀₀.length = Y₁₀.length :=
    le_antisymm (end_le hC hc hK hKl M₁₀ M₀₀ hw₁₀ hB₁₀ hw₀₀ hB₀₀)
      (end_le hC hc hK hKl M₀₀ M₁₀ hw₀₀ hB₀₀ hw₁₀ hB₁₀)
  have t1 : Y₀₁.length = Y₁₁.length :=
    le_antisymm (end_le hC hc hK hKl M₁₁ M₀₁ hw₁₁ hB₁₁ hw₀₁ hB₀₁)
      (end_le hC hc hK hKl M₀₁ M₁₁ hw₀₁ hB₀₁ hw₁₁ hB₁₁)
  have y0 : Y₀₀ = Y₁₀ := (List.append_inj (hB₀₀.symm.trans hB₁₀) t0).1
  have y1 : Y₀₁ = Y₁₁ := (List.append_inj (hB₀₁.symm.trans hB₁₁) t1).1
  subst x0 x1 y0 y1 hw₀₀ hw₀₁ hw₁₀ hw₁₁
  refine ⟨?_, by simp only [List.length_append]; omega⟩
  constructor
  · intro e
    have : X₀₀ = X₁₀ := List.append_cancel_right (List.append_cancel_right e)
    rw [this]
  · intro e
    have : X₀₀ = X₁₀ := List.append_cancel_right (List.append_cancel_right e)
    rw [this]

end Occ

end BurnsideOdd.Sp12AH
