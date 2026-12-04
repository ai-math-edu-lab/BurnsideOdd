import BurnsideOdd.TurnAt

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.left_determined (hC : C.Axioms) {a W Z W' Z' : List α} (ha : a ∈ C.Root)
    (h₁ : W ++ (List.replicate C.τ a).flatten ++ Z ∈ C.Can)
    (h₂ : W' ++ (List.replicate C.τ a).flatten ++ Z' ∈ C.Can)
    (hcls : C.cls W = C.cls W') : W = W' := by
  have h₃ := hC.ih_11 a ha W Z W' Z' C.τ (Nat.le_refl _) h₁ h₂
  have e : C.can (W ++ (List.replicate C.τ a).flatten ++ Z') =
      C.can (W' ++ (List.replicate C.τ a).flatten ++ Z') := by
    apply hC.can_eq_of_cls
    simp only [hC.cls_append, hcls]
  rw [hC.can_of_mem _ h₃, hC.can_of_mem _ h₂] at e
  exact List.append_cancel_right (List.append_cancel_right e)

theorem Axioms.right_determined (hC : C.Axioms) {a W Z W' Z' : List α} (ha : a ∈ C.Root)
    (h₁ : W ++ (List.replicate C.τ a).flatten ++ Z ∈ C.Can)
    (h₂ : W' ++ (List.replicate C.τ a).flatten ++ Z' ∈ C.Can)
    (hcls : C.cls Z = C.cls Z') : Z = Z' := by
  have h₃ := hC.ih_11 a ha W Z W' Z' C.τ (Nat.le_refl _) h₁ h₂
  have e : C.can (W ++ (List.replicate C.τ a).flatten ++ Z) =
      C.can (W ++ (List.replicate C.τ a).flatten ++ Z') := by
    apply hC.can_eq_of_cls
    simp only [hC.cls_append, hcls]
  rw [hC.can_of_mem _ h₁, hC.can_of_mem _ h₃] at e
  exact List.append_cancel_left e

theorem Axioms.turn_local_right (hC : C.Axioms) {a L v M W W' Z Z' : List α}
    (ha : a ∈ C.Root)
    (h₁ : C.can (L ++ v ++ (M ++ (List.replicate C.τ a).flatten ++ Z)) =
      W ++ (List.replicate C.τ a).flatten ++ Z)
    (h₂ : C.can (L ++ v ++ (M ++ (List.replicate C.τ a).flatten ++ Z')) =
      W' ++ (List.replicate C.τ a).flatten ++ Z') : W = W' := by
  have m₁ : W ++ (List.replicate C.τ a).flatten ++ Z ∈ C.Can := by
    rw [← h₁]
    exact hC.can_mem _
  have m₂ : W' ++ (List.replicate C.τ a).flatten ++ Z' ∈ C.Can := by
    rw [← h₂]
    exact hC.can_mem _
  have c₁ := congrArg C.cls h₁
  have c₂ := congrArg C.cls h₂
  rw [hC.can_cls] at c₁ c₂
  simp only [hC.cls_append, mul_assoc] at c₁ c₂
  have hW : C.cls W = C.cls L * (C.cls v * C.cls M) := by
    apply mul_right_cancel (b := C.cls (List.replicate C.τ a).flatten * C.cls Z)
    rw [← c₁]
    simp only [mul_assoc]
  have hW' : C.cls W' = C.cls L * (C.cls v * C.cls M) := by
    apply mul_right_cancel (b := C.cls (List.replicate C.τ a).flatten * C.cls Z')
    rw [← c₂]
    simp only [mul_assoc]
  exact hC.left_determined ha m₁ m₂ (hW.trans hW'.symm)

theorem Axioms.turn_local_left (hC : C.Axioms) {a R v M W W' Z Z' : List α}
    (ha : a ∈ C.Root)
    (h₁ : C.can ((Z ++ (List.replicate C.τ a).flatten ++ M) ++ v ++ R) =
      Z ++ (List.replicate C.τ a).flatten ++ W)
    (h₂ : C.can ((Z' ++ (List.replicate C.τ a).flatten ++ M) ++ v ++ R) =
      Z' ++ (List.replicate C.τ a).flatten ++ W') : W = W' := by
  have m₁ : Z ++ (List.replicate C.τ a).flatten ++ W ∈ C.Can := by
    rw [← h₁]
    exact hC.can_mem _
  have m₂ : Z' ++ (List.replicate C.τ a).flatten ++ W' ∈ C.Can := by
    rw [← h₂]
    exact hC.can_mem _
  have c₁ := congrArg C.cls h₁
  have c₂ := congrArg C.cls h₂
  rw [hC.can_cls] at c₁ c₂
  simp only [hC.cls_append, mul_assoc] at c₁ c₂
  have hW : C.cls W = C.cls M * (C.cls v * C.cls R) := by
    apply mul_left_cancel (a := C.cls Z * C.cls (List.replicate C.τ a).flatten)
    simp only [mul_assoc]
    exact c₁.symm
  have hW' : C.cls W' = C.cls M * (C.cls v * C.cls R) := by
    apply mul_left_cancel (a := C.cls Z' * C.cls (List.replicate C.τ a).flatten)
    simp only [mul_assoc]
    exact c₂.symm
  exact hC.right_determined ha m₁ m₂ (hW.trans hW'.symm)

end RankCtx

end BurnsideOdd
