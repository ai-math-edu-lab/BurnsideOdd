import BurnsideOdd.State

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.turnAt_local_right (hC : C.Axioms)
    {a b P k N₁ Z Z' W W' P₁ x y c v : List α}
    (ha : a ∈ C.Root) (hb : b ∈ C.Root) (hkb : FracPower b k)
    (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hP : P = P₁ ++ x) (hN₁ : N₁ ≠ [])
    (hM : C.MaxOcc P₁ (x ++ k ++ y) (N₁ ++ ((List.replicate C.τ a).flatten ++ Z)))
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x ++ k ++ y) v)
    (h₁ : C.turnAt P k (y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ Z))) =
      W ++ (List.replicate C.τ a).flatten ++ Z)
    (h₂ : C.turnAt P k (y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ Z'))) =
      W' ++ (List.replicate C.τ a).flatten ++ Z') : W = W' := by
  subst hP
  have hM' : C.MaxOcc P₁ (x ++ k ++ y) (N₁ ++ ((List.replicate C.τ a).flatten ++ Z')) :=
    hM.change_right hN₁
  have e₁ := hC.turnAt_of_maxOcc hb hkb hlen hM hc hv
  have e₂ := hC.turnAt_of_maxOcc hb hkb hlen hM' hc hv
  have q₁ : C.can (P₁ ++ v ++ (N₁ ++ (List.replicate C.τ a).flatten ++ Z)) =
      W ++ (List.replicate C.τ a).flatten ++ Z := by
    rw [List.append_assoc N₁, ← e₁]
    exact h₁
  have q₂ : C.can (P₁ ++ v ++ (N₁ ++ (List.replicate C.τ a).flatten ++ Z')) =
      W' ++ (List.replicate C.τ a).flatten ++ Z' := by
    rw [List.append_assoc N₁, ← e₂]
    exact h₂
  exact hC.turn_local_right ha q₁ q₂

theorem Axioms.turnAt_local_left (hC : C.Axioms)
    {a b S k N₁ Z Z' W W' S₁ x y c v : List α}
    (ha : a ∈ C.Root) (hb : b ∈ C.Root) (hkb : FracPower b k)
    (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hS : S = y ++ S₁) (hN₁ : N₁ ≠ [])
    (hM : C.MaxOcc ((Z ++ (List.replicate C.τ a).flatten) ++ N₁) (x ++ k ++ y) S₁)
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x ++ k ++ y) v)
    (h₁ : C.turnAt ((Z ++ (List.replicate C.τ a).flatten ++ N₁) ++ x) k S =
      Z ++ (List.replicate C.τ a).flatten ++ W)
    (h₂ : C.turnAt ((Z' ++ (List.replicate C.τ a).flatten ++ N₁) ++ x) k S =
      Z' ++ (List.replicate C.τ a).flatten ++ W') : W = W' := by
  subst hS
  have hM' : C.MaxOcc ((Z' ++ (List.replicate C.τ a).flatten) ++ N₁) (x ++ k ++ y) S₁ :=
    hM.change_left hN₁
  have e₁ := hC.turnAt_of_maxOcc hb hkb hlen hM hc hv
  have e₂ := hC.turnAt_of_maxOcc hb hkb hlen hM' hc hv
  have q₁ : C.can ((Z ++ (List.replicate C.τ a).flatten ++ N₁) ++ v ++ S₁) =
      Z ++ (List.replicate C.τ a).flatten ++ W := by
    rw [← e₁]
    exact h₁
  have q₂ : C.can ((Z' ++ (List.replicate C.τ a).flatten ++ N₁) ++ v ++ S₁) =
      Z' ++ (List.replicate C.τ a).flatten ++ W' := by
    rw [← e₂]
    exact h₂
  exact hC.turn_local_left ha q₁ q₂

end RankCtx

theorem stepAux_comm_adjacent [DecidableEq ι] (C : RankCtx α) {x y : ι} (hxy : x ≠ y)
    {pre g k₁ G k₂ G₂ H₁ H₂ : List α} {t : List (ι × List α × List α)}
    (e₁ : C.turnAt (pre ++ g) k₁ (G ++ flat ((y, k₂, G₂) :: t)) =
      pre ++ H₁ ++ flat ((y, k₂, G₂) :: t))
    (e₂ : C.turnAt (pre ++ g ++ k₁ ++ G) k₂ (G₂ ++ flat t) =
      (pre ++ g ++ k₁) ++ H₂ ++ flat t)
    (hcomm : C.turnAt (pre ++ H₁) k₂ (G₂ ++ flat t) =
      C.turnAt (pre ++ g) k₁ (H₂ ++ flat t)) :
    stepAux C y pre (stepAux C x pre g ((x, k₁, G) :: (y, k₂, G₂) :: t)).1
        (stepAux C x pre g ((x, k₁, G) :: (y, k₂, G₂) :: t)).2 =
      stepAux C x pre (stepAux C y pre g ((x, k₁, G) :: (y, k₂, G₂) :: t)).1
        (stepAux C y pre g ((x, k₁, G) :: (y, k₂, G₂) :: t)).2 := by
  have hx1 : stepAux C x pre g ((x, k₁, G) :: (y, k₂, G₂) :: t) =
      (H₁, (y, k₂, G₂) :: t) := by
    simp only [stepAux, ↓reduceIte]
    rw [e₁, drop_take_mid]
  have hy2 : stepAux C y pre g ((x, k₁, G) :: (y, k₂, G₂) :: t) =
      (g, (x, k₁, H₂) :: t) := by
    simp only [stepAux, hxy, ↓reduceIte]
    rw [e₂, drop_take_mid]
  rw [hx1, hy2]
  simp only [stepAux, ↓reduceIte]
  rw [hcomm]

end BurnsideOdd
