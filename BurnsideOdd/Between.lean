import BurnsideOdd.Prop454

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.gap_local_right (hC : C.Axioms)
    {a b c pre g k G ka kb km H₁ H₂ P₁ x y N₁ v Gm Gm' : List α} {m m' : ι}
    {t t' : List (ι × List α × List α)}
    (ha : a ∈ C.Root) (hkm : km = ka ++ (List.replicate C.τ a).flatten ++ kb)
    (hb : b ∈ C.Root) (hkb : FracPower b k) (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hpre : pre ++ g = P₁ ++ x) (hGk : G ++ ka = y ++ N₁) (hN₁ : N₁ ≠ [])
    (hM : C.MaxOcc P₁ (x ++ k ++ y)
      (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (Gm ++ flat t)))))
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x ++ k ++ y) v)
    (s₁ : C.turnAt (pre ++ g) k (G ++ flat ((m, km, Gm) :: t)) =
      pre ++ H₁ ++ flat ((m, km, Gm) :: t))
    (s₂ : C.turnAt (pre ++ g) k (G ++ flat ((m', km, Gm') :: t')) =
      pre ++ H₂ ++ flat ((m', km, Gm') :: t')) : H₁ = H₂ := by
  have eS : ∀ (mm : ι) (GG : List α) (tt : List (ι × List α × List α)),
      G ++ flat ((mm, km, GG) :: tt) =
        y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (GG ++ flat tt)))) := by
    intro mm GG tt
    have h0 : G ++ flat ((mm, km, GG) :: tt) =
        (G ++ ka) ++ ((List.replicate C.τ a).flatten ++ (kb ++ (GG ++ flat tt))) := by
      simp [flat, hkm, List.append_assoc]
    rw [h0, hGk, List.append_assoc]
  have eR : ∀ (H : List α) (mm : ι) (GG : List α) (tt : List (ι × List α × List α)),
      pre ++ H ++ flat ((mm, km, GG) :: tt) =
        (pre ++ H ++ ka) ++ (List.replicate C.τ a).flatten ++ (kb ++ (GG ++ flat tt)) := by
    intro H mm GG tt
    simp [flat, hkm, List.append_assoc]
  have h₁ : C.turnAt (pre ++ g) k
      (y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (Gm ++ flat t))))) =
      (pre ++ H₁ ++ ka) ++ (List.replicate C.τ a).flatten ++ (kb ++ (Gm ++ flat t)) := by
    rw [← eS m Gm t, ← eR H₁ m Gm t]
    exact s₁
  have h₂ : C.turnAt (pre ++ g) k
      (y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (Gm' ++ flat t'))))) =
      (pre ++ H₂ ++ ka) ++ (List.replicate C.τ a).flatten ++ (kb ++ (Gm' ++ flat t')) := by
    rw [← eS m' Gm' t', ← eR H₂ m' Gm' t']
    exact s₂
  have hW := hC.turnAt_local_right ha hb hkb hlen hpre hN₁ hM hc hv h₁ h₂
  exact List.append_cancel_left (List.append_cancel_right hW)

theorem Axioms.gap_local_left (hC : C.Axioms)
    {a b c Z₁ Z₂ N g k G H₁ H₂ N₁ x y S₁ v : List α} {t : List (ι × List α × List α)}
    (ha : a ∈ C.Root) (hb : b ∈ C.Root) (hkb : FracPower b k)
    (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hNg : N ++ g = N₁ ++ x) (hN₁ : N₁ ≠ []) (hS : G ++ flat t = y ++ S₁)
    (hM : C.MaxOcc ((Z₁ ++ (List.replicate C.τ a).flatten) ++ N₁) (x ++ k ++ y) S₁)
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x ++ k ++ y) v)
    (s₁ : C.turnAt ((Z₁ ++ (List.replicate C.τ a).flatten ++ N) ++ g) k (G ++ flat t) =
      (Z₁ ++ (List.replicate C.τ a).flatten ++ N) ++ H₁ ++ flat t)
    (s₂ : C.turnAt ((Z₂ ++ (List.replicate C.τ a).flatten ++ N) ++ g) k (G ++ flat t) =
      (Z₂ ++ (List.replicate C.τ a).flatten ++ N) ++ H₂ ++ flat t) : H₁ = H₂ := by
  have eP : ∀ Zz : List α, (Zz ++ (List.replicate C.τ a).flatten ++ N) ++ g =
      (Zz ++ (List.replicate C.τ a).flatten ++ N₁) ++ x := by
    intro Zz
    rw [List.append_assoc (Zz ++ (List.replicate C.τ a).flatten), hNg, ← List.append_assoc]
  have eR : ∀ Zz H : List α, (Zz ++ (List.replicate C.τ a).flatten ++ N) ++ H ++ flat t =
      Zz ++ (List.replicate C.τ a).flatten ++ (N ++ H ++ flat t) := by
    intro Zz H
    simp [List.append_assoc]
  have h₁ : C.turnAt ((Z₁ ++ (List.replicate C.τ a).flatten ++ N₁) ++ x) k (G ++ flat t) =
      Z₁ ++ (List.replicate C.τ a).flatten ++ (N ++ H₁ ++ flat t) := by
    rw [← eP Z₁, ← eR Z₁ H₁]
    exact s₁
  have h₂ : C.turnAt ((Z₂ ++ (List.replicate C.τ a).flatten ++ N₁) ++ x) k (G ++ flat t) =
      Z₂ ++ (List.replicate C.τ a).flatten ++ (N ++ H₂ ++ flat t) := by
    rw [← eP Z₂, ← eR Z₂ H₂]
    exact s₂
  have hW := hC.turnAt_local_left ha hb hkb hlen hS hN₁ hM hc hv h₁ h₂
  exact List.append_cancel_left (List.append_cancel_right hW)

end RankCtx

def LeftHyp [DecidableEq ι] (C : RankCtx α) (y : ι) :
    List α → List α → List α → List (ι × List α × List α) → Prop
  | _, _, _, [] => True
  | pre₁, pre₂, g, (ℓ', k, G) :: t =>
    if ℓ' = y then gapOf C pre₁ g k G t = gapOf C pre₂ g k G t
    else LeftHyp C y (pre₁ ++ g ++ k) (pre₂ ++ g ++ k) G t

theorem stepAux_left_indep [DecidableEq ι] (C : RankCtx α) (y : ι) :
    ∀ (t : List (ι × List α × List α)) (pre₁ pre₂ g : List α),
      LeftHyp C y pre₁ pre₂ g t → stepAux C y pre₁ g t = stepAux C y pre₂ g t := by
  intro t
  induction t with
  | nil =>
    intro pre₁ pre₂ g _
    rfl
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre₁ pre₂ g h
    by_cases hℓ : ℓ' = y
    · simp only [LeftHyp, hℓ, ↓reduceIte] at h
      rw [hℓ, stepAux_head, stepAux_head, h]
    · simp only [LeftHyp, hℓ, ↓reduceIte] at h
      rw [stepAux_tail C hℓ, stepAux_tail C hℓ, ih _ _ _ h]

theorem stepComm_between_of_local [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    {x y m : ι} (hxy : x ≠ y) (hmy : m ≠ y)
    {a b c pre g k G ka kb km H₁ H₂ P₁ x₁ y₁ N₁ v Gm : List α}
    {t : List (ι × List α × List α)}
    (ha : a ∈ C.Root) (hkm : km = ka ++ (List.replicate C.τ a).flatten ++ kb)
    (hb : b ∈ C.Root) (hkb : FracPower b k) (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hpre : pre ++ g = P₁ ++ x₁) (hGk : G ++ ka = y₁ ++ N₁) (hN₁ : N₁ ≠ [])
    (hM : C.MaxOcc P₁ (x₁ ++ k ++ y₁)
      (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (Gm ++ flat t)))))
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x₁ ++ k ++ y₁) v)
    (s₁ : C.turnAt (pre ++ g) k (G ++ flat ((m, km, Gm) :: t)) =
      pre ++ H₁ ++ flat ((m, km, Gm) :: t))
    (s₂ : C.turnAt (pre ++ g) k
        (G ++ flat ((m, km, (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).1) ::
          (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).2)) =
      pre ++ H₂ ++ flat ((m, km, (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).1) ::
        (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).2))
    (hleft : LeftHyp C y (pre ++ H₁ ++ km) (pre ++ g ++ k ++ G ++ km) Gm t) :
    StepComm C x y pre g ((x, k, G) :: (m, km, Gm) :: t) := by
  have hH : H₁ = H₂ :=
    hC.gap_local_right ha hkm hb hkb hlen hpre hGk hN₁ hM hc hv s₁ s₂
  have hHx : gapOf C pre g k G ((m, km, Gm) :: t) = H₁ := by
    unfold gapOf
    rw [s₁, drop_take_mid]
  have hloc : gapOf C pre g k G
      ((m, km, (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).1) ::
        (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).2) = H₁ := by
    unfold gapOf
    rw [s₂, drop_take_mid, hH]
  have hl := stepAux_left_indep C y t _ _ Gm hleft
  exact stepComm_between C hxy hmy hHx rfl hloc hl

end BurnsideOdd
