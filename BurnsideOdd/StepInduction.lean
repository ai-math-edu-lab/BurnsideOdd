import BurnsideOdd.StepComm

namespace BurnsideOdd

variable {α ι : Type*}

noncomputable def gapOf (C : RankCtx α) (pre g k G : List α)
    (t : List (ι × List α × List α)) : List α :=
  ((C.turnAt (pre ++ g) k (G ++ flat t)).drop pre.length).take
    ((C.turnAt (pre ++ g) k (G ++ flat t)).length - pre.length - (flat t).length)

theorem stepAux_head [DecidableEq ι] (C : RankCtx α) (x : ι) (pre g k G : List α)
    (t : List (ι × List α × List α)) :
    stepAux C x pre g ((x, k, G) :: t) = (gapOf C pre g k G t, t) := by
  simp only [stepAux, ↓reduceIte, gapOf]

theorem stepAux_tail [DecidableEq ι] (C : RankCtx α) {x ℓ' : ι} (h : ℓ' ≠ x)
    (pre g k G : List α) (t : List (ι × List α × List α)) :
    stepAux C x pre g ((ℓ', k, G) :: t) =
      (g, (ℓ', k, (stepAux C x (pre ++ g ++ k) G t).1) ::
        (stepAux C x (pre ++ g ++ k) G t).2) := by
  simp only [stepAux, h, ↓reduceIte]

def StepComm [DecidableEq ι] (C : RankCtx α) (x y : ι) (pre g : List α)
    (t : List (ι × List α × List α)) : Prop :=
  stepAux C y pre (stepAux C x pre g t).1 (stepAux C x pre g t).2 =
    stepAux C x pre (stepAux C y pre g t).1 (stepAux C y pre g t).2

theorem StepComm.symm [DecidableEq ι] {C : RankCtx α} {x y : ι} {pre g : List α}
    {t : List (ι × List α × List α)} (h : StepComm C x y pre g t) :
    StepComm C y x pre g t :=
  Eq.symm h

theorem stepComm_skip [DecidableEq ι] (C : RankCtx α) {x y ℓ' : ι} (hx : ℓ' ≠ x)
    (hy : ℓ' ≠ y) {pre g k G : List α} {t : List (ι × List α × List α)}
    (h : StepComm C x y (pre ++ g ++ k) G t) :
    StepComm C x y pre g ((ℓ', k, G) :: t) := by
  have sx := stepAux_tail C hx pre g k G t
  have sy := stepAux_tail C hy pre g k G t
  have l := stepAux_tail C hy pre g k (stepAux C x (pre ++ g ++ k) G t).1
    (stepAux C x (pre ++ g ++ k) G t).2
  have r := stepAux_tail C hx pre g k (stepAux C y (pre ++ g ++ k) G t).1
    (stepAux C y (pre ++ g ++ k) G t).2
  unfold StepComm at h ⊢
  rw [sx, sy]
  refine l.trans ?_
  rw [h]
  exact r.symm

theorem stepComm_absent [DecidableEq ι] (C : RankCtx α) {x y : ι} (hxy : x ≠ y)
    {pre g k G : List α} {t : List (ι × List α × List α)} (hy : ∀ p ∈ t, p.1 ≠ y) :
    StepComm C x y pre g ((x, k, G) :: t) := by
  have s1 : stepAux C x pre g ((x, k, G) :: t) = (gapOf C pre g k G t, t) :=
    stepAux_head C x pre g k G t
  have s2 : stepAux C y pre (gapOf C pre g k G t) t = (gapOf C pre g k G t, t) :=
    stepAux_of_not_mem C y t _ _ hy
  have s3 : stepAux C y pre g ((x, k, G) :: t) = (g, (x, k, G) :: t) := by
    rw [stepAux_tail C hxy, stepAux_of_not_mem C y t _ _ hy]
  unfold StepComm
  rw [s1, s3]
  exact s2.trans s1.symm

theorem stepComm_between [DecidableEq ι] (C : RankCtx α) {x y m : ι} (hxy : x ≠ y)
    (hmy : m ≠ y) {pre g k G km Gm Hx : List α} {t : List (ι × List α × List α)}
    {r₂ : List α × List (ι × List α × List α)}
    (hHx : gapOf C pre g k G ((m, km, Gm) :: t) = Hx)
    (hr₂ : stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t = r₂)
    (hloc : gapOf C pre g k G ((m, km, r₂.1) :: r₂.2) = Hx)
    (hleft : stepAux C y (pre ++ Hx ++ km) Gm t = r₂) :
    StepComm C x y pre g ((x, k, G) :: (m, km, Gm) :: t) := by
  have s1 : stepAux C x pre g ((x, k, G) :: (m, km, Gm) :: t) = (Hx, (m, km, Gm) :: t) := by
    rw [stepAux_head, hHx]
  have s2 : stepAux C y pre Hx ((m, km, Gm) :: t) = (Hx, (m, km, r₂.1) :: r₂.2) := by
    rw [stepAux_tail C hmy, hleft]
  have s3 : stepAux C y (pre ++ g ++ k) G ((m, km, Gm) :: t) =
      (G, (m, km, r₂.1) :: r₂.2) := by
    rw [stepAux_tail C hmy, hr₂]
  have s4 : stepAux C y pre g ((x, k, G) :: (m, km, Gm) :: t) =
      (g, (x, k, G) :: (m, km, r₂.1) :: r₂.2) := by
    rw [stepAux_tail C hxy, s3]
  have s5 : stepAux C x pre g ((x, k, G) :: (m, km, r₂.1) :: r₂.2) =
      (Hx, (m, km, r₂.1) :: r₂.2) := by
    rw [stepAux_head, hloc]
  unfold StepComm
  rw [s1, s4]
  exact s2.trans s5.symm

def FirstHyp [DecidableEq ι] (C : RankCtx α) (x y : ι) :
    List α → List α → List (ι × List α × List α) → Prop
  | _, _, [] => True
  | pre, g, (ℓ', k, G) :: t =>
    if ℓ' = x ∨ ℓ' = y then StepComm C x y pre g ((ℓ', k, G) :: t)
    else FirstHyp C x y (pre ++ g ++ k) G t

theorem stepComm_of_first [DecidableEq ι] (C : RankCtx α) (x y : ι) :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      FirstHyp C x y pre g t → StepComm C x y pre g t := by
  intro t
  induction t with
  | nil =>
    intro pre g _
    rfl
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre g h
    by_cases hc : ℓ' = x ∨ ℓ' = y
    · simp only [FirstHyp, hc, ↓reduceIte] at h
      exact h
    · simp only [FirstHyp, hc, ↓reduceIte] at h
      have hx : ℓ' ≠ x := fun e => hc (Or.inl e)
      have hy : ℓ' ≠ y := fun e => hc (Or.inr e)
      exact stepComm_skip C hx hy (ih _ _ h)

theorem TState.step_comm [DecidableEq ι] (C : RankCtx α) (x y : ι) (s : TState ι α)
    (h : FirstHyp C x y [] s.head s.tail) :
    (s.step C x).step C y = (s.step C y).step C x := by
  have h2 := stepComm_of_first C x y s.tail [] s.head h
  unfold StepComm at h2
  simp only [TState.step]
  rw [h2]

end BurnsideOdd
