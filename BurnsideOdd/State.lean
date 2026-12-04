import BurnsideOdd.Locality

namespace BurnsideOdd

variable {α ι : Type*}

theorem drop_take_mid (pre H suf : List α) :
    ((pre ++ H ++ suf).drop pre.length).take
      ((pre ++ H ++ suf).length - pre.length - suf.length) = H := by
  have e1 : (pre ++ H ++ suf).drop pre.length = H ++ suf := by
    rw [List.append_assoc]
    simp
  have e2 : (pre ++ H ++ suf).length - pre.length - suf.length = H.length := by
    simp only [List.length_append]
    omega
  rw [e1, e2]
  simp

def flat : List (ι × List α × List α) → List α
  | [] => []
  | (_, k, G) :: t => k ++ G ++ flat t

structure TState (ι α : Type*) where
  head : List α
  tail : List (ι × List α × List α)

def TState.word (s : TState ι α) : List α := s.head ++ flat s.tail

def TState.labels (s : TState ι α) : List ι := s.tail.map (fun p => p.1)

noncomputable def stepAux [DecidableEq ι] (C : RankCtx α) (ℓ : ι) :
    List α → List α → List (ι × List α × List α) → List α × List (ι × List α × List α)
  | _, g, [] => (g, [])
  | pre, g, (ℓ', k, G) :: t =>
    if ℓ' = ℓ then
      (((C.turnAt (pre ++ g) k (G ++ flat t)).drop pre.length).take
        ((C.turnAt (pre ++ g) k (G ++ flat t)).length - pre.length - (flat t).length), t)
    else
      (g, (ℓ', k, (stepAux C ℓ (pre ++ g ++ k) G t).1) :: (stepAux C ℓ (pre ++ g ++ k) G t).2)

noncomputable def turnWord [DecidableEq ι] (C : RankCtx α) (ℓ : ι) :
    List α → List α → List (ι × List α × List α) → List α
  | pre, g, [] => pre ++ g
  | pre, g, (ℓ', k, G) :: t =>
    if ℓ' = ℓ then C.turnAt (pre ++ g) k (G ++ flat t)
    else turnWord C ℓ (pre ++ g ++ k) G t

def Shape [DecidableEq ι] (C : RankCtx α) (ℓ : ι) :
    List α → List α → List (ι × List α × List α) → Prop
  | _, _, [] => True
  | pre, g, (ℓ', k, G) :: t =>
    if ℓ' = ℓ then ∃ H, C.turnAt (pre ++ g) k (G ++ flat t) = pre ++ H ++ flat t
    else Shape C ℓ (pre ++ g ++ k) G t

theorem stepAux_of_not_mem [DecidableEq ι] (C : RankCtx α) (ℓ : ι) :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), (∀ p ∈ t, p.1 ≠ ℓ) →
      stepAux C ℓ pre g t = (g, t) := by
  intro t
  induction t with
  | nil =>
    intro pre g _
    rfl
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre g h
    have hℓ : ℓ' ≠ ℓ := h (ℓ', k, G) (by simp)
    have ht : ∀ p ∈ t, p.1 ≠ ℓ := fun p hp => h p (by simp [hp])
    simp only [stepAux, hℓ, ↓reduceIte]
    rw [ih (pre ++ g ++ k) G ht]

theorem stepAux_word [DecidableEq ι] (C : RankCtx α) (ℓ : ι) :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), Shape C ℓ pre g t →
      pre ++ (stepAux C ℓ pre g t).1 ++ flat (stepAux C ℓ pre g t).2 =
        turnWord C ℓ pre g t := by
  intro t
  induction t with
  | nil =>
    intro pre g _
    simp [stepAux, turnWord, flat]
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre g h
    by_cases hℓ : ℓ' = ℓ
    · simp only [stepAux, turnWord, Shape, hℓ, ↓reduceIte] at h ⊢
      obtain ⟨H, hH⟩ := h
      rw [hH, drop_take_mid]
    · simp only [stepAux, turnWord, Shape, hℓ, ↓reduceIte] at h ⊢
      have h2 := ih (pre ++ g ++ k) G h
      rw [← h2]
      simp [flat, List.append_assoc]

noncomputable def TState.step [DecidableEq ι] (C : RankCtx α) (ℓ : ι) (s : TState ι α) :
    TState ι α :=
  ⟨(stepAux C ℓ [] s.head s.tail).1, (stepAux C ℓ [] s.head s.tail).2⟩

theorem TState.step_of_not_mem [DecidableEq ι] (C : RankCtx α) (ℓ : ι) (s : TState ι α)
    (h : ℓ ∉ s.labels) : s.step C ℓ = s := by
  have h2 : ∀ p ∈ s.tail, p.1 ≠ ℓ := by
    intro p hp hpl
    apply h
    rw [← hpl]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  unfold TState.step
  rw [stepAux_of_not_mem C ℓ s.tail [] s.head h2]

theorem TState.step_word [DecidableEq ι] (C : RankCtx α) (ℓ : ι) (s : TState ι α)
    (h : Shape C ℓ [] s.head s.tail) :
    (s.step C ℓ).word = turnWord C ℓ [] s.head s.tail := by
  have h2 := stepAux_word C ℓ s.tail [] s.head h
  simpa [TState.word, TState.step] using h2

end BurnsideOdd
