import BurnsideOdd.Sp12AZRes

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

section Lists

variable {ι α : Type*} [DecidableEq ι] {C : RankCtx α}

theorem occAux_after {m : ι} {P x k y S b P' x' k' y' S' b' : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g pre' g' : List α),
      OccAux C m P x k y S b pre g t → OccAux C m P' x' k' y' S' b' pre' g' t →
        k = k' ∧ y ++ S = y' ++ S' := by
  intro t
  induction t with
  | nil => intro pre g pre' g' h; simp [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, kk, G⟩ := p
    intro pre g pre' g' h h'
    by_cases e : ℓ = m
    · subst e
      rw [occAux_head] at h h'
      obtain ⟨-, hk, hy, -⟩ := h
      obtain ⟨-, hk', hy', -⟩ := h'
      exact ⟨hk.symm.trans hk', hy.symm.trans hy'⟩
    · rw [occAux_tail C e] at h h'
      exact ih _ _ _ _ h h'

def BeforeIn (ℓ m : ι) (l : List ι) : Prop := ∃ l₁ l₂, l = l₁ ++ ℓ :: l₂ ∧ m ∈ l₂

theorem before_of_succOf {g h : ι} : ∀ l : List ι, succOf g l = some h → BeforeIn g h l := by
  intro l
  induction l with
  | nil => intro e; simp [succOf] at e
  | cons a l ih =>
    intro e
    simp only [succOf] at e
    by_cases ag : a = g
    · subst ag
      simp only [↓reduceIte] at e
      exact ⟨[], l, rfl, List.mem_of_mem_head? e⟩
    · simp only [ag, ↓reduceIte] at e
      obtain ⟨l₁, l₂, el, hm⟩ := ih e
      exact ⟨a :: l₁, l₂, by rw [el]; rfl, hm⟩

theorem occAux_step_after {ℓ m : ι} {P x k y S b P' x' k' y' S' b' : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      (t.map (fun p => p.1)).Nodup → BeforeIn ℓ m (t.map (fun p => p.1)) →
      OccAux C m P x k y S b pre g t →
      OccAux C m P' x' k' y' S' b' pre (stepAux C ℓ pre g t).1 (stepAux C ℓ pre g t).2 →
        k = k' ∧ y ++ S = y' ++ S' := by
  intro t
  induction t with
  | nil => intro pre g _ bf; obtain ⟨l₁, l₂, e, -⟩ := bf; simp at e
  | cons p t ih =>
    obtain ⟨ℓ', kk, G⟩ := p
    intro pre g nd bf h h'
    obtain ⟨l₁, l₂, e, hm⟩ := bf
    simp only [List.map_cons] at nd e
    have nd' := (List.nodup_cons.mp nd)
    by_cases hl : ℓ' = ℓ
    · subst hl
      have hne : ℓ' ≠ m := by
        rintro rfl
        rcases l₁ with _ | ⟨c, l₁⟩
        · simp only [List.nil_append, List.cons.injEq] at e
          obtain ⟨-, rfl⟩ := e
          exact nd'.1 hm
        · simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨rfl, e⟩ := e
          exact nd'.1 (by rw [e]; simp [hm])
      simp only [stepAux, ↓reduceIte] at h'
      rw [occAux_tail C hne] at h
      exact occAux_after _ _ _ _ _ h h'
    · have hne : ℓ' ≠ m := by
        rintro rfl
        rcases l₁ with _ | ⟨c, l₁⟩
        · simp only [List.nil_append, List.cons.injEq] at e
          exact hl e.1
        · simp only [List.cons_append, List.cons.injEq] at e
          obtain ⟨-, e⟩ := e
          exact nd'.1 (by rw [e]; simp [hm])
      simp only [stepAux, hl, ↓reduceIte] at h'
      rw [occAux_tail C hne] at h h'
      have bf' : BeforeIn ℓ m (t.map (fun p => p.1)) := by
        rcases l₁ with _ | ⟨c, l₁⟩
        · simp only [List.nil_append, List.cons.injEq] at e
          exact absurd e.1 hl
        · simp only [List.cons_append, List.cons.injEq] at e
          exact ⟨l₁, l₂, e.2, hm⟩
      exact ih _ _ nd'.2 bf' h h'

end Lists

section State

variable {ι α : Type*} [DecidableEq ι] {C : RankCtx α}

theorem step_after {s : TState ι α} (hnd : s.labels.Nodup) {g h : ι}
    (hg : succOf g s.labels = some h) {P x k y S b P' x' k' y' S' b' : List α}
    (o : s.Occ C h P x k y S b) (o' : (s.run C [g]).Occ C h P' x' k' y' S' b') :
    k = k' ∧ y ++ S = y' ++ S' :=
  occAux_step_after (ℓ := g) s.tail [] s.head hnd (before_of_succOf _ hg) o o'

theorem step_core_pos {s : TState ι α} (hnd : s.labels.Nodup) {g h : ι}
    (hg : succOf g s.labels = some h) {P x k y S b P' x' k' y' S' b' : List α}
    (o : s.Occ C h P x k y S b) (o' : (s.run C [g]).Occ C h P' x' k' y' S' b') :
    k' = k ∧ (P' ++ x').length + k.length + (y ++ S).length = (s.run C [g]).word.length := by
  obtain ⟨e1, e2⟩ := step_after hnd hg o o'
  have w := TState.occ_word o'
  refine ⟨e1.symm, ?_⟩
  rw [w, e2, ← e1]
  simp only [List.length_append, Nat.add_assoc]

end State

end BurnsideOdd.Sp12AZ
