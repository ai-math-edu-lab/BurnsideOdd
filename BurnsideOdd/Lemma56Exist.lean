import BurnsideOdd.Lemma56Full

namespace BurnsideOdd

variable {α ι : Type*}

theorem getElem?_length_append_cons (l₁ : List ι) (a : ι) (t : List ι) :
    (l₁ ++ a :: t)[l₁.length]? = some a := by
  induction l₁ with
  | nil => simp
  | cons c l ih => simp

theorem rightOf_index {l : List ι} (hnd : l.Nodup) {q : ℕ} {a ℓ : ι} (ha : l[q]? = some a)
    (h : RightOf l a ℓ) : ∃ j, q < j ∧ l[j]? = some ℓ := by
  obtain ⟨l₁, l₂, l₃, e⟩ := h
  have h1 : l[l₁.length]? = some a := by
    rw [e, List.append_assoc]
    exact getElem?_length_append_cons l₁ a (l₂ ++ ℓ :: l₃)
  have h2 : l[(l₁ ++ a :: l₂).length]? = some ℓ := by
    rw [e]
    exact getElem?_length_append_cons (l₁ ++ a :: l₂) ℓ l₃
  have hq : q = l₁.length := nodup_getElem?_inj l _ _ hnd ha h1
  refine ⟨(l₁ ++ a :: l₂).length, ?_, h2⟩
  rw [hq, List.length_append, List.length_cons]
  omega

theorem getElem?_of_decomp {l pre seq rest : List ι} (hl : l = pre ++ seq ++ rest) {p : ℕ}
    {a : ι} (hp : seq[p]? = some a) : l[pre.length + p]? = some a := by
  have hlt : p < seq.length := lt_of_getElem? hp
  have hle : pre.length ≤ pre.length + p := Nat.le_add_right _ _
  rw [hl, List.append_assoc, List.getElem?_append_right hle, Nat.add_sub_cancel_left,
    List.getElem?_append_left hlt]
  exact hp

theorem getElem?_next_of_decomp {l pre seq rest : List ι} {nx : ι}
    (hl : l = pre ++ seq ++ nx :: rest) : l[pre.length + seq.length]? = some nx := by
  have h := getElem?_length_append_cons (pre ++ seq) nx rest
  rw [List.length_append] at h
  rw [hl]
  exact h

theorem getElem?_concat_cases {l : List ι} {x a : ι} {p : ℕ} (h : (l ++ [x])[p]? = some a) :
    l[p]? = some a ∨ (p = l.length ∧ a = x) := by
  by_cases hp : p < l.length
  · left
    rw [List.getElem?_append_left hp] at h
    exact h
  · right
    have hle : l.length ≤ p := by omega
    rw [List.getElem?_append_right hle] at h
    have hlt := lt_of_getElem? h
    have hp' : p = l.length := by
      simp only [List.length_singleton] at hlt
      omega
    refine ⟨hp', ?_⟩
    rw [hp', Nat.sub_self] at h
    simpa using h.symm

theorem infix_pair_of_succOf [DecidableEq ι] {a b : ι} :
    ∀ l : List ι, succOf a l = some b → [a, b] <:+: l := by
  intro l
  induction l with
  | nil =>
    intro h
    simp [succOf] at h
  | cons c l ih =>
    intro h
    by_cases hc : c = a
    · rw [hc, succOf_cons_self] at h
      cases l with
      | nil => simp at h
      | cons e l =>
        have he : e = b := by simpa using h
        exact ⟨[], l, by simp [hc, he]⟩
    · rw [succOf_cons_ne hc] at h
      exact (ih h).trans (List.suffix_cons c l).isInfix

theorem mem_toggle_cons [DecidableEq ι] {x a nx : ι} {σ : List ι} (hx : x ≠ nx)
    (n : σ.Nodup) (n' : (nx :: σ).Nodup) : x ∈ toggle a (nx :: σ) ↔ x ∈ toggle a σ := by
  by_cases hxa : x = a
  · rw [hxa] at hx ⊢
    exact (mem_toggle_self n').trans
      ((not_congr (mem_cons_iff_of_ne hx)).trans (mem_toggle_self n).symm)
  · exact (mem_toggle_of_ne hxa).trans
      ((mem_cons_iff_of_ne hx).trans (mem_toggle_of_ne hxa).symm)

theorem TState.side_exists [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C) {a : ι}
    (hal : a ∈ s.labels) {γ : List ι} (nγ : γ.Nodup) : ∃ z B, s.Side C γ a z B := by
  obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hal
  by_cases ha : a ∈ γ
  · obtain ⟨w, P₁, x₁, k₁, y₁, S₁, b₁, P', S', ho₁, hh⟩ :=
      TState.hatAt_exists hC hS1 hSle hτS hs hnd (nγ.erase a) (not_mem_erase_self nγ a) ho
        (hBd a hal P x k y S b ho)
    exact ⟨w, b₁.length,
      (TState.side_of_mem ha).mpr ⟨P₁, x₁, k₁, y₁, S₁, b₁, P', S', ho₁, hh, rfl⟩⟩
  · have hs' := TState.invG_run hC hS1 hSle hτS γ s hs
    have hal' := TState.mem_labels_run C γ s ha hal
    obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁⟩ := TState.occ_exists hs' hal'
    exact ⟨x₁ ++ k₁ ++ y₁, b₁.length,
      (TState.side_of_not_mem ha).mpr ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁, rfl, rfl⟩⟩

def TState.EssNonIso [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (a₀ a₁ : ι) : Prop :=
  ∃ ρ : List ι, ρ.Nodup ∧ (∀ a ∈ ρ, a = a₀ ∨ a = a₁) ∧
    ((∃ z z' B B', s.Side C ρ a₁ z B ∧ s.Side C (toggle a₀ ρ) a₁ z' B' ∧ z ≠ z') ∨
     (∃ z z' B B', s.Side C ρ a₀ z B ∧ s.Side C (toggle a₁ ρ) a₀ z' B' ∧ z ≠ z'))

end BurnsideOdd
