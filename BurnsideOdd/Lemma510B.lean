import BurnsideOdd.Lemma510
import BurnsideOdd.TurnCorrC

namespace BurnsideOdd

namespace L510

variable {α : Type*} {C : RankCtx α}

section Pos

theorem before_iff_lt {a b : ℕ} :
    ∀ l : List ℕ, l.Pairwise (· < ·) → a ∈ l → b ∈ l → (Before a b l ↔ a < b) := by
  intro l
  induction l with
  | nil => intro _ ha; simp at ha
  | cons c l ih =>
    intro hs ha hb
    rw [List.pairwise_cons] at hs
    by_cases hca : c = a
    · subst hca
      rw [before_cons_self]
      constructor
      · intro hbl
        exact hs.1 b hbl
      · intro hlt
        rcases List.mem_cons.mp hb with e | e
        · omega
        · exact e
    · rw [before_cons_ne hca]
      have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hca
        · exact e
      have hca' := hs.1 a ha'
      rcases List.mem_cons.mp hb with e | e
      · subst e
        constructor
        · intro h
          have := hs.1 b (before_mem l h).2
          omega
        · intro h
          omega
      · exact ih hs.2 ha' e

theorem rightOf_lt {l : List ℕ} (hs : l.Pairwise (· < ·)) {a b : ℕ} (h : RightOf l a b) :
    a < b ∧ b ∈ l := by
  obtain ⟨l₁, l₂, l₃, rfl⟩ := h
  refine ⟨?_, by simp⟩
  have e : l₁ ++ a :: l₂ ++ b :: l₃ = (l₁ ++ a :: l₂) ++ b :: l₃ := by simp
  rw [e, List.pairwise_append] at hs
  exact hs.2.2 a (by simp) b (by simp)

theorem rightOf_of_succOf {a b : ℕ} : ∀ l : List ℕ, succOf a l = some b → RightOf l a b := by
  intro l
  induction l with
  | nil => intro h; simp [succOf] at h
  | cons c l ih =>
    intro h
    by_cases hc : c = a
    · subst hc
      rw [succOf_cons_self] at h
      cases l with
      | nil => simp at h
      | cons d l' =>
        have hd : d = b := by simpa using h
        subst hd
        exact ⟨[], [], l', by simp⟩
    · rw [succOf_cons_ne hc] at h
      obtain ⟨l₁, l₂, l₃, e⟩ := ih h
      exact ⟨c :: l₁, l₂, l₃, by rw [e]; simp⟩

theorem succOf_le {a b c : ℕ} : ∀ l : List ℕ, l.Pairwise (· < ·) → succOf a l = some b →
    c ∈ l → a < c → b ≤ c := by
  intro l
  induction l with
  | nil => intro _ h; simp [succOf] at h
  | cons d l ih =>
    intro hs h hc hac
    rw [List.pairwise_cons] at hs
    by_cases hd : d = a
    · subst hd
      rw [succOf_cons_self] at h
      cases l with
      | nil => simp at h
      | cons e l' =>
        have he : e = b := by simpa using h
        subst he
        rcases List.mem_cons.mp hc with h1 | h1
        · omega
        · rcases List.mem_cons.mp h1 with h2 | h2
          · omega
          · exact Nat.le_of_lt ((List.pairwise_cons.mp hs.2).1 c h2)
    · rw [succOf_cons_ne hd] at h
      have haL := succOf_mem_self l h
      have hda := hs.1 a haL
      rcases List.mem_cons.mp hc with h1 | h1
      · omega
      · exact ih hs.2 h h1 hac

theorem succOf_transfer {l₁ l₂ : List ℕ} (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    {K : ℕ} (hK : ∀ c, c ≤ K → (c ∈ l₁ ↔ c ∈ l₂)) {a b : ℕ} (hab : succOf a l₁ = some b)
    (hb : b ≤ K) : succOf a l₂ = some b := by
  have hlt := ofWord_succOf_lt l₁ h₁ hab
  apply ofWord_succOf_of_sorted l₂ h₂ ((hK a (by omega)).mp (succOf_mem_self l₁ hab))
    ((hK b hb).mp (succOf_mem l₁ hab)) hlt
  intro c hc hac
  by_cases hcK : c ≤ K
  · exact succOf_le l₁ h₁ hab ((hK c hcK).mpr hc) hac
  · omega

theorem filter_le_prefix (K : ℕ) : ∀ l : List ℕ, l.Pairwise (· < ·) →
    l.filter (fun c => decide (c ≤ K)) <+: l := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons c l ih =>
    intro hs
    rw [List.pairwise_cons] at hs
    by_cases hc : c ≤ K
    · rw [List.filter_cons_of_pos (by simpa using hc)]
      exact (List.prefix_cons_inj c).mpr (ih hs.2)
    · rw [List.filter_cons_of_neg (by simpa using hc)]
      have : l.filter (fun c => decide (c ≤ K)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have := hs.1 x hx
        simp only [decide_eq_true_eq]
        omega
      rw [this]
      exact List.nil_prefix

theorem infix_transfer {l₁ l₂ seq : List ℕ} (h₁ : l₁.Pairwise (· < ·))
    (h₂ : l₂.Pairwise (· < ·)) {K : ℕ} (hK : ∀ c, c ≤ K → (c ∈ l₁ ↔ c ∈ l₂))
    (hseq : seq <:+: l₁) (hle : ∀ c ∈ seq, c ≤ K) : seq <:+: l₂ := by
  have heq : l₁.filter (fun c => decide (c ≤ K)) = l₂.filter (fun c => decide (c ≤ K)) := by
    apply TC.sorted_ext _ _ (h₁.filter _) (h₂.filter _)
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hxK⟩
      exact ⟨(hK x hxK).mp hx, hxK⟩
    · rintro ⟨hx, hxK⟩
      exact ⟨(hK x hxK).mpr hx, hxK⟩
  obtain ⟨A, B, hAB⟩ := hseq
  have hsub : seq <:+: l₁.filter (fun c => decide (c ≤ K)) := by
    rw [← hAB, List.filter_append, List.filter_append]
    have hs1 : seq.filter (fun c => decide (c ≤ K)) = seq := by
      rw [List.filter_eq_self]
      intro c hc
      simpa using hle c hc
    rw [hs1]
    by_cases hseq0 : seq = []
    · subst hseq0
      exact List.nil_infix
    · obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil seq hseq0
      have hA : A.filter (fun c => decide (c ≤ K)) = A := by
        rw [List.filter_eq_self]
        intro a ha
        rw [← hAB] at h₁
        have e : A ++ seq ++ B = A ++ (seq ++ B) := by simp
        rw [e, List.pairwise_append] at h₁
        have := h₁.2.2 a ha c₀ (List.mem_append_left _ hc₀)
        have := hle c₀ hc₀
        simp only [decide_eq_true_eq]
        omega
      rw [hA]
      exact ⟨A, B.filter (fun c => decide (c ≤ K)), rfl⟩
  rw [heq] at hsub
  exact hsub.trans (filter_le_prefix K l₂ h₂).isInfix

theorem le_of_getLast {seq : List ℕ} (hs : seq.Pairwise (· < ·)) {ut : ℕ}
    (hl : seq.getLast? = some ut) {a : ℕ} (ha : a ∈ seq) : a ≤ ut := by
  obtain ⟨l', hl'⟩ : ∃ l', seq = l' ++ [ut] := by
    have hne : seq ≠ [] := by intro h; subst h; simp at hl
    refine ⟨seq.dropLast, ?_⟩
    have := List.dropLast_append_getLast hne
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
    rw [← hl]
    exact this.symm
  subst hl'
  rcases List.mem_append.mp ha with h | h
  · rw [List.pairwise_append] at hs
    exact Nat.le_of_lt (hs.2.2 a h ut (by simp))
  · simp at h
    omega

theorem succOf_of_infix {seq l : List ℕ} (hseq : seq <:+: l) (hnd : l.Nodup) {i : ℕ} {a b : ℕ}
    (ha : seq[i]? = some a) (hb : seq[i + 1]? = some b) : succOf a l = some b := by
  obtain ⟨A, B, rfl⟩ := hseq
  have hi : i + 1 < seq.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hb
    simp at hb
  apply succOf_of_getElem? (A ++ seq ++ B) (A.length + i) hnd
  · rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact ha
  · rw [List.append_assoc, List.getElem?_append_right (by omega),
      show A.length + i + 1 - A.length = i + 1 by omega, List.getElem?_append_left (by omega)]
    exact hb

end Pos

section Labels

variable {θ : ℕ} {X R R' : List α}

theorem inX_of_le (hC : C.Axioms) (H : C.WordHyp θ (X ++ R)) {a q₂ : ℕ}
    (ha : a ∈ (TState.ofWord C θ (X ++ R)).labels) (hq₂ : InX C θ (X ++ R) X q₂) (hle : a ≤ q₂) :
    InX C θ (X ++ R) X a := by
  refine ⟨ha, fun P x k y S b ho => ?_⟩
  rcases Nat.lt_or_ge a q₂ with hlt | hge
  · have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
    have hbef := (before_iff_lt _ (TState.ofWord_sorted hC H) ha hq₂.1).mpr hlt
    obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, ho₂⟩ := TState.occ_exists (TState.ofWord_invG hC H) hq₂.1
    have h1 := TC.occ_end_before K (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H) hbef ho ho₂
    have h2 := hq₂.2 P₂ x₂ k₂ y₂ S₂ b₂ ho₂
    simp only [List.length_append] at h1 h2 ⊢
    omega
  · have : a = q₂ := by omega
    subst this
    exact hq₂.2 P x k y S b ho

theorem labels_le_iff (hC : C.Axioms) (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R'))
    {q₂ : ℕ} (hq₂ : InX C θ (X ++ R) X q₂) {c : ℕ} (hc : c ≤ q₂) :
    c ∈ (TState.ofWord C θ (X ++ R)).labels ↔ c ∈ (TState.ofWord C θ (X ++ R')).labels := by
  have hP := psim_ofWord hC H H' (R := R) (R' := R')
  constructor
  · intro h
    exact (hP.mem c (inX_of_le hC H h hq₂ hc)).2
  · intro h
    have hq₂' : InX C θ (X ++ R') X q₂ := by
      refine ⟨(hP.mem q₂ hq₂).2, fun P x k y S b ho => ?_⟩
      obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁⟩ :=
        TState.occ_exists (TState.ofWord_invG hC H) hq₂.1
      obtain ⟨hlt, x', k', y', S', b', ho', hu⟩ := hP.occ q₂ hq₂ P₁ x₁ k₁ y₁ S₁ b₁ ho₁
      obtain ⟨e1, e2, e3, e4, -, -⟩ := TState.occ_unique hC ho' ho
      rw [← e1, ← e2, ← e3, ← e4, ← hu]
      exact hlt
    have hc' := inX_of_le hC H' h hq₂' hc
    exact ((psim_ofWord hC H' H (R := R') (R' := R)).mem c hc').2

end Labels

end L510

end BurnsideOdd
