import BurnsideOdd.CanForm
import BurnsideOdd.GenCut

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable (C : RankCtx α)

def LongOcc (θ : ℕ) (A P u S : List α) : Prop :=
  A = P ++ u ++ S ∧ C.MaxOcc P u S ∧ ∃ a ∈ C.Root, FracPower a u ∧ θ * a.length ≤ u.length

def SemiCan (d : ℕ) (A : List α) : Prop :=
  ∀ P u S a, A = P ++ u ++ S → C.MaxOcc P u S → a ∈ C.Root → FracPower a u →
    u.length + d * a.length ≤ C.n * a.length

def SemiCanAbove (θ d : ℕ) (A : List α) : Prop :=
  ∀ P u S a, A = P ++ u ++ S → C.MaxOcc P u S → a ∈ C.Root → FracPower a u →
    θ * a.length ≤ u.length → u.length + d * a.length ≤ C.n * a.length

theorem SemiCan.above {C : RankCtx α} {d : ℕ} {A : List α} (h : C.SemiCan d A) (θ : ℕ) :
    C.SemiCanAbove θ d A :=
  fun P u S a hA hM ha hf _ => h P u S a hA hM ha hf

open Classical in
noncomputable def longStarts (θ : ℕ) (A : List α) : List ℕ :=
  (List.range (A.length + 1)).filter (fun i => decide (∃ u S, C.LongOcc θ A (A.take i) u S))

end RankCtx

section Positions

variable {C : RankCtx α}

theorem RankCtx.LongOcc.prefix_eq {θ : ℕ} {A P u S : List α} (h : C.LongOcc θ A P u S) :
    A.take P.length = P := by
  rw [h.1, List.append_assoc]
  simp

theorem RankCtx.LongOcc.len_le {θ : ℕ} {A P u S : List α} (h : C.LongOcc θ A P u S) :
    P.length ≤ A.length := by
  rw [h.1]
  simp only [List.length_append]
  omega

theorem RankCtx.mem_longStarts {θ : ℕ} {A : List α} {i : ℕ} :
    i ∈ C.longStarts θ A ↔ i ≤ A.length ∧ ∃ u S, C.LongOcc θ A (A.take i) u S := by
  unfold RankCtx.longStarts
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

theorem RankCtx.LongOcc.mem_longStarts {θ : ℕ} {A P u S : List α} (h : C.LongOcc θ A P u S) :
    P.length ∈ C.longStarts θ A := by
  rw [RankCtx.mem_longStarts]
  refine ⟨h.len_le, u, S, ?_⟩
  rw [h.prefix_eq]
  exact h

theorem RankCtx.longStarts_sorted (θ : ℕ) (A : List α) :
    (C.longStarts θ A).Pairwise (· < ·) := by
  unfold RankCtx.longStarts
  exact List.Pairwise.filter _ (List.pairwise_lt_range)

theorem RankCtx.longStarts_nodup (θ : ℕ) (A : List α) : (C.longStarts θ A).Nodup :=
  (C.longStarts_sorted θ A).imp (fun h => Nat.ne_of_lt h)

theorem RankCtx.maxOcc_eq_of_start {A P u S P' u' S' : List α} (hA : A = P ++ u ++ S)
    (hA' : A = P' ++ u' ++ S') (hM : C.MaxOcc P u S) (hM' : C.MaxOcc P' u' S')
    (hl : P.length = P'.length) : P = P' ∧ u = u' ∧ S = S' := by
  have hPP : P = P' := by
    have h1 : A.take P.length = P := by rw [hA, List.append_assoc]; simp
    have h2 : A.take P'.length = P' := by rw [hA', List.append_assoc]; simp
    rw [← h1, ← h2, hl]
  subst hPP
  have h3 : u ++ S = u' ++ S' := by
    have : P ++ (u ++ S) = P ++ (u' ++ S') := by
      rw [← List.append_assoc, ← List.append_assoc, ← hA, ← hA']
    exact List.append_cancel_left this
  rcases List.append_eq_append_iff.mp h3 with ⟨c, hu', hS⟩ | ⟨c, hu, hS'⟩
  ·
    have hfr : C.IsFrac ([] ++ u ++ c) := by rw [List.nil_append, ← hu']; exact hM'.1
    have hc := (hM.2 [] c P S' (by simp) hS hfr).2
    subst hc
    simp at hu' hS
    exact ⟨rfl, hu'.symm, hS⟩
  · have hfr : C.IsFrac ([] ++ u' ++ c) := by rw [List.nil_append, ← hu]; exact hM.1
    have hc := (hM'.2 [] c P S (by simp) hS' hfr).2
    subst hc
    simp at hu hS'
    exact ⟨rfl, hu, hS'.symm⟩

end Positions

theorem ofWord_cutAux [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) :
    ∀ (O : List (ι × OccData α)) (pre W : List α),
      (∀ p ∈ O, OccOK C (pre ++ W) p.2) →
      O.Pairwise (fun p q => p.2.P.length < q.2.P.length) →
      (O.map (fun p => p.1)).Nodup →
      (∀ p ∈ O.head?, pre.length ≤ p.2.P.length) →
      ∃ g t, W = g ++ flat t ∧ t.map (fun p => p.1) = O.map (fun p => p.1) ∧
        InitG C pre g t ∧
        (∀ p ∈ O.head?, pre.length + g.length =
          p.2.P.length + (C.S * p.2.a.length + (C.τ + 1) * p.2.a.length)) ∧
        (∀ p ∈ O, ∃ x k y, p.2.u = x ++ k ++ y ∧
          OccAux C p.1 p.2.P x k y p.2.S p.2.a pre g t) := by
  intro O
  induction O with
  | nil =>
    intro pre W _ _ _ _
    exact ⟨W, [], by simp [flat], rfl, by simp only [InitG], by simp, by simp⟩
  | cons p O ih =>
    obtain ⟨ℓ, o⟩ := p
    intro pre W hok hsort hnodup hhead
    have hnd' := List.nodup_cons.mp hnodup
    have hoko : OccOK C (pre ++ W) o := hok (ℓ, o) (by simp)
    obtain ⟨hA, hM, ha, hv, hlow, hhigh⟩ := hoko
    have hpl : pre.length ≤ o.P.length := hhead (ℓ, o) (by simp)
    have hfa := RankCtx.IsCompl.fracPower hv
    have hal := (hC.root_primitive o.a ha).length_pos
    have e5 : (2 * C.S + 3 * C.τ + 3) * o.a.length =
        2 * (C.S * o.a.length + (C.τ + 1) * o.a.length) + (C.τ + 1) * o.a.length := by ring
    obtain ⟨x, k, y, hu, hxl, hyl⟩ :=
      split3 o.u (C.S * o.a.length + (C.τ + 1) * o.a.length) (by omega)
    have hpp : pre <+: o.P := by
      have h1 : pre <+: pre ++ W := List.prefix_append _ _
      have h2 : o.P <+: pre ++ W := by
        rw [hA, List.append_assoc]
        exact List.prefix_append _ _
      exact List.prefix_of_prefix_length_le h1 h2 hpl
    obtain ⟨d, hd⟩ := hpp
    have hdl := congrArg List.length hd
    rw [List.length_append] at hdl
    have hW : W = d ++ o.u ++ o.S := by
      have h3 : pre ++ W = pre ++ (d ++ o.u ++ o.S) := by
        rw [hA, ← hd]
        simp [List.append_assoc]
      exact List.append_cancel_left h3
    have hul := congrArg List.length hu
    simp only [List.length_append] at hul
    have hkl : (C.τ + 1) * o.a.length ≤ k.length := by omega
    have hword : (pre ++ (d ++ x) ++ k) ++ (y ++ o.S) = pre ++ W := by
      rw [hW, hu]
      simp [List.append_assoc]
    have hprel : (pre ++ (d ++ x) ++ k).length = o.P.length + x.length + k.length := by
      rw [← hd]
      simp only [List.length_append]
      omega
    have hnext : ∀ p ∈ O,
        o.P.length + o.u.length ≤ p.2.P.length + (C.S * o.a.length + (C.τ + 1) * o.a.length) ∧
        o.P.length + o.u.length ≤
          p.2.P.length + (C.S * p.2.a.length + (C.τ + 1) * p.2.a.length) := by
      intro p hpO
      obtain ⟨hA₂, hM₂, ha₂, hv₂, -, -⟩ := hok p (List.mem_cons_of_mem _ hpO)
      have hlt : o.P.length < p.2.P.length := (List.pairwise_cons.mp hsort).1 p hpO
      have hov := hC.occ_overlap (hA.symm.trans hA₂) hM ha hfa hM₂ ha₂
        (RankCtx.IsCompl.fracPower hv₂) hlt
      have h4 : (C.τ + 1) * min o.a.length p.2.a.length ≤ (C.τ + 1) * o.a.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
      have h5 : (C.τ + 1) * min o.a.length p.2.a.length ≤ (C.τ + 1) * p.2.a.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
      constructor <;> omega
    obtain ⟨g', t', hW', hlab, hinit, hheadout, hocc⟩ := ih (pre ++ (d ++ x) ++ k) (y ++ o.S)
      (by
        intro p hp
        rw [hword]
        exact hok p (List.mem_cons_of_mem _ hp))
      (List.Pairwise.of_cons hsort) hnd'.2
      (by
        intro p hp
        have h6 := (hnext p (List.mem_of_mem_head? hp)).1
        rw [hprel]
        omega)
    refine ⟨d ++ x, (ℓ, k, g') :: t', ?_, ?_, ?_, ?_, ?_⟩
    · have e : flat ((ℓ, k, g') :: t') = k ++ (y ++ o.S) := by
        rw [hW']
        simp [flat, List.append_assoc]
      rw [e, hW, hu]
      simp [List.append_assoc]
    · simp [hlab]
    · simp only [InitG]
      refine ⟨⟨x, y, o.P, o.S, o.a, o.v, ?_, hW'.symm, ?_, ha, ?_, hkl, ?_,
        fun _ => ⟨by omega, ⟨d, rfl⟩⟩, ?_⟩, hinit⟩
      · rw [← hd]
        simp [List.append_assoc]
      · rw [← hu]
        exact hM
      · rw [← hu]
        exact hv
      · rw [← hu]
        exact hhigh
      · intro ht'
        refine ⟨by omega, ?_⟩
        rcases O with _ | ⟨p₂, O''⟩
        · simp at hlab
          exact absurd hlab ht'
        · have h7 := hheadout p₂ (by simp)
          have h8 := (hnext p₂ (by simp)).2
          have h1 : y <+: y ++ o.S := List.prefix_append _ _
          have h2 : g' <+: y ++ o.S := by
            rw [hW']
            exact List.prefix_append _ _
          exact List.prefix_of_prefix_length_le h1 h2 (by omega)
    · intro p hp
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      subst hp
      simp only [List.length_append]
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with e | hpO
      · subst e
        refine ⟨x, k, y, hu, ?_⟩
        show OccAux C ℓ o.P x k y o.S o.a pre (d ++ x) ((ℓ, k, g') :: t')
        rw [occAux_head]
        refine ⟨?_, rfl, hW'.symm, ?_, ha, ?_, hkl⟩
        · rw [← hd]
          simp [List.append_assoc]
        · rw [← hu]
          exact hM
        · rw [← hu]
          exact hfa
      · obtain ⟨x', k', y', hu', h'⟩ := hocc p hpO
        have hne : ℓ ≠ p.1 := by
          intro e
          apply hnd'.1
          exact List.mem_map.mpr ⟨p, hpO, e.symm⟩
        refine ⟨x', k', y', hu', ?_⟩
        rw [occAux_tail C hne]
        exact h'

def RankCtx.semiDepth (C : RankCtx α) (θ : ℕ) : ℕ :=
  min (5 * C.S + 3 * C.τ + 5) (max (4 * C.S + 3 * C.τ + 4) (θ + 2 * C.S))

theorem RankCtx.semiDepth_ge (C : RankCtx α) (θ : ℕ) :
    4 * C.S + 3 * C.τ + 4 ≤ C.semiDepth θ := by
  unfold RankCtx.semiDepth; omega

theorem RankCtx.semiDepth_ge_θ (C : RankCtx α) {θ : ℕ} (hθ : θ ≤ 3 * C.S + 3 * C.τ + 5) :
    θ + 2 * C.S ≤ C.semiDepth θ := by
  unfold RankCtx.semiDepth; omega

theorem RankCtx.semiDepth_eq (C : RankCtx α) {θ : ℕ} (hθ : θ ≤ 2 * C.S + 3 * C.τ + 4) :
    C.semiDepth θ = 4 * C.S + 3 * C.τ + 4 := by
  unfold RankCtx.semiDepth; omega

structure RankCtx.WordHyp (C : RankCtx α) (θ : ℕ) (A : List α) : Prop where
  can : A ∈ C.Can
  θ_low : 2 * C.S + 3 * C.τ + 3 ≤ θ
  semi : C.SemiCanAbove θ (C.semiDepth θ) A
  S_pos : 1 ≤ C.S
  S_le : C.S ≤ C.τ + 1
  τ_le : C.τ ≤ 2 * C.S + 2

theorem RankCtx.SemiCanAbove.mono {C : RankCtx α} {θ d d' : ℕ} {A : List α}
    (h : C.SemiCanAbove θ d A) (hd : d' ≤ d) : C.SemiCanAbove θ d' A := by
  intro P u S a hA hM ha hf hθ
  have h1 := h P u S a hA hM ha hf hθ
  have h2 : d' * a.length ≤ d * a.length := Nat.mul_le_mul_right _ hd
  omega

theorem RankCtx.LongOcc.occData {C : RankCtx α} (hC : C.Axioms) {θ : ℕ} {A P u S : List α}
    (hθ : 2 * C.S + 3 * C.τ + 3 ≤ θ) (hB : C.SemiCanAbove θ (4 * C.S + 3 * C.τ + 4) A)
    (h : C.LongOcc θ A P u S) : ∃ a v, OccOK C A ⟨P, u, S, a, v⟩ := by
  obtain ⟨hA, hM, a, ha, hfa, hθa⟩ := h
  have hb := hB P u S a hA hM ha hfa hθa
  have h2 : (2 * C.S + 3 * C.τ + 3) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ hθ
  obtain ⟨a', ha', hal, v, hv⟩ := hC.exists_compl ha hfa (by omega)
  refine ⟨a', v, hA, hM, ha', hv, ?_, ?_⟩
  · show (2 * C.S + 3 * C.τ + 3) * a'.length ≤ u.length
    rw [hal]
    omega
  · show u.length + (4 * C.S + 3 * C.τ + 4) * a'.length ≤ C.n * a'.length
    rw [hal]
    exact hb

theorem ofWord_exists_family {C : RankCtx α} (hC : C.Axioms) {θ : ℕ} {A : List α}
    (hθ : 2 * C.S + 3 * C.τ + 3 ≤ θ) (hB : C.SemiCanAbove θ (4 * C.S + 3 * C.τ + 4) A) :
    ∀ L : List ℕ, (∀ i ∈ L, i ∈ C.longStarts θ A) →
      ∃ O : List (ℕ × OccData α), O.map (fun p => p.1) = L ∧
        ∀ p ∈ O, OccOK C A p.2 ∧ p.2.P.length = p.1 ∧ C.LongOcc θ A p.2.P p.2.u p.2.S := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨[], rfl, by simp⟩
  | cons i L ih =>
    intro hL
    obtain ⟨O, hO, hOk⟩ := ih (fun j hj => hL j (List.mem_cons_of_mem _ hj))
    obtain ⟨hi, u, S, hlong⟩ := RankCtx.mem_longStarts.mp (hL i (by simp))
    obtain ⟨a, v, hok⟩ := hlong.occData hC hθ hB
    refine ⟨(i, ⟨A.take i, u, S, a, v⟩) :: O, by simp [hO], ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with e | hp'
    · subst e
      refine ⟨hok, ?_, hlong⟩
      show (A.take i).length = i
      simp only [List.length_take]
      omega
    · exact hOk p hp'

def OfWordSpec (C : RankCtx α) (θ : ℕ) (A : List α) (s : TState ℕ α) : Prop :=
  s.word = A ∧ s.labels = C.longStarts θ A ∧ s.InitG C ∧
    ∀ i ∈ C.longStarts θ A, ∃ P u S x k y b, C.LongOcc θ A P u S ∧ P.length = i ∧
      u = x ++ k ++ y ∧ s.Occ C i P x k y S b

theorem ofWord_exists_spec {C : RankCtx α} (hC : C.Axioms) {θ : ℕ} {A : List α}
    (hA : A ∈ C.Can) (hθ : 2 * C.S + 3 * C.τ + 3 ≤ θ)
    (hB : C.SemiCanAbove θ (4 * C.S + 3 * C.τ + 4) A) : ∃ s, OfWordSpec C θ A s := by
  obtain ⟨O, hO, hOk⟩ := ofWord_exists_family hC hθ hB (C.longStarts θ A) (fun i hi => hi)
  have hsort : O.Pairwise (fun p q => p.2.P.length < q.2.P.length) := by
    have h1 : (O.map (fun p => p.1)).Pairwise (· < ·) := by
      rw [hO]
      exact C.longStarts_sorted θ A
    rw [List.pairwise_map] at h1
    exact h1.imp_of_mem (fun {p q} hp hq h => by rw [(hOk p hp).2.1, (hOk q hq).2.1]; exact h)
  have hnd : (O.map (fun p => p.1)).Nodup := by
    rw [hO]
    exact C.longStarts_nodup θ A
  obtain ⟨g, t, hW, hlab, hinit, -, hocc⟩ := ofWord_cutAux hC O [] A
    (by intro p hp; rw [List.nil_append]; exact (hOk p hp).1) hsort hnd (by intro p _; simp)
  refine ⟨⟨g, t⟩, hW.symm, ?_, ?_, ?_⟩
  · show t.map (fun p => p.1) = _
    rw [hlab, hO]
  · refine ⟨?_, hinit⟩
    show g ++ flat t ∈ C.Can
    rw [← hW]
    exact hA
  · intro i hi
    rw [← hO] at hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    obtain ⟨x, k, y, hu, h⟩ := hocc p hp
    exact ⟨p.2.P, p.2.u, p.2.S, x, k, y, p.2.a, (hOk p hp).2.2, (hOk p hp).2.1, hu, h⟩

open Classical in
noncomputable def TState.ofWord (C : RankCtx α) (θ : ℕ) (A : List α) : TState ℕ α :=
  if h : ∃ s, OfWordSpec C θ A s then h.choose else ⟨A, []⟩

theorem RankCtx.WordHyp.of_semiCan {C : RankCtx α} {θ : ℕ} {A : List α} (hA : A ∈ C.Can)
    (hθ : 2 * C.S + 3 * C.τ + 3 ≤ θ) (hsemi : C.SemiCan (C.semiDepth θ) A)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2) : C.WordHyp θ A :=
  ⟨hA, hθ, hsemi.above θ, hS1, hSle, hτS⟩

theorem RankCtx.wordHyp_art {C : RankCtx α} {A : List α} (hS : C.S = C.τ) (hτ : 1 ≤ C.τ)
    (hA : A ∈ C.Can) (hsemi : C.SemiCan (7 * C.τ + 4) A) : C.WordHyp (5 * C.τ + 3) A := by
  have e : C.semiDepth (5 * C.τ + 3) = 7 * C.τ + 4 := by
    rw [C.semiDepth_eq (by rw [hS]; omega), hS]; ring
  refine RankCtx.WordHyp.of_semiCan hA (by rw [hS]; omega) (by rw [e]; exact hsemi)
    (by omega) (by omega) (by omega)

section OfWord

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem TState.ofWord_word (C : RankCtx α) (θ : ℕ) (A : List α) :
    (TState.ofWord C θ A).word = A := by
  unfold TState.ofWord
  split
  · next h => exact h.choose_spec.1
  · simp [TState.word, flat]

theorem RankCtx.WordHyp.semi' (H : C.WordHyp θ A) :
    C.SemiCanAbove θ (4 * C.S + 3 * C.τ + 4) A :=
  H.semi.mono (C.semiDepth_ge θ)

theorem RankCtx.WordHyp.semiθ (H : C.WordHyp θ A) (hθ : θ ≤ 3 * C.S + 3 * C.τ + 5) :
    C.SemiCanAbove θ (θ + 2 * C.S) A :=
  H.semi.mono (C.semiDepth_ge_θ hθ)

theorem TState.ofWord_spec (hC : C.Axioms) (H : C.WordHyp θ A) :
    OfWordSpec C θ A (TState.ofWord C θ A) := by
  have h := ofWord_exists_spec hC H.can H.θ_low H.semi'
  unfold TState.ofWord
  split
  · next h' => exact h'.choose_spec
  · next h' => exact absurd h h'

theorem TState.ofWord_labels (hC : C.Axioms) (H : C.WordHyp θ A) :
    (TState.ofWord C θ A).labels = C.longStarts θ A :=
  (TState.ofWord_spec hC H).2.1

theorem TState.ofWord_nodup (hC : C.Axioms) (H : C.WordHyp θ A) :
    (TState.ofWord C θ A).labels.Nodup := by
  rw [TState.ofWord_labels hC H]
  exact C.longStarts_nodup θ A

theorem TState.ofWord_sorted (hC : C.Axioms) (H : C.WordHyp θ A) :
    (TState.ofWord C θ A).labels.Pairwise (· < ·) := by
  rw [TState.ofWord_labels hC H]
  exact C.longStarts_sorted θ A

theorem TState.ofWord_initG (hC : C.Axioms) (H : C.WordHyp θ A) :
    (TState.ofWord C θ A).InitG C :=
  (TState.ofWord_spec hC H).2.2.1

theorem TState.ofWord_invG (hC : C.Axioms) (H : C.WordHyp θ A) :
    (TState.ofWord C θ A).InvG C :=
  (TState.ofWord C θ A).invG_of_initG hC (TState.ofWord_initG hC H)

theorem TState.ofWord_occ (hC : C.Axioms) (H : C.WordHyp θ A) {m : ℕ}
    {P x k y S b : List α} (h : (TState.ofWord C θ A).Occ C m P x k y S b) :
    P.length = m ∧ C.LongOcc θ A P (x ++ k ++ y) S := by
  have hm : m ∈ (TState.ofWord C θ A).labels := occAux_mem _ _ _ h
  rw [TState.ofWord_labels hC H] at hm
  obtain ⟨P', u', S', x', k', y', b', hlong, hl, hu, h'⟩ := (TState.ofWord_spec hC H).2.2.2 m hm
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique hC h h'
  subst e1 e2 e3 e4 e5
  rw [← hu]
  exact ⟨hl, hlong⟩

theorem TState.ofWord_occ_of_long (hC : C.Axioms) (H : C.WordHyp θ A) {P u S : List α}
    (h : C.LongOcc θ A P u S) :
    P.length ∈ (TState.ofWord C θ A).labels ∧
      ∃ x k y b, u = x ++ k ++ y ∧ (TState.ofWord C θ A).Occ C P.length P x k y S b := by
  have hm := h.mem_longStarts
  refine ⟨by rw [TState.ofWord_labels hC H]; exact hm, ?_⟩
  obtain ⟨P', u', S', x', k', y', b', hlong, hl, hu, h'⟩ :=
    (TState.ofWord_spec hC H).2.2.2 P.length hm
  obtain ⟨e1, e2, e3⟩ := C.maxOcc_eq_of_start hlong.1 h.1 hlong.2.1 h.2.1 hl
  subst e1 e2 e3
  exact ⟨x', k', y', b', hu, h'⟩

theorem TState.ofWord_bounded (hC : C.Axioms) (H : C.WordHyp θ A) :
    (TState.ofWord C θ A).Bounded C := by
  intro m _ P x k y S b ho
  obtain ⟨-, hlong⟩ := TState.ofWord_occ hC H ho
  obtain ⟨hA, hM, a₀, ha₀, hfa₀, hθa⟩ := hlong
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have e : a₀.length = b.length := hC.root_length_eq hb ha₀ (RankCtx.fracPower_core hfb)
    (RankCtx.fracPower_core hfa₀) hkb
  rw [e] at hθa
  exact (H.semi'.mono (d' := 4 * C.S + 3 * C.τ + 3) (by omega)) P (x ++ k ++ y) S b hA hM hb hfb hθa

theorem TState.ofWord_run_perm (hC : C.Axioms) (H : C.WordHyp θ A) {l₁ l₂ : List ℕ}
    (h : l₁.Perm l₂) (hnd : l₁.Nodup) :
    (TState.ofWord C θ A).run C l₁ = (TState.ofWord C θ A).run C l₂ :=
  TState.run_perm_of_initG hC H.S_pos H.S_le H.τ_le h hnd _ (TState.ofWord_initG hC H)

end OfWord

theorem ofWord_succOf_lt {a b : ℕ} :
    ∀ L : List ℕ, L.Pairwise (· < ·) → succOf a L = some b → a < b := by
  intro L
  induction L with
  | nil =>
    intro _ h
    simp [succOf] at h
  | cons c L ih =>
    intro hs h
    rw [List.pairwise_cons] at hs
    by_cases hc : c = a
    · subst hc
      rw [succOf_cons_self] at h
      exact hs.1 b (List.mem_of_mem_head? h)
    · rw [succOf_cons_ne hc] at h
      exact ih hs.2 h

theorem ofWord_succOf_of_sorted {a b : ℕ} :
    ∀ L : List ℕ, L.Pairwise (· < ·) → a ∈ L → b ∈ L → a < b →
      (∀ c ∈ L, a < c → b ≤ c) → succOf a L = some b := by
  intro L
  induction L with
  | nil =>
    intro _ ha
    simp at ha
  | cons c L ih =>
    intro hs ha hb hab hmin
    rw [List.pairwise_cons] at hs
    by_cases hc : c = a
    · subst hc
      rw [succOf_cons_self]
      have hbL : b ∈ L := by
        rcases List.mem_cons.mp hb with e | e
        · omega
        · exact e
      cases L with
      | nil => simp at hbL
      | cons d L' =>
        rw [List.head?_cons, Option.some.injEq]
        have hd1 : c < d := hs.1 d (by simp)
        have hd2 : b ≤ d := hmin d (by simp) hd1
        rcases List.mem_cons.mp hbL with e | e
        · exact e.symm
        · have : d < b := (List.pairwise_cons.mp hs.2).1 b e
          omega
    · rw [succOf_cons_ne hc]
      have haL : a ∈ L := by
        rcases List.mem_cons.mp ha with e | e
        · exact absurd e.symm hc
        · exact e
      have hbL : b ∈ L := by
        rcases List.mem_cons.mp hb with e | e
        · exfalso
          subst e
          have := hs.1 a haL
          omega
        · exact e
      exact ih hs.2 haL hbL hab (fun c' hc' => hmin c' (List.mem_cons_of_mem _ hc'))

theorem TState.adjacent_of_essNonIso [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C)
    {a₀ a₁ : ι} (h0 : a₀ ∈ s.labels) (h1 : a₁ ∈ s.labels) (hne : a₀ ≠ a₁)
    (hE : s.EssNonIso C a₀ a₁) :
    succOf a₀ s.labels = some a₁ ∨ succOf a₁ s.labels = some a₀ := by
  by_contra hadj
  have hA : succOf a₀ s.labels ≠ some a₁ := fun h => hadj (Or.inl h)
  have hB : succOf a₁ s.labels ≠ some a₀ := fun h => hadj (Or.inr h)
  have key : ∀ t u, t ∈ s.labels → u ∈ s.labels → u ≠ t → succOf u s.labels ≠ some t →
      succOf t s.labels ≠ some u → ∀ ρ : List ι, ρ.Nodup → (∀ c ∈ ρ, c ∈ s.labels) →
      ∀ z z' B B', s.Side C ρ t z B → s.Side C (toggle u ρ) t z' B' → z = z' := by
    intro t u ht hu hut hut1 hut2 ρ hρ hρl z z' B B' hz hz'
    have hρ' : (toggle u ρ).Nodup := toggle_nodup hρ
    have hρl' : ∀ c ∈ toggle u ρ, c ∈ s.labels := by
      intro c hc
      rcases mem_of_mem_toggle hc with e | e
      · rw [e]
        exact hu
      · exact hρl c e
    obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs ht
    have hL : (∃ m ∈ ρ, succOf m s.labels = some t) ↔
        (∃ m ∈ toggle u ρ, succOf m s.labels = some t) := by
      constructor
      · rintro ⟨m, hm, hmt⟩
        have hmu : m ≠ u := fun e => hut1 (e ▸ hmt)
        exact ⟨m, (mem_toggle_of_ne hmu).mpr hm, hmt⟩
      · rintro ⟨m, hm, hmt⟩
        have hmu : m ≠ u := fun e => hut1 (e ▸ hmt)
        exact ⟨m, (mem_toggle_of_ne hmu).mp hm, hmt⟩
    have hR : (∃ m ∈ ρ, succOf t s.labels = some m) ↔
        (∃ m ∈ toggle u ρ, succOf t s.labels = some m) := by
      constructor
      · rintro ⟨m, hm, hmt⟩
        have hmu : m ≠ u := fun e => hut2 (e ▸ hmt)
        exact ⟨m, (mem_toggle_of_ne hmu).mpr hm, hmt⟩
      · rintro ⟨m, hm, hmt⟩
        have hmu : m ≠ u := fun e => hut2 (e ▸ hmt)
        exact ⟨m, (mem_toggle_of_ne hmu).mp hm, hmt⟩
    have hlen := (TState.side_congr hC hS1 hSle hτS hs hnd hρ hρ' hρl hρl'
      (mem_toggle_of_ne (Ne.symm hut)).symm hL hR ho (hBd t ht P x k y S b ho)
      (TState.nbBound_of_bounded hBd t) hz hz').2
    by_cases huρ : u ∈ ρ
    · have hu' : u ∉ toggle u ρ := fun h => (mem_toggle_self hρ).mp h huρ
      exact (TState.side_eq_of_len hC hS1 hSle hτS hs hnd hBd ht hut hρ' hρ hρl' hρl
        (fun c hc => mem_toggle_of_ne hc) hu' huρ hz' hz hlen.symm).symm
    · have hu' : u ∈ toggle u ρ := (mem_toggle_self hρ).mpr huρ
      exact TState.side_eq_of_len hC hS1 hSle hτS hs hnd hBd ht hut hρ hρ' hρl hρl'
        (fun c hc => (mem_toggle_of_ne hc).symm) huρ hu' hz hz' hlen
  obtain ⟨ρ, hρ, hρs, hcase⟩ := hE
  have hρl : ∀ c ∈ ρ, c ∈ s.labels := by
    intro c hc
    rcases hρs c hc with e | e
    · rw [e]
      exact h0
    · rw [e]
      exact h1
  rcases hcase with ⟨z, z', B, B', hz, hz', hzz⟩ | ⟨z, z', B, B', hz, hz', hzz⟩
  · exact hzz (key a₁ a₀ h1 h0 hne hA hB ρ hρ hρl z z' B B' hz hz')
  · exact hzz (key a₀ a₁ h0 h1 (Ne.symm hne) hB hA ρ hρ hρl z z' B B' hz hz')

def RankCtx.TurnStep (C : RankCtx α) (X Y : List α) : Prop :=
  ∃ P u S a v, X = P ++ u ++ S ∧ C.MaxOcc P u S ∧ a ∈ C.Root ∧ C.IsCompl a u v ∧
    (C.τ + 1) * a.length ≤ u.length ∧ Y = C.can (P ++ v ++ S)

theorem ofWord_occAux_compl [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {m : ι}
    {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool),
      InvG C pre g yp cl t → OccAux C m P x k y S b pre g t →
      ∃ a ∈ C.Root, ∃ v, C.IsCompl a (x ++ k ++ y) v := by
  intro t
  induction t with
  | nil =>
    intro pre g yp cl _ h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g yp cl hinv h
    simp only [InvG] at hinv
    obtain ⟨xc, yc, cr, hcore, -, -, -, -, hi⟩ := hinv
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at h
      obtain ⟨hP, hk, hS, hM, hb, hfb, hkb⟩ := h
      subst hk
      obtain ⟨ex, ey⟩ := hC.coreG_occ_eq hcore hP hS hM hb hfb hkb
      obtain ⟨P₁, S₁, a, v, -, -, -, ha, hv, -, -⟩ := hcore
      subst ex ey
      exact ⟨a, ha, v, hv⟩
    · rw [occAux_tail C hℓ] at h
      exact ih _ _ _ _ hi h

theorem TState.run_turns [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2) :
    ∀ (σ : List ι) (s : TState ι α), s.InvG C →
      Relation.ReflTransGen C.TurnStep s.word (s.run C σ).word := by
  intro σ
  induction σ with
  | nil =>
    intro s _
    exact Relation.ReflTransGen.refl
  | cons ℓ σ ih =>
    intro s hs
    have hstep : Relation.ReflTransGen C.TurnStep s.word (s.step C ℓ).word := by
      by_cases hl : ℓ ∈ s.labels
      · obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hl
        obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
        obtain ⟨yp, cl, hi⟩ := hs.2
        obtain ⟨a, ha, v, hv⟩ := ofWord_occAux_compl hC _ _ _ _ _ hi ho
        have hal : a.length = b.length := hC.root_length_eq hb ha (RankCtx.fracPower_core hfb)
          (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv)) hkb
        have hw := TState.step_word_of_occ hC hS1 hSle hτS s hs ho ha hv
        refine Relation.ReflTransGen.single ⟨P, x ++ k ++ y, S, a, v, TState.occ_word ho, hM, ha,
          hv, ?_, hw⟩
        rw [hal]
        simp only [List.length_append]
        omega
      · rw [TState.step_of_not_mem C ℓ s hl]
    exact hstep.trans (ih (s.step C ℓ) (TState.invG_step hC hS1 hSle hτS ℓ s hs))

section Words

variable {C : RankCtx α} {θ : ℕ} {A : List α}

noncomputable def RankCtx.canCfgW (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tie : ℕ → Bool)
    (A : List α) : List ℕ :=
  ((TState.ofWord C θ A).sys C).canCfg lam m tie

noncomputable def RankCtx.canR (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tie : ℕ → Bool)
    (A : List α) : List α :=
  TState.canWord C (TState.ofWord C θ A) lam m tie

theorem RankCtx.canR_eq (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tie : ℕ → Bool)
    (A : List α) :
    C.canR θ lam m tie A = ((TState.ofWord C θ A).run C (C.canCfgW θ lam m tie A)).word :=
  rfl

theorem RankCtx.canR_turns (hC : C.Axioms) (H : C.WordHyp θ A) (lam m : ℕ → ℕ)
    (tie : ℕ → Bool) : Relation.ReflTransGen C.TurnStep A (C.canR θ lam m tie A) := by
  have h := TState.run_turns hC H.S_pos H.S_le H.τ_le (C.canCfgW θ lam m tie A)
    (TState.ofWord C θ A) (TState.ofWord_invG hC H)
  rw [TState.ofWord_word] at h
  exact h

theorem RankCtx.canR_mem (hC : C.Axioms) (H : C.WordHyp θ A) (lam m : ℕ → ℕ)
    (tie : ℕ → Bool) : C.canR θ lam m tie A ∈ C.Can :=
  (TState.invG_run hC H.S_pos H.S_le H.τ_le _ _ (TState.ofWord_invG hC H)).1

def RankCtx.Gap519New (C : RankCtx α) (θ G : ℕ) (lam m : ℕ → ℕ) (tie : ℕ → Bool)
    (A : List α) : Prop :=
  ∀ Pw w Sw c, C.canR θ lam m tie A = Pw ++ w ++ Sw → C.MaxOcc Pw w Sw → c ∈ C.Root →
    FracPower c w → C.n * c.length + G * c.length ≤ 2 * w.length →
    ∃ a ∈ (TState.ofWord C θ A).labels,
      (TState.ofWord C θ A).Side C (C.canCfgW θ lam m tie A) a w c.length

theorem RankCtx.lemma_5_19_word (hC : C.Axioms) (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) (tie : ℕ → Bool) {G : ℕ}
    (hG : 4 * C.S + 2 * C.τ + 2 ≤ G)
    (gap_5_Broad_new : C.Gap519New θ G lam m tie A) :
    C.canR θ lam m tie A ∈ C.Can ∧
      ∀ Pw w Sw c, C.canR θ lam m tie A = Pw ++ w ++ Sw → C.MaxOcc Pw w Sw → c ∈ C.Root →
        FracPower c w → 2 * w.length < C.n * c.length + G * c.length := by
  refine ⟨C.canR_mem hC H lam m tie, ?_⟩
  intro Pw w Sw c hW hM hc hf
  by_contra hcon
  obtain ⟨a, ha, hside⟩ := gap_5_Broad_new Pw w Sw c hW hM hc hf (by omega)
  have := TState.lemma_5_19 hC H.S_pos H.S_le H.τ_le (TState.ofWord_invG hC H)
    (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H) hlam tie ha hside
  have hG' := Nat.mul_le_mul_right c.length hG
  have e : (4 * C.S + 2 * C.τ + 2) * c.length =
      2 * C.S * c.length + 2 * ((C.S + C.τ + 1) * c.length) := by ring
  omega

end Words

section Lemma52

variable {C : RankCtx α}

def RankCtx.TauFree (C : RankCtx α) (D : List α) : Prop :=
  ∀ a ∈ C.Root, ¬ ((List.replicate C.τ a).flatten <:+: D)

def RankCtx.StrongIsoIn (C : RankCtx α) (G : List α) : Prop :=
  ∃ a ∈ C.Root, ∃ b ∈ C.Root, ∃ d ∈ C.Root, ∃ M₁ M₂,
    (List.replicate C.τ a).flatten ++ M₁ ++ (List.replicate C.τ b).flatten ++ M₂ ++
      (List.replicate C.τ d).flatten <:+: G

theorem RankCtx.Axioms.pow_prefix_of_frac (hC : C.Axioms) {c w : List α} (hc : c ∈ C.Root)
    (hw : FracPower c w) {N : ℕ} (hl : N * c.length ≤ w.length) :
    ∃ c' ∈ C.Root, (List.replicate N c').flatten <+: w := by
  have hal := (hC.root_primitive c hc).length_pos
  obtain ⟨ρ, hρ⟩ := hw.letters
  have hl' : (c.rotate ρ).length = c.length := List.length_rotate _ _
  have hpre : w <+: (List.replicate w.length (c.rotate ρ)).flatten :=
    prefix_pow_of_letters (by rw [hl']; exact hal)
      (fun i hi => by rw [hρ i hi, pw_rotate hal])
  have h2 : N * 1 ≤ N * c.length := Nat.mul_le_mul_left _ hal
  have hτk : N ≤ w.length := by omega
  have hp1 : (List.replicate N (c.rotate ρ)).flatten <+:
      (List.replicate w.length (c.rotate ρ)).flatten := by
    obtain ⟨d, hd⟩ : ∃ d, w.length = N + d := ⟨w.length - N, by omega⟩
    rw [hd, flatten_replicate_add]
    exact List.prefix_append _ _
  have hlen : (List.replicate N (c.rotate ρ)).flatten.length ≤ w.length := by
    rw [length_flatten_replicate, hl']
    omega
  exact ⟨c.rotate ρ, hC.root_rotate c hc ρ, List.prefix_of_prefix_length_le hp1 hpre hlen⟩

theorem RankCtx.Axioms.frac_lt_of_tauFree (hC : C.Axioms) {D w c : List α} (hD : C.TauFree D)
    (hc : c ∈ C.Root) (hw : FracPower c w) (hwD : w <:+: D) : w.length < C.τ * c.length := by
  by_contra h
  obtain ⟨c', hc', hp⟩ := hC.pow_prefix_of_frac hc hw (N := C.τ) (by omega)
  exact hD c' hc' (hp.isInfix.trans hwD)

theorem RankCtx.Axioms.frac_lt_of_not_strongIso (hC : C.Axioms) {G w c : List α}
    (hG : ¬ C.StrongIsoIn G) (hc : c ∈ C.Root) (hw : FracPower c w) (hwG : w <:+: G) :
    w.length < 3 * (C.τ * c.length) := by
  by_contra h
  have e : 3 * (C.τ * c.length) = (C.τ + C.τ + C.τ) * c.length := by ring
  obtain ⟨c', hc', hp⟩ := hC.pow_prefix_of_frac hc hw (N := C.τ + C.τ + C.τ) (by omega)
  apply hG
  refine ⟨c', hc', c', hc', c', hc', [], [], ?_⟩
  have e2 : (List.replicate C.τ c').flatten ++ [] ++ (List.replicate C.τ c').flatten ++ [] ++
      (List.replicate C.τ c').flatten = (List.replicate (C.τ + C.τ + C.τ) c').flatten := by
    rw [flatten_replicate_add, flatten_replicate_add]
    simp
  rw [e2]
  exact hp.isInfix.trans hwG

theorem ofWord_infix_take {W X w Y : List α} {s : ℕ} (h : W = X ++ w ++ Y)
    (hs : X.length + w.length ≤ s) : w <:+: W.take s := by
  subst h
  rw [List.take_append,
    List.take_of_length_le (by simp only [List.length_append]; omega)]
  exact ⟨X, _, rfl⟩

theorem ofWord_infix_window {W X w Y : List α} {e s : ℕ} (h : W = X ++ w ++ Y) (he : e ≤ X.length)
    (hs : X.length + w.length ≤ s) : w <:+: (W.drop e).take (s - e) := by
  have h2 : W.drop e = X.drop e ++ w ++ Y := by
    rw [h, List.append_assoc, List.append_assoc, List.drop_append_of_le_length he]
  exact ofWord_infix_take h2 (by rw [List.length_drop]; omega)

theorem ofWord_frac_piece {W Pu u Su c : List α} (hW : W = Pu ++ u ++ Su) (hf : FracPower c u)
    {x y : ℕ} (hx : Pu.length ≤ x) (hxy : x ≤ y) (hy : y ≤ Pu.length + u.length) :
    ∃ X w Y, W = X ++ w ++ Y ∧ X.length = x ∧ w.length = y - x ∧ FracPower c w := by
  refine ⟨Pu ++ u.take (x - Pu.length), (u.drop (x - Pu.length)).take (y - x),
    (u.drop (x - Pu.length)).drop (y - x) ++ Su, ?_, ?_, ?_, ?_⟩
  · have e1 : (u.drop (x - Pu.length)).take (y - x) ++ (u.drop (x - Pu.length)).drop (y - x) =
        u.drop (x - Pu.length) := List.take_append_drop _ _
    have e2 : u.take (x - Pu.length) ++ u.drop (x - Pu.length) = u := List.take_append_drop _ _
    rw [hW]
    calc Pu ++ u ++ Su = Pu ++ (u.take (x - Pu.length) ++ ((u.drop (x - Pu.length)).take (y - x) ++
          (u.drop (x - Pu.length)).drop (y - x))) ++ Su := by rw [e1, e2]
      _ = _ := by simp only [List.append_assoc]
  · simp only [List.length_append, List.length_take]
    omega
  · simp only [List.length_take, List.length_drop]
    omega
  · obtain ⟨N, hN⟩ := hf
    exact ⟨N, ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix).trans hN⟩

end Lemma52

end BurnsideOdd
