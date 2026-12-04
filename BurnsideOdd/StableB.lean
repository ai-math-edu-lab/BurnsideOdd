import BurnsideOdd.Stable

namespace BurnsideOdd

namespace Stb

open RankCtx

variable {α ι : Type*}

theorem shape_mem_of_solA [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {i : ι} (hil : i ∈ l) :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), SolA C l pre g t →
      pre ++ g ++ flat t ∈ C.Can → Shape C i pre g t ∧ turnWord C i pre g t ∈ C.Can := by
  intro t
  induction t with
  | nil =>
    intro pre g _ hcan
    refine ⟨by simp only [Shape], ?_⟩
    simpa [turnWord, flat] using hcan
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro pre g hs hcan
    simp only [SolA] at hs
    by_cases hℓ : ℓ = i
    · subst hℓ
      have tA := hs.2.1 hil
      refine ⟨by simp only [Shape, ↓reduceIte]; exact tA.shape hC, ?_⟩
      simp only [turnWord, ↓reduceIte]
      obtain ⟨P₁, x, y, S₁, c, v, -, -, -, -, -, -, -, -, -, -, -, hP, hS, hM, hc, hv, hkc, -⟩ := tA
      rw [hC.turnAt_eq ⟨hP, hS, hM, hc, hv⟩ hc (fracPower_core (IsCompl.fracPower hv)) hkc]
      exact hC.can_mem _
    · have hcan' : (pre ++ g ++ k) ++ G ++ flat t ∈ C.Can := by
        rw [flat_cons_assoc' pre g k G ℓ t]
        exact hcan
      obtain ⟨h1, h2⟩ := ih (pre ++ g ++ k) G hs.2.2 hcan'
      exact ⟨by simp only [Shape, hℓ, ↓reduceIte]; exact h1,
        by simp only [turnWord, hℓ, ↓reduceIte]; exact h2⟩

theorem word_step_mem [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {s : TState ι α} (hs : SolA C l [] s.head s.tail) (hA : s.word ∈ C.Can) {i : ι}
    (hil : i ∈ l) : (s.step C i).word ∈ C.Can := by
  have hcan : [] ++ s.head ++ flat s.tail ∈ C.Can := by simpa [TState.word] using hA
  obtain ⟨hsh, hmem⟩ := shape_mem_of_solA hC hil s.tail [] s.head hs hcan
  rw [TState.step_word C i s hsh]
  exact hmem

def preAt (pre g : List α) : List (ι × List α × List α) → List α
  | [] => pre
  | (_, k, G) :: t => preAt (pre ++ g ++ k) G t

def gapAt (g : List α) : List (ι × List α × List α) → List α
  | [] => g
  | (_, _, G) :: t => gapAt G t

theorem preAt_gapAt : ∀ (t : List (ι × List α × List α)) (pre g : List α),
    preAt pre g t ++ gapAt g t = pre ++ g ++ flat t := by
  intro t
  induction t with
  | nil => intro pre g; simp [preAt, gapAt, flat]
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro pre g
    simp only [preAt, gapAt]
    rw [ih]
    simp [flat, List.append_assoc]

theorem preAt_concat (ℓ : ι) (k G : List α) : ∀ (t : List (ι × List α × List α)) (pre g : List α),
    preAt pre g (t ++ [(ℓ, k, G)]) = preAt pre g t ++ gapAt g t ++ k := by
  intro t
  induction t with
  | nil => intro pre g; simp [preAt, gapAt]
  | cons p t ih =>
    obtain ⟨ℓ', k', G'⟩ := p
    intro pre g
    simp only [List.cons_append, preAt, gapAt]
    exact ih _ _

theorem gapAt_concat (ℓ : ι) (k G : List α) : ∀ (t : List (ι × List α × List α)) (g : List α),
    gapAt g (t ++ [(ℓ, k, G)]) = G := by
  intro t
  induction t with
  | nil => intro g; rfl
  | cons p t ih =>
    obtain ⟨ℓ', k', G'⟩ := p
    intro g
    simp only [List.cons_append, gapAt]
    exact ih _

theorem flat_append (t₁ t₂ : List (ι × List α × List α)) : flat (t₁ ++ t₂) = flat t₁ ++ flat t₂ := by
  induction t₁ with
  | nil => simp [flat]
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    simp [flat, ih, List.append_assoc]

theorem solA_split {C : RankCtx α} {l : List ι} :
    ∀ (t₁ t₂ : List (ι × List α × List α)) (pre g : List α),
      SolA C l pre g (t₁ ++ t₂) → SolA C l (preAt pre g t₁) (gapAt g t₁) t₂ := by
  intro t₁
  induction t₁ with
  | nil => intro t₂ pre g h; exact h
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro t₂ pre g h
    simp only [List.cons_append, SolA] at h
    exact ih t₂ _ _ h.2.2

theorem occAux_split [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α} :
    ∀ (t₁ t₂ : List (ι × List α × List α)) (pre g : List α), (∀ p ∈ t₁, p.1 ≠ m) →
      (OccAux C m P x k y S b pre g (t₁ ++ t₂) ↔
        OccAux C m P x k y S b (preAt pre g t₁) (gapAt g t₁) t₂) := by
  intro t₁
  induction t₁ with
  | nil => intro t₂ pre g _; exact Iff.rfl
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro t₂ pre g h
    have hℓ : ℓ ≠ m := h (ℓ, k', G) (by simp)
    rw [List.cons_append, occAux_tail C hℓ]
    exact ih t₂ _ _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem stepAux_split [DecidableEq ι] (C : RankCtx α) {i p : ι} (hpi : p ≠ i) (kp Gp k G : List α)
    (t₂ : List (ι × List α × List α)) :
    ∀ (t₀ : List (ι × List α × List α)) (pre g : List α), (∀ q ∈ t₀, q.1 ≠ i) →
      stepAux C i pre g (t₀ ++ (p, kp, Gp) :: (i, k, G) :: t₂) =
        (g, t₀ ++ (p, kp, gapOf C (preAt pre g t₀ ++ gapAt g t₀ ++ kp) Gp k G t₂) :: t₂) := by
  intro t₀
  induction t₀ with
  | nil =>
    intro pre g _
    simp only [List.nil_append, preAt, gapAt]
    rw [stepAux_tail C hpi, stepAux_head]
  | cons q t ih =>
    obtain ⟨ℓ, k', G'⟩ := q
    intro pre g h
    have hℓ : ℓ ≠ i := h (ℓ, k', G') (by simp)
    rw [List.cons_append, stepAux_tail C hℓ, ih _ _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp [preAt, gapAt]

theorem isoPos_of_pos {C : RankCtx α} {A P u S P' u' S' Q w R : List α}
    (hA1 : A = P ++ u ++ S) (hA2 : A = Q ++ w ++ R) (hA3 : A = P' ++ u' ++ S')
    (h1 : P.length + u.length ≤ Q.length) (h2 : Q.length + w.length ≤ P'.length)
    (hw : IsoWord C w) : IsoPos C P u P' := by
  have pA1 : P ++ u <+: A := by
    rw [hA1]
    exact List.prefix_append _ _
  have pA2 : Q <+: A := by
    rw [hA2, List.append_assoc]
    exact List.prefix_append _ _
  have pA3 : Q ++ w <+: A := by
    rw [hA2]
    exact List.prefix_append _ _
  have pA4 : P' <+: A := by
    rw [hA3, List.append_assoc]
    exact List.prefix_append _ _
  obtain ⟨Y, hY⟩ := List.prefix_of_prefix_length_le pA1 pA2 (by simp only [List.length_append]; omega)
  obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le pA3 pA4 (by simp only [List.length_append]; omega)
  obtain ⟨a, ha, hi⟩ := hw
  refine ⟨Y ++ w ++ Z, ?_, ⟨a, ha, hi.trans ⟨Y, Z, rfl⟩⟩⟩
  rw [← hZ, ← hY]
  simp [List.append_assoc]

theorem isoWord_core {C : RankCtx α} (hC : C.Axioms) {b k : List α} (hb : b ∈ C.Root)
    (hkb : FracPower b k) (hk : (C.τ + 1) * b.length ≤ k.length) : IsoWord C k := by
  have hτk : C.τ * b.length ≤ k.length := by
    have e : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
    omega
  obtain ⟨a, ha, -, kb, hka⟩ := blocking hC hb hkb hτk
  exact ⟨a, ha, ⟨[], kb, by rw [hka]; simp⟩⟩

theorem Isolated.symm [DecidableEq ι] {C : RankCtx α} {s : TState ι α} {m m' : ι}
    (h : Isolated C s m m') : Isolated C s m' m := by
  intro P x k y S b P' x' k' y' S' b' h₁ h₂
  exact (h P' x' k' y' S' b' P x k y S b h₂ h₁).symm

theorem Close.symm [DecidableEq ι] {C : RankCtx α} {s : TState ι α} {m m' : ι}
    (h : Close C s m m') : Close C s m' m := fun h' => h h'.symm

theorem preAt_append : ∀ (t t' : List (ι × List α × List α)) (pre g : List α),
    preAt pre g (t ++ t') = preAt (preAt pre g t) (gapAt g t) t' := by
  intro t
  induction t with
  | nil => intro t' pre g; rfl
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro t' pre g
    simp only [List.cons_append, preAt, gapAt]
    exact ih _ _ _

theorem preAt_prefix : ∀ (t : List (ι × List α × List α)) (pre g : List α),
    ∃ Z, preAt pre g t = pre ++ Z := by
  intro t
  induction t with
  | nil => intro pre g; exact ⟨[], by simp [preAt]⟩
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro pre g
    obtain ⟨Z, hZ⟩ := ih (pre ++ g ++ k) G
    exact ⟨g ++ k ++ Z, by simp only [preAt]; rw [hZ]; simp [List.append_assoc]⟩

theorem preAt_after (ℓ : ι) (k G : List α) (t t' : List (ι × List α × List α)) (pre g : List α) :
    ∃ Z, preAt pre g (t ++ (ℓ, k, G) :: t') = pre ++ g ++ flat t ++ k ++ Z := by
  rw [preAt_append]
  simp only [preAt]
  obtain ⟨Z, hZ⟩ := preAt_prefix t' (preAt pre g t ++ gapAt g t ++ k) G
  refine ⟨Z, ?_⟩
  rw [hZ, preAt_gapAt]

theorem occAux_at [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α}
    {t₁ t₂ : List (ι × List α × List α)} {pre g k' G : List α} (hm : ∀ p ∈ t₁, p.1 ≠ m)
    (h : OccAux C m P x k y S b pre g (t₁ ++ (m, k', G) :: t₂)) :
    pre ++ g ++ flat t₁ = P ++ x ∧ k' = k ∧ G ++ flat t₂ = y ++ S ∧
      C.MaxOcc P (x ++ k ++ y) S ∧ b ∈ C.Root ∧ FracPower b (x ++ k ++ y) ∧
      (C.τ + 1) * b.length ≤ k.length := by
  rw [occAux_split t₁ _ pre g hm, occAux_head] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [← preAt_gapAt]; exact h1, h2, h3, h4⟩

theorem not_mem_left [DecidableEq ι] {t₁ : List (ι × List α × List α)} {e : ι × List α × List α}
    {t₂ : List (ι × List α × List α)} (hnd : ((t₁ ++ e :: t₂).map (fun p => p.1)).Nodup) :
    ∀ p ∈ t₁, p.1 ≠ e.1 := by
  intro p hp he
  rw [List.map_append, List.nodup_append] at hnd
  exact hnd.2.2 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩) e.1 (by simp) he

theorem isolated_adj_iff [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {s : TState ι α}
    (hnd : s.labels.Nodup) {t₁ t₂ : List (ι × List α × List α)} {m m' : ι}
    {k G k' G' : List α} (ht : s.tail = t₁ ++ (m, k, G) :: (m', k', G') :: t₂)
    {P x y S b P' x' y' S' b' : List α} (h₁ : s.Occ C m P x k y S b)
    (h₂ : s.Occ C m' P' x' k' y' S' b') :
    Isolated C s m m' ↔ ∃ W, G = y ++ W ++ x' ∧ IsoWord C W := by
  have hnd' : ((t₁ ++ (m, k, G) :: (m', k', G') :: t₂).map (fun p => p.1)).Nodup := by
    rw [← ht]
    exact hnd
  have hm := not_mem_left hnd'
  have hnd'' : (((t₁ ++ [(m, k, G)]) ++ (m', k', G') :: t₂).map (fun p => p.1)).Nodup := by
    simpa [List.append_assoc] using hnd'
  have hm' := not_mem_left hnd''
  have h₁' : OccAux C m P x k y S b [] s.head (t₁ ++ (m, k, G) :: (m', k', G') :: t₂) := by
    rw [← ht]
    exact h₁
  have h₂' : OccAux C m' P' x' k' y' S' b' [] s.head
      ((t₁ ++ [(m, k, G)]) ++ (m', k', G') :: t₂) := by
    rw [List.append_assoc, List.singleton_append, ← ht]
    exact h₂
  obtain ⟨e1, -, e3, -, -, -, -⟩ := occAux_at hm h₁'
  obtain ⟨f1, -, -, -, -, -, -⟩ := occAux_at hm' h₂'
  have hkne : k ≠ [] := by
    obtain ⟨-, -, -, -, hb, -, hk⟩ := occAux_at hm h₁'
    exact hC.core_ne_nil hb hk
  have hP' : P' ++ x' = (P ++ x) ++ k ++ G := by
    rw [← f1, ← e1, flat_append]
    simp [flat, List.append_assoc]
  constructor
  · intro hiso
    rcases hiso P x k y S b P' x' k' y' S' b' h₁ h₂ with ⟨W, hW, hWi⟩ | ⟨W, hW, -⟩
    · refine ⟨W, ?_, hWi⟩
      rw [hW] at hP'
      have h3 : (P ++ x ++ k) ++ (y ++ W ++ x') = (P ++ x ++ k) ++ G := by
        rw [← hP']
        simp [List.append_assoc]
      exact (List.append_cancel_left h3).symm
    · exfalso
      have l1 := congrArg List.length hW
      have l2 := congrArg List.length hP'
      simp only [List.length_append] at l1 l2
      have : 0 < k.length := List.length_pos_of_ne_nil hkne
      omega
  · rintro ⟨W, hG, hWi⟩
    intro P₁ x₁ k₁ y₁ S₁ b₁ P₁' x₁' k₁' y₁' S₁' b₁' g₁ g₂
    obtain ⟨u1, u2, u3, u4, -, -⟩ := TState.occ_unique hC h₁ g₁
    obtain ⟨v1, v2, v3, v4, -, -⟩ := TState.occ_unique hC h₂ g₂
    subst u1 u2 u3 u4 v1 v2 v3 v4
    left
    refine ⟨W, ?_, hWi⟩
    rw [hG] at hP'
    have h3 : P' ++ x' = (P ++ (x ++ k ++ y) ++ W) ++ x' := by
      rw [hP']
      simp [List.append_assoc]
    exact List.append_cancel_right h3

theorem isolated_nonadj [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {s : TState ι α} (hs : SolA C l [] s.head s.tail) (hnd : s.labels.Nodup)
    {t₁ t₂ t₃ : List (ι × List α × List α)} {m m₁ m' : ι} {k G k₁ G₁ k' G' : List α}
    (ht : s.tail = t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: (t₂ ++ (m', k', G') :: t₃))
    (hml : m ∈ l) (hml' : m' ∈ l) : Isolated C s m m' := by
  have hnd' : ((t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: (t₂ ++ (m', k', G') :: t₃)).map
      (fun p => p.1)).Nodup := by
    rw [← ht]
    exact hnd
  have hm := not_mem_left hnd'
  have e2 : t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: (t₂ ++ (m', k', G') :: t₃) =
      (t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: t₂) ++ (m', k', G') :: t₃ := by simp
  have hnd'' : (((t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: t₂) ++ (m', k', G') :: t₃).map
      (fun p => p.1)).Nodup := by
    rw [← e2, ← ht]
    exact hnd
  have hm' := not_mem_left hnd''
  have hs1 : SolA C l [] s.head (t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: (t₂ ++ (m', k', G') :: t₃)) := by
    rw [← ht]
    exact hs
  have hs2 : SolA C l [] s.head ((t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: t₂) ++ (m', k', G') :: t₃) := by
    rw [← e2]
    exact hs1
  have hA1 := solA_split _ _ _ _ hs1
  have hA2 := solA_split _ _ _ _ hs2
  simp only [SolA] at hA1 hA2
  have hT1 := hA1.2.1 hml
  have hT2 := hA2.2.1 hml'
  obtain ⟨P₁, x₁, y₁, N₁, c₁, v₁, hP₁, hG₁, hM₁, hc₁, hv₁, hk₁⟩ := hT1.right_end
  obtain ⟨x₂, y₂, S₂, N₂, c₂, v₂, hg₂, hS₂, hM₂, hc₂, hv₂, hk₂⟩ := hT2.left_end
  obtain ⟨b₁', hb₁', hf₁', hk₁'⟩ := (hA1.2.2.1).root
  intro P x kk y S b P' x' kk' y' S' b' h₁ h₂
  have h₁' : OccAux C m P x kk y S b [] s.head
      (t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: (t₂ ++ (m', k', G') :: t₃)) := by
    rw [← ht]
    exact h₁
  have h₂' : OccAux C m' P' x' kk' y' S' b' [] s.head
      ((t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: t₂) ++ (m', k', G') :: t₃) := by
    rw [← e2, ← ht]
    exact h₂
  obtain ⟨e1, ek, e3, eM, eb, ef, ekb⟩ := occAux_at hm h₁'
  obtain ⟨f1, fk, f3, fM, fb, ff, fkb⟩ := occAux_at hm' h₂'
  subst ek fk
  have hQ1 : preAt [] s.head t₁ ++ gapAt s.head t₁ = [] ++ s.head ++ flat t₁ := preAt_gapAt _ _ _
  obtain ⟨ux, uy⟩ := hC.maxOcc_unique eM hM₁ (by rw [← e1, ← hP₁, hQ1])
    (by
      rw [← e3, hG₁]
      simp [flat, List.append_assoc]) eb (fracPower_core ef) ekb
  subst ux uy
  have hQ2 := preAt_gapAt ((t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: t₂)) [] s.head
  obtain ⟨vx, vy⟩ := hC.maxOcc_unique fM hM₂
    (by rw [← f1, ← hQ2, hg₂]; simp [List.append_assoc]) (f3.symm.trans hS₂) fb
    (fracPower_core ff) fkb
  subst vx vy
  have hW : s.word = P ++ (x ++ k ++ y) ++ S := by
    rw [TState.occ_word h₁]
  have hW' : s.word = P' ++ (x' ++ k' ++ y') ++ S' := by
    rw [TState.occ_word h₂]
  obtain ⟨Z, hZ⟩ := preAt_after m₁ k₁ G₁ (t₁ ++ [(m, k, G)]) t₂ [] s.head
  have hQw : s.word = (s.head ++ flat t₁ ++ k ++ G) ++ k₁ ++ (G₁ ++ flat (t₂ ++ (m', k', G') :: t₃)) := by
    show s.head ++ flat s.tail = _
    rw [ht, flat_append]
    simp [flat, List.append_assoc]
  refine Or.inl (isoPos_of_pos hW hQw hW' ?_ ?_ (isoWord_core hC hb₁' hf₁' hk₁'))
  · have l1 := congrArg List.length e1
    have l2 := congrArg List.length hG₁
    simp only [List.length_append, List.nil_append] at l1 l2 ⊢
    omega
  · have hP'e : P' = preAt [] s.head (t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: t₂) ++ N₂ := by
      have h3 : P' ++ x' = (preAt [] s.head (t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: t₂) ++ N₂) ++ x' := by
        rw [← f1, ← hQ2, hg₂]
        simp [List.append_assoc]
      exact List.append_cancel_right h3
    have e4 : t₁ ++ (m, k, G) :: (m₁, k₁, G₁) :: t₂ = (t₁ ++ [(m, k, G)]) ++ (m₁, k₁, G₁) :: t₂ := by
      simp
    rw [hP'e, e4, hZ]
    simp only [List.length_append, flat_append, flat, List.nil_append, List.append_nil]
    omega

end Stb

end BurnsideOdd
