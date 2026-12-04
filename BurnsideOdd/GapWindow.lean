import BurnsideOdd.Lemma519B
import BurnsideOdd.HatCount

namespace BurnsideOdd

namespace S47f

open RankCtx

variable {α ι : Type*}

theorem g_before_mid [DecidableEq ι] {a b : ι} {M : List ι} :
    ∀ L : List ι, (L ++ a :: b :: M).Nodup → Before a b (L ++ a :: b :: M) := by
  intro L
  induction L with
  | nil =>
    intro _
    rw [List.nil_append, before_cons_self]
    simp
  | cons c L ih =>
    intro hnd
    have hca : c ≠ a := by
      intro e
      subst e
      exact (List.nodup_cons.mp hnd).1 (by simp)
    rw [List.cons_append, before_cons_ne hca]
    exact ih (List.nodup_cons.mp hnd).2

theorem g_split_of_succOf [DecidableEq ι] {m j : ι} :
    ∀ l : List ι, succOf m l = some j → ∃ A B, l = A ++ m :: j :: B := by
  intro l
  induction l with
  | nil => intro h; simp [succOf] at h
  | cons c l ih =>
    intro h
    by_cases hc : c = m
    · subst hc
      rw [succOf_cons_self] at h
      cases l with
      | nil => simp at h
      | cons d l' =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact ⟨[], l', by simp⟩
    · rw [succOf_cons_ne hc] at h
      obtain ⟨A, B, hAB⟩ := ih h
      exact ⟨c :: A, B, by rw [hAB]; simp⟩

theorem g_pairwise_before [DecidableEq ι] :
    ∀ l : List ι, l.Nodup → l.Pairwise (fun a b => Before a b l)
  | [], _ => List.Pairwise.nil
  | c :: l, hnd => by
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    refine List.Pairwise.cons ?_ ?_
    · intro b hb
      rw [before_cons_self]
      exact hb
    · refine (g_pairwise_before l hl).imp_of_mem ?_
      intro a b ha _ h
      have hca : c ≠ a := fun e => hc (e ▸ ha)
      rw [before_cons_ne hca]
      exact h

section Order

variable [DecidableEq ι] {C : RankCtx α}

theorem g_end_le (hC : C.Axioms) {l : List ι} {a b : ι}
    {P x k y S c P₂ x₂ k₂ y₂ S₂ c₂ : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), Stb.SolA C l pre g t →
      (∀ e ∈ t, e.1 ∈ l) → (t.map (fun e => e.1)).Nodup → Before a b (t.map (fun e => e.1)) →
      OccAux C a P x k y S c pre g t → OccAux C b P₂ x₂ k₂ y₂ S₂ c₂ pre g t →
      (P ++ (x ++ k ++ y)).length ≤ (P₂ ++ x₂).length := by
  intro t
  induction t with
  | nil => intro pre g _ _ _ h; simp [Before] at h
  | cons e t ih =>
    obtain ⟨ℓ, k', G⟩ := e
    intro pre g hsol hall hnd hbef ha hb
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hℓt, hndt⟩ := hnd
    simp only [Stb.SolA] at hsol
    by_cases hℓ : ℓ = a
    · subst hℓ
      rw [List.map_cons, before_cons_self] at hbef
      have hne : ℓ ≠ b := fun e => hℓt (by rw [e]; exact hbef)
      rw [occAux_head] at ha
      obtain ⟨hP, hk, hS, hM, hc, hf, hkl⟩ := ha
      subst hk
      obtain ⟨P₁, x₁, y₁, N, c₁, v, hP₁, hG, hM₁, -, -, -⟩ :=
        (hsol.2.1 (hall _ List.mem_cons_self)).right_end
      obtain ⟨-, hy⟩ := hC.maxOcc_unique hM hM₁ (hP.symm.trans hP₁)
        (by rw [← hS, hG]; simp [List.append_assoc]) hc (fracPower_core hf) hkl
      rw [occAux_tail C hne] at hb
      have h2 := TC.occAux_pre_len t _ _ hb
      rw [hG, ← hy] at h2
      have e1 := congrArg List.length hP
      simp only [List.length_append] at h2 e1 ⊢
      omega
    · have hℓb : ℓ ≠ b := by
        intro e
        subst e
        rw [List.map_cons, before_cons_ne hℓ] at hbef
        exact hℓt (before_mem _ hbef).2
      rw [List.map_cons, before_cons_ne hℓ] at hbef
      rw [occAux_tail C hℓ] at ha
      rw [occAux_tail C hℓb] at hb
      exact ih _ _ hsol.2.2 (fun e he => hall e (List.mem_cons_of_mem _ he)) hndt hbef ha hb

theorem g_order (hC : C.Axioms) {l : List ι} {s : TState ι α} (hs : Stb.Stable C l s)
    (hl : s.labels = l) {a b : ι} (hab : Before a b s.labels)
    {P x k y S c P₂ x₂ k₂ y₂ S₂ c₂ : List α}
    (h : s.Occ C a P x k y S c) (h₂ : s.Occ C b P₂ x₂ k₂ y₂ S₂ c₂) :
    (P ++ (x ++ k ++ y)).length ≤ (P₂ ++ x₂).length ∧ P.length < P₂.length := by
  have hsol : Stb.SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have hall : ∀ e ∈ s.tail, e.1 ∈ l := fun e he => by
    rw [← hl]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hnd : s.labels.Nodup := by rw [hl]; exact hs.1.1
  have h1 := g_end_le hC s.tail [] s.head hsol hall hnd hab h h₂
  refine ⟨h1, ?_⟩
  obtain ⟨hM, -, -, -⟩ := occAux_data _ _ _ h
  obtain ⟨hM₂, hc₂, -, hkc₂⟩ := occAux_data _ _ _ h₂
  have hc₂l := (hC.root_primitive c₂ hc₂).length_pos
  have hk₂ : 0 < k₂.length := by
    have : 0 < (C.τ + 1) * c₂.length := Nat.mul_pos (Nat.succ_pos _) hc₂l
    omega
  have W := (TState.occ_word h).symm.trans (TState.occ_word h₂)
  apply TC.maxOcc_start_lt_of_end_lt W hM hM₂
  simp only [List.length_append] at h1 ⊢
  omega

end Order

section Sim

variable [DecidableEq ι] {C : RankCtx α}

structure GSim (C : RankCtx α) (s t : TState ι α) : Prop where
  word : s.word = t.word
  labels : s.labels = t.labels
  occ : ∀ a ∈ s.labels, TC.SameOcc C s a t a

theorem gsim_occ_back (hC : C.Axioms) {s t : TState ι α} (hsim : GSim C s t) {m : ι}
    (hm : m ∈ s.labels) (hex : ∃ P x k y S b, s.Occ C m P x k y S b) {P x k y S b : List α}
    (ho : t.Occ C m P x k y S b) :
    ∃ x' k' y' b', s.Occ C m P x' k' y' S b' ∧ x' ++ k' ++ y' = x ++ k ++ y := by
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, h₁⟩ := hex
  obtain ⟨x₂, k₂, y₂, b₂, h₂, hw⟩ := hsim.occ m hm _ _ _ _ _ _ h₁
  obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique hC h₂ ho
  subst eP eS
  exact ⟨x₁, k₁, y₁, b₁, h₁, by rw [hw, ex, ek, ey]⟩

theorem gsim_step (K : TC.Std C) (hSτ : C.S ≤ C.τ) {l : List ι} {s t : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) (ht : t.InvG C)
    (hsim : GSim C s t) {a₀ : ι} (ha₀ : a₀ ∈ l) : GSim C (s.step C a₀) (t.step C a₀) := by
  have hC := K.ax
  have hnd : s.labels.Nodup := by rw [hl]; exact hs.1.1
  have hndt : t.labels.Nodup := by rw [← hsim.labels]; exact hnd
  have hsol : Stb.SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have ha₀s : a₀ ∈ s.labels := by rw [hl]; exact ha₀
  obtain ⟨P, x, k, y, S, c, h⟩ := Stb.occ_exists_at hsol ha₀s
  obtain ⟨x', k', y', c', h', hw⟩ := hsim.occ a₀ ha₀s P x k y S c h
  have ht' := ht
  obtain ⟨-, yp, cl, hi⟩ := ht'
  obtain ⟨r, hr, v, hv⟩ := ofWord_occAux_compl hC _ _ _ _ _ hi h'
  have w1 := Stb.step_word_occ hC hsol hA ha₀ h hr (by rw [hw]; exact hv)
  have w2 := TState.step_word_of_occ hC K.S1 K.Sle K.τS t ht h' hr hv
  have hwrd : (s.step C a₀).word = (t.step C a₀).word := by rw [w1, w2]
  refine ⟨hwrd, by rw [TState.labels_step, TState.labels_step, hsim.labels], ?_⟩
  intro b hb P₁ x₁ k₁ y₁ S₁ c₁ h₁
  rw [TState.labels_step, List.Nodup.mem_erase_iff hnd] at hb
  obtain ⟨hba, hbs⟩ := hb
  obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, h₂⟩ := Stb.occ_exists_at hsol hbs
  obtain ⟨x₂', k₂', y₂', c₂', h₂', hw₂⟩ := hsim.occ b hbs P₂ x₂ k₂ y₂ S₂ c₂ h₂
  obtain ⟨hM₁, hc₁, hfc₁, hkc₁⟩ := occAux_data _ _ _ h₁
  rcases BurnsideOdd.before_total s.labels ha₀s hbs (Ne.symm hba) with e | e
  ·
    have hnext : ∀ A k G B, s.tail = A ++ (a₀, k, G) :: B →
        ∀ km Gm A', A ≠ A' ++ [(b, km, Gm)] := by
      intro A k G B hAB km Gm A' hA'
      subst hA'
      have hlab : s.labels = A'.map (fun e => e.1) ++ b :: a₀ :: B.map (fun e => e.1) := by
        simp [TState.labels, hAB]
      have hnd' : (A'.map (fun e => e.1) ++ b :: a₀ :: B.map (fun e => e.1)).Nodup := by
        rw [← hlab]; exact hnd
      have hb' := g_before_mid _ hnd'
      rw [← hlab] at hb'
      exact before_asymm _ hnd e hb'
    obtain ⟨ey, ek⟩ := Stb.y_step hC hSτ hs hA hl ha₀ (Ne.symm hba) hnext h₂ h₁
    obtain ⟨-, eyS⟩ := occAux_step_after s.tail [] s.head hnd e h₂ h₁
    rw [ey] at eyS
    have eS : S₁ = S₂ := List.append_cancel_left eyS
    have e' : Before a₀ b t.labels := by rw [← hsim.labels]; exact e
    obtain ⟨P₄, x₄, c₄, h₄, -⟩ := TC.occ_step_keep_right K ht hndt e' h₂'
    obtain ⟨hM₄, hc₄, hfc₄, hkc₄⟩ := occAux_data _ _ _ h₄
    have W := (TState.occ_word h₁).symm.trans (hwrd.trans (TState.occ_word h₄))
    rw [ey, ek, eS] at W hM₁
    rw [ek] at hkc₁ hfc₁
    obtain ⟨hPP, hww⟩ := TC.same_end hC W hM₁ hM₄ hc₁ (fracPower_core hfc₁) hkc₁ hc₄
      (fracPower_core hfc₄) hkc₄
    rw [← hPP] at h₄
    rw [← eS] at h₄
    refine ⟨x₄, k₂', y₂', c₄, h₄, ?_⟩
    rw [ey, ek]
    exact hww
  ·
    have hprev : ∀ A k G B, s.tail = A ++ (a₀, k, G) :: B →
        ∀ km Gm B', B ≠ (b, km, Gm) :: B' := by
      intro A k G B hAB km Gm B' hB
      subst hB
      have hlab : s.labels = A.map (fun e => e.1) ++ a₀ :: b :: B'.map (fun e => e.1) := by
        simp [TState.labels, hAB]
      have hnd' : (A.map (fun e => e.1) ++ a₀ :: b :: B'.map (fun e => e.1)).Nodup := by
        rw [← hlab]; exact hnd
      have hb' := g_before_mid _ hnd'
      rw [← hlab] at hb'
      exact before_asymm _ hnd e hb'
    obtain ⟨ex, ek⟩ := Stb.x_step hC hSτ hs hA hl ha₀ (Ne.symm hba) hprev h₂ h₁
    obtain ⟨-, ePx⟩ := occAux_step_before s.tail [] s.head hnd e h₂ h₁
    rw [ex] at ePx
    have eP : P₁ = P₂ := List.append_cancel_right ePx
    have e' : Before b a₀ t.labels := by rw [← hsim.labels]; exact e
    obtain ⟨y₄, S₄, c₄, h₄, -⟩ := TC.occ_step_keep_left K ht hndt e' h₂'
    obtain ⟨hM₄, hc₄, hfc₄, hkc₄⟩ := occAux_data _ _ _ h₄
    have W := (TState.occ_word h₁).symm.trans (hwrd.trans (TState.occ_word h₄))
    rw [ex, ek, eP] at W hM₁
    rw [ek] at hkc₁ hfc₁
    obtain ⟨hww, hSS⟩ := TC.same_start hC W hM₁ hM₄ hc₁ (fracPower_core hfc₁) hkc₁ hc₄
      (fracPower_core hfc₄) hkc₄
    rw [← hSS, ← eP] at h₄
    refine ⟨x₂', k₂', y₄, c₄, h₄, ?_⟩
    rw [ex, ek]
    exact hww

theorem gsim_run (K : TC.Std C) (hSτ : C.S ≤ C.τ) :
    ∀ (σ l : List ι) (s t : TState ι α), Stb.Stable C l s → s.word ∈ C.Can → s.labels = l →
      t.InvG C → GSim C s t → σ.Nodup → (∀ i ∈ σ, i ∈ l) →
      GSim C (s.run C σ) (t.run C σ) := by
  intro σ
  induction σ with
  | nil => intro l s t _ _ _ _ h _ _; exact h
  | cons i σ ih =>
    intro l s t hs hA hl ht h hσ hsub
    have hil : i ∈ l := hsub i (by simp)
    have hσ' := List.nodup_cons.mp hσ
    obtain ⟨hs₁, hA₁, hl₁⟩ := Stb.stable_step K.ax hSτ hs hA hl hil
    have h1 := gsim_step K hSτ hs hA hl ht h hil
    have hsub₁ : ∀ j ∈ σ, j ∈ l.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hσ'.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub j (List.mem_cons_of_mem _ hj))
    exact ih (l.erase i) (s.step C i) (t.step C i) hs₁ hA₁ hl₁
      (TState.invG_step K.ax K.S1 K.Sle K.τS i t ht) h1 hσ'.2 hsub₁

theorem g_occ_exists_run (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {m : ι} (hm : m ∈ l) (hmσ : m ∉ σ) :
    m ∈ (s.run C σ).labels ∧ ∃ P x k y S b, (s.run C σ).Occ C m P x k y S b := by
  obtain ⟨l', hs', -, hl', hin⟩ := Stb.stable_run hC hSτ σ l s hs hA hl hσ hsub
  have hsol' : Stb.SolA C l' [] (s.run C σ).head (s.run C σ).tail :=
    hs'.1.2 [] List.nodup_nil (by intro i hi; cases hi)
  have hm' : m ∈ (s.run C σ).labels := by rw [hl']; exact hin m hm hmσ
  exact ⟨hm', Stb.occ_exists_at hsol' hm'⟩

theorem g_hatIn_iff (K : TC.Std C) (hSτ : C.S ≤ C.τ) {l : List ι} {s t : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) (ht : t.InvG C)
    (hsim : GSim C s t) {σ : List ι} (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι}
    (hj : j ∈ σ) {P w S : List α} :
    Stb.HatIn C s σ j P w S ↔ Stb.HatIn C t σ j P w S := by
  have hσ' := hσ.erase j
  have hsub' : ∀ i ∈ σ.erase j, i ∈ l := fun i hi => hsub i (List.mem_of_mem_erase hi)
  have hR := gsim_run K hSτ (σ.erase j) l s t hs hA hl ht hsim hσ' hsub'
  obtain ⟨hjr, hex⟩ := g_occ_exists_run K.ax hSτ hs hA hl hσ' hsub' (hsub j hj) hσ.not_mem_erase
  constructor
  · rintro ⟨P₀, x, k, y, S₀, b, ho, hh⟩
    obtain ⟨x', k', y', b', ho', hw⟩ := hR.occ j hjr _ _ _ _ _ _ ho
    exact ⟨P₀, x', k', y', S₀, b', ho', by rw [← hw]; exact hh⟩
  · rintro ⟨P₀, x, k, y, S₀, b, ho, hh⟩
    obtain ⟨x', k', y', b', ho', hw⟩ := gsim_occ_back K.ax hR hjr hex ho
    exact ⟨P₀, x', k', y', S₀, b', ho', by rw [hw]; exact hh⟩

theorem g_noNew_transfer (K : TC.Std C) (hSτ : C.S ≤ C.τ) {l : List ι} {s t : TState ι α}
    (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) (ht : t.InvG C)
    (hsim : GSim C s t) {θ : ℚ} (hN : NoNew C l t θ) : NoNew C l s θ := by
  intro σ hσ hsub P w S c hW hM hc hf hlen
  have hR := gsim_run K hSτ σ l s t hs hA hl ht hsim hσ hsub
  have hW' : (t.run C σ).word = P ++ w ++ S := by rw [← hR.word]; exact hW
  rcases hN σ hσ hsub P w S c hW' hM hc hf hlen with ⟨j, hj, hh⟩ |
      ⟨m, hm, hmσ, x, k, y, b, ho, hw⟩
  · exact Or.inl ⟨j, hj, (g_hatIn_iff K hSτ hs hA hl ht hsim hσ hsub hj).mpr hh⟩
  · right
    obtain ⟨hmr, hex⟩ := g_occ_exists_run K.ax hSτ hs hA hl hσ hsub hm hmσ
    obtain ⟨x', k', y', b', ho', hw'⟩ := gsim_occ_back K.ax hR hmr hex ho
    exact ⟨m, hm, hmσ, x', k', y', b', ho', by rw [hw', hw]⟩

end Sim

section Twin

variable {C : RankCtx α}

def OccSpec (C : RankCtx α) (s : TState ℕ α) (m : ℕ) (o : OccData α) : Prop :=
  Stb.OccART C s.word o ∧ ∃ x k y b, s.Occ C m o.P x k y o.S b ∧ o.u = x ++ k ++ y

open Classical in
noncomputable def occOf (C : RankCtx α) (s : TState ℕ α) (m : ℕ) : OccData α :=
  if h : ∃ o, OccSpec C s m o then Classical.choose h else ⟨[], [], [], [], []⟩

theorem occOf_spec {s : TState ℕ α} {m : ℕ} (h : ∃ o, OccSpec C s m o) :
    OccSpec C s m (occOf C s m) := by
  unfold occOf
  split
  · rename_i h'
    exact Classical.choose_spec h'
  · exact absurd h ‹_›

theorem exists_occSpec (hC : C.Axioms) {A : List α} (hA : A ∈ S47.SCan C (mu C))
    {s : TState ℕ α} (hs : FullState C A s) {m : ℕ} (hm : m ∈ s.labels) :
    ∃ o, OccSpec C s m o := by
  have hsol : Stb.SolA C s.labels [] s.head s.tail :=
    hs.stable.1.2 [] List.nodup_nil (by intro i hi; cases hi)
  obtain ⟨P, x, k, y, S, b, ho⟩ := Stb.occ_exists_at hsol hm
  obtain ⟨-, hb, hfb, -⟩ := occAux_data _ _ _ ho
  obtain ⟨hAu, hM, a₀, ha₀, hfa₀, hθa⟩ := hs.sound m P x k y S b ho
  have h1 := mu_bound hA hAu hb hfb
  have hlen : (x ++ k ++ y).length ≤ C.n * b.length := by omega
  obtain ⟨a, ha, -, v, hv⟩ := hC.exists_compl hb hfb hlen
  have hτ := hC.tau_pos ha
  have hl0 : (C.τ + 1) * a₀.length ≤ (x ++ k ++ y).length := by
    have : (C.τ + 1) * a₀.length ≤ (5 * C.τ + 3) * a₀.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hal0 : a.length = a₀.length := hC.root_length_eq ha₀ ha hfa₀ (IsCompl.fracPower hv) hl0
  refine ⟨⟨P, x ++ k ++ y, S, a, v⟩, ⟨?_, hM, ha, hv, ?_, ?_⟩, x, k, y, b, ho, rfl⟩
  · rw [hs.word]; exact hAu
  · show (5 * C.τ + 3) * a.length ≤ (x ++ k ++ y).length
    rw [hal0]; exact hθa
  · exact mu_bound hA hAu ha (IsCompl.fracPower hv)

theorem exists_twin (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {A : List α}
    (hA : A ∈ S47.SCan C (mu C)) {s : TState ℕ α} (hs : FullState C A s) :
    ∃ t : TState ℕ α, t.InitG C ∧ GSim C s t := by
  set O : List (ℕ × OccData α) := s.labels.map (fun m => (m, occOf C s m)) with hO
  have hnd : s.labels.Nodup := hs.stable.1.1
  have hspec : ∀ m ∈ s.labels, OccSpec C s m (occOf C s m) :=
    fun m hm => occOf_spec (exists_occSpec hC hA hs hm)
  have hart : ∀ p ∈ O, Stb.OccART C A p.2 := by
    intro p hp
    rw [hO, List.mem_map] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    have := (hspec m hm).1
    rw [hs.word] at this
    exact this
  have hsort : O.Pairwise (fun p q => p.2.P.length < q.2.P.length) := by
    rw [hO, List.pairwise_map]
    refine (g_pairwise_before s.labels hnd).imp_of_mem ?_
    intro a b ha hb hab
    obtain ⟨-, x, k, y, b₁, h₁, -⟩ := hspec a ha
    obtain ⟨-, x₂, k₂, y₂, b₂, h₂, -⟩ := hspec b hb
    exact (g_order hC hs.stable rfl hab h₁ h₂).2
  obtain ⟨g, tl, hW, hlab, hinit, hI, -⟩ := Stb.cutAuxI hC O [] A
    (fun p hp => by simpa using Stb.occOK_of_art hC hSτ (hart p hp)) hsort (by intro p _; simp)
  set t : TState ℕ α := ⟨g, tl⟩ with htdef
  have htw : t.word = A := hW.symm
  have htl : t.labels = s.labels := by
    show tl.map (fun p => p.1) = s.labels
    rw [hlab, hO, List.map_map]
    exact List.map_id' _ |>.trans rfl
  have hInit : t.InitG C := ⟨by rw [htw]; exact hA.1, hinit⟩
  have hinv := TState.invG_of_initG hC _ hInit
  have hocc : ∀ m P x k y S b, t.Occ C m P x k y S b →
      m ∈ s.labels ∧ P = (occOf C s m).P ∧ x ++ k ++ y = (occOf C s m).u ∧
        S = (occOf C s m).S := by
    intro m P x k y S b h
    obtain ⟨o, hoO, hP, hu, hS, -⟩ := Stb.occAux_ident hC (Stb.base_of_art hart) tl [] g hI h
    rw [hO, List.mem_map] at hoO
    obtain ⟨m', hm', he⟩ := hoO
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hm', hP, hu, hS⟩
  refine ⟨t, hInit, ⟨by rw [hs.word, htw], htl.symm, ?_⟩⟩
  intro a ha P x k y S c h
  obtain ⟨P', x', k', y', S', c', h'⟩ := TState.occ_exists hinv (by rw [htl]; exact ha)
  obtain ⟨-, eP', eu', eS'⟩ := hocc a P' x' k' y' S' c' h'
  obtain ⟨-, x₁, k₁, y₁, b₁, h₁, hu₁⟩ := hspec a ha
  obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique hC h h₁
  rw [eP', ← eP, eS', ← eS] at h'
  refine ⟨x', k', y', c', h', ?_⟩
  rw [eu', hu₁, ex, ek, ey]

end Twin

section NoNewFull

variable {C : RankCtx α}

def LongBound (C : RankCtx α) (A : List α) : Prop :=
  ∀ P u S, C.LongOcc (5 * C.τ + 3) A P u S → ∀ b ∈ C.Root, FracPower b u →
    u.length + (5 * C.S + 3 * C.τ + 5) * b.length ≤ C.n * b.length

theorem longBound_of_scan {A : List α}
    (hA : A ∈ S47.SCan C ((C.n : ℚ) - (5 * C.S + 3 * C.τ + 5))) : LongBound C A := by
  intro P u S hlong b hb hfb
  have h := hA.2 b hb u ⟨P, S, hlong.1.symm⟩ hfb
  apply nat_of_bound
  push_cast
  exact h

theorem twin_bounded (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {A : List α}
    (hA : A ∈ S47.SCan C (mu C)) (hbd : LongBound C A) {s t : TState ℕ α}
    (hs : FullState C A s) (hsim : GSim C s t) : t.Bounded C := by
  intro m hm P x k y S b ho
  have hms : m ∈ s.labels := by rw [hsim.labels]; exact hm
  obtain ⟨-, hex⟩ := g_occ_exists_run (σ := []) hC hSτ hs.stable (by rw [hs.word]; exact hA.1)
    rfl List.nodup_nil (by intro i hi; cases hi) hms List.not_mem_nil
  obtain ⟨x', k', y', b', ho', hw⟩ := gsim_occ_back hC hsim hms hex ho
  have hlong := hs.sound m P x' k' y' S b' ho'
  rw [hw] at hlong
  obtain ⟨-, hb, hfb, -⟩ := occAux_data _ _ _ ho
  exact budget_le (by omega) (hbd P _ S hlong b hb hfb)

theorem noNew_full (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {A : List α} (hA : A ∈ S47.SCan C (mu C))
    (hbd : LongBound C A) {s : TState ℕ α} (hs : FullState C A s) :
    NoNew C s.labels s (9 * (C.τ : ℚ) + 5) := by
  have K : TC.Std C := ⟨hC, hS1, by omega, hτS⟩
  obtain ⟨t, hI, hsim⟩ := exists_twin hC hSτ hA hs
  have ht := TState.invG_of_initG hC _ hI
  have hsA : s.word ∈ C.Can := by rw [hs.word]; exact hA.1
  have hndt : t.labels.Nodup := by rw [← hsim.labels]; exact hs.stable.1.1
  have hBd := twin_bounded hC hSτ hA hbd hs hsim
  have hclean : ∀ i l c, L519.Oc C t.word i l c →
      (∀ d ∈ t.labels, ∀ P x k y S b, t.Occ C d P x k y S b →
        ¬ (P.length ≤ i ∧ i + l ≤ P.length + (x ++ k ++ y).length)) →
      l < (5 * C.τ + 3) * c.length := by
    intro i l c hc hout
    rw [← hsim.word] at hc
    refine L519.clean_full hC hs i l c hc ?_
    intro d hd P x k y S b ho
    obtain ⟨x', k', y', b', ho', hw⟩ := hsim.occ d hd P x k y S b ho
    have := hout d (by rw [← hsim.labels]; exact hd) P x' k' y' S b' ho'
    rw [← hw] at this
    exact this
  have h := L519.noNew_of_invG K ht hndt hBd (θ := 5 * C.τ + 3) (by omega) hclean
  have hN : NoNew C t.labels t (9 * (C.τ : ℚ) + 5) := by
    intro σ hσ hσl P w S c hW hM hc hf hlen
    apply h σ hσ hσl P w S c hW hM hc hf
    have hcl : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
    have hle : ((5 * C.τ + 3 : ℕ) : ℚ) + 2 * ((C.S : ℚ) + C.τ + 1) ≤ 9 * (C.τ : ℚ) + 5 := by
      have : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hSτ
      push_cast
      linarith
    calc (((5 * C.τ + 3 : ℕ) : ℚ) + 2 * ((C.S : ℚ) + C.τ + 1)) * c.length
        ≤ (9 * (C.τ : ℚ) + 5) * c.length := mul_le_mul_of_nonneg_right hle hcl
      _ ≤ w.length := hlen
  have hN' : NoNew C s.labels t (9 * (C.τ : ℚ) + 5) := by rw [hsim.labels]; exact hN
  exact g_noNew_transfer K hSτ hs.stable hsA rfl ht hsim hN'

end NoNewFull

section HatLocalFull

variable {C : RankCtx α}

theorem g_agree_L [DecidableEq ι] {l σ₁ σ₂ : List ι} {j : ι} (hnd : l.Nodup)
    (hag : Agree l σ₁ σ₂ j) :
    (∃ m ∈ σ₁.erase j, succOf m l = some j) ↔ (∃ m ∈ σ₂.erase j, succOf m l = some j) := by
  have key : ∀ m, succOf m l = some j → (m ∈ σ₁.erase j ↔ m ∈ σ₂.erase j) := by
    intro m e
    obtain ⟨A, B, hAB⟩ := g_split_of_succOf l e
    have hmj := succOf_ne l hnd e
    rw [List.mem_erase_of_ne hmj, List.mem_erase_of_ne hmj]
    exact hag.1 A m B hAB
  constructor
  · rintro ⟨m, hm, e⟩; exact ⟨m, (key m e).mp hm, e⟩
  · rintro ⟨m, hm, e⟩; exact ⟨m, (key m e).mpr hm, e⟩

theorem g_agree_R [DecidableEq ι] {l σ₁ σ₂ : List ι} {j : ι} (hnd : l.Nodup)
    (hag : Agree l σ₁ σ₂ j) :
    (∃ m ∈ σ₁.erase j, succOf j l = some m) ↔ (∃ m ∈ σ₂.erase j, succOf j l = some m) := by
  have key : ∀ m, succOf j l = some m → (m ∈ σ₁.erase j ↔ m ∈ σ₂.erase j) := by
    intro m e
    obtain ⟨A, B, hAB⟩ := g_split_of_succOf l e
    have hmj := (succOf_ne l hnd e).symm
    rw [List.mem_erase_of_ne hmj, List.mem_erase_of_ne hmj]
    exact hag.2 A m B hAB
  constructor
  · rintro ⟨m, hm, e⟩; exact ⟨m, (key m e).mp hm, e⟩
  · rintro ⟨m, hm, e⟩; exact ⟨m, (key m e).mpr hm, e⟩

theorem hat_root_len [DecidableEq ι] (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι}
    {s : TState ι α} (hs : Stb.Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l)
    {σ : List ι} (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι} (hj : j ∈ σ)
    {P' w S' : List α} (hh : Stb.HatIn C s σ j P' w S') {c : List α} (hc : c ∈ C.Root)
    (hfc : FracPower c w) {P₀ x₀ k₀ y₀ S₀ b₀ : List α} (h₀ : s.Occ C j P₀ x₀ k₀ y₀ S₀ b₀) :
    c.length = b₀.length := by
  obtain ⟨l', hs', -, -, hjl'⟩ := Stb.before_last hC hSτ hs hA hl hσ hsub hj
  obtain ⟨P, x, k, y, S, b, hocc, hhat⟩ := hh
  obtain ⟨-, hbb, -⟩ := Stb.lemma_4_59 hC hSτ (σ.erase j) l s hs hA hl (hσ.erase j)
    (fun i hi => hsub i (List.mem_of_mem_erase hi)) j (hsub j hj) hσ.not_mem_erase
    P₀ x₀ k₀ y₀ S₀ b₀ P x k y S b h₀ hocc
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hL, hR, hw, hM⟩ := hhat
  obtain ⟨hMo, hb, hfb, hkb⟩ := occAux_data _ _ _ hocc
  obtain ⟨h1, h2⟩ := hs'.2 j hjl' _ _ _ _ _ _ hocc
  have hal : a.length = b.length := hC.root_length_eq hb ha (fracPower_core hfb)
    (fracPower_core (IsCompl.fracPower hv)) hkb
  have hcost := hC.cost_remainder ha hv T
  have hlen := hv.length
  rw [hal] at hcost hlen
  have hτ := hC.tau_pos hb
  have eK : (4 * C.τ + 1 + Stb.closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1)) *
      b.length = (4 * C.τ + 1) * b.length +
        Stb.closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1) * b.length := by ring
  have e2 : (4 * C.τ + 1) * b.length = (C.τ + 1) * b.length + 3 * (C.τ * b.length) := by ring
  have e3 := Nat.mul_le_mul_right b.length hSτ
  have hv' : (C.τ + 1) * b.length ≤ v'.length := by omega
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfa : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hv'w : v' <:+: w := ⟨x₁, w₁, by rw [hw]⟩
  have hfc' : FracPower c v' := S47.frac_sub hfc hv'w
  have hia : (winv C.inv a).length = b.length := by rw [winv_length, hal]
  have hcl : c.length = (winv C.inv a).length :=
    hC.root_length_eq (hC.root_inv a ha) hc hfa hfc' (by rw [hia]; exact hv')
  rw [hcl, hia, hbb]

theorem g_div_lt {w₁ w₂ B S τ : ℕ} (hB : 0 < B) (hS : S ≤ τ)
    (h : w₁ < w₂ + (S * B + (τ + 1) * B)) :
    (w₁ : ℚ) / B < (w₂ : ℚ) / B + (2 * (τ : ℚ) + 1) := by
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hSB : S * B ≤ τ * B := Nat.mul_le_mul_right _ hS
  have hnat : w₁ < w₂ + (2 * τ + 1) * B := by
    have e : (2 * τ + 1) * B = τ * B + (τ + 1) * B := by ring
    omega
  have hq : (w₁ : ℚ) < w₂ + (2 * (τ : ℚ) + 1) * B := by exact_mod_cast hnat
  rw [div_lt_iff₀ hB']
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hB')]
  exact hq

theorem hatLocal_full (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSτ : C.S ≤ C.τ)
    (hτS : C.τ ≤ 2 * C.S + 2) {A : List α} (hA : A ∈ S47.SCan C (mu C))
    (hbd : LongBound C A) {s : TState ℕ α} (hs : FullState C A s) :
    HatLocal C s.labels s := by
  have K : TC.Std C := ⟨hC, hS1, by omega, hτS⟩
  obtain ⟨t, hI, hsim⟩ := exists_twin hC hSτ hA hs
  have ht := TState.invG_of_initG hC _ hI
  have hsA : s.word ∈ C.Can := by rw [hs.word]; exact hA.1
  have hnd : s.labels.Nodup := hs.stable.1.1
  have hndt : t.labels.Nodup := by rw [← hsim.labels]; exact hnd
  have hBd := twin_bounded hC hSτ hA hbd hs hsim
  have hN := fun j => TState.nbBound_of_bounded hBd j
  have toHat : ∀ σ : List ℕ, σ.Nodup → (∀ i ∈ σ, i ∈ s.labels) → ∀ j, j ∈ σ →
      ∀ P w S, Stb.HatIn C s σ j P w S → t.HatAt C j (σ.erase j) w := by
    intro σ hσ hsub j hj P w S h
    obtain ⟨P₀, x, k, y, S₀, b, ho, hh⟩ :=
      (g_hatIn_iff K hSτ hs.stable hsA rfl ht hsim hσ hsub hj).mp h
    exact ⟨P₀, x, k, y, S₀, b, P, S, ho, hh⟩
  have orig : ∀ j ∈ s.labels, ∃ P₀ x₀ k₀ y₀ S₀ b₀ x₁ k₁ y₁ b₁,
      s.Occ C j P₀ x₀ k₀ y₀ S₀ b₀ ∧ t.Occ C j P₀ x₁ k₁ y₁ S₀ b₁ ∧
        x₀ ++ k₀ ++ y₀ = x₁ ++ k₁ ++ y₁ := by
    intro j hj
    obtain ⟨-, P₀, x₀, k₀, y₀, S₀, b₀, h₀⟩ := g_occ_exists_run (σ := []) hC hSτ hs.stable hsA
      rfl List.nodup_nil (by intro i hi; cases hi) hj List.not_mem_nil
    obtain ⟨x₁, k₁, y₁, b₁, h₁, hw⟩ := hsim.occ j hj _ _ _ _ _ _ h₀
    exact ⟨P₀, x₀, k₀, y₀, S₀, b₀, x₁, k₁, y₁, b₁, h₀, h₁, hw⟩
  refine ⟨?_, ?_⟩
  · intro σ₁ σ₂ hσ₁ hσ₂ hsub₁ hsub₂ j hj₁ hj₂ hag P₁ w₁ S₁ P₂ w₂ S₂ h₁ h₂
    have a₁ := toHat σ₁ hσ₁ hsub₁ j hj₁ P₁ w₁ S₁ h₁
    have a₂ := toHat σ₂ hσ₂ hsub₂ j hj₂ P₂ w₂ S₂ h₂
    obtain ⟨P₀, -, -, -, S₀, -, x₁, k₁, y₁, b₁, -, h₀, -⟩ := orig j (hsub₁ j hj₁)
    have hjt : j ∈ t.labels := by rw [← hsim.labels]; exact hsub₁ j hj₁
    have hμ := hBd j hjt _ _ _ _ _ _ h₀
    have hL := g_agree_L hnd hag
    have hR := g_agree_R hnd hag
    rw [hsim.labels] at hL hR
    have e := TState.hatAt_congr K.ax K.S1 K.Sle K.τS ht hndt (hσ₁.erase j) hσ₁.not_mem_erase
      (fun m hm => by rw [← hsim.labels]; exact hsub₁ m (List.mem_of_mem_erase hm))
      (hσ₂.erase j) hσ₂.not_mem_erase
      (fun m hm => by rw [← hsim.labels]; exact hsub₂ m (List.mem_of_mem_erase hm))
      hL hR h₀ hμ (hN j) a₁ a₂
    exact e.symm
  · intro σ hσ hsub j q hj hq hqσ P₁ w₁ S₁ P₂ w₂ S₂ h₁ h₂ c hc hfc c' hc' hfc'
    have hσq := nodup_concat hσ hqσ
    have hsubq : ∀ i ∈ σ ++ [q], i ∈ s.labels := by
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hsub i hi
      · rw [List.mem_singleton.mp hi]; exact hq
    have hjq : j ∈ σ ++ [q] := List.mem_append_left _ hj
    have hqj : q ≠ j := fun e => hqσ (e ▸ hj)
    have a₁ := toHat σ hσ hsub j hj P₁ w₁ S₁ h₁
    have a₂ := toHat (σ ++ [q]) hσq hsubq j hjq P₂ w₂ S₂ h₂
    rw [List.erase_append_left _ hj] at a₂
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, x₁, k₁, y₁, b₁, h₀s, h₀, hw₀⟩ := orig j (hsub j hj)
    have hjt : j ∈ t.labels := by rw [← hsim.labels]; exact hsub j hj
    have hμ := hBd j hjt _ _ _ _ _ _ h₀
    have hcl := hat_root_len hC hSτ hs.stable hsA rfl hσ hsub hj h₁ hc hfc h₀s
    have hcl' := hat_root_len hC hSτ hs.stable hsA rfl hσq hsubq hjq h₂ hc' hfc' h₀s
    obtain ⟨-, hb₁, hfb₁, hkb₁⟩ := occAux_data _ _ _ h₀
    obtain ⟨-, hb₀, hfb₀, -⟩ := occAux_data _ _ _ h₀s
    have hbb : b₀.length = b₁.length := by
      apply hC.root_length_eq hb₁ hb₀ hfb₁ (hw₀ ▸ hfb₀)
      have : k₁.length ≤ (x₁ ++ k₁ ++ y₁).length := by simp only [List.length_append]; omega
      omega
    have hB : 0 < b₁.length := (hC.root_primitive b₁ hb₁).length_pos
    rw [hcl, hcl', hbb]
    have hqρ : q ∉ σ.erase j := fun h => hqσ (List.mem_of_mem_erase h)
    unfold S47.eps
    by_cases hnb : succOf q t.labels = some j ∨ succOf j t.labels = some q
    · obtain ⟨n1, n2⟩ := TState.hatAt_step_nb K.ax K.S1 K.Sle K.τS ht hndt (hσ.erase j)
        hσ.not_mem_erase hqρ hnb h₀ hμ a₁ a₂
      exact ⟨g_div_lt hB hSτ n1, g_div_lt hB hSτ n2⟩
    · have hnL : succOf q t.labels ≠ some j := fun e => hnb (Or.inl e)
      have hnR : succOf j t.labels ≠ some q := fun e => hnb (Or.inr e)
      have e := TState.hatAt_step_other K.ax K.S1 K.Sle K.τS ht hndt (hσ.erase j)
        hσ.not_mem_erase hqρ hqj (by rw [← hsim.labels]; exact hq) hnL hnR h₀ hμ (hN j) a₁ a₂
      rw [e]
      have hτ0 : (0 : ℚ) < 2 * (C.τ : ℚ) + 1 := by positivity
      exact ⟨by linarith, by linarith⟩

end HatLocalFull

end S47f

end BurnsideOdd
