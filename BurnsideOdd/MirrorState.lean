import BurnsideOdd.RankROpen1

namespace BurnsideOdd

namespace RankR

section Generic

variable {α ι κ : Type*} {C : RankCtx α}

theorem longOcc_winv (hC : C.Axioms) {θ : ℕ} {A P u S : List α} (h : C.LongOcc θ A P u S) :
    C.LongOcc θ (winv C.inv A) (winv C.inv S) (winv C.inv u) (winv C.inv P) := by
  obtain ⟨hA, hM, a, ha, hfa, hθ⟩ := h
  refine ⟨?_, hC.maxOcc_winv hM, winv C.inv a, hC.root_inv a ha, fracPower_winv C.inv hfa, ?_⟩
  · rw [hA]
    simp [winv_append, List.append_assoc]
  · rw [winv_length, winv_length]
    exact hθ

open Classical in
noncomputable def occLen (C : RankCtx α) (θ : ℕ) (A : List α) (i : ℕ) : ℕ :=
  if h : ∃ u S, C.LongOcc θ A (A.take i) u S then h.choose.length else 0

noncomputable def mirLab (C : RankCtx α) (θ : ℕ) (A : List α) (i : ℕ) : ℕ :=
  A.length - (i + occLen C θ A i)

theorem mirLab_eq {θ : ℕ} {A P u S : List α} (h : C.LongOcc θ A P u S) :
    mirLab C θ A P.length = S.length := by
  have hex : ∃ u S, C.LongOcc θ A (A.take P.length) u S :=
    ⟨u, S, by rw [h.prefix_eq]; exact h⟩
  have e : occLen C θ A P.length = u.length := by
    unfold occLen
    split
    · next h' =>
      obtain ⟨S₂, h₂⟩ := h'.choose_spec
      obtain ⟨-, e2, -⟩ := C.maxOcc_eq_of_start h.1 h₂.1 h.2.1 h₂.2.1
        (by rw [h.prefix_eq])
      rw [← e2]
    · next h' => exact absurd hex h'
  unfold mirLab
  rw [e]
  have l := congrArg List.length h.1
  simp only [List.length_append] at l
  omega

theorem mirLab_mirLab (hC : C.Axioms) {θ : ℕ} {A P u S : List α} (h : C.LongOcc θ A P u S) :
    mirLab C θ (winv C.inv A) (mirLab C θ A P.length) = P.length := by
  rw [mirLab_eq h, ← winv_length C.inv S, mirLab_eq (longOcc_winv hC h), winv_length]

variable {θ : ℕ} {A : List α}

theorem ofWord_label_occ (hC : C.Axioms) (H : C.WordHyp θ A) {a : ℕ}
    (ha : a ∈ (TState.ofWord C θ A).labels) :
    ∃ P u S, C.LongOcc θ A P u S ∧ P.length = a := by
  rw [TState.ofWord_labels hC H, RankCtx.mem_longStarts] at ha
  obtain ⟨hle, u, S, h⟩ := ha
  refine ⟨_, u, S, h, ?_⟩
  simp only [List.length_take]
  omega

theorem ofWord_mirOcc (hC : C.Axioms) (H : C.WordHyp θ A) (H' : C.WordHyp θ (winv C.inv A))
    {a : ℕ} {P x k y S c : List α} (h : (TState.ofWord C θ A).Occ C a P x k y S c) :
    mirLab C θ A a ∈ (TState.ofWord C θ (winv C.inv A)).labels ∧
    ∃ x' k' y' c', (TState.ofWord C θ (winv C.inv A)).Occ C (mirLab C θ A a) (winv C.inv S)
      x' k' y' (winv C.inv P) c' ∧ x' ++ k' ++ y' = winv C.inv (x ++ k ++ y) := by
  obtain ⟨hl, hlong⟩ := TState.ofWord_occ hC H h
  have e : mirLab C θ A a = (winv C.inv S).length := by
    rw [← hl, mirLab_eq hlong, winv_length]
  obtain ⟨hm, x', k', y', b, hu, ho⟩ := TState.ofWord_occ_of_long hC H' (longOcc_winv hC hlong)
  rw [e]
  exact ⟨hm, x', k', y', b, ho, hu.symm⟩

theorem ofWord_labels_mirror (hC : C.Axioms) (H : C.WordHyp θ A)
    (H' : C.WordHyp θ (winv C.inv A)) :
    (TState.ofWord C θ (winv C.inv A)).labels =
      (TState.ofWord C θ A).labels.reverse.map (mirLab C θ A) := by
  apply TC.sorted_ext
  · exact TState.ofWord_sorted hC H'
  · rw [List.pairwise_map, List.pairwise_reverse]
    refine (TState.ofWord_sorted hC H).imp_of_mem ?_
    intro a b ha hb hab
    obtain ⟨P, u, S, h, hP⟩ := ofWord_label_occ hC H ha
    obtain ⟨P₂, u₂, S₂, h₂, hP₂⟩ := ofWord_label_occ hC H hb
    rw [← hP, ← hP₂, mirLab_eq h, mirLab_eq h₂]
    have l0 := TC.maxOcc_end_lt_of_start_lt (C := C) (h.1.symm.trans h₂.1) h.2.1 h₂.2.1
      (by omega)
    have l1 := congrArg List.length h.1
    have l2 := congrArg List.length h₂.1
    simp only [List.length_append] at l1 l2
    omega
  · intro i
    constructor
    · intro hi
      obtain ⟨P, u, S, h, hP⟩ := ofWord_label_occ hC H' hi
      have h' := longOcc_winv hC h
      rw [winv_winv hC.inv_inv] at h'
      rw [List.mem_map]
      refine ⟨(winv C.inv S).length, List.mem_reverse.mpr ?_, ?_⟩
      · rw [TState.ofWord_labels hC H]
        exact h'.mem_longStarts
      · rw [mirLab_eq h', winv_length, hP]
    · intro hi
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
      have ha' := List.mem_reverse.mp ha
      obtain ⟨P, x, k, y, S, c, ho⟩ := TState.occ_exists (TState.ofWord_invG hC H) ha'
      exact (ofWord_mirOcc hC H H' ho).1

def MirOcc [DecidableEq ι] [DecidableEq κ] (C : RankCtx α) (s : TState ι α) (a : ι)
    (t : TState κ α) (b : κ) : Prop :=
  ∀ P x k y S c, s.Occ C a P x k y S c →
    ∃ x' k' y' c', t.Occ C b (winv C.inv S) x' k' y' (winv C.inv P) c' ∧
      x' ++ k' ++ y' = winv C.inv (x ++ k ++ y)

structure MSim [DecidableEq ι] [DecidableEq κ] (C : RankCtx α) (s : TState ι α)
    (t : TState κ α) (f : ι → κ) : Prop where
  word : t.word = winv C.inv s.word
  labels : t.labels = s.labels.reverse.map f
  occ : ∀ a ∈ s.labels, MirOcc C s a t (f a)

theorem ofWord_msim (hC : C.Axioms) (H : C.WordHyp θ A) (H' : C.WordHyp θ (winv C.inv A)) :
    MSim C (TState.ofWord C θ A) (TState.ofWord C θ (winv C.inv A)) (mirLab C θ A) where
  word := by rw [TState.ofWord_word, TState.ofWord_word]
  labels := ofWord_labels_mirror hC H H'
  occ := fun _ _ _ _ _ _ _ _ h => (ofWord_mirOcc hC H H' h).2

theorem erase_map_inj [DecidableEq ι] [DecidableEq κ] {f : ι → κ} {L : List ι}
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) {a : ι} (ha : a ∈ L) :
    ∀ l : List ι, (∀ c ∈ l, c ∈ L) → (l.map f).erase (f a) = (l.erase a).map f := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons b t ih =>
    intro hl
    have hb := hl b (by simp)
    have ht : ∀ c ∈ t, c ∈ L := fun c hc => hl c (by simp [hc])
    by_cases e : b = a
    · subst e
      simp
    · have e' : f b ≠ f a := fun h => e (hinj b hb a ha h)
      simp only [List.map_cons, List.erase_cons, beq_iff_eq, e, e', ↓reduceIte, ih ht]

theorem reverse_erase_of_nodup [DecidableEq ι] {l : List ι} (h : l.Nodup) (a : ι) :
    (l.erase a).reverse = l.reverse.erase a := by
  rw [h.erase_eq_filter, (List.nodup_reverse.mpr h).erase_eq_filter, List.filter_reverse]

theorem msim_before [DecidableEq ι] [DecidableEq κ] (K : TC.Std C) {s : TState ι α}
    {t : TState κ α} (hs : s.InvG C) (hnd : s.labels.Nodup) (ht : t.InvG C)
    (hndt : t.labels.Nodup) {f : ι → κ} (h : MSim C s t f) {a b : ι}
    (hab : Before a b s.labels) (hne : f a ≠ f b) : Before (f b) (f a) t.labels := by
  obtain ⟨ha, hb⟩ := before_mem _ hab
  obtain ⟨P, x, k, y, S, c, ho⟩ := TState.occ_exists hs ha
  obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, ho₂⟩ := TState.occ_exists hs hb
  obtain ⟨x', k', y', c', ho', -⟩ := h.occ a ha P x k y S c ho
  obtain ⟨x₂', k₂', y₂', c₂', ho₂', -⟩ := h.occ b hb P₂ x₂ k₂ y₂ S₂ c₂ ho₂
  have l1 := TC.occ_start_lt K hs hnd hab ho ho₂
  have W := (TState.occ_word ho).symm.trans (TState.occ_word ho₂)
  have l2 := TC.maxOcc_end_lt_of_start_lt W (occAux_data _ _ _ ho).1
    (occAux_data _ _ _ ho₂).1 l1
  have l3 := congrArg List.length W
  simp only [List.length_append] at l2 l3
  have hfa : f a ∈ t.labels := occAux_mem _ _ _ ho'
  have hfb : f b ∈ t.labels := occAux_mem _ _ _ ho₂'
  rcases TC.before_total _ hfb hfa (Ne.symm hne) with e | e
  · exact e
  · exfalso
    have l4 := TC.occ_start_lt K ht hndt e ho' ho₂'
    rw [winv_length, winv_length] at l4
    omega

theorem msim_step [DecidableEq ι] [DecidableEq κ] (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    {s : TState ι α} {t : TState κ α} {f : ι → κ} {L : List ι}
    (hs : s.InvG C) (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup)
    (hsub : ∀ a ∈ s.labels, a ∈ L) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b)
    (h : MSim C s t f) {a₀ : ι} (ha₀ : a₀ ∈ L) :
    MSim C (s.step C a₀) (t.step C (f a₀)) f := by
  by_cases hin : a₀ ∈ s.labels
  swap
  · have hin' : f a₀ ∉ t.labels := by
      rw [h.labels]
      intro hm
      obtain ⟨c, hc, e⟩ := List.mem_map.mp hm
      have hc' := List.mem_reverse.mp hc
      exact hin (hinj c (hsub c hc') a₀ ha₀ e ▸ hc')
    rw [TState.step_of_not_mem C a₀ s hin, TState.step_of_not_mem C (f a₀) t hin']
    exact h
  obtain ⟨P, x, k, y, S, c, ho⟩ := TState.occ_exists hs hin
  obtain ⟨x', k', y', c', ho', hw⟩ := h.occ a₀ hin P x k y S c ho
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨r, hr, v, hv⟩ := ofWord_occAux_compl K.ax _ _ _ _ _ hi ho
  have hrl := (K.ax.root_primitive r hr).length_pos
  obtain ⟨w₀, -, hwv⟩ := RankCtx.IsCompl.rotate_pow hv hrl
  have hv' : C.IsCompl (winv C.inv (r.rotate (x ++ k ++ y).length)) (x' ++ k' ++ y')
      (winv C.inv v) := ⟨v, by rw [hw]; exact hwv, rfl⟩
  have w1 := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs ho hr hv
  have w2 := TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht ho'
    (K.ax.root_inv _ (K.ax.root_rotate r hr _)) hv'
  have hwrd : (t.step C (f a₀)).word = winv C.inv (s.step C a₀).word := by
    rw [w1, w2, ← hcan]
    simp only [winv_append, List.append_assoc]
  refine ⟨hwrd, ?_, ?_⟩
  · rw [TState.labels_step, TState.labels_step, h.labels,
      erase_map_inj hinj ha₀ _ (fun c hc => hsub c (List.mem_reverse.mp hc)),
      reverse_erase_of_nodup hnd]
  · intro b hb P₁ x₁ k₁ y₁ S₁ c₁ h₁
    have hb' : b ∈ s.labels ∧ b ≠ a₀ := by
      rw [TState.labels_step, List.Nodup.mem_erase_iff hnd] at hb
      exact ⟨hb.2, hb.1⟩
    obtain ⟨P₂, x₂, k₂, y₂, S₂, c₂, h₂⟩ := TState.occ_exists hs hb'.1
    obtain ⟨x₂', k₂', y₂', c₂', h₂', -⟩ := h.occ b hb'.1 P₂ x₂ k₂ y₂ S₂ c₂ h₂
    have hfne : f a₀ ≠ f b := fun e => hb'.2 (hinj _ (hsub _ hb'.1) _ ha₀ e.symm)
    rcases TC.before_total _ hin hb'.1 (Ne.symm hb'.2) with e | e
    ·
      have e' := msim_before K hs hnd ht hndt h e hfne
      obtain ⟨P₃, x₃, c₃, h₃, -⟩ := TC.occ_step_keep_right K hs hnd e h₂
      obtain ⟨y₄, S₄, c₄, h₄, -⟩ := TC.occ_step_keep_left K ht hndt e' h₂'
      obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax h₁ h₃
      subst eP ex ek ey eS
      obtain ⟨hM₃, hc₃, hfc₃, hkc₃⟩ := occAux_data _ _ _ h₃
      obtain ⟨hM₄, hc₄, hfc₄, hkc₄⟩ := occAux_data _ _ _ h₄
      have W : winv C.inv S₁ ++ (winv C.inv y₁ ++ winv C.inv k₁ ++ winv C.inv x₁) ++
          winv C.inv P₁ = winv C.inv S₁ ++ (x₂' ++ k₂' ++ y₄) ++ S₄ := by
        rw [← TState.occ_word h₄, hwrd, TState.occ_word h₃]
        simp only [winv_append, List.append_assoc]
      have hMi : C.MaxOcc (winv C.inv S₁) (winv C.inv y₁ ++ winv C.inv k₁ ++ winv C.inv x₁)
          (winv C.inv P₁) := by
        have := K.ax.maxOcc_winv hM₃
        simpa only [winv_append, List.append_assoc] using this
      obtain ⟨hww, hSS⟩ := TC.same_start K.ax W hMi hM₄ (K.ax.root_inv _ hc₃)
        (fracPower_winv C.inv (RankCtx.fracPower_core hfc₃))
        (by rw [winv_length, winv_length]; exact hkc₃) hc₄ (RankCtx.fracPower_core hfc₄) hkc₄
      refine ⟨x₂', k₂', y₄, c₄, ?_, ?_⟩
      · rw [hSS]
        exact h₄
      · rw [← hww]
        simp only [winv_append, List.append_assoc]
    ·
      have e' := msim_before K hs hnd ht hndt h e (Ne.symm hfne)
      obtain ⟨y₃, S₃, c₃, h₃, -⟩ := TC.occ_step_keep_left K hs hnd e h₂
      obtain ⟨P₄, x₄, c₄, h₄, -⟩ := TC.occ_step_keep_right K ht hndt e' h₂'
      obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax h₁ h₃
      subst eP ex ek ey eS
      obtain ⟨hM₃, hc₃, hfc₃, hkc₃⟩ := occAux_data _ _ _ h₃
      obtain ⟨hM₄, hc₄, hfc₄, hkc₄⟩ := occAux_data _ _ _ h₄
      have W : winv C.inv S₁ ++ (winv C.inv y₁ ++ winv C.inv k₁ ++ winv C.inv x₁) ++
          winv C.inv P₁ = P₄ ++ (x₄ ++ k₂' ++ y₂') ++ winv C.inv P₁ := by
        rw [← TState.occ_word h₄, hwrd, TState.occ_word h₃]
        simp only [winv_append, List.append_assoc]
      have hMi : C.MaxOcc (winv C.inv S₁) (winv C.inv y₁ ++ winv C.inv k₁ ++ winv C.inv x₁)
          (winv C.inv P₁) := by
        have := K.ax.maxOcc_winv hM₃
        simpa only [winv_append, List.append_assoc] using this
      obtain ⟨hPP, hww⟩ := TC.same_end K.ax W hMi hM₄ (K.ax.root_inv _ hc₃)
        (fracPower_winv C.inv (RankCtx.fracPower_core hfc₃))
        (by rw [winv_length, winv_length]; exact hkc₃) hc₄ (RankCtx.fracPower_core hfc₄) hkc₄
      refine ⟨x₄, k₂', y₂', c₄, ?_, ?_⟩
      · rw [hPP]
        exact h₄
      · rw [← hww]
        simp only [winv_append, List.append_assoc]

theorem msim_run [DecidableEq ι] [DecidableEq κ] (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X)) {f : ι → κ} {L : List ι}
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    ∀ (γ : List ι) (s : TState ι α) (t : TState κ α), s.InvG C → s.labels.Nodup →
      t.InvG C → t.labels.Nodup → (∀ a ∈ s.labels, a ∈ L) → (∀ a ∈ γ, a ∈ L) →
      MSim C s t f → MSim C (s.run C γ) (t.run C (γ.map f)) f := by
  intro γ
  induction γ with
  | nil =>
    intro s t _ _ _ _ _ _ h
    exact h
  | cons a₀ γ ih =>
    intro s t hs hnd ht hndt hsub hγ h
    show MSim C ((s.step C a₀).run C γ) ((t.step C (f a₀)).run C (γ.map f)) f
    have ha₀ := hγ a₀ (by simp)
    exact ih (s.step C a₀) (t.step C (f a₀)) (TState.invG_step K.ax K.S1 K.Sle K.τS a₀ s hs)
      (TC.labels_nodup_step C hnd a₀) (TState.invG_step K.ax K.S1 K.Sle K.τS (f a₀) t ht)
      (TC.labels_nodup_step C hndt (f a₀))
      (fun a ha => by
        rw [TState.labels_step] at ha
        exact hsub a (List.mem_of_mem_erase ha))
      (fun a ha => hγ a (List.mem_cons_of_mem _ ha))
      (msim_step K hcan hs hnd ht hndt hsub hinj h ha₀)

theorem hatOcc_winv (hC : C.Axioms) (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ →
      C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {P u S P' w S' : List α} (h : C.HatOcc P u S P' w S') :
    C.HatOcc (winv C.inv S) (winv C.inv u) (winv C.inv P) (winv C.inv S') (winv C.inv w)
      (winv C.inv P') := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hL, hR, hw, hM⟩ := h
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨w₀, -, hwv⟩ := RankCtx.IsCompl.rotate_pow hv hal
  refine ⟨winv C.inv (a.rotate u.length), winv C.inv v, winv C.inv R', winv C.inv E₂,
    winv C.inv E₁, winv C.inv E₃, winv C.inv v', winv C.inv D₂, winv C.inv D₁, winv C.inv D₃,
    winv C.inv L', winv C.inv w₁, winv C.inv x₁, hC.root_inv _ (hC.root_rotate a ha _),
    ⟨v, hwv, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_, htri _ _ _ T.triE, htri _ _ _ T.triD⟩, ?_, ?_, ?_,
    hC.maxOcc_winv hM⟩
  · rw [T.hR, winv_append]
  · rw [T.hL, winv_append]
  · rw [T.hv]
    simp only [winv_append, List.append_assoc]
  · have e : winv C.inv S ++ winv C.inv v ++ winv C.inv P = winv C.inv (P ++ v ++ S) := by
      simp only [winv_append, List.append_assoc]
    rw [e, hcan, T.hres]
    simp only [winv_append, List.append_assoc]
  · intro e
    apply T.hne
    have := congrArg List.length e
    rw [winv_length, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero this
  · have := congrArg (winv C.inv) hR
    simpa only [winv_append] using this
  · have := congrArg (winv C.inv) hL
    simpa only [winv_append] using this
  · rw [hw]
    simp only [winv_append, List.append_assoc]

theorem mir_root_len [DecidableEq ι] [DecidableEq κ] (hC : C.Axioms) {s : TState ι α}
    {t : TState κ α} {a : ι} {b : κ} {P x k y S c P' x' k' y' S' c' : List α}
    (h : s.Occ C a P x k y S c) (h' : t.Occ C b P' x' k' y' S' c')
    (hw : x' ++ k' ++ y' = winv C.inv (x ++ k ++ y)) : c'.length = c.length := by
  obtain ⟨-, hc, hfc, -⟩ := occAux_data _ _ _ h
  obtain ⟨-, hc', hfc', hkc'⟩ := occAux_data _ _ _ h'
  have h1 : FracPower (winv C.inv c) (x' ++ k' ++ y') := by
    rw [hw]
    exact fracPower_winv C.inv hfc
  have h2 := hC.root_length_eq hc' (hC.root_inv c hc) hfc' h1
    (by simp only [List.length_append]; omega)
  rw [winv_length] at h2
  exact h2.symm

theorem msim_side [DecidableEq ι] [DecidableEq κ] (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ →
      C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {s : TState ι α} {t : TState κ α} {f : ι → κ} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (ht : t.InvG C) (hndt : t.labels.Nodup)
    (hinj : ∀ a ∈ s.labels, ∀ b ∈ s.labels, f a = f b → a = b) (h : MSim C s t f)
    {γ : List ι} (hγ : ∀ c ∈ γ, c ∈ s.labels) {a : ι} (ha : a ∈ s.labels) (z' : List α)
    (B : ℕ) :
    t.Side C (γ.map f) (f a) z' B ↔ ∃ z, s.Side C γ a z B ∧ z' = winv C.inv z := by
  have hww := winv_winv K.ax.inv_inv
  have hrun : ∀ ρ : List ι, (∀ c ∈ ρ, c ∈ s.labels) →
      MSim C (s.run C ρ) (t.run C (ρ.map f)) f ∧ (s.run C ρ).InvG C ∧
        (t.run C (ρ.map f)).InvG C := fun ρ hρ =>
    ⟨msim_run K hcan hinj ρ s t hs hnd ht hndt (fun _ h => h) hρ h,
      TState.invG_run K.ax K.S1 K.Sle K.τS ρ s hs,
      TState.invG_run K.ax K.S1 K.Sle K.τS _ t ht⟩
  have fwd : ∀ ρ : List ι, (∀ c ∈ ρ, c ∈ s.labels) → ∀ P x k y S b,
      (s.run C ρ).Occ C a P x k y S b → ∃ x' k' y' c',
        (t.run C (ρ.map f)).Occ C (f a) (winv C.inv S) x' k' y' (winv C.inv P) c' ∧
        x' ++ k' ++ y' = winv C.inv (x ++ k ++ y) ∧ c'.length = b.length := by
    intro ρ hρ P x k y S b ho
    obtain ⟨M, -, -⟩ := hrun ρ hρ
    have hm : a ∈ (s.run C ρ).labels := occAux_mem _ _ _ ho
    obtain ⟨x', k', y', c', ho', hw⟩ := M.occ a hm P x k y S b ho
    exact ⟨x', k', y', c', ho', hw, mir_root_len K.ax ho ho' hw⟩
  have bwd : ∀ ρ : List ι, (∀ c ∈ ρ, c ∈ s.labels) → ∀ P x k y S b,
      (t.run C (ρ.map f)).Occ C (f a) P x k y S b → ∃ P₀ x₀ k₀ y₀ S₀ b₀,
        (s.run C ρ).Occ C a P₀ x₀ k₀ y₀ S₀ b₀ ∧ P = winv C.inv S₀ ∧ S = winv C.inv P₀ ∧
        x ++ k ++ y = winv C.inv (x₀ ++ k₀ ++ y₀) ∧ b.length = b₀.length := by
    intro ρ hρ P x k y S b ho
    obtain ⟨M, hsI, -⟩ := hrun ρ hρ
    have hm : f a ∈ (t.run C (ρ.map f)).labels := occAux_mem _ _ _ ho
    rw [M.labels] at hm
    obtain ⟨c, hc, e⟩ := List.mem_map.mp hm
    have hc' := List.mem_reverse.mp hc
    have hcs : c ∈ s.labels := ((TC.mem_labels_run C ρ s hnd).mp hc').1
    have hca : c = a := hinj c hcs a ha e
    subst hca
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hsI hc'
    obtain ⟨x', k', y', c', ho', hw, hl⟩ := fwd ρ hρ P₀ x₀ k₀ y₀ S₀ b₀ ho₀
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := TState.occ_unique K.ax ho ho'
    subst e1 e2 e3 e4 e5
    exact ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀, rfl, rfl, hw, by rw [← e6, hl]⟩
  by_cases hag : a ∈ γ
  · have hfa : f a ∈ γ.map f := List.mem_map_of_mem hag
    rw [TState.side_of_mem hfa, erase_map_inj hinj ha γ hγ]
    have hρ : ∀ c ∈ γ.erase a, c ∈ s.labels := fun c hc => hγ c (List.mem_of_mem_erase hc)
    constructor
    · rintro ⟨P, x, k, y, S, b, P', S', ho, hh, hB⟩
      obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀, e1, e2, e3, e4⟩ := bwd _ hρ _ _ _ _ _ _ ho
      subst e1 e2
      have hh' := hatOcc_winv K.ax hcan htri hh
      rw [e3, hww, hww, hww] at hh'
      refine ⟨winv C.inv z', (TState.side_of_mem hag).mpr
        ⟨P₀, x₀, k₀, y₀, S₀, b₀, winv C.inv S', winv C.inv P', ho₀, hh', by rw [hB, e4]⟩,
        (hww z').symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨P, x, k, y, S, b, P', S', ho, hh, hB⟩ := (TState.side_of_mem hag).mp hz
      obtain ⟨x', k', y', c', ho', hw, hc'⟩ := fwd _ hρ _ _ _ _ _ _ ho
      refine ⟨winv C.inv S, x', k', y', winv C.inv P, c', winv C.inv S', winv C.inv P', ho', ?_,
        by rw [hB, hc']⟩
      rw [hw]
      exact hatOcc_winv K.ax hcan htri hh
  · have hfa : f a ∉ γ.map f := by
      intro hm
      obtain ⟨c, hc, e⟩ := List.mem_map.mp hm
      exact hag (hinj c (hγ c hc) a ha e ▸ hc)
    rw [TState.side_of_not_mem hfa]
    constructor
    · rintro ⟨P, x, k, y, S, b, ho, rfl, hB⟩
      obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀, -, -, e3, e4⟩ := bwd γ hγ _ _ _ _ _ _ ho
      exact ⟨x₀ ++ k₀ ++ y₀, (TState.side_of_not_mem hag).mpr
        ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀, rfl, by rw [hB, e4]⟩, e3⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨P, x, k, y, S, b, ho, rfl, hB⟩ := (TState.side_of_not_mem hag).mp hz
      obtain ⟨x', k', y', c', ho', hw, hc'⟩ := fwd γ hγ _ _ _ _ _ _ ho
      exact ⟨winv C.inv S, x', k', y', winv C.inv P, c', ho', hw.symm, by rw [hB, hc']⟩

end Generic

section Concrete

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem ctxR_winv (X : Wd m) : winv (ctxR T).inv X = FreeGroup.invRev X := by
  rw [ctxR_inv, TowerGlue.winv_linv]

theorem ctxR_std (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n) : TC.Std (ctxR T) :=
  ⟨(hyps T (by omega) hτ (by omega)).1, by rw [ctxR_S]; omega, by rw [ctxR_S, ctxR_τ]; omega,
    by rw [ctxR_S, ctxR_τ]; omega⟩

theorem ctxR_can_winv (X : Wd m) :
    (ctxR T).can (winv (ctxR T).inv X) = winv (ctxR T).inv ((ctxR T).can X) := by
  rw [ctxR_winv, ctxR_winv, ctxR_can]
  exact T.ih7 k le_rfl X

theorem ctxR_tri_winv (D₁ D₂ D₃ : Wd m) (h : (ctxR T).Tri D₁ D₂ D₃) :
    (ctxR T).Tri (winv (ctxR T).inv D₂) (winv (ctxR T).inv D₁) (winv (ctxR T).inv D₃) := by
  rw [ctxR_winv, ctxR_winv, ctxR_winv]
  rw [ctxR_Tri] at h ⊢
  exact T.toTower.tri_invRev (by simp) h

theorem wordHyp_inv (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y : Wd m}
    (hY : Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1)) :
    (ctxR T).WordHyp (5 * τ + 3) (winv (ctxR T).inv Y) := by
  have h := f_scan_inv T (fun _ _ => false) (by omega) (by omega) _ Y hY
  rw [ctxR_winv]
  exact wordHyp_of_lam T (by omega) (by omega) h

theorem mirrorAt_of (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y : Wd m}
    (hY : Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1)) :
    MirrorAt T Y (mirLab (ctxR T) (5 * τ + 3) Y)
      (mirLab (ctxR T) (5 * τ + 3) (FreeGroup.invRev Y)) := by
  have K := ctxR_std T (by omega) (by omega)
  have H := wordHyp_of_lam T (by omega) (by omega) hY
  have H' := wordHyp_inv T hτ hn hY
  have hM := ofWord_msim K.ax H H'
  have hYi := ctxR_winv T Y
  rw [hYi] at H' hM
  have hs := TState.ofWord_invG K.ax H
  have ht := TState.ofWord_invG K.ax H'
  have hnd := TState.ofWord_nodup K.ax H
  have hndt := TState.ofWord_nodup K.ax H'
  have hleft : ∀ a ∈ (stW T Y).labels, mirLab (ctxR T) (5 * τ + 3) (FreeGroup.invRev Y)
      (mirLab (ctxR T) (5 * τ + 3) Y a) = a := by
    intro a ha
    obtain ⟨P, u, S, h, hP⟩ := ofWord_label_occ K.ax H ha
    have := mirLab_mirLab K.ax h
    rw [hYi, hP] at this
    exact this
  have hinj : ∀ a ∈ (stW T Y).labels, ∀ b ∈ (stW T Y).labels,
      mirLab (ctxR T) (5 * τ + 3) Y a = mirLab (ctxR T) (5 * τ + 3) Y b → a = b := by
    intro a ha b hb e
    rw [← hleft a ha, ← hleft b hb, e]
  refine ⟨hM.labels, hleft, ?_, ?_⟩
  · intro γ hγ a ha z' B
    have := msim_side K (ctxR_can_winv T) (ctxR_tri_winv T) hs hnd ht hndt hinj hM hγ ha z' B
    simp only [ctxR_winv] at this
    exact this
  · intro L hL hndL
    have hr := (msim_run K (ctxR_can_winv T) hinj L _ _ hs hnd ht hndt (fun _ h => h) hL
      hM).word
    have hp : (L.map (mirLab (ctxR T) (5 * τ + 3) Y)).Perm
        (L.reverse.map (mirLab (ctxR T) (5 * τ + 3) Y)) := by
      rw [List.map_reverse]
      exact (List.reverse_perm _).symm
    have hndφ : (L.map (mirLab (ctxR T) (5 * τ + 3) Y)).Nodup :=
      hndL.map_on (fun x hx y hy e => hinj x (hL x hx) y (hL y hy) e)
    show ((TState.ofWord (ctxR T) (5 * τ + 3) (FreeGroup.invRev Y)).run (ctxR T)
      (L.reverse.map (mirLab (ctxR T) (5 * τ + 3) Y))).word = _
    rw [← TState.ofWord_run_perm K.ax H' hp hndφ, hr, ctxR_winv]

def TieInv (tieW : Wd m → ℕ → Bool) : Prop :=
  ∀ Y ∈ S47.SCan (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1), ∀ P u S : Wd m,
    (ctxR T).LongOcc (5 * τ + 3) Y P u S →
      tieW (FreeGroup.invRev Y) S.length = tieW Y P.length

end Concrete

end RankR

end BurnsideOdd
