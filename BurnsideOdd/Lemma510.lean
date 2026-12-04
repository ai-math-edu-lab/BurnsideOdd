import BurnsideOdd.Lemma519B

namespace BurnsideOdd

namespace L510

variable {α ι : Type*} {C : RankCtx α}

section Words

theorem maxOcc_eq_of_end {A P u S P' u' S' : List α} (hA : A = P ++ u ++ S)
    (hA' : A = P' ++ u' ++ S') (hM : C.MaxOcc P u S) (hM' : C.MaxOcc P' u' S')
    (hl : S.length = S'.length) : P = P' ∧ u = u' ∧ S = S' := by
  have hS : S = S' := by
    have h1 : A.drop (A.length - S.length) = S := by
      rw [hA]
      simp only [List.length_append]
      rw [show P.length + u.length + S.length - S.length = (P ++ u).length by simp]
      exact List.drop_left
    have h2 : A.drop (A.length - S'.length) = S' := by
      rw [hA']
      simp only [List.length_append]
      rw [show P'.length + u'.length + S'.length - S'.length = (P' ++ u').length by simp]
      exact List.drop_left
    rw [← h1, ← h2, hl]
  subst hS
  have h3 : P ++ u = P' ++ u' := List.append_cancel_right (hA.symm.trans hA')
  rcases List.append_eq_append_iff.mp h3 with ⟨c, hP', hu⟩ | ⟨c, hP, hu'⟩
  · have hfr : C.IsFrac (c ++ u' ++ []) := by rw [List.append_nil, ← hu]; exact hM.1
    have hc := (hM'.2 c [] P S hP' (by simp) hfr).1
    subst hc
    simp at hP' hu
    exact ⟨hP'.symm, hu, rfl⟩
  · have hfr : C.IsFrac (c ++ u ++ []) := by rw [List.append_nil, ← hu']; exact hM'.1
    have hc := (hM.2 c [] P' S hP (by simp) hfr).1
    subst hc
    simp at hP hu'
    exact ⟨hP, hu'.symm, rfl⟩

theorem maxOcc_prefix_transfer {Z W₁ W₂ P u S : List α} (h₁ : Z <+: W₁) (h₂ : Z <+: W₂)
    (hW : W₁ = P ++ u ++ S) (hM : C.MaxOcc P u S) (hlt : P.length + u.length < Z.length) :
    ∃ S', W₂ = P ++ u ++ S' ∧ C.MaxOcc P u S' := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  obtain ⟨S', hS', hM'⟩ := L519.maxOcc_common_prefix (C := C) (R' := R₂) (hR₁.trans hW) hM hlt
  exact ⟨S', hR₂.symm.trans hS', hM'⟩

theorem prefix_split {Z W₁ W₂ B Z₁ : List α} (h₁ : Z <+: W₁) (h₂ : Z <+: W₂)
    (hW : W₁ = B ++ Z₁) (hB : B.length ≤ Z.length) :
    ∃ Z₂, W₂ = B ++ Z₂ ∧ Z.drop B.length <+: Z₁ ∧ Z.drop B.length <+: Z₂ := by
  have hBZ : B <+: Z := List.prefix_of_prefix_length_le (by rw [hW]; exact List.prefix_append _ _)
    h₁ hB
  obtain ⟨Zc, hZc⟩ := hBZ
  have hZc' : Z.drop B.length = Zc := by rw [← hZc]; simp
  rw [hZc']
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  refine ⟨Zc ++ R₂, ?_, ?_, ⟨R₂, rfl⟩⟩
  · rw [← hR₂, ← hZc, List.append_assoc]
  · have : B ++ (Zc ++ R₁) = B ++ Z₁ := by rw [← hW, ← hR₁, ← hZc, List.append_assoc]
    rw [← List.append_cancel_left this]
    exact List.prefix_append _ _

theorem sep_mono {G G' : List α} (h : C.Sep G) (hG : G <:+: G') : C.Sep G' := by
  obtain ⟨w, b, hb, hf, hw, hl⟩ := h
  exact ⟨w, b, hb, hf, hw.trans hG, hl⟩

theorem type2_E₂_lt (hC : C.Axioms) {L N Q v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (T : C.Type2 L (N ++ Q) v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hsep : C.Sep N) :
    ∃ N', N = E₂ ++ N' ∧ R' = N' ++ Q := by
  obtain ⟨w, b, hb, hfb, hwN, hl⟩ := hsep
  obtain ⟨c, hc, hcp⟩ := hC.pow_prefix_of_frac hb hfb (N := C.S) hl
  have hcN : (List.replicate C.S c).flatten <:+: N := hcp.isInfix.trans hwN
  obtain ⟨Na, Nb, hNab⟩ := hcN
  have hside : C.Side E₂ := ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩
  have hR := T.hR
  have hlt : E₂.length < Na.length + (List.replicate C.S c).flatten.length := by
    by_contra hge
    push Not at hge
    apply hC.side_runs E₂ hside c hc
    have hp1 : Na ++ (List.replicate C.S c).flatten <+: E₂ := by
      have p1 : Na ++ (List.replicate C.S c).flatten <+: N ++ Q := by
        rw [← hNab, List.append_assoc]
        exact List.prefix_append _ _
      have p2 : E₂ <+: N ++ Q := by rw [hR]; exact List.prefix_append _ _
      exact List.prefix_of_prefix_length_le p1 p2 (by simp only [List.length_append]; omega)
    obtain ⟨t', ht'⟩ := hp1
    exact ⟨Na, t', ht'⟩
  have hlN : E₂.length ≤ N.length := by
    rw [← hNab]
    simp only [List.length_append] at hlt ⊢
    omega
  rcases List.append_eq_append_iff.mp hR with ⟨c', hE, hRc⟩ | ⟨c', hN', hQ⟩
  ·
    have : c' = [] := by
      have := congrArg List.length hE
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst this
    have hRc' : Q = R' := by simpa using hRc
    exact ⟨[], by simpa using hE.symm, by rw [hRc']; simp⟩
  · exact ⟨c', hN', hQ⟩

theorem isCompl_unique (hC : C.Axioms) {a a₂ u v v₂ : List α} (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hv₂ : C.IsCompl a₂ u v₂) (hl : a.length = a₂.length)
    (hu : a.length ≤ u.length) : a = a₂ ∧ v = v₂ := by
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨w₂, hw₂, rfl⟩ := hv₂
  have hn : C.n ≠ 0 := by
    intro h0
    rw [h0] at hw
    have h5 := congrArg List.length hw
    simp only [List.length_append, List.replicate_zero, List.flatten_nil, List.length_nil] at h5
    omega
  have e1 : ((List.replicate C.n a).flatten).take a.length = a := by
    obtain ⟨n', hn'⟩ : ∃ n', C.n = n' + 1 := ⟨C.n - 1, by omega⟩
    rw [hn', List.replicate_succ, List.flatten_cons]
    exact List.take_left
  have e2 : ((List.replicate C.n a₂).flatten).take a₂.length = a₂ := by
    obtain ⟨n', hn'⟩ : ∃ n', C.n = n' + 1 := ⟨C.n - 1, by omega⟩
    rw [hn', List.replicate_succ, List.flatten_cons]
    exact List.take_left
  have e3 : (u ++ w).take a.length = u.take a.length := List.take_append_of_le_length hu
  have e4 : (u ++ w₂).take a₂.length = u.take a₂.length :=
    List.take_append_of_le_length (by omega)
  have haa : a = a₂ := by
    rw [← e1, ← e2, ← hw, ← hw₂, e3, e4, hl]
  subst haa
  refine ⟨rfl, ?_⟩
  have : u ++ w = u ++ w₂ := hw.trans hw₂.symm
  rw [List.append_cancel_left this]

theorem word_step (hC : C.Axioms) {P v N M₀ d Z₁ Z₂ : List α} (hd : d ∈ C.Root)
    (hsep : C.Sep N)
    {L₁ D₁₁ D₂₁ D₃₁ v₁ E₁₁ E₂₁ E₃₁ R₁ : List α}
    (T₁ : C.Type2 P (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₁)) v L₁ D₁₁ D₂₁ D₃₁ v₁ E₁₁
      E₂₁ E₃₁ R₁)
    {L₂ D₁₂ D₂₂ D₃₂ v₂ E₁₂ E₂₂ E₃₂ R₂ : List α}
    (T₂ : C.Type2 P (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₂)) v L₂ D₁₂ D₂₂ D₃₂ v₂ E₁₂
      E₂₂ E₃₂ R₂) :
    ∃ W, C.can (P ++ v ++ (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₁))) =
        W ++ (List.replicate C.τ d).flatten ++ Z₁ ∧
      C.can (P ++ v ++ (N ++ (M₀ ++ (List.replicate C.τ d).flatten ++ Z₂))) =
        W ++ (List.replicate C.τ d).flatten ++ Z₂ := by
  obtain ⟨N₁, -, hR₁⟩ := type2_E₂_lt hC T₁ hsep
  obtain ⟨N₂, -, hR₂⟩ := type2_E₂_lt hC T₂ hsep
  have r₁ : C.can (P ++ v ++ ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁)) =
      (L₁ ++ D₃₁ ++ v₁ ++ E₃₁ ++ N₁ ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₁ := by
    have := T₁.hres
    rw [hR₁] at this
    simp only [List.append_assoc] at this ⊢
    exact this
  have r₂ : C.can (P ++ v ++ ((N ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₂)) =
      (L₂ ++ D₃₂ ++ v₂ ++ E₃₂ ++ N₂ ++ M₀) ++ (List.replicate C.τ d).flatten ++ Z₂ := by
    have := T₂.hres
    rw [hR₂] at this
    simp only [List.append_assoc] at this ⊢
    exact this
  have hW := hC.turn_local_right hd r₁ r₂
  refine ⟨L₁ ++ D₃₁ ++ v₁ ++ E₃₁ ++ N₁ ++ M₀, ?_, ?_⟩
  · rw [← r₁]
    simp only [List.append_assoc]
  · rw [hW, ← r₂]
    simp only [List.append_assoc]

end Words

section Lists

variable [DecidableEq ι]

theorem before_trans {i j k : ι} :
    ∀ l : List ι, l.Nodup → Before i j l → Before j k l → Before i k l := by
  intro l
  induction l with
  | nil => intro _ h; simp [Before] at h
  | cons c l ih =>
    intro hnd hij hjk
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hci : c = i
    · subst hci
      rw [before_cons_self] at hij ⊢
      by_cases hcj : c = j
      · subst hcj
        exact absurd hij hc
      · rw [before_cons_ne hcj] at hjk
        exact (before_mem l hjk).2
    · rw [before_cons_ne hci] at hij ⊢
      by_cases hcj : c = j
      · subst hcj
        exact absurd (before_mem l hij).2 hc
      · rw [before_cons_ne hcj] at hjk
        exact ih hl hij hjk

theorem exists_succOf_of_before {a j : ι} :
    ∀ l : List ι, Before a j l → ∃ j₀, succOf a l = some j₀ := by
  intro l
  induction l with
  | nil => intro h; simp [Before] at h
  | cons c l ih =>
    intro h
    by_cases hc : c = a
    · subst hc
      rw [before_cons_self] at h
      rw [succOf_cons_self]
      cases l with
      | nil => simp at h
      | cons d l' => exact ⟨d, rfl⟩
    · rw [before_cons_ne hc] at h
      rw [succOf_cons_ne hc]
      exact ih h

end Lists

section Sim

variable [DecidableEq ι]

structure PSim (C : RankCtx α) (s t : TState ι α) (D : ι → Prop) (Z : List α) : Prop where
  pre_s : Z <+: s.word
  pre_t : Z <+: t.word
  mem : ∀ a, D a → a ∈ s.labels ∧ a ∈ t.labels
  occ : ∀ a, D a → ∀ P x k y S c, s.Occ C a P x k y S c →
    (P ++ (x ++ k ++ y)).length < Z.length ∧
      ∃ x' k' y' S' c', t.Occ C a P x' k' y' S' c' ∧ x ++ k ++ y = x' ++ k' ++ y'

theorem PSim.mono {s t : TState ι α} {D D' : ι → Prop} {Z : List α} (h : PSim C s t D Z)
    (hD : ∀ a, D' a → D a) : PSim C s t D' Z :=
  ⟨h.pre_s, h.pre_t, fun a ha => h.mem a (hD a ha), fun a ha => h.occ a (hD a ha)⟩

theorem later_block (K : TC.Std C) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {a j : ι} (hbef : Before a j s.labels) {P x k y S c Pj xj kj yj Sj cj : List α}
    (ho : s.Occ C a P x k y S c) (hoj : s.Occ C j Pj xj kj yj Sj cj) :
    ∃ N, C.Sep N ∧ S = N ++ (kj ++ yj ++ Sj) ∧ Pj ++ xj = P ++ (x ++ k ++ y) ++ N := by
  obtain ⟨j₀, hj₀⟩ := exists_succOf_of_before s.labels hbef
  have hj₀l : j₀ ∈ s.labels := succOf_mem _ hj₀
  obtain ⟨P₀, x₀, k₀, y₀, S₀, c₀, ho₀⟩ := TState.occ_exists hs hj₀l
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, hN₁, -, hS₁, hPx₁, -, -⟩ :=
    occAux_adj K.ax s.tail [] s.head yp cl hi hnd hj₀ ho ho₀
  have hw := TState.occ_word ho
  have hwj := TState.occ_word hoj
  have hpos : (P₀ ++ x₀).length ≤ (Pj ++ xj).length := by
    rcases before_of_succOf_before s.labels hnd hj₀ hbef with e | e
    · subst e
      obtain ⟨e1, e2, -, -, -, -⟩ := TState.occ_unique K.ax ho₀ hoj
      rw [e1, e2]
    · have h1 := TC.occ_end_before K hs hnd e ho₀ hoj
      simp only [List.length_append] at h1 ⊢
      omega
  have hlen : (P ++ (x ++ k ++ y)).length ≤ (Pj ++ xj).length := by
    rw [hPx₁] at hpos
    simp only [List.length_append] at hpos ⊢
    omega
  have hW : P ++ (x ++ k ++ y) ++ S = (Pj ++ xj) ++ (kj ++ yj ++ Sj) := by
    rw [← hw, hwj]
    simp [List.append_assoc]
  have hpre : P ++ (x ++ k ++ y) <+: Pj ++ xj :=
    List.prefix_of_prefix_length_le ⟨S, hW⟩ (List.prefix_append _ _) hlen
  obtain ⟨N, hN⟩ := hpre
  have hSN : S = N ++ (kj ++ yj ++ Sj) := by
    have : P ++ (x ++ k ++ y) ++ S = P ++ (x ++ k ++ y) ++ (N ++ (kj ++ yj ++ Sj)) := by
      rw [hW, ← hN, List.append_assoc]
    exact List.append_cancel_left this
  have hN₁N : N₁ <+: N := by
    have p1 : N₁ <+: S := by rw [hS₁]; exact List.prefix_append _ _
    have p2 : N <+: S := by rw [hSN]; exact List.prefix_append _ _
    apply List.prefix_of_prefix_length_le p1 p2
    have : (P₀ ++ x₀).length = (P ++ (x ++ k ++ y)).length + N₁.length := by
      rw [hPx₁, List.length_append]
    have : (Pj ++ xj).length = (P ++ (x ++ k ++ y)).length + N.length := by
      rw [← hN, List.length_append]
    omega
  exact ⟨N, sep_mono hN₁ hN₁N.isInfix, hSN, hN.symm⟩

theorem psim_block (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {a j : ι} (hj : D j)
    (hbef : Before a j s.labels) {P x k y S c x' k' y' S₂ c' : List α}
    (ho : s.Occ C a P x k y S c) (ho' : t.Occ C a P x' k' y' S₂ c')
    (hu : x ++ k ++ y = x' ++ k' ++ y') :
    ∃ N d Z₁ Z₂ Pj xj kj yj Sj cj, C.Sep N ∧ d ∈ C.Root ∧
      S = N ++ (d ++ (List.replicate C.τ d).flatten ++ Z₁) ∧
      S₂ = N ++ (d ++ (List.replicate C.τ d).flatten ++ Z₂) ∧
      (P ++ (x ++ k ++ y) ++ N ++ d ++ (List.replicate C.τ d).flatten).length < Z.length ∧
      Z.drop (P ++ (x ++ k ++ y) ++ N ++ d ++ (List.replicate C.τ d).flatten).length <+: Z₁ ∧
      Z.drop (P ++ (x ++ k ++ y) ++ N ++ d ++ (List.replicate C.τ d).flatten).length <+: Z₂ ∧
      s.Occ C j Pj xj kj yj Sj cj ∧
      kj ++ yj ++ Sj = d ++ (List.replicate C.τ d).flatten ++ Z₁ := by
  obtain ⟨hjs, -⟩ := h.mem j hj
  obtain ⟨Pj, xj, kj, yj, Sj, cj, hoj⟩ := TState.occ_exists hs hjs
  obtain ⟨hltj, -⟩ := h.occ j hj Pj xj kj yj Sj cj hoj
  obtain ⟨N, hN, hSN, hPN⟩ := later_block K hs hnd hbef ho hoj
  obtain ⟨-, hcj, hfcj, hkcj⟩ := occAux_data _ _ _ hoj
  have hfk : FracPower cj (([] : List α) ++ kj.take ((C.τ + 1) * cj.length) ++
      kj.drop ((C.τ + 1) * cj.length)) := by
    rw [List.nil_append, List.take_append_drop]
    exact RankCtx.fracPower_core hfcj
  obtain ⟨d, hd, -, hdw⟩ := K.ax.frac_block hcj hfk (by rw [List.length_take]; omega)
  have hkj : kj = d ++ (List.replicate C.τ d).flatten ++ kj.drop ((C.τ + 1) * cj.length) := by
    conv_lhs => rw [← List.take_append_drop ((C.τ + 1) * cj.length) kj, hdw]
    rw [List.replicate_succ, List.flatten_cons]
  set Z₁ := kj.drop ((C.τ + 1) * cj.length) ++ yj ++ Sj with hZ₁
  have hkZ : kj ++ yj ++ Sj = d ++ (List.replicate C.τ d).flatten ++ Z₁ := by
    conv_lhs => rw [hkj]
    simp [hZ₁, List.append_assoc]
  have hS : S = N ++ (d ++ (List.replicate C.τ d).flatten ++ Z₁) := by rw [hSN, hkZ]
  set B := P ++ (x ++ k ++ y) ++ N ++ d ++ (List.replicate C.τ d).flatten with hB
  have hsW : s.word = B ++ Z₁ := by
    rw [TState.occ_word ho, hS, hB]
    simp [List.append_assoc]
  have hBl : B.length < Z.length := by
    have e1 : (Pj ++ xj).length = (P ++ (x ++ k ++ y) ++ N).length := by rw [hPN]
    have e2 := congrArg List.length hkj
    simp only [List.length_append] at e1 e2 hltj
    rw [hB]
    simp only [List.length_append]
    omega
  obtain ⟨Z₂, htW, hc₁, hc₂⟩ := prefix_split h.pre_s h.pre_t hsW (Nat.le_of_lt hBl)
  have hS₂ : S₂ = N ++ (d ++ (List.replicate C.τ d).flatten ++ Z₂) := by
    have e : P ++ (x ++ k ++ y) ++ S₂ = P ++ (x ++ k ++ y) ++
        (N ++ (d ++ (List.replicate C.τ d).flatten ++ Z₂)) := by
      rw [hu, ← TState.occ_word ho', htW, hB, ← hu]
      simp [List.append_assoc]
    exact List.append_cancel_left e
  exact ⟨N, d, Z₁, Z₂, Pj, xj, kj, yj, Sj, cj, hN, hd, hS, hS₂, hBl, hc₁, hc₂, hoj, hkZ⟩

theorem psim_step (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (ht : t.InvG C) (hndt : t.labels.Nodup) {D : ι → Prop} {Z : List α} (h : PSim C s t D Z)
    {a₀ j : ι} (ha₀ : D a₀) (hj : D j) (hbef : Before a₀ j s.labels) :
    ∃ Z', PSim C (s.step C a₀) (t.step C a₀) (fun a => D a ∧ a ≠ a₀) Z' := by
  obtain ⟨ha₀s, ha₀t⟩ := h.mem a₀ ha₀
  obtain ⟨P, x, k, y, S, c, ho⟩ := TState.occ_exists hs ha₀s
  obtain ⟨-, x', k', y', S₂, c', ho', hu⟩ := h.occ a₀ ha₀ P x k y S c ho
  obtain ⟨N, d, Z₁, Z₂, Pj, xj, kj, yj, Sj, cj, hN, hd, hS, hS₂, hBl, hc₁, hc₂, hoj, hkZ⟩ :=
    psim_block K hs hnd h hj hbef ho ho' hu
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, -, -, T, -⟩ :=
    TState.turn_data K.ax K.τS hs ho
  obtain ⟨a₂, v₂, L'₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, ha₂, hv₂, -, -, T₂, -⟩ :=
    TState.turn_data K.ax K.τS ht ho'
  rw [← hu] at hv₂
  obtain ⟨-, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hlen : (C.τ + 1) * c.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hal : a.length = c.length :=
    K.ax.root_length_eq hcr ha hfc (RankCtx.IsCompl.fracPower hv) hlen
  have hal₂ : a₂.length = c.length :=
    K.ax.root_length_eq hcr ha₂ hfc (RankCtx.IsCompl.fracPower hv₂) hlen
  have hcl := (K.ax.root_primitive c hcr).length_pos
  obtain ⟨rfl, rfl⟩ := isCompl_unique K.ax ha hv hv₂ (by omega) (by
    have : c.length ≤ (C.τ + 1) * c.length := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  rw [hS] at T
  rw [hS₂] at T₂
  obtain ⟨W, e₁, e₂⟩ := word_step K.ax (M₀ := d) hd hN
    (by simpa only [List.append_assoc] using T) (by simpa only [List.append_assoc] using T₂)
  have hsw : (s.step C a₀).word = W ++ (List.replicate C.τ d).flatten ++ Z₁ := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs ho ha hv, hS]
    rw [← e₁]
  have hv' : C.IsCompl a (x' ++ k' ++ y') v := by rw [← hu]; exact hv
  have htw : (t.step C a₀).word = W ++ (List.replicate C.τ d).flatten ++ Z₂ := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht ho' ha hv', hS₂]
    rw [← e₂]
  set B := P ++ (x ++ k ++ y) ++ N ++ d ++ (List.replicate C.τ d).flatten with hB
  set Z' := W ++ (List.replicate C.τ d).flatten ++ Z.drop B.length with hZ'
  have hZ's : Z' <+: (s.step C a₀).word := by
    rw [hsw, hZ', List.append_assoc, List.append_assoc]
    exact (List.prefix_append_right_inj W).mpr ((List.prefix_append_right_inj _).mpr hc₁)
  have hZ't : Z' <+: (t.step C a₀).word := by
    rw [htw, hZ', List.append_assoc, List.append_assoc]
    exact (List.prefix_append_right_inj W).mpr ((List.prefix_append_right_inj _).mpr hc₂)
  have hsW : s.word = B ++ Z₁ := by
    rw [TState.occ_word ho, hS, hB]
    simp [List.append_assoc]
  have htW : t.word = B ++ Z₂ := by
    rw [TState.occ_word ho', hS₂, hB, ← hu]
    simp [List.append_assoc]
  have hZ'l : Z'.length = W.length + (List.replicate C.τ d).flatten.length + (Z.length - B.length) := by
    rw [hZ']
    simp only [List.length_append, List.length_drop]
  have hs₁ := TState.invG_step K.ax K.S1 K.Sle K.τS a₀ s hs
  have hnd₁ := TC.labels_nodup_step C hnd a₀
  refine ⟨Z', hZ's, hZ't, fun b hb => ⟨TState.mem_labels_step C (h.mem b hb.1).1 hb.2,
    TState.mem_labels_step C (h.mem b hb.1).2 hb.2⟩, ?_⟩
  rintro b ⟨hb, hba⟩ P₁ x₁ k₁ y₁ S₁ c₁ h₁
  obtain ⟨hbs, hbt⟩ := h.mem b hb
  obtain ⟨Pb, xb, kb, yb, Sb, cb, hob⟩ := TState.occ_exists hs hbs
  obtain ⟨hltb, xb', kb', yb', Sb', cb', hob', hub⟩ := h.occ b hb Pb xb kb yb Sb cb hob
  have wb := TState.occ_word hob
  have wb' := TState.occ_word hob'
  rcases TC.before_total _ ha₀s hbs (Ne.symm hba) with e | e
  ·
    obtain ⟨P₃, x₃, c₃, h₃, -⟩ := TC.occ_step_keep_right K hs hnd e hob
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax h₁ h₃
    subst e1 e2 e3 e4 e5
    have e' := TC.before_transfer K hs hnd ht hndt e ha₀t hbt (Ne.symm hba) ho hob ho' hob'
    obtain ⟨P₄, x₄, c₄, h₄, -⟩ := TC.occ_step_keep_right K ht hndt e' hob'
    have w3 := TState.occ_word h₁
    have w4 := TState.occ_word h₄
    have l1 := congrArg List.length (hsw.symm.trans w3)
    have l2 := congrArg List.length (hsW.symm.trans wb)
    have l3 := congrArg List.length (htw.symm.trans w4)
    have l4 := congrArg List.length (htW.symm.trans wb')
    have l5 := congrArg List.length hub
    simp only [List.length_append] at l1 l2 l3 l4 l5 hltb hBl hZ'l
    have hend : (P₁ ++ (x₁ ++ k₁ ++ y₁)).length < Z'.length := by
      simp only [List.length_append]
      omega
    obtain ⟨S₅, h₅, hM₅⟩ := maxOcc_prefix_transfer hZ's hZ't w3 (occAux_data _ _ _ h₁).1
      (by simpa only [List.length_append] using hend)
    have l6 := congrArg List.length (htw.symm.trans h₅)
    simp only [List.length_append] at l6
    obtain ⟨eP, ew, -⟩ := maxOcc_eq_of_end h₅ w4 hM₅ (occAux_data _ _ _ h₄).1 (by omega)
    subst eP
    exact ⟨hend, x₄, kb', yb', Sb', c₄, h₄, ew⟩
  ·
    obtain ⟨y₃, S₃, c₃, h₃, -⟩ := TC.occ_step_keep_left K hs hnd e hob
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax h₁ h₃
    subst e1 e2 e3 e4 e5
    obtain ⟨P₅, x₅, c₅, h₅, -⟩ := TC.occ_step_keep_right K hs hnd hbef hoj
    have hbj : Before b j (s.step C a₀).labels := by
      rw [TState.labels_step]
      exact (TC.before_erase hba.symm (before_ne s.labels hnd hbef)
        s.labels).mpr (before_trans s.labels hnd e hbef)
    have hlt5 := TC.occ_end_before K hs₁ hnd₁ hbj h₁ h₅
    have w5 := TState.occ_word h₅
    have l1 := congrArg List.length (hsw.symm.trans w5)
    have l2 := congrArg List.length hkZ
    simp only [List.length_append] at l1 l2 hlt5 hBl hZ'l
    have hend : (P₁ ++ (x₁ ++ k₁ ++ y₁)).length < Z'.length := by
      simp only [List.length_append]
      omega
    have e' := TC.before_transfer K hs hnd ht hndt e hbt ha₀t hba hob ho hob' ho'
    obtain ⟨y₄, S₄, c₄, h₄, -⟩ := TC.occ_step_keep_left K ht hndt e' hob'
    have w3 := TState.occ_word h₁
    obtain ⟨S₆, h₆, hM₆⟩ := maxOcc_prefix_transfer hZ's hZ't w3 (occAux_data _ _ _ h₁).1
      (by simpa only [List.length_append] using hend)
    obtain ⟨-, ew, -⟩ := RankCtx.maxOcc_eq_of_start h₆ (TState.occ_word h₄) hM₆
      (occAux_data _ _ _ h₄).1 rfl
    exact ⟨hend, xb', kb', y₄, S₄, c₄, h₄, ew⟩

theorem psim_run (K : TC.Std C) :
    ∀ (γ : List ι) {s t : TState ι α} {D : ι → Prop} {Z : List α}, s.InvG C →
      s.labels.Nodup → t.InvG C → t.labels.Nodup → PSim C s t D Z → γ.Nodup →
      (∀ a ∈ γ, D a) → (∀ a ∈ γ, ∃ j, D j ∧ j ∉ γ ∧ Before a j s.labels) →
      ∃ Z', PSim C (s.run C γ) (t.run C γ) (fun a => D a ∧ a ∉ γ) Z' := by
  intro γ
  induction γ with
  | nil =>
    intro s t D Z _ _ _ _ h _ _ _
    exact ⟨Z, h.mono (fun a ha => ha.1)⟩
  | cons a₀ γ ih =>
    intro s t D Z hs hnd ht hndt h hγ hD hlater
    obtain ⟨ha₀γ, hγ'⟩ := List.nodup_cons.mp hγ
    obtain ⟨j, hj, hjγ, hbef⟩ := hlater a₀ (by simp)
    obtain ⟨Z₁, h₁⟩ := psim_step K hs hnd ht hndt h (hD a₀ (by simp)) hj hbef
    have hne : ∀ a ∈ γ, a ≠ a₀ := fun a ha e => ha₀γ (e ▸ ha)
    obtain ⟨Z₂, h₂⟩ := ih (TState.invG_step K.ax K.S1 K.Sle K.τS a₀ s hs)
      (TC.labels_nodup_step C hnd a₀) (TState.invG_step K.ax K.S1 K.Sle K.τS a₀ t ht)
      (TC.labels_nodup_step C hndt a₀) h₁ hγ'
      (fun a ha => ⟨hD a (List.mem_cons_of_mem _ ha), hne a ha⟩)
      (fun a ha => by
        obtain ⟨j', hj', hj'γ, hb'⟩ := hlater a (List.mem_cons_of_mem _ ha)
        have hj'a₀ : j' ≠ a₀ := fun e => hj'γ (by simp [e])
        refine ⟨j', ⟨hj', hj'a₀⟩, fun hm => hj'γ (List.mem_cons_of_mem _ hm), ?_⟩
        rw [TState.labels_step]
        exact (TC.before_erase (hne a ha).symm hj'a₀.symm s.labels).mpr hb')
    refine ⟨Z₂, h₂.mono ?_⟩
    rintro a ⟨ha, haγ⟩
    exact ⟨⟨ha, fun e => haγ (by simp [e])⟩, fun hm => haγ (List.mem_cons_of_mem _ hm)⟩

theorem hat_transfer (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {a j : ι} (hj : D j)
    (hbef : Before a j s.labels) {P x k y S c x' k' y' S₂ c' : List α}
    (ho : s.Occ C a P x k y S c) (ho' : t.Occ C a P x' k' y' S₂ c')
    (hu : x ++ k ++ y = x' ++ k' ++ y')
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * c.length ≤ C.n * c.length)
    {P₁ w₁ S₁ P₂ w₂ S₂' : List α}
    (H₁ : C.HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (H₂ : C.HatOcc P (x' ++ k' ++ y') S₂ P₂ w₂ S₂') :
    w₂ = w₁ := by
  obtain ⟨N, d, Z₁, Z₂, -, -, -, -, -, -, hN, hd, hS, hS₂, -⟩ :=
    psim_block K hs hnd h hj hbef ho ho' hu
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have e₁ : S = (N ++ [] ++ d) ++ (List.replicate C.τ d).flatten ++ Z₁ := by
    rw [hS]; simp [List.append_assoc]
  have e₂ : S₂ = (N ++ [] ++ d) ++ (List.replicate C.τ d).flatten ++ Z₂ := by
    rw [hS₂]; simp [List.append_assoc]
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by rw [← TState.occ_word ho]; exact hs.1
  rw [e₁] at hA hM H₁
  rw [e₂, ← hu] at H₂
  exact K.ax.hat_local_right K.Sle hd hN hA hM hcr hfc
    (by simp only [List.length_append]; omega) hμ H₁ H₂

theorem side_transfer (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (ht : t.InvG C) (hndt : t.labels.Nodup) (hBs : s.Bounded C) (hBt : t.Bounded C)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {ρ : List ι} (hρ : ρ.Nodup)
    (hρD : ∀ a ∈ ρ, D a) {j : ι} (hj : D j) (hjρ : j ∉ ρ)
    (hρj : ∀ a ∈ ρ, Before a j s.labels) {i : ι} (hi : D i) (hij : Before i j s.labels)
    {z : List α} {B : ℕ} (hz : s.Side C ρ i z B) : t.Side C ρ i z B := by
  by_cases hiρ : i ∈ ρ
  · rw [TState.side_of_mem hiρ] at hz
    obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := hz
    have hγ := hρ.erase i
    have hiγ : i ∉ ρ.erase i := not_mem_erase_self hρ i
    have hjγ : j ∉ ρ.erase i := fun hm => hjρ (List.mem_of_mem_erase hm)
    obtain ⟨Z', h'⟩ := psim_run K (ρ.erase i) hs hnd ht hndt h hγ
      (fun a ha => hρD a (List.mem_of_mem_erase ha))
      (fun a ha => ⟨j, hj, hjγ, hρj a (List.mem_of_mem_erase ha)⟩)
    have hs' := TState.invG_run K.ax K.S1 K.Sle K.τS (ρ.erase i) s hs
    have hnd' := TState.labels_run_nodup C (ρ.erase i) s hnd
    obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hi, hiγ⟩ P x k y S b ho
    obtain ⟨z', B', hz'⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt
      (h.mem i hi).2 hρ
    rw [TState.side_of_mem hiρ] at hz'
    obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, Q', T', ho₂, hH₂, hB₂⟩ := hz'
    obtain ⟨eQ, ex, ek, ey, eS, eb⟩ := TState.occ_unique K.ax ho' ho₂
    subst eQ ex ek ey eS
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs (h.mem i hi).1
    obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hnd hγ hiγ ho₀ ho
    have hBd := hBs i (h.mem i hi).1 P₀ x₀ k₀ y₀ S₀ b₀ ho₀
    have hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length := by
      rw [hbl]
      have e1 : (2 * C.S + C.τ + 1) * b₀.length =
          2 * (C.S * b₀.length) + C.τ * b₀.length + 1 * b₀.length := by ring
      have e2 : (4 * C.S + 3 * C.τ + 3) * b₀.length =
          4 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
      have e3 : 2 * (C.S * b₀.length + (C.τ + 1) * b₀.length) =
          2 * (C.S * b₀.length) + 2 * (C.τ * b₀.length) + 2 * b₀.length := by ring
      rw [e1]
      rw [e2] at hBd
      rw [e3] at hlen
      omega
    have hbef' : Before i j (s.run C (ρ.erase i)).labels :=
      (TC.before_run C (ρ.erase i) s hiγ hjγ).mpr hij
    have hzz := hat_transfer K hs' hnd' h' ⟨hj, hjγ⟩ hbef' ho ho' hu hμ hH hH₂
    subst hzz
    obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
    obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
    have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb (by rw [hu]; exact hfb')
      (by simp only [List.length_append]; omega)
    rw [TState.side_of_mem hiρ]
    exact ⟨P, x', k', y', S₂, b', Q', T', ho', hH₂, by rw [hB, hbb]⟩
  · rw [TState.side_of_not_mem hiρ] at hz
    obtain ⟨P, x, k, y, S, b, ho, rfl, hB⟩ := hz
    obtain ⟨Z', h'⟩ := psim_run K ρ hs hnd ht hndt h hρ hρD
      (fun a ha => ⟨j, hj, hjρ, hρj a ha⟩)
    obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hi, hiρ⟩ P x k y S b ho
    obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
    obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
    have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb (by rw [hu]; exact hfb')
      (by simp only [List.length_append]; omega)
    rw [TState.side_of_not_mem hiρ]
    exact ⟨P, x', k', y', S₂, b', ho', hu, by rw [hB, hbb]⟩

end Sim

section OfWord

variable {θ : ℕ}

def InX (C : RankCtx α) (θ : ℕ) (A X : List α) (a : ℕ) : Prop :=
  a ∈ (TState.ofWord C θ A).labels ∧ ∀ P x k y S b, (TState.ofWord C θ A).Occ C a P x k y S b →
    (P ++ (x ++ k ++ y)).length < X.length

theorem psim_ofWord (hC : C.Axioms) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) :
    PSim C (TState.ofWord C θ (X ++ R)) (TState.ofWord C θ (X ++ R')) (InX C θ (X ++ R) X) X := by
  refine ⟨by rw [TState.ofWord_word]; exact List.prefix_append _ _,
    by rw [TState.ofWord_word]; exact List.prefix_append _ _, fun a ha => ⟨ha.1, ?_⟩,
    fun a ha P x k y S b ho => ⟨ha.2 P x k y S b ho, ?_⟩⟩
  · obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists (TState.ofWord_invG hC H) ha.1
    exact (L519.tracked_common_prefix hC H H' ho
      (by simpa only [List.length_append] using ha.2 P x k y S b ho)).1
  · obtain ⟨-, x', k', y', S', b', ho', hu⟩ := L519.tracked_common_prefix hC H H' ho
      (by simpa only [List.length_append] using ha.2 P x k y S b ho)
    exact ⟨x', k', y', S', b', ho', hu.symm⟩

end OfWord

end L510

end BurnsideOdd
