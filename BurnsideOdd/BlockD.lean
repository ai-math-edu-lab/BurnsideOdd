import BurnsideOdd.BlockC

namespace BurnsideOdd

namespace Blk

open RankCtx L510 S71 S71b S71c

variable {α ι : Type*}

theorem succOf_exists_of_rightOf [DecidableEq ι] {a b : ι} :
    ∀ (l₁ l₂ l₃ : List ι), (l₁ ++ a :: l₂ ++ b :: l₃).Nodup →
      ∃ c, succOf a (l₁ ++ a :: l₂ ++ b :: l₃) = some c := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ l₃ _
    cases l₂ with
    | nil => exact ⟨b, by simp [succOf_cons_self]⟩
    | cons d l₂ => exact ⟨d, by simp [succOf_cons_self]⟩
  | cons c l₁ ih =>
    intro l₂ l₃ hnd
    rw [List.cons_append, List.cons_append] at hnd ⊢
    obtain ⟨hc, hnd'⟩ := List.nodup_cons.mp hnd
    have hca : c ≠ a := by
      intro e
      apply hc
      rw [e]
      simp
    obtain ⟨d, hd⟩ := ih l₂ l₃ hnd'
    exact ⟨d, by rw [succOf_cons_ne hca]; exact hd⟩

section Sep

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

theorem drop_of_word {A P u S : List α} (h : A = P ++ u ++ S) : S = A.drop (P ++ u).length := by
  rw [h]
  simp

theorem cand_transfer_sep (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R'))
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ)
    {ut : ℕ} (hlast : seq.getLast? = some ut)
    {et : ℕ} (hends : ∀ i ∈ seq, ∃ v, OccAt C θ (X ++ R) i v ∧ i + v.length ≤ et)
    (het : et ≤ X.length) (hiso : C.StrongIsoIn (win (X ++ R) et (X.length - et)))
    (hsucc : ∀ q', succOf ut (TState.ofWord C θ (X ++ R')).labels = some q' →
      ¬ InX C θ (X ++ R') X q' → ∀ v, OccAt C θ (X ++ R') ut v →
      C.StrongIsoIn (win (X ++ R') (ut + v.length) (q' - (ut + v.length)))) :
    (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ := by
  set s := TState.ofWord C θ (X ++ R) with hsdef
  set t := TState.ofWord C θ (X ++ R') with htdef
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have hs := TState.ofWord_invG hC H
  have ht := TState.ofWord_invG hC H'
  have hnd := TState.ofWord_nodup hC H
  have hndt := TState.ofWord_nodup hC H'
  have hBs := TState.ofWord_bounded hC H
  have hBt := TState.ofWord_bounded hC H'
  have hsort := TState.ofWord_sorted hC H
  have hsortt := TState.ofWord_sorted hC H'
  have hP := psim_ofWord hC H H' (R := R) (R' := R')
  have hcm := hc.common
  have hseqs : seq.Pairwise (· < ·) := hsort.sublist hcm.consecutive.sublist
  have hseql : ∀ a ∈ seq, a ∈ s.labels := fun a ha => hcm.consecutive.subset ha
  have hutS : ut ∈ seq := List.mem_of_getLast? hlast
  have hutl : ut ∈ s.labels := hseql ut hutS
  have hmemle : ∀ a ∈ seq, a ≤ ut := fun a ha => le_of_getLast hseqs hlast ha
  have hetX : et < X.length := by
    by_contra hcon
    rw [show X.length - et = 0 by omega] at hiso
    unfold win at hiso
    rw [List.take_zero] at hiso
    exact h71_strongIso_ne_nil hC (le_trans H.S_pos hSτ) hiso
  obtain ⟨vt, hot, hvte⟩ := hends ut hutS
  have hDut : InX C θ (X ++ R) X ut := by
    refine ⟨hutl, fun P x k y S b ho => ?_⟩
    obtain ⟨hPl, hlong⟩ := TState.ofWord_occ hC H ho
    have hoa : OccAt C θ (X ++ R) ut (x ++ k ++ y) := ⟨P, S, hlong, hPl⟩
    rw [hoa.unique hot, List.length_append, hPl]
    omega
  have hDseq : ∀ a ∈ seq, InX C θ (X ++ R) X a := fun a ha =>
    inX_of_le hC H (hseql a ha) hDut (hmemle a ha)
  have hbefut : ∀ a ∈ seq, a ≠ ut → Before a ut s.labels := fun a ha hne =>
    (before_iff_lt _ hsort (hseql a ha) hutl).mpr (by have := hmemle a ha; omega)
  have hK : ∀ c, c ≤ ut → (c ∈ s.labels ↔ c ∈ t.labels) := fun c hc =>
    labels_le_iff hC H H' hDut hc
  have hconsec : seq <:+: t.labels :=
    infix_transfer hsort hsortt hK hcm.consecutive (fun c hc => hmemle c hc)
  obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs hutl
  obtain ⟨-, x₀', k₀', y₀', S₀', b₀', ho₀', hu₀⟩ := hP.occ ut hDut P₀ x₀ k₀ y₀ S₀ b₀ ho₀
  have hP₀l : (P₀ ++ (x₀ ++ k₀ ++ y₀)).length = ut + vt.length := by
    obtain ⟨hPl, hlong⟩ := TState.ofWord_occ hC H ho₀
    have hoa : OccAt C θ (X ++ R) ut (x₀ ++ k₀ ++ y₀) := ⟨P₀, S₀, hlong, hPl⟩
    rw [hoa.unique hot, List.length_append, hPl]
  obtain ⟨a, ha, b, hb, d, hd, M₁, M₂, G₀, G₁, hWi⟩ := hiso
  have hwin : win (X ++ R) et (X.length - et) = X.drop et := by
    unfold win
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp)]
    rw [List.take_of_length_le (by simp)]
  rw [hwin] at hWi
  set Gap := (X.drop (ut + vt.length)).take (et - (ut + vt.length)) with hGap
  have hXd : X.drop (ut + vt.length) = Gap ++ X.drop et := by
    rw [hGap]
    conv_lhs => rw [← List.take_append_drop (et - (ut + vt.length)) (X.drop (ut + vt.length))]
    rw [List.drop_drop]
    congr 2
    omega
  set N := Gap ++ G₀ ++ (List.replicate C.τ a).flatten with hN
  have hsepN : C.Sep N := by
    rw [hN]
    have := sep_of_pow (G₀ := Gap ++ G₀) (G₁ := []) hSτ ha (C := C)
    simpa [List.append_assoc] using this
  have hSform : ∀ R₀ : List α, (X ++ R₀).drop (ut + vt.length) =
      (N ++ M₁) ++ (List.replicate C.τ b).flatten ++
        (M₂ ++ (List.replicate C.τ d).flatten ++ G₁ ++ R₀) := by
    intro R₀
    rw [List.drop_append_of_le_length (by omega), hXd, ← hWi, hN]
    simp [List.append_assoc]
  have hS₀ : S₀ = (N ++ M₁) ++ (List.replicate C.τ b).flatten ++
      (M₂ ++ (List.replicate C.τ d).flatten ++ G₁ ++ R) := by
    rw [drop_of_word ((TState.ofWord_word C θ (X ++ R)).symm.trans (TState.occ_word ho₀)),
      hP₀l]
    exact hSform R
  have hS₀' : S₀' = (N ++ M₁) ++ (List.replicate C.τ b).flatten ++
      (M₂ ++ (List.replicate C.τ d).flatten ++ G₁ ++ R') := by
    rw [drop_of_word ((TState.ofWord_word C θ (X ++ R')).symm.trans (TState.occ_word ho₀')),
      ← hu₀, hP₀l]
    exact hSform R'
  have tr : ∀ (ρ : List ℕ) (i : ℕ) (z : List α) (B : ℕ), ρ.Nodup → (∀ a ∈ ρ, a ∈ seq) →
      i ∈ seq → s.Side C ρ i z B → t.Side C ρ i z B := by
    intro ρ i z B hρ hρs hi hz
    have hρD : ∀ a ∈ ρ, InX C θ (X ++ R) X a := fun a ha => hDseq a (hρs a ha)
    by_cases hutρ : ut ∈ ρ
    · by_cases hiut : i = ut
      · subst hiut
        rw [TState.side_of_mem hutρ] at hz
        obtain ⟨P, x, k, y, S, b', P', S', ho, hH, hB⟩ := hz
        have hγ := hρ.erase i
        have hiγ : i ∉ ρ.erase i := not_mem_erase_self hρ i
        have hγs : ∀ a ∈ ρ.erase i, a ∈ seq ∧ a ≠ i := fun a ha =>
          ⟨hρs a (List.mem_of_mem_erase ha), fun e => hiγ (e ▸ ha)⟩
        obtain ⟨Z', h'⟩ := psim_run K (ρ.erase i) hs hnd ht hndt hP hγ
          (fun a ha => hDseq a (hγs a ha).1)
          (fun a ha => ⟨i, hDut, hiγ, hbefut a (hγs a ha).1 (hγs a ha).2⟩)
        obtain ⟨-, x', k', y', S₂, b'', ho', hu⟩ := h'.occ i ⟨hDut, hiγ⟩ P x k y S b' ho
        obtain ⟨z', B', hz'⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt
          (hconsec.subset hutS) hρ
        rw [TState.side_of_mem hutρ] at hz'
        obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, Q', T', ho₂, hH₂, hB₂⟩ := hz'
        obtain ⟨eQ, ex, ek, ey, eS, eb⟩ := TState.occ_unique K.ax ho' ho₂
        subst eQ ex ek ey eS
        have hzz := hat_transfer_iso K hSτ hs hnd ht hndt hBs hP hγ
          (fun a ha => hDseq a (hγs a ha).1) hDut hiγ
          (fun a ha => hbefut a (hγs a ha).1 (hγs a ha).2) ho₀ ho₀' hb hsepN hS₀ hS₀'
          ho ho' hu hH hH₂
        subst hzz
        obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
        obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
        have hbb : b''.length = b'.length := K.ax.root_length_eq hbr hbr' hfb
          (by rw [hu]; exact hfb') (by simp only [List.length_append]; omega)
        rw [TState.side_of_mem hutρ]
        exact ⟨P, x', k', y', S₂, b'', Q', T', ho', hH₂, by rw [hB, hbb]⟩
      · exact side_transfer_last K hSτ hs hnd ht hndt hBs hBt hP hρ hρD hutρ
          (fun c hc hne => hbefut c (hρs c hc) hne) (hDseq i hi) (hbefut i hi hiut) hz
    · by_cases hiut : i = ut
      · subst hiut
        exact side_transfer_unturned K hs hnd ht hndt hP hρ hρD
          (fun c hc => ⟨i, hDut, hutρ, hbefut c (hρs c hc) (fun e => hutρ (e ▸ hc))⟩)
          hDut hutρ hz
      · exact side_transfer K hs hnd ht hndt hBs hBt hP hρ hρD hDut hutρ
          (fun c hc => hbefut c (hρs c hc) (fun e => hutρ (e ▸ hc))) (hDseq i hi)
          (hbefut i hi hiut) hz
  have hσs : ∀ a ∈ σ, a ∈ seq := hcm.sub
  have htog : ∀ a, a ∈ seq → ∀ c ∈ toggle a σ, c ∈ seq := by
    intro a ha c hc
    rcases mem_of_mem_toggle hc with e | e
    · exact e ▸ ha
    · exact hσs c e
  refine ⟨⟨hconsec, hcm.two, hcm.sub, hcm.nodup, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    intro a₀ a₁ h0 h1
    have ha₀ : a₀ ∈ seq := List.mem_of_getElem? h0
    have ha₁ : a₁ ∈ seq := List.mem_of_getElem? h1
    obtain ⟨ρ, hρ, hρa, hcase⟩ := hcm.c1 a₀ a₁ h0 h1
    have hρs' : ∀ a ∈ ρ, a ∈ seq := fun a ha => by
      rcases hρa a ha with e | e
      · exact e ▸ ha₀
      · exact e ▸ ha₁
    have htg : ∀ b, b ∈ seq → ∀ c ∈ toggle b ρ, c ∈ seq := by
      intro b hb c hc
      rcases mem_of_mem_toggle hc with e | e
      · exact e ▸ hb
      · exact hρs' c e
    refine ⟨ρ, hρ, hρa, ?_⟩
    rcases hcase with ⟨z, z', B, B', hz, hz', hne⟩ | ⟨z, z', B, B', hz, hz', hne⟩
    · exact Or.inl ⟨z, z', B, B', tr ρ a₁ z B hρ hρs' ha₁ hz,
        tr _ a₁ z' B' (toggle_nodup hρ) (htg a₀ ha₀) ha₁ hz', hne⟩
    · exact Or.inr ⟨z, z', B, B', tr ρ a₀ z B hρ hρs' ha₀ hz,
        tr _ a₀ z' B' (toggle_nodup hρ) (htg a₁ ha₁) ha₀ hz', hne⟩
  ·
    intro a₀ a₁ h0 h1
    have ha₀ : a₀ ∈ seq := List.mem_of_getElem? h0
    have ha₁ : a₁ ∈ seq := List.mem_of_getElem? h1
    obtain ⟨z, z', B, B', hz, hz', h3, h3'⟩ := hcm.c3 a₀ a₁ h0 h1
    exact ⟨z, z', B, B', tr σ a₁ z B hcm.nodup hσs ha₁ hz,
      tr _ a₁ z' B' (toggle_nodup hcm.nodup) (htog a₀ ha₀) ha₁ hz', h3, h3'⟩
  ·
    intro p a a' hp ha ha'
    have haS : a ∈ seq := List.mem_of_getElem? ha
    have ha'S : a' ∈ seq := List.mem_of_getElem? ha'
    obtain ⟨z, B, hz, h4⟩ := hcm.c4 p a a' hp ha ha'
    exact ⟨z, B, tr _ a' z B (toggle_nodup hcm.nodup) (htog a haS) ha'S hz, h4⟩
  ·
    intro p a hp hp' ha
    have haS : a ∈ seq := List.mem_of_getElem? ha
    obtain ⟨z, B, hz, h2⟩ := hc.c2 p a hp hp' ha
    exact ⟨z, B, tr σ a z B hcm.nodup hσs haS hz, h2⟩
  ·
    intro a ha
    have haS : a ∈ seq := List.mem_of_getLast? ha
    obtain ⟨z, B, hz, h2⟩ := hc.last a ha
    exact ⟨z, B, tr σ a z B hcm.nodup hσs haS hz, h2⟩
  ·
    intro a ℓ ha hr
    have hau : a = ut := Option.some.inj (ha.symm.trans hlast)
    subst hau
    have haS : a ∈ seq := List.mem_of_getLast? ha
    obtain ⟨hlt, hℓt⟩ := rightOf_lt hsortt hr
    obtain ⟨q', hq'⟩ : ∃ q', succOf a t.labels = some q' := by
      obtain ⟨l₁, l₂, l₃, hl⟩ := hr
      have := succOf_exists_of_rightOf l₁ l₂ l₃ (hl ▸ hndt)
      rw [hl]
      exact this
    have haq' := ofWord_succOf_lt _ hsortt hq'
    have hqσ : q' ∉ σ := fun hm => by have := hmemle q' (hσs q' hm); omega
    have hal : a ∈ t.labels := hconsec.subset haS
    have hσl : ∀ c ∈ σ, c ∈ t.labels := fun c hc => hconsec.subset (hσs c hc)
    obtain ⟨z, B, hz, h2⟩ := hc.last a ha
    have hzt := tr σ a z B hcm.nodup hσs haS hz
    by_cases hℓq : ℓ = q'
    · subst hℓq
      by_cases hqX : InX C θ (X ++ R') X ℓ
      ·
        have hP' := psim_ofWord hC H' H (R := R') (R' := R)
        have hDq : InX C θ (X ++ R) X ℓ := by
          refine ⟨(hP'.mem ℓ hqX).2, fun P x k y S b ho => ?_⟩
          obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁⟩ := TState.occ_exists ht hqX.1
          obtain ⟨hlt₁, x', k', y', S', b', ho', hu⟩ := hP'.occ ℓ hqX P₁ x₁ k₁ y₁ S₁ b₁ ho₁
          obtain ⟨e1, e2, e3, e4, -, -⟩ := TState.occ_unique K.ax ho' ho
          rw [← e1, ← e2, ← e3, ← e4, ← hu]
          exact hlt₁
        have hK' : ∀ c, c ≤ ℓ → (c ∈ t.labels ↔ c ∈ s.labels) := fun c hc =>
          labels_le_iff hC H' H hqX hc
        have hqs : succOf a s.labels = some ℓ := succOf_transfer hsortt hsort hK' hq' le_rfl
        obtain ⟨z₅, B₅, hz₅, h5⟩ := hc.c5 a ℓ ha (rightOf_of_succOf _ hqs)
        have hqσ' : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨hqσ, hcm.nodup⟩
        refine ⟨z₅, B₅, side_transfer_last K hSτ hs hnd ht hndt hBs hBt hP hqσ' ?_
          (List.mem_cons_self) ?_ (hDseq a haS)
          ((before_iff_lt _ hsort hutl hDq.1).mpr haq') hz₅, h5⟩
        · intro c hc
          rcases List.mem_cons.mp hc with e | e
          · rw [e]; exact hDq
          · exact hDseq c (hσs c e)
        · intro c hc hne
          rcases List.mem_cons.mp hc with e | e
          · exact absurd e hne
          · exact (before_iff_lt _ hsort (hseql c (hσs c e)) hDq.1).mpr
              (by have := hmemle c (hσs c e); omega)
      ·
        obtain ⟨vt', hot'⟩ := OccAt.of_label hC H' hal
        have hiso' := hsucc ℓ hq' hqX vt' hot'
        obtain ⟨z', B', hz', hlen, hB⟩ :=
          side_succ_of_iso hC H' hSτ hq' hot' hiso' hcm.nodup hσl hqσ hzt
        refine ⟨z', B', hz', ?_⟩
        rw [hB, show 2 * z'.length = 2 * z.length by rw [hlen]]
        exact h2
    ·
      have hℓσ : ℓ ∉ σ := fun hm => by have := hmemle ℓ (hσs ℓ hm); omega
      have hσℓ : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨hℓσ, hcm.nodup⟩
      obtain ⟨z₁, B₁, hz₁⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt hal hσℓ
      have h2s := hcm.two
      obtain ⟨p, hp⟩ : ∃ p, seq[seq.length - 2]? = some p :=
        ⟨seq[seq.length - 2]'(by omega), List.getElem?_eq_getElem _⟩
      have hla : seq[seq.length - 2 + 1]? = some a := by
        rw [show seq.length - 2 + 1 = seq.length - 1 by omega, ← List.getLast?_eq_getElem?]
        exact ha
      have hpa : succOf p t.labels = some a := succOf_of_infix hconsec hndt hp hla
      have hpa_lt : p < a := ofWord_succOf_lt _ hsortt hpa
      have hσl' : ∀ c ∈ ℓ :: σ, c ∈ t.labels := by
        intro c hc
        rcases List.mem_cons.mp hc with e | e
        · rw [e]; exact hℓt
        · exact hσl c e
      obtain ⟨hB, hlen⟩ := TState.side_congr' K.ax K.S1 K.Sle K.τS ht hndt hBt hpa hσℓ hcm.nodup
        hσl' hσl
        (by simp only [List.mem_cons]; constructor
            · rintro (e | e)
              · omega
              · exact e
            · exact Or.inr)
        (by simp only [List.mem_cons]; constructor
            · rintro (e | e)
              · omega
              · exact e
            · exact Or.inr)
        (by
          constructor
          · rintro ⟨m', hm', hsm⟩
            rw [hq'] at hsm
            have e := Option.some.inj hsm
            subst e
            rcases List.mem_cons.mp hm' with e | e
            · exact absurd e.symm hℓq
            · exact ⟨_, e, hq'⟩
          · rintro ⟨m', hm', hsm⟩
            exact ⟨m', List.mem_cons_of_mem _ hm', hsm⟩)
        hz₁ hzt
      refine ⟨z₁, B₁, hz₁, ?_⟩
      rw [hB, show 2 * z₁.length = 2 * z.length by rw [hlen]]
      exact h2

theorem inX_of_occAt (hC : C.Axioms) {X R : List α} (H : C.WordHyp θ (X ++ R)) {c : ℕ}
    {u : List α} (ho : OccAt C θ (X ++ R) c u) (hlt : c + u.length < X.length) :
    InX C θ (X ++ R) X c := by
  refine ⟨ho.mem_labels hC H, fun P x k y S b hoc => ?_⟩
  obtain ⟨hPl, hlong⟩ := TState.ofWord_occ hC H hoc
  have hoa : OccAt C θ (X ++ R) c (x ++ k ++ y) := ⟨P, S, hlong, hPl⟩
  rw [List.length_append, hPl, hoa.unique ho]
  exact hlt

theorem inX_transfer (hC : C.Axioms) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) {c : ℕ} (hc : InX C θ (X ++ R) X c) :
    InX C θ (X ++ R') X c := by
  have hP := psim_ofWord hC H H' (R := R) (R' := R')
  refine ⟨(hP.mem c hc).2, fun P x k y S b ho => ?_⟩
  obtain ⟨P₁, x₁, k₁, y₁, S₁, b₁, ho₁⟩ := TState.occ_exists (TState.ofWord_invG hC H) hc.1
  obtain ⟨hlt, x', k', y', S', b', ho', hu⟩ := hP.occ c hc P₁ x₁ k₁ y₁ S₁ b₁ ho₁
  obtain ⟨e1, e2, e3, e4, -, -⟩ := TState.occ_unique hC ho' ho
  rw [← e1, ← e2, ← e3, ← e4, ← hu]
  exact hlt

theorem occAt_common {X R R' : List α} {c : ℕ} {u u' : List α}
    (ho : OccAt C θ (X ++ R) c u) (hlt : c + u.length < X.length)
    (ho' : OccAt C θ (X ++ R') c u') : u' = u := by
  obtain ⟨P, S, hl, hP⟩ := ho
  obtain ⟨P', S', hl', hP'⟩ := ho'
  obtain ⟨S'', hW'', hM''⟩ := maxOcc_prefix_transfer (C := C) (Z := X) ⟨R, rfl⟩ ⟨R', rfl⟩
    hl.1 hl.2.1 (by omega)
  obtain ⟨-, hu, -⟩ := RankCtx.maxOcc_eq_of_start hW'' hl'.1 hM'' hl'.2.1 (by omega)
  exact hu.symm

end Sep

section C712

variable {C : RankCtx α} {θ : ℕ}

theorem cor_7_12_sep (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    (hτ4 : 4 ≤ C.τ) (hθ4 : 4 * C.τ + 1 ≤ θ)
    {P u M R Pre X : List α} {N₀ lo hi : ℕ}
    (H : C.WordHyp θ (P ++ u ++ (M ++ R)))
    (hlong : C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R))
    (hmeas : ∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧
      2 * u.length < hi * a.length)
    (hreg : Pre ++ (List.replicate N₀ X).flatten = P ++ u ++ M) (hpre : P.length ≤ Pre.length)
    (hN₀ : 8 ≤ N₀) (hX : Primitive X) (hXR : X ∉ C.Root) (h78 : R78 C X)
    (hsh : ∀ N', SideShift C θ (P ++ u ++ (M ++ R)) Pre X N')
    (hiso : ∀ kind seq σ, (TState.ofWord C θ (P ++ u ++ (M ++ R))).Cand C lam m kind seq σ →
      NoIso C θ (P ++ u ++ (M ++ R)) seq) :
    C.RightContext θ lam m lo hi P u M R := by
  set W := P ++ u ++ (M ++ R) with hWdef
  have hXl := hX.length_pos
  have hθ := θ_ge H
  have hWl : (List.replicate N₀ X).flatten.length = N₀ * X.length := length_flatten_replicate _ _
  have hPuM : (P ++ u ++ M).length = Pre.length + N₀ * X.length := by
    rw [← hreg, List.length_append, hWl]
  have hW : W = Pre ++ (List.replicate N₀ X).flatten ++ R := by
    rw [hWdef, hreg]
    simp only [List.append_assoc]
  have hWlen : (P ++ u ++ M).length ≤ W.length := by
    rw [hWdef]
    simp only [List.length_append]
    omega
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hc.common.consecutive.sublist
  obtain ⟨ut, hot⟩ := OccAt.of_label hC H
    (hc.common.consecutive.subset (pt_mem (show seq.length - 1 < seq.length by omega)))
  have mkReg : ∀ N', N' ≤ N₀ → Pre.length + N' * X.length ≤ pt seq (seq.length - 1) + ut.length →
      Reg C θ W seq Pre X N' := by
    intro N' hN' hlast
    refine ⟨⟨(List.replicate (N₀ - N') X).flatten ++ R, ?_⟩, hX, hXR, hc.common.consecutive, hpos,
      ⟨ut, hot, hlast⟩, fun h => absurd h (by omega)⟩
    rw [hW, show N₀ = N' + (N₀ - N') by omega, flatten_replicate_add, Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
  have h710 : ∀ N', N' ≤ N₀ → Pre.length + N' * X.length ≤ pt seq (seq.length - 1) + ut.length →
      N' ≤ 6 := fun N' hN' hlast =>
    lemma_7_10_after hC H hm h21 hlam hgap hbbb hc (mkReg N' hN' hlast) (hsh N') hτ4 h78
      (hiso kind seq σ hc) (by omega)
  have het : pt seq (seq.length - 1) + ut.length < Pre.length + N₀ * X.length := by
    by_contra hcon
    have := h710 N₀ le_rfl (by omega)
    omega
  have hends : ∀ i ∈ seq, ∃ v, OccAt C θ W i v ∧ i + v.length ≤ pt seq (seq.length - 1) + ut.length := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov⟩ := OccAt.of_label hC H (hc.common.consecutive.subset hi)
    refine ⟨v, hov, ?_⟩
    rcases Nat.lt_or_ge j (seq.length - 1) with hlt | hge
    · have := hov.lt_end hC (by omega) hot (by rw [← hpj]; exact pt_lt hs hlt (by omega))
      omega
    · have e : j = seq.length - 1 := by omega
      rw [← hpj, e] at hov ⊢
      rw [hov.unique hot]
  refine ⟨fun i hi => ?_, fun R' H' => ?_⟩
  · obtain ⟨v, hov, hend⟩ := hends i hi
    obtain ⟨P', S', hl', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl'.prefix_eq]
    exact hl'
  · set et := pt seq (seq.length - 1) + ut.length with het_def
    set ul := pt seq (seq.length - 1) with hul
    set W' := P ++ u ++ (M ++ R') with hW'def
    have hW' : W' = Pre ++ (List.replicate N₀ X).flatten ++ R' := by
      rw [hW'def, hreg]
      simp only [List.append_assoc]
    have eA : ∀ R₀ : List α, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
      simp [List.append_assoc]
    have H₀ : C.WordHyp θ ((P ++ u ++ M) ++ R) := by rw [← eA]; exact H
    have H₀' : C.WordHyp θ ((P ++ u ++ M) ++ R') := by rw [← eA]; exact H'
    have hc₀ : (TState.ofWord C θ ((P ++ u ++ M) ++ R)).Cand C lam m kind seq σ := by
      rw [← eA]; exact hc
    have hlast : seq.getLast? = some ul := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    obtain ⟨a, ha, hfa, hθa⟩ := hot.root
    have hot₀ : OccAt C θ ((P ++ u ++ M) ++ R) ul ut := by rw [← eA]; exact hot
    have hcommon : ∀ v, OccAt C θ ((P ++ u ++ M) ++ R') ul v → v = ut := fun v hv =>
      occAt_common hot₀ (by omega) hv
    have key : C.StrongIsoIn (win W et ((P ++ u ++ M).length - et)) ∧
        ∀ q', succOf ul (TState.ofWord C θ ((P ++ u ++ M) ++ R')).labels = some q' →
          ¬ InX C θ ((P ++ u ++ M) ++ R') (P ++ u ++ M) q' →
          ∀ v, OccAt C θ ((P ++ u ++ M) ++ R') ul v →
          C.StrongIsoIn (win ((P ++ u ++ M) ++ R') (ul + v.length) (q' - (ul + v.length))) := by
      by_cases hin : Pre.length < ul
      · by_cases hsh2 : ul + X.length + ut.length < Pre.length + N₀ * X.length
        · have ho' : OccAt C θ W (ul + X.length) ut :=
            hot.shift hW hin (by omega) (by omega) hsh2 (Nat.add_mod_right _ _)
          refine ⟨?_, ?_⟩
          · have hov := hot.overlap hC ho' (by omega) ha hfa ha hfa
            rw [Nat.min_self] at hov
            obtain ⟨P', S', hl', hP'⟩ := ho'
            obtain ⟨X', w, Y', hWw, hX', hw, hfw⟩ := ofWord_frac_piece hl'.1 hfa
              (x := max et (ul + X.length))
              (y := ul + X.length + ut.length) (by omega) (by omega) (by omega)
            have h3 : 3 * (C.τ * a.length) + (C.τ + 1) * a.length ≤ θ * a.length := by
              have : (4 * C.τ + 1) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ hθ4
              have e : (4 * C.τ + 1) * a.length = 3 * (C.τ * a.length) + (C.τ + 1) * a.length := by
                ring
              omega
            apply strongIso_mono (strongIso_of_frac hC ha hfw (by omega))
            rw [← win_of_eq hWw, hX', hw]
            exact win_sub W (by omega) (by omega) (by omega)
          ·
            intro q' hq' hqX v hv
            exfalso
            have ho'₀ : OccAt C θ ((P ++ u ++ M) ++ R) (ul + X.length) ut := by
              rw [← eA]; exact ho'
            have hDsh : InX C θ ((P ++ u ++ M) ++ R) (P ++ u ++ M) (ul + X.length) :=
              inX_of_occAt hC H₀ ho'₀ (by omega)
            have hDsh' := inX_transfer hC H₀ H₀' hDsh
            have hsortt := TState.ofWord_sorted hC H₀'
            have hle := succOf_le _ hsortt hq' hDsh'.1 (by omega)
            exact hqX (inX_of_le hC H₀' (succOf_mem _ hq') hDsh' hle)
        ·
          exfalso
          have hl2 := hot.len_lt_two hC (by omega) hW hX hXR (by omega) (by omega)
          have e1 : N₀ * X.length = (N₀ - 1) * X.length + X.length := by
            rw [← Nat.succ_mul, show (N₀ - 1).succ = N₀ by omega]
          have := h710 (N₀ - 1) (by omega) (by omega)
          omega
      ·
        have hXN : ∀ R₀ : List α, win (Pre ++ (List.replicate N₀ X).flatten ++ R₀) Pre.length
            (N₀ * X.length) = (List.replicate N₀ X).flatten := by
          intro R₀
          have := win_of_eq (W := Pre ++ (List.replicate N₀ X).flatten ++ R₀) rfl
          rwa [hWl] at this
        have h4 := R78.strongIso4 h78 hXl
        have h78' := h78
        obtain ⟨a₀, a₁, X₁, kr, mm, ha', -, hmm, hrot, -⟩ := h78'
        have hak : (List.replicate C.τ (a₀ ++ a₁)).flatten <:+: X.rotate kr := by
          rw [hrot]
          exact (pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
        have het2 : et ≤ Pre.length + 2 * X.length := by
          by_contra hcon
          have hpX : FracPower X (win W Pre.length (et - Pre.length)) := by
            refine ⟨N₀, ?_⟩
            rw [← hXN R, ← hW]
            exact win_sub W le_rfl (by omega) (by omega)
          have hpc : FracPower a (win W Pre.length (et - Pre.length)) := by
            apply S71.fracPower_infix hfa
            rw [← hot.win]
            exact win_sub W (by omega) (by omega) hot.end_le
          have := frac_window_lt_two hC hX hXR ha' hak ha hpX hpc
          rw [win_length (by omega)] at this
          omega
        have hX4 : ∀ R₀ : List α, win (Pre ++ (List.replicate N₀ X).flatten ++ R₀)
            (Pre.length + 2 * X.length) (4 * X.length) = (List.replicate 4 X).flatten := by
          intro R₀
          have hsplit : Pre ++ (List.replicate N₀ X).flatten ++ R₀ =
              (Pre ++ (List.replicate 2 X).flatten) ++ (List.replicate 4 X).flatten ++
              ((List.replicate (N₀ - 6) X).flatten ++ R₀) := by
            rw [show N₀ = 2 + 4 + (N₀ - 6) by omega, flatten_replicate_add,
              flatten_replicate_add]
            simp only [List.append_assoc, Nat.add_sub_cancel_left]
          have h4w := win_of_eq hsplit
          simp only [List.length_append, length_flatten_replicate] at h4w
          rw [← h4w]
        have h8 : 8 * X.length ≤ N₀ * X.length := Nat.mul_le_mul_right _ hN₀
        refine ⟨?_, ?_⟩
        · apply strongIso_mono h4
          rw [← hX4 R, ← hW]
          exact win_sub W (by omega) (by omega) (by omega)
        · intro q' hq' hqX v hv
          have hvut := hcommon v hv
          subst hvut
          have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ (List.replicate N₀ X).flatten ++ R' := by
            rw [← eA]
            exact hW'
          have hW₀'l : ((P ++ u ++ M) ++ R').length = Pre.length + N₀ * X.length + R'.length := by
            rw [hW₀']
            simp only [List.length_append, hWl]
          obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
          have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
            by_contra hcon
            exact hqX (inX_of_occAt hC H₀' how' (by omega))
          obtain ⟨c, hc', hfc, -⟩ := how'.root
          have hq'le : q' + w'.length ≤ ((P ++ u ++ M) ++ R').length := how'.end_le
          have hq6 : Pre.length + 6 * X.length ≤ q' := by
            by_cases hq'X : q' < (P ++ u ++ M).length
            · have hpX : FracPower X (win ((P ++ u ++ M) ++ R') (max q' Pre.length)
                  (Pre.length + N₀ * X.length - max q' Pre.length)) := by
                refine ⟨N₀, ?_⟩
                rw [← hXN R', ← hW₀']
                exact win_sub _ (by omega) (by omega) (by omega)
              have hpc : FracPower c (win ((P ++ u ++ M) ++ R') (max q' Pre.length)
                  (Pre.length + N₀ * X.length - max q' Pre.length)) := by
                apply S71.fracPower_infix hfc
                rw [← how'.win]
                exact win_sub _ (by omega) (by omega) hq'le
              have hlt2 := frac_window_lt_two hC hX hXR ha' hak hc' hpX hpc
              rw [win_length (by omega)] at hlt2
              omega
            · omega
          apply strongIso_mono h4
          rw [← hX4 R', ← hW₀']
          exact win_sub _ (by omega) (by omega) (by omega)
    rw [hW'def, eA]
    exact cand_transfer_sep hC hSτ H₀ H₀' hc₀ hlast (et := et) (by rw [← eA]; exact hends)
      (by omega) (by rw [← eA]; exact key.1) key.2

theorem cor_7_12_done (hC : C.Axioms) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    (hτ4 : 4 ≤ C.τ) (hθ4 : 4 * C.τ + 1 ≤ θ)
    {P u M R Pre X : List α} {N₀ lo hi : ℕ}
    (H : C.WordHyp θ (P ++ u ++ (M ++ R)))
    (hlong : C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R))
    (hmeas : ∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧
      2 * u.length < hi * a.length)
    (hreg : Pre ++ (List.replicate N₀ X).flatten = P ++ u ++ M) (hpre : P.length ≤ Pre.length)
    (hN₀ : 8 ≤ N₀) (hX : Primitive X) (hXR : X ∉ C.Root) (h78 : R78 C X)
    (hSτ : C.S ≤ C.τ) :
    C.RightContext θ lam m lo hi P u M R :=
  cor_7_12_sep hC hSτ hm h21 hlam hgap hbbb hτ4 hθ4 H hlong hmeas hreg hpre hN₀ hX hXR h78
    (fun _ => sideShift_holds hC H hSτ) (fun _ _ _ hc => noIso_holds hC H hSτ hc)

end C712

end Blk

end BurnsideOdd
