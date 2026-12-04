import BurnsideOdd.CtxDecide

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace LemFR

open L510

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

def C5At (C : RankCtx α) (s : TState ℕ α) (lam m : ℕ → ℕ) (kind : Bool) (seq σ : List ℕ)
    (ut y : ℕ) : Prop :=
  ∃ z B, s.Side C (y :: σ) ut z B ∧ Cmp kind (2 * z.length) (lam (m (seq.length - 1)) * B)

theorem succ_le_of_lt {l : List ℕ} (hs : l.Pairwise (· < ·)) {a c : ℕ} (ha : a ∈ l)
    (hc : c ∈ l) (hac : a < c) : ∃ b, succOf a l = some b ∧ b ≤ c := by
  have hbef : Before a c l := (before_iff_lt l hs ha hc).mpr hac
  obtain ⟨b, hb⟩ := exists_succOf_of_before l hbef
  exact ⟨b, hb, succOf_le l hs hb hc hac⟩

theorem endIn_of_inX (hC : C.Axioms) {A X : List α} (H : C.WordHyp θ A) {i : ℕ}
    (h : InX C θ A X i) : EndIn C θ A X i := by
  have hm := h.1
  rw [TState.ofWord_labels hC H] at hm
  obtain ⟨hiA, u, S, hlong⟩ := RankCtx.mem_longStarts.mp hm
  obtain ⟨-, x, k, y, b, hu, ho⟩ := TState.ofWord_occ_of_long hC H hlong
  have hl : (A.take i).length = i := by
    rw [List.length_take]
    omega
  rw [hl] at ho
  have hb := h.2 _ x k y S b ho
  refine ⟨u, S, hlong, ?_⟩
  rw [hu]
  simp only [List.length_append] at hb hl ⊢
  omega

variable {X R R' : List α}

theorem cand_iff_c5 (hC : C.Axioms) (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R'))
    {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ)
    {ut y : ℕ} (hlast : seq.getLast? = some ut)
    (hy : succOf ut (TState.ofWord C θ (X ++ R)).labels = some y)
    (hyX : InX C θ (X ++ R) X y) :
    (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ ↔
      C5At C (TState.ofWord C θ (X ++ R')) lam m kind seq σ ut y := by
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
  have hutq := ofWord_succOf_lt _ hsort hy
  have hyl : y ∈ s.labels := succOf_mem _ hy
  have hmemle : ∀ a ∈ seq, a ≤ ut := fun a ha => le_of_getLast hseqs hlast ha
  have hseql : ∀ a ∈ seq, a ∈ s.labels := fun a ha => hcm.consecutive.subset ha
  have hDseq : ∀ a ∈ seq, InX C θ (X ++ R) X a := fun a ha =>
    inX_of_le hC H (hseql a ha) hyX (by have := hmemle a ha; omega)
  have hbef : ∀ a ∈ seq, Before a y s.labels := fun a ha =>
    (before_iff_lt _ hsort (hseql a ha) hyl).mpr (by have := hmemle a ha; omega)
  have tr : ∀ (ρ : List ℕ) (i : ℕ) (z : List α) (B : ℕ), ρ.Nodup → (∀ a ∈ ρ, a ∈ seq) →
      i ∈ seq → s.Side C ρ i z B → t.Side C ρ i z B := by
    intro ρ i z B hρ hρs hi hz
    have hyρ : y ∉ ρ := fun hm => by have := hmemle y (hρs y hm); omega
    exact side_transfer K hs hnd ht hndt hBs hBt hP hρ (fun a ha => hDseq a (hρs a ha)) hyX hyρ
      (fun a ha => hbef a (hρs a ha)) (hDseq i hi) (hbef i hi) hz
  have hσs : ∀ a ∈ σ, a ∈ seq := hcm.sub
  have htog : ∀ a, a ∈ seq → ∀ c ∈ toggle a σ, c ∈ seq := by
    intro a ha c hc
    rcases mem_of_mem_toggle hc with e | e
    · exact e ▸ ha
    · exact hσs c e
  have hK : ∀ c, c ≤ y → (c ∈ s.labels ↔ c ∈ t.labels) := fun c hc =>
    labels_le_iff hC H H' hyX hc
  have hyt : succOf ut t.labels = some y := succOf_transfer hsort hsortt hK hy le_rfl
  have hconsec : seq <:+: t.labels :=
    infix_transfer hsort hsortt hK hcm.consecutive (fun c hc => by have := hmemle c hc; omega)
  constructor
  · intro hct
    obtain ⟨z, B, hz, h5⟩ := hct.c5 ut y hlast (rightOf_of_succOf _ hyt)
    exact ⟨z, B, hz, h5⟩
  rintro ⟨z5, B5, hz5, h55⟩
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
    by_cases hℓy : ℓ = y
    · subst hℓy
      exact ⟨z5, B5, hz5, h55⟩
    ·
      obtain ⟨z, B, hz, h2⟩ := hc.last a ha
      have hz' := tr σ a z B hcm.nodup hσs haS hz
      have hℓσ : ℓ ∉ σ := fun hm => by have := hmemle ℓ (hσs ℓ hm); omega
      have hσℓ : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨hℓσ, hcm.nodup⟩
      have hal : a ∈ t.labels := hconsec.subset haS
      obtain ⟨z₁, B₁, hz₁⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt hal hσℓ
      have h2s := hcm.two
      obtain ⟨p, hp⟩ : ∃ p, seq[seq.length - 2]? = some p :=
        ⟨seq[seq.length - 2]'(by omega), List.getElem?_eq_getElem _⟩
      have hla : seq[seq.length - 2 + 1]? = some a := by
        rw [show seq.length - 2 + 1 = seq.length - 1 by omega, ← List.getLast?_eq_getElem?]
        exact ha
      have hpa : succOf p t.labels = some a := succOf_of_infix hconsec hndt hp hla
      have hpa_lt : p < a := ofWord_succOf_lt _ hsortt hpa
      have hσl : ∀ c ∈ ℓ :: σ, c ∈ t.labels := by
        intro c hc
        rcases List.mem_cons.mp hc with e | e
        · rw [e]; exact hℓt
        · exact hconsec.subset (hσs c e)
      obtain ⟨hB, hlen⟩ := TState.side_congr' K.ax K.S1 K.Sle K.τS ht hndt hBt hpa hσℓ hcm.nodup
        hσl (fun c hc => hconsec.subset (hσs c hc))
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
            rw [hyt] at hsm
            have e := Option.some.inj hsm
            subst e
            rcases List.mem_cons.mp hm' with e | e
            · exact absurd e.symm hℓy
            · exact ⟨_, e, hyt⟩
          · rintro ⟨m', hm', hsm⟩
            exact ⟨m', List.mem_cons_of_mem _ hm', hsm⟩)
        hz₁ hz'
      refine ⟨z₁, B₁, hz₁, ?_⟩
      rw [hB, show 2 * z₁.length = 2 * z.length by rw [hlen]]
      exact h2

theorem cand_consec_ess (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {kind : Bool}
    {seq σ : List ℕ} (hc : (TState.ofWord C θ A).Cand C lam m kind seq σ) {p a' a : ℕ}
    (hp : 1 ≤ p) (ha' : seq[p - 1]? = some a') (ha : seq[p]? = some a) :
    (TState.ofWord C θ A).EssNonIso C a' a := by
  set s := TState.ofWord C θ A with hsdef
  have hY := H.sysAx hC
  have hcm := hc.common
  by_cases hp1 : p = 1
  · subst hp1
    obtain ⟨ρ, hρ, hρa, hcase⟩ := hcm.c1 a' a ha' ha
    exact ⟨ρ, hρ, hρa, hcase⟩
  have hp2 : 2 ≤ p := by omega
  have hlen : p < seq.length := lt_of_getElem? ha
  obtain ⟨z, B, hz, h2⟩ := hc.c2 (p - 1) a' (by omega) (by omega) ha'
  obtain ⟨z', B', hz', h4⟩ := hcm.c4 p a a' hp2 ha ha'
  have hlab : ∀ c ∈ seq, c ∈ s.labels := fun c hc' => hcm.consecutive.subset hc'
  have ha'l := hlab a' (List.mem_of_getElem? ha')
  have hal := hlab a (List.mem_of_getElem? ha)
  have hBB : B = B' := (hY.root ha'l hcm.nodup (toggle_nodup hcm.nodup) hz hz').1
  have hne_len : z.length ≠ z'.length := by
    intro e
    rw [e, hBB] at h2
    omega
  have hsucc : succOf a' s.labels = some a := by
    have ha'' : seq[p - 1 + 1]? = some a := by rw [show p - 1 + 1 = p by omega]; exact ha
    exact succOf_of_infix hcm.consecutive (TState.ofWord_nodup hC H) ha' ha''
  have hlt : a' < a := ofWord_succOf_lt _ (TState.ofWord_sorted hC H) hsucc
  have hσC : (s.sys C).Cfg σ := ⟨hcm.nodup, fun c hc' => hlab c (hcm.sub c hc')⟩
  set ρ := σ.filter (fun c => decide (c = a' ∨ c = a)) with hρdef
  have hρC : (s.sys C).Cfg ρ :=
    ⟨hcm.nodup.filter _, fun c hc' => hσC.2 c (List.mem_of_mem_filter hc')⟩
  have hρa : ∀ c ∈ ρ, c = a' ∨ c = a := fun c hc' => by
    simpa using (List.mem_filter.mp hc').2
  have hmem : a' ∈ σ ↔ a' ∈ ρ := by
    rw [hρdef, List.mem_filter]
    simp
  have hchg : (s.sys C).slen a' (toggle a σ) ≠ (s.sys C).slen a' σ := by
    rw [SideSys.slen_eq hY ha'l (hσC.tog hal) hz', SideSys.slen_eq hY ha'l hσC hz]
    exact fun e => hne_len e.symm
  have hchg' : (s.sys C).slen a' (toggle a ρ) ≠ (s.sys C).slen a' ρ := fun e =>
    hchg ((SideSys.toggle_change_iff hY ha'l hal (by omega) hσC hρC hmem).mpr e)
  obtain ⟨z₁, B₁, hz₁⟩ := hY.exists_side ha'l hρC.1
  obtain ⟨z₂, B₂, hz₂⟩ := hY.exists_side ha'l (toggle_nodup hρC.1)
  have hne : z₁ ≠ z₂ := by
    intro e
    apply hchg'
    rw [SideSys.slen_eq hY ha'l (hρC.tog hal) hz₂, SideSys.slen_eq hY ha'l hρC hz₁, e]
  exact ⟨ρ, hρC.1, hρa, Or.inr ⟨z₁, z₂, B₁, B₂, hz₁, hz₂, hne⟩⟩

end LemFR

end BurnsideOdd
