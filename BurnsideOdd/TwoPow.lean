import BurnsideOdd.Dying

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TwoPow

open RankCtx L510 S71 S71b S71c Blk Inert

variable {α : Type*}

def C5At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (A : List α) (kind : Bool) (σ : List ℕ)
    (j ut q : ℕ) : Prop :=
  ∀ z B, (TState.ofWord C θ A).Side C σ ut z B → Cmp kind (2 * z.length) (lam (m j) * B) →
    ∃ z' B', (TState.ofWord C θ A).Side C (q :: σ) ut z' B' ∧
      Cmp kind (2 * z'.length) (lam (m j) * B')

def NearT : Bool → ℕ → ℕ → ℕ → Prop
  | true, zz, lb, w => lb < zz + w
  | false, zz, lb, w => zz < lb + w

section Sep

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

theorem cand_transfer_two (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R'))
    {kind : Bool} {seq σ : List ℕ} (hc : (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ)
    {ut : ℕ} (hlast : seq.getLast? = some ut)
    {et : ℕ} (hends : ∀ i ∈ seq, ∃ v, OccAt C θ (X ++ R) i v ∧ i + v.length ≤ et)
    (het : et ≤ X.length) (hiso : C.StrongIsoIn (win (X ++ R) et (X.length - et)))
    (hsucc : ∀ q', succOf ut (TState.ofWord C θ (X ++ R')).labels = some q' →
      ¬ InX C θ (X ++ R') X q' → ∀ v, OccAt C θ (X ++ R') ut v →
      C.StrongIsoIn (win (X ++ R') (ut + v.length) (q' - (ut + v.length))) ∨
      (C.Sep (win (X ++ R') (ut + v.length) (q' - (ut + v.length))) ∧
        (ut ∈ σ → ∀ c ∈ C.Root, FracPower c v →
          lam (m (seq.length - 1)) * c.length + 2 * v.length +
            2 * ((3 * C.S + C.τ + 1) * c.length) ≤ 2 * (C.n * c.length))) ∨
      C5At C θ lam m (X ++ R') kind σ (seq.length - 1) ut q') :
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
        rcases hsucc ℓ hq' hqX vt' hot' with hiso' | ⟨hsep', hin'⟩ | hc5
        rotate_right
        · exact hc5 z B hzt h2
        · obtain ⟨z', B', hz', hlen, hB⟩ :=
            side_succ_of_iso hC H' hSτ hq' hot' hiso' hcm.nodup hσl hqσ hzt
          refine ⟨z', B', hz', ?_⟩
          rw [hB, show 2 * z'.length = 2 * z.length by rw [hlen]]
          exact h2
        ·
          have hσℓ : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨hqσ, hcm.nodup⟩
          obtain ⟨z', B', hz'⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt hal hσℓ
          refine ⟨z', B', hz', ?_⟩
          by_cases hut : a ∈ σ
          · obtain ⟨b', hb', hfb', hB', hlt'⟩ :=
              hat_lower_sep hC H' hq' hot' hsep' hσℓ (List.mem_cons_of_mem _ hut) hz'
            have hin := hin' hut b' hb' hfb'
            cases kind
            · rw [cmp_false, hB']
              omega
            · exfalso
              obtain ⟨b'', hb'', hfb'', hB'', hlt''⟩ :=
                hat_lower_nosucc hC H' hot' hcm.nodup hut
                  (fun ℓ' hℓ' e => hqσ (by rw [hq'] at e; rw [Option.some.inj e]; exact hℓ')) hzt
              have hin2 := hin' hut b'' hb'' hfb''
              rw [cmp_true, hB''] at h2
              omega
          · obtain ⟨Pa, xa, ka, ya, Sa, ba, hu, hoa, -, -, -⟩ := hot'.state hC H'
            obtain ⟨Pf, xf, kf, yf, Sf, bf, hof⟩ := TState.occ_exists ht (succOf_mem _ hq')
            have hle := le_of_sep_win hC H'.S_pos hsep'
            rw [hu] at hle hsep'
            have hS := h71_gap_split hC H' hoa hof hle
            obtain ⟨k1, -⟩ := TState.sep_inert_kept hC H'.S_pos H'.S_le H'.τ_le ht hndt hq' hoa hof
              hsep' hS
            have et : toggle ℓ σ = ℓ :: σ := by simp [toggle, hqσ]
            have hl := k1 σ z z' B B' hcm.nodup hut hzt (by rw [et]; exact hz')
            have hB1 := Blk.side_B hC H'.S_pos H'.S_le H'.τ_le ht hcm.nodup hoa hzt
            have hB2 := Blk.side_B hC H'.S_pos H'.S_le H'.τ_le ht hσℓ hoa hz'
            rw [hB2, ← hB1, ← hl]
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

theorem side_turn_succ_close (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {ut q : ℕ}
    (hq : succOf ut (TState.ofWord C θ A).labels = some q) {u : List α} (hou : OccAt C θ A ut u)
    (hsep : C.Sep (win A (ut + u.length) (q - (ut + u.length))))
    {σ : List ℕ} (hσ : σ.Nodup) (hutσ : ut ∈ σ) (hqσ : q ∉ σ)
    {z z' : List α} {B B' : ℕ} (hz : (TState.ofWord C θ A).Side C σ ut z B)
    (hz' : (TState.ofWord C θ A).Side C (q :: σ) ut z' B') :
    B' = B ∧ z'.length < z.length + 4 * (C.S * B) ∧ z.length < z'.length + 4 * (C.S * B) := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hS1 := H.S_pos
  have hSle := H.S_le
  have hτS := H.τ_le
  obtain ⟨P, x, k, y, S, b, hu, hoa, -, -, -⟩ := hou.state hC H
  obtain ⟨Pf, xf, kf, yf, Sf, bf, hof⟩ := TState.occ_exists hs (succOf_mem _ hq)
  have hle := Inert.le_of_sep_win hC H.S_pos hsep
  rw [hu] at hle hsep
  have hS := h71_gap_split hC H hoa hof hle
  have hqut : q ≠ ut := (succOf_ne _ hnd hq).symm
  have hσq : (q :: σ).Nodup := List.nodup_cons.mpr ⟨hqσ, hσ⟩
  have hutq : ut ∈ q :: σ := List.mem_cons_of_mem _ hutσ
  obtain ⟨P₁, x₁, y₁, S₁, b₁, ho₁, hB, hlo, hup⟩ :=
    TState.side_hat_data hC hS1 hSle hτS hs hσ hutσ hoa hz
  obtain ⟨P₂, x₂, y₂, S₂, b₂, ho₂, hB', hlo', hup'⟩ :=
    TState.side_hat_data hC hS1 hSle hτS hs hσq hutq hoa hz'
  have e : (q :: σ).erase ut = q :: σ.erase ut := by simp [hqut]
  rw [e] at ho₂
  have hn1 : (σ.erase ut).Nodup := hσ.erase ut
  have hm1 : ut ∉ σ.erase ut := not_mem_erase_self hσ ut
  have hn2 : (q :: σ.erase ut).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hqσ (List.mem_of_mem_erase h), hn1⟩
  have hm2 : ut ∉ q :: σ.erase ut := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hqut h.symm
    · exact hm1 h
  obtain ⟨ex, -⟩ := TState.occ_run_ends hC hS1 hSle hτS hs hnd hn1 hn2 hm1 hm2 hoa ho₁ ho₂
  have hx : x₁.length = x₂.length := ex (by
    constructor
    · rintro ⟨p, hp, e'⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, e'⟩
    · rintro ⟨p, hp, e'⟩
      rcases List.mem_cons.mp hp with h | h
      · exfalso
        subst h
        exact succOf_asymm _ hnd hq e'
      · exact ⟨p, h, e'⟩)
  have hy₁ := TState.y_len_of_sep hC hS1 hSle hτS hs hnd hq hoa hof hsep hS hn1 hm1 ho₁
  have hy₂ := TState.y_len_of_sep hC hS1 hSle hτS hs hnd hq hoa hof hsep hS hn2 hm2 ho₂
  simp only [List.length_append] at hlo hup hlo' hup'
  rw [hB', hB]
  refine ⟨rfl, ?_, ?_⟩ <;> omega

theorem c5At_of_far (hC : C.Axioms) {A : List α} (H : C.WordHyp θ A) {ut q : ℕ}
    (hq : succOf ut (TState.ofWord C θ A).labels = some q) {u : List α} (hou : OccAt C θ A ut u)
    (hsep : C.Sep (win A (ut + u.length) (q - (ut + u.length))))
    {σ : List ℕ} (hσ : σ.Nodup) (hutσ : ut ∈ σ) (hqσ : q ∉ σ) {kind : Bool} {j : ℕ}
    {z : List α} {B : ℕ} (hz : (TState.ofWord C θ A).Side C σ ut z B)
    (hcmp : Cmp kind (2 * z.length) (lam (m j) * B))
    (hfar : ¬ NearT kind (2 * z.length) (lam (m j) * B) (8 * (C.S * B))) :
    ∃ z' B', (TState.ofWord C θ A).Side C (q :: σ) ut z' B' ∧
      Cmp kind (2 * z'.length) (lam (m j) * B') := by
  have hs := TState.ofWord_invG hC H
  have hnd := TState.ofWord_nodup hC H
  have hBd := TState.ofWord_bounded hC H
  have hσq : (q :: σ).Nodup := List.nodup_cons.mpr ⟨hqσ, hσ⟩
  obtain ⟨z', B', hz'⟩ := TState.side_exists hC H.S_pos H.S_le H.τ_le hs hnd hBd
    (succOf_mem_self _ hq) hσq
  obtain ⟨hBB, h1, h2⟩ := side_turn_succ_close hC H hq hou hsep hσ hutσ hqσ hz hz'
  refine ⟨z', B', hz', ?_⟩
  rw [hBB]
  cases kind
  · simp only [Cmp, NearT] at hcmp hfar ⊢
    omega
  · simp only [Cmp, NearT] at hcmp hfar ⊢
    omega

end Sep

end TwoPow

end BurnsideOdd
