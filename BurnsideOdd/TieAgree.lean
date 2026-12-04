import BurnsideOdd.CtxDecideB

namespace BurnsideOdd

namespace L510

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open RankR

section Mark

variable {ι α : Type*} [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} {W T₁ T₂ : List ι} {a q : ι}

theorem mem_filterW {W l : List ι} {c : ι} :
    c ∈ l.filter (fun c => decide (c ∈ W)) ↔ c ∈ l ∧ c ∈ W := by
  simp [List.mem_filter]

theorem LocAt.resetL (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {γ γ' : List ι} (H : Y₁.ResetL a γ γ') :
    Y₂.ResetL a (γ.filter (fun c => decide (c ∈ W))) (γ'.filter (fun c => decide (c ∈ W))) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  refine ⟨h1.filter _, fun c hc => ?_, fun c hc hm => ?_, fun c hc => ?_⟩
  · rw [h.e₂]; exact List.mem_append_left _ (mem_filterW.mp hc).2
  · have hcW' : succOf c W = some a :=
      (succOf_append_iff W T₂ h.nd₂ h.ha).mp (by rw [← h.e₂]; exact hc)
    have hc1 : succOf c Y₁.labels = some a := by
      rw [h.e₁]; exact (succOf_append_iff W T₁ h.nd₁ h.ha).mpr hcW'
    exact h3 c hc1 (mem_filterW.mp hm).1
  · rw [mem_filterW, mem_filterW]
    by_cases hcW : c ∈ W
    · have hc1 : succOf c Y₁.labels ≠ some a := by
        intro e
        apply hc
        rw [h.e₂]
        rw [h.e₁] at e
        exact (succOf_append_iff W T₂ h.nd₂ h.ha).mpr ((succOf_append_iff W T₁ h.nd₁ h.ha).mp e)
      rw [h4 c hc1]
    · simp [hcW]

theorem LocAt.markL (h : LocAt Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {NU NV LU LV : ℕ}
    (H : Y₁.MarkL lam m a NU NV LU LV) : Y₂.MarkL lam m a NU NV LU LV := by
  obtain ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, hA, hs1, hl1, hmU, hr1, hs2, hl2,
    hA', hs3, hl3, hmV, hr2, hs4, hl4⟩ := H
  have hnd₁ : Y₁.labels.Nodup := h.ax₁.nodup
  have hha : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have consL : ∀ γ : List ι, (∀ c ∈ γ, c ∈ Y₁.labels) → ∀ c ∈ a :: γ, c ∈ Y₁.labels := by
    intro γ hγ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hha
    · exact hγ c hc
  have aV' := SideSys.NdAgree.notMem_reset hnd₁ hA'.2.2.1 hr2.2.2.2
  have hfa : ∀ γ : List ι, (a :: γ).filter (fun c => decide (c ∈ W)) =
      a :: γ.filter (fun c => decide (c ∈ W)) :=
    fun γ => List.filter_cons_of_pos (by simpa using h.ha)
  obtain ⟨yU, c₁, t1, k1⟩ := h.side_filter hA.1 hA.2.1 hs1
  obtain ⟨yU', c₂, t2, k2⟩ := h.side_filter hr1.1 hr1.2.1 hs2
  obtain ⟨yV, c₃, t3, k3⟩ := h.side_filter (List.nodup_cons.mpr ⟨hA'.2.2.1, hA'.1⟩)
    (consL _ hA'.2.1) hs3
  obtain ⟨yV', c₄, t4, k4⟩ := h.side_filter (List.nodup_cons.mpr ⟨aV', hr2.1⟩)
    (consL _ hr2.2.1) hs4
  rw [hfa] at t3 t4
  refine ⟨_, _, _, _, yU, yU', yV, yV', c₁, c₂, c₃, c₄, h.adm hcert hA, t1, by rw [k1, hl1], ?_,
    h.resetL hr1, t2, by rw [k2, hl2], h.adm hcert hA', t3, by rw [k3, hl3], ?_, h.resetL hr2, t4,
    by rw [k4, hl4]⟩
  · unfold SideSys.MinU; rw [← h.lenU_eq hcert]; exact hmU
  · unfold SideSys.MinV; rw [← h.lenV_eq hcert]; exact hmV

end Mark

section Steps

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem tieData_loc (hC : C.Axioms) {A B : List α} (HA : C.WordHyp θ A) (HB : C.WordHyp θ B)
    {W T₁ T₂ : List ℕ} {a q : ℕ} {lam m : ℕ → ℕ}
    (h : LocAt ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C) W T₁ T₂ a q)
    (hcert : ∀ f, ((TState.ofWord C θ A).sys C).CertR lam m a q f ↔
      ((TState.ofWord C θ B).sys C).CertR lam m a q f)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {P u S S' : List α} (hl : C.LongOcc θ A P u S) (hl' : C.LongOcc θ B P u S')
    (hP : P.length = a) {r : List α} {p : ℤ} {NU NV : ℕ} (hd : C.TieData θ lam m A a r p NU NV) :
    C.TieData θ lam m B a r p NU NV := by
  have haB : a ∈ (TState.ofWord C θ B).labels := by
    rw [← hP]; exact (TState.ofWord_occ_of_long hC HB hl').1
  have hY := HB.sysAx hC
  obtain ⟨r', p', NU', NV', hd'⟩ := C.tieData_exists hC HB hlam haB
  have hmA : ∃ LU LV, ((TState.ofWord C θ A).sys C).MarkL lam m a NU NV LU LV := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, LU, LV, -, -, -, -, -, -, -, -,
      hmark, -⟩ := hd
    exact ⟨LU, LV, hmark⟩
  have hmB' : ∃ LU LV, ((TState.ofWord C θ B).sys C).MarkL lam m a NU' NV' LU LV := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, LU, LV, -, -, -, -, -, -, -, -,
      hmark, -⟩ := hd'
    exact ⟨LU, LV, hmark⟩
  obtain ⟨LU, LV, hmA⟩ := hmA
  obtain ⟨LU', LV', hmB'⟩ := hmB'
  obtain ⟨eU, eV, -, -⟩ := hY.markL_unique haB (h.markL hcert hmA) hmB'
  subst eU eV
  obtain ⟨b, hb, hfb, hθb⟩ := hl.2.2
  have hθ := HA.θ_low
  have hτb : (C.τ + 1) * b.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hθb
  obtain ⟨e1, e2⟩ := RankCtx.TieData.point_left hC HA HB hd hd'
    ⟨P, u, S, u, S', u, [], [], b, hl, hP, hl', hP, by simp, by simp, hb, hfb, hτb⟩
    (fun LU LV LU' LV' m1 m2 => by
      obtain ⟨-, -, e3, e4⟩ := hY.markL_unique haB (h.markL hcert m1) m2
      exact ⟨e3, e4⟩)
  subst e1 e2
  exact hd'

theorem tieC_prefix [LinearOrder α] (K : TC.Std C) {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R')) {a q j : ℕ}
    (hq : succOf a (TState.ofWord C θ (X ++ R)).labels = some q)
    (hj : succOf q (TState.ofWord C θ (X ++ R)).labels = some j)
    (hjX : EndIn C θ (X ++ R) X j) {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hR : ∀ kind seq σ, (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some a → (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ)
    {P u S S' : List α} (hl : C.LongOcc θ (X ++ R) P u S) (hl' : C.LongOcc θ (X ++ R') P u S')
    (hP : P.length = a) :
    C.tieC θ lam m (X ++ R') a = C.tieC θ lam m (X ++ R) a := by
  obtain ⟨W, T₁, T₂, h⟩ := prefix_loc K H H' hq hj hjX
  have hcert := h.certR_iff (fun kind seq σ c h0 =>
    TState.cand_sys_iff.mp (hR kind seq σ (TState.cand_sys_iff.mpr c) h0))
  unfold RankCtx.tieC
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨r, p, NU, NV, hd, hw⟩
    exact ⟨r, p, NU, NV,
      tieData_loc K.ax H' H h.symm (fun f => (hcert f).symm) hlam hl' hl hP hd, hw⟩
  · rintro ⟨r, p, NU, NV, hd, hw⟩
    exact ⟨r, p, NU, NV, tieData_loc K.ax H H' h hcert hlam hl hl' hP hd, hw⟩

theorem tieC_winv [LinearOrder α] (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) {lam m : ℕ → ℕ} {Y P u S : List α} (H : C.WordHyp θ Y)
    (h : C.LongOcc θ Y P u S) :
    C.tieC θ lam m (winv C.inv Y) S.length = C.tieC θ lam m Y P.length := by
  have hC := K.ax
  have hww := winv_winv hC.inv_inv
  have H' : C.WordHyp θ (winv C.inv Y) := wordHyp_winv hC hcan H
  have H'' : C.WordHyp θ (winv C.inv (winv C.inv Y)) := wordHyp_winv hC hcan H'
  have I := mirror_iso K hcan htri H H'
  have I' := mirror_iso K hcan htri H' H''
  rw [hww] at I'
  have hlabS : mirLab C θ Y P.length = S.length := mirLab_eq h
  have hlong' := longOcc_winv hC h
  have hlabP : mirLab C θ (winv C.inv Y) S.length = P.length := by
    have := mirLab_eq hlong'
    rwa [winv_length, winv_length] at this
  unfold RankCtx.tieC
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨r, p, NU, NV, hd, hwin⟩
    obtain ⟨r', p', hd', hc⟩ := hd.mirror hC hcan htri h2n H' (hww Y).symm I'
      (fun P u S h => mirLab_eq h)
    rw [hlabP] at hd'
    refine ⟨r', p', NU, NV, hd', ?_⟩
    rcases hwin with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [hc h1, TBCut.tieAbs_inverse hC.inv_inv]
      exact h2
  · rintro ⟨r, p, NU, NV, hd, hwin⟩
    obtain ⟨r', p', hd', hc⟩ := hd.mirror hC hcan htri h2n H rfl I
      (fun P u S h => mirLab_eq h)
    rw [hlabS] at hd'
    refine ⟨r', p', NU, NV, hd', ?_⟩
    rcases hwin with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, ?_⟩
      rw [hc h1, TBCut.tieAbs_inverse hC.inv_inv]
      exact h2

theorem tieC_suffix [LinearOrder α] (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n)
    {L L' Y : List α} (H : C.WordHyp θ (L ++ Y)) (H' : C.WordHyp θ (L' ++ Y)) {a p p₂ : ℕ}
    (hp : succOf p (TState.ofWord C θ (L ++ Y)).labels = some a)
    (hp₂ : succOf p₂ (TState.ofWord C θ (L ++ Y)).labels = some p) (hp₂L : L.length < p₂)
    {lam m : ℕ → ℕ} (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hLC : ∀ (kind : Bool) (seq σ : List ℕ),
      (TState.ofWord C θ (L ++ Y)).CandLeft C lam m kind seq σ → seq[0]? = some a →
      (∀ i ∈ seq, L.length < i) ∧
        (TState.ofWord C θ (L' ++ Y)).CandLeft C lam m kind
          (seq.map (fun i => i + L'.length - L.length)) (σ.map (fun i => i + L'.length - L.length))) :
    C.tieC θ lam m (L' ++ Y) (a + L'.length - L.length) = C.tieC θ lam m (L ++ Y) a := by
  have hC := K.ax
  have Hw := wordHyp_winv hC hcan H
  have Hw' := wordHyp_winv hC hcan H'
  have I := mirror_iso K hcan htri H Hw
  have I' := mirror_iso K hcan htri H' Hw'
  have Hi : C.WordHyp θ (winv C.inv Y ++ winv C.inv L) := by rw [← winv_append]; exact Hw
  have Hi' : C.WordHyp θ (winv C.inv Y ++ winv C.inv L') := by rw [← winv_append]; exact Hw'
  set φ := mirLab C θ (L ++ Y) with hφ
  set φi := mirLab C θ (winv C.inv (L ++ Y)) with hφi
  set ψ := mirLab C θ (L' ++ Y) with hψ
  have hsort := TState.ofWord_sorted hC H
  have hnd := TState.ofWord_nodup hC H
  have hpa : p < a := ofWord_succOf_lt _ hsort hp
  have hp₂p : p₂ < p := ofWord_succOf_lt _ hsort hp₂
  have haL : a ∈ (TState.ofWord C θ (L ++ Y)).labels := succOf_mem _ hp
  have hpL : p ∈ (TState.ofWord C θ (L ++ Y)).labels := succOf_mem _ hp₂
  have hp₂L' : p₂ ∈ (TState.ofWord C θ (L ++ Y)).labels := succOf_mem_self _ hp₂
  have occY : ∀ i ∈ (TState.ofWord C θ (L ++ Y)).labels, L.length < i →
      ∃ P u S P', C.LongOcc θ (L ++ Y) P u S ∧ P.length = i ∧ C.LongOcc θ (L' ++ Y) P' u S ∧
        P'.length = i + L'.length - L.length ∧ φ i = S.length ∧
        ψ (i + L'.length - L.length) = S.length := by
    intro i hi hiL
    obtain ⟨P, u, S, h, hP⟩ := ofWord_label_occ hC H hi
    obtain ⟨P', h', hl'⟩ := longOcc_common_suffix (L' := L') hC h (by omega)
    have e1 : P'.length = i + L'.length - L.length := by omega
    refine ⟨P, u, S, P', h, hP, h', e1, ?_, ?_⟩
    · rw [hφ, ← hP]; exact mirLab_eq h
    · rw [hψ, ← e1]; exact mirLab_eq h'
  obtain ⟨Pa, ua, Sa, Pa', hla, hPa, hla', hPa', hφa, hψa⟩ := occY a haL (by omega)
  have hrev : ∀ {x y : ℕ}, x ∈ (TState.ofWord C θ (L ++ Y)).labels →
      succOf y (TState.ofWord C θ (L ++ Y)).labels = some x →
      succOf (φ x) (TState.ofWord C θ (winv C.inv (L ++ Y))).labels = some (φ y) := by
    intro x y hx hxy
    have e := I.labels
    change (TState.ofWord C θ (winv C.inv (L ++ Y))).labels =
      (TState.ofWord C θ (L ++ Y)).labels.reverse.map φ at e
    have hs : succOf (φ x) ((TState.ofWord C θ (L ++ Y)).labels.reverse.map φ) =
        (succOf x (TState.ofWord C θ (L ++ Y)).labels.reverse).map φ :=
      I.succOf_map (l := (TState.ofWord C θ (L ++ Y)).labels.reverse) (fun c hc => hc)
        (mem_rev_labels.mpr hx)
    have : succOf x (TState.ofWord C θ (L ++ Y)).labels.reverse = some y :=
      (succOf_reverse hnd).mpr hxy
    rw [e, hs, this]; rfl
  have hq := hrev haL hp
  have hj := hrev hpL hp₂
  rw [winv_append] at hq hj I
  have hjX : EndIn C θ (winv C.inv Y ++ winv C.inv L) (winv C.inv Y) (φ p₂) := by
    obtain ⟨P₂, u₂, S₂, h₂, hP₂⟩ := ofWord_label_occ hC H hp₂L'
    have hi := longOcc_winv hC h₂
    rw [winv_append] at hi
    have e : φ p₂ = (winv C.inv S₂).length := by rw [hφ, ← hP₂, mirLab_eq h₂, winv_length]
    refine ⟨winv C.inv u₂, winv C.inv P₂, ?_, ?_⟩
    · rw [e, hi.prefix_eq]; exact hi
    · have := congrArg List.length h₂.1
      simp only [List.length_append, winv_length] at this ⊢
      rw [e, winv_length]
      omega
  have hR : ∀ kind seq σ,
      (TState.ofWord C θ (winv C.inv Y ++ winv C.inv L)).Cand C lam m kind seq σ →
      seq[0]? = some (φ a) →
      (TState.ofWord C θ (winv C.inv Y ++ winv C.inv L')).Cand C lam m kind seq σ := by
    intro kind seq σ c h0
    have c₁ := I.symm.cand (TState.cand_sys_iff.mp c)
    have h0' : (seq.map φi)[0]? = some a := by
      rw [List.getElem?_map, h0, Option.map_some, hφi, hφ, ← hPa, mirLab_mirLab hC hla]
    obtain ⟨hgt, c₂⟩ := hLC kind _ _ c₁ h0'
    have c₃ := I'.cand c₂
    have hid : ∀ x ∈ seq, ψ (φi x + L'.length - L.length) = x := by
      intro x hx
      have hxL : x ∈ ((TState.ofWord C θ (winv C.inv Y ++ winv C.inv L)).sys C).labels :=
        c.common.consecutive.subset hx
      obtain ⟨hφix, hx'⟩ := I.right hxL
      have hφix' : φi x ∈ (TState.ofWord C θ (L ++ Y)).labels := mem_rev_labels.mp hφix
      have hgtx : L.length < φi x := hgt _ (List.mem_map_of_mem hx)
      obtain ⟨-, -, S, -, -, -, -, -, e1, e2⟩ := occY _ hφix' hgtx
      rw [e2, ← e1]
      exact hx'
    have e1 : ((seq.map φi).map (fun i => i + L'.length - L.length)).map ψ = seq := by
      rw [List.map_map, List.map_map]
      conv_rhs => rw [← List.map_id seq]
      exact List.map_congr_left (fun x hx => hid x hx)
    have e2 : ((σ.map φi).map (fun i => i + L'.length - L.length)).map ψ = σ := by
      rw [List.map_map, List.map_map]
      conv_rhs => rw [← List.map_id σ]
      exact List.map_congr_left (fun x hx => hid x (c.common.sub x hx))
    rw [e1, e2, winv_append] at c₃
    exact TState.cand_sys_iff.mpr c₃
  have hli : C.LongOcc θ (winv C.inv Y ++ winv C.inv L) (winv C.inv Sa) (winv C.inv ua)
      (winv C.inv Pa) := by
    have := longOcc_winv hC hla; rwa [winv_append] at this
  have hli' : C.LongOcc θ (winv C.inv Y ++ winv C.inv L') (winv C.inv Sa) (winv C.inv ua)
      (winv C.inv Pa') := by
    have := longOcc_winv hC hla'; rwa [winv_append] at this
  have key := tieC_prefix K Hi Hi' hq hj hjX hlam hR hli hli' (by rw [winv_length, hφa])
  have t1 := tieC_winv (lam := lam) (m := m) K hcan htri h2n H hla
  have t2 := tieC_winv (lam := lam) (m := m) K hcan htri h2n H' hla'
  rw [winv_append] at t1 t2
  rw [← hPa', ← hPa, ← t1, ← t2, ← hφa]
  exact key

end Steps

section Agree

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem tieAgree_tieC [LinearOrder α] (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) {lam m : ℕ → ℕ} (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (lo hi : ℕ) : TieAgree C θ lam m lo hi (C.tieC θ lam m) := by
  intro L M u M' R L' R' H H' hl hl' hL hR hb
  have hC := K.ax
  obtain ⟨HB, hlB⟩ := wordHyp_mix hC H H' hl hl'
  obtain ⟨hbR, hbL⟩ := hb
  have s1 : C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')) (L ++ M).length =
      C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)) (L ++ M).length := by
    rcases hR with ⟨rfl, rfl⟩ | ⟨hRC, -⟩
    · rfl
    · rcases hbR with ⟨rfl, rfl⟩ | ⟨q, j, hq, hj, hjX⟩
      · rfl
      · have e : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q :=
          fun Q => by simp [List.append_assoc]
        have hl₁ : C.LongOcc θ ((L ++ M ++ u ++ M') ++ R) (L ++ M) u (M' ++ R) := by
          rw [← e]; exact hl
        have hl₂ : C.LongOcc θ ((L ++ M ++ u ++ M') ++ R') (L ++ M) u (M' ++ R') := by
          rw [← e]; exact hlB
        rw [e] at H HB hq hj hjX ⊢
        rw [e]
        refine tieC_prefix K H HB hq hj hjX hlam ?_ hl₁ hl₂ rfl
        intro kind seq σ c h0
        have c' : (TState.ofWord C θ ((L ++ M) ++ u ++ (M' ++ R))).Cand C lam m kind seq σ := by
          rw [e]; exact c
        have h := (hRC.2.2 kind seq σ c' h0).2 R' (by rw [e]; exact HB)
        rw [e] at h
        exact h
  have s2 : C.tieC θ lam m (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M).length =
      C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')) (L ++ M).length := by
    rcases hL with ⟨rfl, rfl⟩ | ⟨-, hLC⟩
    · rfl
    · rcases hbL with ⟨rfl, rfl⟩ | ⟨p, p₂, hp, hp₂, hp₂L⟩
      · rfl
      · have e : ∀ Q : List α, Q ++ M ++ u ++ (M' ++ R') = Q ++ (M ++ u ++ (M' ++ R')) :=
          fun Q => by simp [List.append_assoc]
        have ea : (L' ++ M).length + L.length - L'.length = (L ++ M).length := by
          simp only [List.length_append]; omega
        rw [e L'] at H' hp hp₂ ⊢
        rw [e L] at HB ⊢
        rw [← ea]
        refine (tieC_suffix K hcan htri h2n H' HB hp hp₂ hp₂L hlam ?_).symm
        intro kind seq σ c h0
        have c' : (TState.ofWord C θ (L' ++ M ++ u ++ (M' ++ R'))).CandLeft C lam m kind seq σ := by
          rw [e]; exact c
        obtain ⟨hin, htr⟩ := hLC.2.2 kind seq σ c' h0
        have h := htr L (by rw [e]; exact HB)
        rw [e] at h
        exact ⟨hin, h⟩
  rw [s2, s1]

end Agree

section Tower

open Ind

variable {m n τ k : ℕ}

theorem tieAgree_tieCR (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n)
    (lo hi : ℕ) : TieAgree (ctxR T) (5 * τ + 3) (thr n τ) mSeq lo hi (tieCR T) := by
  letI := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact tieAgree_tieC (ctxR_std T (by omega) (by omega)) (ctxR_can_winv T) (ctxR_tri_winv T)
    (by rw [ctxR_n]; omega) (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) lo hi

end Tower

end L510

end BurnsideOdd
