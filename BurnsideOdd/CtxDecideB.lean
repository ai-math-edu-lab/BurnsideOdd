import BurnsideOdd.CtxDecide

namespace BurnsideOdd

namespace L510

set_option linter.unusedSectionVars false

open RankR

section Mix

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem maxOcc_common_suffix (hC : C.Axioms) {L L' Y P w S : List α} (h : L ++ Y = P ++ w ++ S)
    (hM : C.MaxOcc P w S) (hlt : L.length < P.length) :
    ∃ P', L' ++ Y = P' ++ w ++ S ∧ C.MaxOcc P' w S ∧ P'.length + L.length = P.length + L'.length := by
  have hww := winv_winv hC.inv_inv
  have hi : winv C.inv Y ++ winv C.inv L = winv C.inv S ++ winv C.inv w ++ winv C.inv P := by
    have := congrArg (winv C.inv) h
    simpa only [winv_append, List.append_assoc] using this
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  obtain ⟨S'', h₁, hM₁⟩ := L519.maxOcc_common_prefix (C := C) (R' := winv C.inv L') hi
    (hC.maxOcc_winv hM) (by simp only [winv_length]; omega)
  refine ⟨winv C.inv S'', ?_, ?_, ?_⟩
  · have := congrArg (winv C.inv) h₁
    simp only [winv_append, hww, List.append_assoc] at this
    rw [this]; simp only [List.append_assoc]
  · have := hC.maxOcc_winv hM₁
    rwa [hww, hww] at this
  · have := congrArg List.length h₁
    simp only [List.length_append, winv_length] at this ⊢
    omega

theorem longOcc_common_suffix (hC : C.Axioms) {L L' Y P w S : List α}
    (h : C.LongOcc θ (L ++ Y) P w S) (hlt : L.length < P.length) :
    ∃ P', C.LongOcc θ (L' ++ Y) P' w S ∧ P'.length + L.length = P.length + L'.length := by
  obtain ⟨P', h1, h2, h3⟩ := maxOcc_common_suffix (L' := L') hC h.1 h.2.1 hlt
  exact ⟨P', ⟨h1, h2, h.2.2⟩, h3⟩

theorem wordHyp_mix (hC : C.Axioms) {L L' Z₁ u Z₂ R R' : List α}
    (H : C.WordHyp θ (L ++ Z₁ ++ u ++ (Z₂ ++ R)))
    (H' : C.WordHyp θ (L' ++ Z₁ ++ u ++ (Z₂ ++ R')))
    (hl : C.LongOcc θ (L ++ Z₁ ++ u ++ (Z₂ ++ R)) (L ++ Z₁) u (Z₂ ++ R))
    (hl' : C.LongOcc θ (L' ++ Z₁ ++ u ++ (Z₂ ++ R')) (L' ++ Z₁) u (Z₂ ++ R')) :
    C.WordHyp θ (L ++ Z₁ ++ u ++ (Z₂ ++ R')) ∧
      C.LongOcc θ (L ++ Z₁ ++ u ++ (Z₂ ++ R')) (L ++ Z₁) u (Z₂ ++ R') := by
  obtain ⟨c, hc, hfc, hθc⟩ := hl.2.2
  have hθ := H.θ_low
  have hτc : (C.τ + 1) * c.length ≤ u.length :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) hθc
  have hM : C.MaxOcc (L ++ Z₁) u (Z₂ ++ R') := by
    have h1 := hl.2.1
    have h2 := hl'.2.1
    rw [RankCtx.maxOcc_iff_neighbours] at h1 h2 ⊢
    exact ⟨h1.1, h1.2.1, h2.2.2⟩
  have hlB : C.LongOcc θ (L ++ Z₁ ++ u ++ (Z₂ ++ R')) (L ++ Z₁) u (Z₂ ++ R') :=
    ⟨rfl, hM, c, hc, hfc, hθc⟩
  refine ⟨⟨?_, H.θ_low, ?_, H.S_pos, H.S_le, H.τ_le⟩, hlB⟩
  ·
    have hf0 : FracPower c ([] ++ u.take ((C.τ + 1) * c.length) ++
        u.drop ((C.τ + 1) * c.length)) := by
      rw [List.nil_append, List.take_append_drop]; exact hfc
    obtain ⟨d, hd, -, hdw⟩ := hC.frac_block hc hf0 (by rw [List.length_take]; omega)
    have hu : u = (List.replicate C.τ d).flatten ++ (d ++ u.drop ((C.τ + 1) * c.length)) := by
      conv_lhs => rw [← List.take_append_drop ((C.τ + 1) * c.length) u, hdw]
      rw [List.replicate_succ', List.flatten_append]
      simp [List.append_assoc]
    set rest := d ++ u.drop ((C.τ + 1) * c.length)
    have e : ∀ (K Q : List α), K ++ Z₁ ++ u ++ (Z₂ ++ Q) =
        (K ++ Z₁) ++ (List.replicate C.τ d).flatten ++ (rest ++ (Z₂ ++ Q)) := by
      intro K Q
      rw [hu]; simp [List.append_assoc]
    rw [e]
    have hA := H.can
    have hA' := H'.can
    rw [e] at hA hA'
    exact hC.ih_11 d hd _ _ _ _ C.τ le_rfl hA hA'
  ·
    intro P w S a' hB hMw ha' hf' hθ'
    set X := L ++ Z₁ ++ u ++ Z₂ with hX
    have eB : L ++ Z₁ ++ u ++ (Z₂ ++ R') = X ++ R' := by simp [hX, List.append_assoc]
    have eA : L ++ Z₁ ++ u ++ (Z₂ ++ R) = X ++ R := by simp [hX, List.append_assoc]
    have hlB := congrArg List.length hB
    simp only [List.length_append] at hlB
    by_cases h1 : P.length + w.length < X.length
    ·
      obtain ⟨S', h₁, hM₁⟩ := L519.maxOcc_common_prefix (C := C) (R' := R) (hB.symm.trans eB).symm
        hMw h1
      exact H.semi P w S' a' (eA.trans h₁) hM₁ ha' hf' hθ'
    · by_cases h2 : L.length < P.length
      ·
        have e2 : L ++ (Z₁ ++ u ++ (Z₂ ++ R')) = P ++ w ++ S := by
          rw [← hB]; simp [List.append_assoc]
        obtain ⟨P', h₁, hM₁, -⟩ := maxOcc_common_suffix (L' := L') hC e2 hMw h2
        exact H'.semi P' w S a' (by rw [← h₁]; simp [List.append_assoc]) hM₁ ha' hf' hθ'
      ·
        have hX' : X.length = L.length + Z₁.length + u.length + Z₂.length := by
          rw [hX]; simp only [List.length_append]
        have e3 : P ++ w ++ S = (L ++ Z₁) ++ u ++ (Z₂ ++ R') := by rw [← hB]
        obtain ⟨x, y, hw, hPx, hyS⟩ := TC.split_at e3 (by simp only [List.length_append]; omega)
          (by simp only [List.length_append]; omega)
        rw [hw] at hMw
        have hM' : C.MaxOcc (L ++ Z₁) ([] ++ u ++ []) (Z₂ ++ R') := by simpa using hM
        have hP' : P ++ x = (L ++ Z₁) ++ [] := by rw [List.append_nil, hPx]
        have hS' : y ++ S = [] ++ (Z₂ ++ R') := by rw [List.nil_append, hyS]
        obtain ⟨rfl, rfl⟩ := hC.maxOcc_unique hMw hM' hP' hS' hc hfc hτc
        simp only [List.append_nil, List.nil_append] at hw
        subst hw
        exact H.semi _ _ _ a' hl.1 hl.2.1 ha' hf' hθ'

end Mix

section Suffix

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem mem_rev_labels {s : TState ℕ α} {a : ℕ} : a ∈ (s.sys C).rev.labels ↔ a ∈ s.labels := by
  show a ∈ s.labels.reverse ↔ _
  exact List.mem_reverse

theorem winsV_suffix (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {L L' Y : List α} (H : C.WordHyp θ (L ++ Y)) (H' : C.WordHyp θ (L' ++ Y)) {a p p₂ : ℕ}
    (hp : succOf p (TState.ofWord C θ (L ++ Y)).labels = some a)
    (hp₂ : succOf p₂ (TState.ofWord C θ (L ++ Y)).labels = some p) (hp₂L : L.length < p₂)
    {lam m : ℕ → ℕ}
    (hLC : ∀ (kind : Bool) (seq σ : List ℕ),
      (TState.ofWord C θ (L ++ Y)).CandLeft C lam m kind seq σ → seq[0]? = some a →
      (∀ i ∈ seq, L.length < i) ∧
        (TState.ofWord C θ (L' ++ Y)).CandLeft C lam m kind
          (seq.map (fun i => i + L'.length - L.length)) (σ.map (fun i => i + L'.length - L.length)))
    (t : Prop) :
    ((TState.ofWord C θ (L ++ Y)).sys C).WinsV lam m t a ↔
      ((TState.ofWord C θ (L' ++ Y)).sys C).WinsV lam m t (a + L'.length - L.length) := by
  have hC := K.ax
  have hww := winv_winv hC.inv_inv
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
  have key := winsV_prefix K Hi Hi' hq hj hjX hR t
  have ha' : a + L'.length - L.length ∈ (TState.ofWord C θ (L' ++ Y)).labels := by
    rw [← hPa', TState.ofWord_labels hC H']; exact hla'.mem_longStarts
  have k1 := I.winsV lam m t (mem_rev_labels.mpr haL)
  have k2 := I'.winsV lam m t (mem_rev_labels.mpr ha')
  rw [winv_append] at k2
  have e : φ a = ψ (a + L'.length - L.length) := hφa.trans hψa.symm
  rw [← SideSys.winsV_rev (Y := (TState.ofWord C θ (L ++ Y)).sys C), ← k1, key, e, k2,
    SideSys.winsV_rev]

theorem canCfgW_suffix (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {L L' Y : List α} (H : C.WordHyp θ (L ++ Y)) (H' : C.WordHyp θ (L' ++ Y)) {a p p₂ : ℕ}
    (hp : succOf p (TState.ofWord C θ (L ++ Y)).labels = some a)
    (hp₂ : succOf p₂ (TState.ofWord C θ (L ++ Y)).labels = some p) (hp₂L : L.length < p₂)
    {lam m : ℕ → ℕ}
    (hLC : ∀ (kind : Bool) (seq σ : List ℕ),
      (TState.ofWord C θ (L ++ Y)).CandLeft C lam m kind seq σ → seq[0]? = some a →
      (∀ i ∈ seq, L.length < i) ∧
        (TState.ofWord C θ (L' ++ Y)).CandLeft C lam m kind
          (seq.map (fun i => i + L'.length - L.length)) (σ.map (fun i => i + L'.length - L.length)))
    {tie tie' : ℕ → Bool} (htie : tie' (a + L'.length - L.length) = tie a) :
    a ∈ C.canCfgW θ lam m tie (L ++ Y) ↔
      a + L'.length - L.length ∈ C.canCfgW θ lam m tie' (L' ++ Y) := by
  have hC := K.ax
  have haL : a ∈ (TState.ofWord C θ (L ++ Y)).labels := succOf_mem _ hp
  have hsort := TState.ofWord_sorted hC H
  have hpa : p < a := ofWord_succOf_lt _ hsort hp
  have hp₂p : p₂ < p := ofWord_succOf_lt _ hsort hp₂
  have ha' : a + L'.length - L.length ∈ (TState.ofWord C θ (L' ++ Y)).labels := by
    obtain ⟨P, u, S, h, hP⟩ := ofWord_label_occ hC H haL
    obtain ⟨P', h', hl'⟩ := longOcc_common_suffix (L' := L') hC h (by omega)
    rw [show a + L'.length - L.length = P'.length by omega, TState.ofWord_labels hC H']
    exact h'.mem_longStarts
  rw [mem_canCfgW_iff hC H tie haL, mem_canCfgW_iff hC H' tie' ha', htie]
  exact winsV_suffix K hcan htri H H' hp hp₂ hp₂L hLC _

end Suffix

section Two

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ}

def TwoAfter (C : RankCtx α) (θ : ℕ) (L M u M' R : List α) : Prop :=
  ∃ q j, succOf (L ++ M).length (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).labels = some q ∧
    succOf q (TState.ofWord C θ (L ++ M ++ u ++ (M' ++ R))).labels = some j ∧
    EndIn C θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M ++ u ++ M') j

def TwoBefore (C : RankCtx α) (θ : ℕ) (L M u R : List α) : Prop :=
  ∃ p p₂, succOf p (TState.ofWord C θ (L ++ M ++ u ++ R)).labels = some (L ++ M).length ∧
    succOf p₂ (TState.ofWord C θ (L ++ M ++ u ++ R)).labels = some p ∧ L.length < p₂

theorem step_prefix (K : TC.Std C) {L M u M' R R' : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (HB : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hRC : C.RightContext θ lam m lo hi (L ++ M) u M' R) (hB : TwoAfter C θ L M u M' R)
    {tie tie' : ℕ → Bool} (htie : tie' (L ++ M).length = tie (L ++ M).length) :
    (L ++ M).length ∈ C.canCfgW θ lam m tie (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m tie' (L ++ M ++ u ++ (M' ++ R')) := by
  obtain ⟨q, j, hq, hj, hjX⟩ := hB
  have e : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q := fun Q => by
    simp [List.append_assoc]
  rw [e] at H HB hq hj hjX ⊢
  rw [e]
  refine canCfgW_prefix K H HB hq hj hjX ?_ htie
  intro kind seq σ c h0
  have c' : (TState.ofWord C θ ((L ++ M) ++ u ++ (M' ++ R))).Cand C lam m kind seq σ := by
    rw [e]; exact c
  have h := (hRC.2.2 kind seq σ c' h0).2 R' (by rw [e]; exact HB)
  rw [e] at h
  exact h

theorem step_suffix (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {L L' M u R' : List α}
    (H' : C.WordHyp θ (L' ++ M ++ u ++ R')) (HB : C.WordHyp θ (L ++ M ++ u ++ R'))
    (hLC : S71c.LeftContext C θ lam m lo hi L' M u R') (hB : TwoBefore C θ L' M u R')
    {tie tie' : ℕ → Bool} (htie : tie' (L ++ M).length = tie (L' ++ M).length) :
    (L' ++ M).length ∈ C.canCfgW θ lam m tie (L' ++ M ++ u ++ R') ↔
      (L ++ M).length ∈ C.canCfgW θ lam m tie' (L ++ M ++ u ++ R') := by
  obtain ⟨p, p₂, hp, hp₂, hp₂L⟩ := hB
  have e : ∀ Q : List α, Q ++ M ++ u ++ R' = Q ++ (M ++ u ++ R') := fun Q => by
    simp [List.append_assoc]
  have ea : (L' ++ M).length + L.length - L'.length = (L ++ M).length := by
    simp only [List.length_append]; omega
  rw [e] at H' HB hp hp₂ ⊢
  rw [e, ← ea]
  refine canCfgW_suffix K hcan htri H' HB hp hp₂ hp₂L ?_ (by rw [ea]; exact htie)
  intro kind seq σ c h0
  have c' : (TState.ofWord C θ (L' ++ M ++ u ++ R')).CandLeft C lam m kind seq σ := by
    rw [e]; exact c
  obtain ⟨hin, htr⟩ := hLC.2.2 kind seq σ c' h0
  have h := htr L (by rw [e]; exact HB)
  rw [e] at h
  exact ⟨hin, h⟩

theorem decide_local (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {L M u M' R L' R' : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R'))
    (hRs : (R = [] ∧ R' = []) ∨
      (C.RightContext θ lam m lo hi (L ++ M) u M' R ∧ TwoAfter C θ L M u M' R))
    (hLs : (L = [] ∧ L' = []) ∨
      (S71c.LeftContext C θ lam m lo hi L' M u (M' ++ R') ∧ TwoBefore C θ L' M u (M' ++ R')))
    {tie tie' : ℕ → Bool} (htie : tie' (L' ++ M).length = tie (L ++ M).length) :
    (L ++ M).length ∈ C.canCfgW θ lam m tie (L ++ M ++ u ++ (M' ++ R)) ↔
      (L' ++ M).length ∈ C.canCfgW θ lam m tie' (L' ++ M ++ u ++ (M' ++ R')) := by
  have hC := K.ax
  obtain ⟨HB, -⟩ := wordHyp_mix hC H H' hl hl'
  rcases hRs with ⟨rfl, rfl⟩ | ⟨hRC, hRB⟩
  · rcases hLs with ⟨rfl, rfl⟩ | ⟨hLC, hLB⟩
    ·
      have ha : ([] ++ M).length ∈ (TState.ofWord C θ ([] ++ M ++ u ++ (M' ++ []))).labels := by
        rw [TState.ofWord_labels hC H]; exact hl.mem_longStarts
      rw [mem_canCfgW_iff hC H tie ha, mem_canCfgW_iff hC H tie' ha, htie]
    ·
      exact (step_suffix K hcan htri H' H hLC hLB htie.symm).symm
  · rcases hLs with ⟨rfl, rfl⟩ | ⟨hLC, hLB⟩
    ·
      exact step_prefix K H H' hRC hRB htie
    ·
      rw [step_prefix K H HB hRC hRB (tie' := fun _ => tie (L ++ M).length) rfl]
      exact (step_suffix K hcan htri H' HB hLC hLB
        (tie' := fun _ => tie (L ++ M).length) htie.symm).symm

def Blocked (C : RankCtx α) (θ : ℕ) (L M u M' R L' R' : List α) : Prop :=
  ((R = [] ∧ R' = []) ∨ TwoAfter C θ L M u M' R) ∧
    ((L = [] ∧ L' = []) ∨ TwoBefore C θ L' M u (M' ++ R'))

def TieAgree (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ)
    (tieW : List α → ℕ → Bool) : Prop :=
  ∀ (L M u M' R L' R' : List α),
    C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) → C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) →
    C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) →
    C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') →
    ((L = [] ∧ L' = []) ∨ (S71c.LeftContext C θ lam m lo hi L M u (M' ++ R) ∧
      S71c.LeftContext C θ lam m lo hi L' M u (M' ++ R'))) →
    ((R = [] ∧ R' = []) ∨ (C.RightContext θ lam m lo hi (L ++ M) u M' R ∧
      C.RightContext θ lam m lo hi (L' ++ M) u M' R')) →
    Blocked C θ L M u M' R L' R' →
    tieW (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M).length =
      tieW (L ++ M ++ u ++ (M' ++ R)) (L ++ M).length

end Two

end L510

end BurnsideOdd
