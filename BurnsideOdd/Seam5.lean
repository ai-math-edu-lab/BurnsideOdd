import BurnsideOdd.Lemma510

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Seam5

open L510 RankCtx

variable {α ι : Type*} {C : RankCtx α}

section Sim

variable [DecidableEq ι]

def WB (C : RankCtx α) (s : TState ι α) (Z : List α) (j : ι) : Prop :=
  j ∈ s.labels ∧ ∀ P x k y S c, s.Occ C j P x k y S c →
    (P ++ x).length + (C.τ + 1) * c.length < Z.length

theorem wb_of_psim {s t : TState ι α} {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {j : ι}
    (hj : D j) : WB C s Z j := by
  refine ⟨(h.mem j hj).1, fun P x k y S c ho => ?_⟩
  obtain ⟨hlt, -⟩ := h.occ j hj P x k y S c ho
  obtain ⟨-, -, -, hkc⟩ := occAux_data _ _ _ ho
  simp only [List.length_append] at hlt ⊢
  omega

theorem psim_block_w (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {a j : ι} (hj : WB C s Z j)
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
      kj ++ yj ++ Sj = d ++ (List.replicate C.τ d).flatten ++ Z₁ ∧
      (d ++ (List.replicate C.τ d).flatten).length = (C.τ + 1) * cj.length := by
  have hjs := hj.1
  obtain ⟨Pj, xj, kj, yj, Sj, cj, hoj⟩ := TState.occ_exists hs hjs
  have hltj := hj.2 Pj xj kj yj Sj cj hoj
  obtain ⟨N, hN, hSN, hPN⟩ := later_block K hs hnd hbef ho hoj
  obtain ⟨-, hcj, hfcj, hkcj⟩ := occAux_data _ _ _ hoj
  have hfk : FracPower cj (([] : List α) ++ kj.take ((C.τ + 1) * cj.length) ++
      kj.drop ((C.τ + 1) * cj.length)) := by
    rw [List.nil_append, List.take_append_drop]
    exact RankCtx.fracPower_core hfcj
  obtain ⟨d, hd, -, hdw⟩ := K.ax.frac_block hcj hfk (by rw [List.length_take]; omega)
  have hdl : (d ++ (List.replicate C.τ d).flatten).length = (C.τ + 1) * cj.length := by
    have e := congrArg List.length hdw
    rw [List.length_take, List.replicate_succ, List.flatten_cons] at e
    omega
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
    have e2 := hdl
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
  exact ⟨N, d, Z₁, Z₂, Pj, xj, kj, yj, Sj, cj, hN, hd, hS, hS₂, hBl, hc₁, hc₂, hoj, hkZ, hdl⟩

theorem psim_step_w (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (ht : t.InvG C) (hndt : t.labels.Nodup) {D : ι → Prop} {Z : List α} (h : PSim C s t D Z)
    {a₀ j : ι} (ha₀ : D a₀) (hj : WB C s Z j) (hbef : Before a₀ j s.labels) :
    ∃ Z', PSim C (s.step C a₀) (t.step C a₀) (fun a => D a ∧ a ≠ a₀) Z' ∧
      WB C (s.step C a₀) Z' j := by
  obtain ⟨ha₀s, ha₀t⟩ := h.mem a₀ ha₀
  obtain ⟨P, x, k, y, S, c, ho⟩ := TState.occ_exists hs ha₀s
  obtain ⟨-, x', k', y', S₂, c', ho', hu⟩ := h.occ a₀ ha₀ P x k y S c ho
  obtain ⟨N, d, Z₁, Z₂, Pj, xj, kj, yj, Sj, cj, hN, hd, hS, hS₂, hBl, hc₁, hc₂, hoj, hkZ, hdl⟩ :=
    psim_block_w K hs hnd h hj hbef ho ho' hu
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
  have hWB : WB C (s.step C a₀) Z' j := by
    have hja₀ : j ≠ a₀ := (before_ne _ hnd hbef).symm
    refine ⟨TState.mem_labels_step C hj.1 hja₀, ?_⟩
    intro P₅ x₅ k₅ y₅ S₅ c₅ h₅
    obtain ⟨P₆, x₆, c₆, h₆, hc₆⟩ := TC.occ_step_keep_right K hs hnd hbef hoj
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := TState.occ_unique K.ax h₅ h₆
    subst e1 e2 e3 e4 e5
    have w6 := TState.occ_word h₆
    have l1 := congrArg List.length (hsw.symm.trans w6)
    have l2 := congrArg List.length hkZ
    rw [← e6, hc₆]
    simp only [List.length_append] at l1 l2 hBl hZ'l hdl ⊢
    omega
  refine ⟨Z', ⟨hZ's, hZ't, fun b hb => ⟨TState.mem_labels_step C (h.mem b hb.1).1 hb.2,
    TState.mem_labels_step C (h.mem b hb.1).2 hb.2⟩, ?_⟩, hWB⟩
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

theorem psim_run_w (K : TC.Std C) :
    ∀ (γ : List ι) {s t : TState ι α} {D : ι → Prop} {Z : List α} {j : ι}, s.InvG C →
      s.labels.Nodup → t.InvG C → t.labels.Nodup → PSim C s t D Z → WB C s Z j → γ.Nodup →
      (∀ a ∈ γ, D a) → (∀ a ∈ γ, Before a j s.labels) → j ∉ γ →
      ∃ Z', PSim C (s.run C γ) (t.run C γ) (fun a => D a ∧ a ∉ γ) Z' ∧ WB C (s.run C γ) Z' j := by
  intro γ
  induction γ with
  | nil =>
    intro s t D Z j _ _ _ _ h hj _ _ _ _
    exact ⟨Z, h.mono (fun a ha => ha.1), hj⟩
  | cons a₀ γ ih =>
    intro s t D Z j hs hnd ht hndt h hj hγ hD hbef hjγ
    obtain ⟨ha₀γ, hγ'⟩ := List.nodup_cons.mp hγ
    have hja₀ : j ≠ a₀ := fun e => hjγ (by simp [e])
    obtain ⟨Z₁, h₁, hj₁⟩ := psim_step_w K hs hnd ht hndt h (hD a₀ (by simp)) hj
      (hbef a₀ (by simp))
    have hne : ∀ a ∈ γ, a ≠ a₀ := fun a ha e => ha₀γ (e ▸ ha)
    obtain ⟨Z₂, h₂, hj₂⟩ := ih (TState.invG_step K.ax K.S1 K.Sle K.τS a₀ s hs)
      (TC.labels_nodup_step C hnd a₀) (TState.invG_step K.ax K.S1 K.Sle K.τS a₀ t ht)
      (TC.labels_nodup_step C hndt a₀) h₁ hj₁ hγ'
      (fun a ha => ⟨hD a (List.mem_cons_of_mem _ ha), hne a ha⟩)
      (fun a ha => by
        rw [TState.labels_step]
        exact (TC.before_erase (hne a ha).symm hja₀.symm s.labels).mpr
          (hbef a (List.mem_cons_of_mem _ ha)))
      (fun hm => hjγ (List.mem_cons_of_mem _ hm))
    refine ⟨Z₂, h₂.mono ?_, hj₂⟩
    rintro a ⟨ha, haγ⟩
    exact ⟨⟨ha, fun e => haγ (by simp [e])⟩, fun hm => haγ (List.mem_cons_of_mem _ hm)⟩

theorem hat_transfer_w (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {a j : ι} (hj : WB C s Z j)
    (hbef : Before a j s.labels) {P x k y S c x' k' y' S₂ c' : List α}
    (ho : s.Occ C a P x k y S c) (ho' : t.Occ C a P x' k' y' S₂ c')
    (hu : x ++ k ++ y = x' ++ k' ++ y')
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * c.length ≤ C.n * c.length)
    {P₁ w₁ S₁ P₂ w₂ S₂' : List α}
    (H₁ : C.HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (H₂ : C.HatOcc P (x' ++ k' ++ y') S₂ P₂ w₂ S₂') :
    w₂ = w₁ := by
  obtain ⟨N, d, Z₁, Z₂, -, -, -, -, -, -, hN, hd, hS, hS₂, -⟩ :=
    psim_block_w K hs hnd h hj hbef ho ho' hu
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

theorem side_transfer_w (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (ht : t.InvG C) (hndt : t.labels.Nodup) (hBs : s.Bounded C) (hBt : t.Bounded C)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {ρ : List ι} (hρ : ρ.Nodup)
    (hρD : ∀ a ∈ ρ, D a) {j : ι} (hj : WB C s Z j) (hjρ : j ∉ ρ)
    (hρj : ∀ a ∈ ρ, Before a j s.labels) {i : ι} (hi : D i) (hij : Before i j s.labels)
    {z : List α} {B : ℕ} (hz : s.Side C ρ i z B) : t.Side C ρ i z B := by
  by_cases hiρ : i ∈ ρ
  · rw [TState.side_of_mem hiρ] at hz
    obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := hz
    have hγ := hρ.erase i
    have hiγ : i ∉ ρ.erase i := not_mem_erase_self hρ i
    have hjγ : j ∉ ρ.erase i := fun hm => hjρ (List.mem_of_mem_erase hm)
    obtain ⟨Z', h', hjw⟩ := psim_run_w K (ρ.erase i) hs hnd ht hndt h hj hγ
      (fun a ha => hρD a (List.mem_of_mem_erase ha))
      (fun a ha => hρj a (List.mem_of_mem_erase ha)) hjγ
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
    have hzz := hat_transfer_w K hs' hnd' h' hjw hbef' ho ho' hu hμ hH hH₂
    subst hzz
    obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
    obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
    have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb (by rw [hu]; exact hfb')
      (by simp only [List.length_append]; omega)
    rw [TState.side_of_mem hiρ]
    exact ⟨P, x', k', y', S₂, b', Q', T', ho', hH₂, by rw [hB, hbb]⟩
  · rw [TState.side_of_not_mem hiρ] at hz
    obtain ⟨P, x, k, y, S, b, ho, rfl, hB⟩ := hz
    obtain ⟨Z', h', -⟩ := psim_run_w K ρ hs hnd ht hndt h hj hρ hρD hρj hjρ
    obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hi, hiρ⟩ P x k y S b ho
    obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
    obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
    have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb (by rw [hu]; exact hfb')
      (by simp only [List.length_append]; omega)
    rw [TState.side_of_not_mem hiρ]
    exact ⟨P, x', k', y', S₂, b', ho', hu, by rw [hB, hbb]⟩

end Sim

end Seam5

end BurnsideOdd
