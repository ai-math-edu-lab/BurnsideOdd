import BurnsideOdd.Sp12VFixed

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AH

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12D Sp12X Sp12Y Sp12Z Sp12R L510 Low

section Abstract

variable {ι α : Type*} [DecidableEq ι] {Y₁ Y₂ : SideSys ι α}

structure LocW (Y₁ Y₂ : SideSys ι α) (W₀ W T₁ T₂ : List ι) (a q : ι) : Prop where
  ax₁ : Y₁.Ax
  ax₂ : Y₂.Ax
  e₁ : Y₁.labels = W ++ T₁
  e₂ : Y₂.labels = W ++ T₂
  ha : a ∈ W₀
  pre : W₀ <+: W
  hq : succOf a W = some q
  side0 : SideEqOn Y₁ Y₂ (· ∈ W₀)
  sideA : ∀ ρ : List ι, ρ.Nodup → (∀ c ∈ ρ, c ∈ W) → ∀ (z : List α) (B : ℕ),
    Y₁.Side ρ a z B ↔ Y₂.Side ρ a z B
  ess : Y₁.EssNonIso a q ↔ Y₂.EssNonIso a q

variable {W₀ W T₁ T₂ : List ι} {a q : ι}

theorem LocW.symm (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) : LocW Y₂ Y₁ W₀ W T₂ T₁ a q :=
  ⟨h.ax₂, h.ax₁, h.e₂, h.e₁, h.ha, h.pre, h.hq, h.side0.symm,
    fun ρ nρ hρ z B => (h.sideA ρ nρ hρ z B).symm, h.ess.symm⟩

theorem LocW.haW (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) : a ∈ W := h.pre.subset h.ha

theorem LocW.nd₁ (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) : (W ++ T₁).Nodup := by rw [← h.e₁]; exact h.ax₁.nodup

theorem LocW.nd₂ (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) : (W ++ T₂).Nodup := by rw [← h.e₂]; exact h.ax₂.nodup

theorem LocW.qW (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) : q ∈ W := succOf_mem _ h.hq

theorem LocW.succ₁ (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) : succOf a Y₁.labels = some q := by
  rw [h.e₁]; exact (succOf_append_iff W T₁ h.nd₁ h.qW).mpr h.hq

theorem LocW.succ₂ (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) : succOf a Y₂.labels = some q := by
  rw [h.e₂]; exact (succOf_append_iff W T₂ h.nd₂ h.qW).mpr h.hq

theorem LocW.pred (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {p : ι} (hp : succOf a Y₂.rev.labels = some p) :
    succOf a Y₁.rev.labels = some p ∧ p ∈ W₀ := by
  obtain ⟨W', hW⟩ := h.pre
  have nd₁ : (W₀ ++ (W' ++ T₁)).Nodup := by rw [← List.append_assoc, hW]; exact h.nd₁
  have nd₂ : (W₀ ++ (W' ++ T₂)).Nodup := by rw [← List.append_assoc, hW]; exact h.nd₂
  have l₁ : Y₁.labels = W₀ ++ (W' ++ T₁) := by rw [h.e₁, ← hW, List.append_assoc]
  have l₂ : Y₂.labels = W₀ ++ (W' ++ T₂) := by rw [h.e₂, ← hW, List.append_assoc]
  have h1 : succOf p Y₂.labels = some a := (succOf_reverse h.ax₂.nodup).mp hp
  rw [l₂] at h1
  have h2 := (succOf_append_iff W₀ _ nd₂ h.ha).mp h1
  refine ⟨(succOf_reverse h.ax₁.nodup).mpr ?_, succOf_mem_self _ h2⟩
  rw [l₁]
  exact (succOf_append_iff W₀ _ nd₁ h.ha).mpr h2

theorem LocW.hasSeqLeft (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ} {kind : Bool} {p : ι}
    {f : Bool} (H : Y₁.rev.HasSeq lam m kind a p f) : Y₂.rev.HasSeq lam m kind a p f := by
  obtain ⟨W', hW⟩ := h.pre
  have e₁ : Y₁.rev.labels = (W' ++ T₁).reverse ++ W₀.reverse := by
    show Y₁.labels.reverse = _; rw [h.e₁, ← hW, List.append_assoc, List.reverse_append]
  have e₂ : Y₂.rev.labels = (W' ++ T₂).reverse ++ W₀.reverse := by
    show Y₂.labels.reverse = _; rw [h.e₂, ← hW, List.append_assoc, List.reverse_append]
  exact hasSeq_suffix e₁ e₂ (List.nodup_reverse.mpr h.ax₁.nodup)
    (List.nodup_reverse.mpr h.ax₂.nodup)
    (h.side0.rev.mono (fun c hc => List.mem_reverse.mp hc)) (List.mem_reverse.mpr h.ha) H

theorem LocW.adm (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {γ : List ι}
    (hA : Y₁.Adm lam m a γ) : Y₂.Adm lam m a (γ.filter (fun c => decide (c ∈ W))) := by
  obtain ⟨n1, l1, a1, r1, lf1⟩ := hA
  have hmem : ∀ c, c ∈ γ.filter (fun c => decide (c ∈ W)) ↔ c ∈ γ ∧ c ∈ W := by
    intro c; simp [List.mem_filter]
  refine ⟨n1.filter _, fun c hc => ?_, fun hc => a1 ((hmem a).mp hc).1, ?_, ?_⟩
  · rw [h.e₂]; exact List.mem_append_left _ ((hmem c).mp hc).2
  · intro q' hq'
    have e : q' = q := Option.some.inj (hq'.symm.trans h.succ₂)
    subst e
    obtain ⟨r1a, r1b⟩ := r1 q' h.succ₁
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨e1, e2⟩ := r1a ((hmem q').mp hm).1
      exact ⟨h.ess.mp e1, (hcert true).mp e2⟩
    · have hn : q' ∉ γ := fun hγ => hm ((hmem q').mpr ⟨hγ, h.qW⟩)
      exact (hcert false).mp (r1b hn (h.ess.mpr hE))
  · intro p hp
    obtain ⟨hp1, hpW⟩ := h.pred hp
    obtain ⟨l1a, l1b⟩ := lf1 p hp1
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨e1, e2⟩ := l1a ((hmem p).mp hm).1
      exact ⟨h.side0.rev.ess h.ha hpW e1, h.hasSeqLeft e2⟩
    · have hn : p ∉ γ := fun hγ => hm ((hmem p).mpr ⟨hγ, h.pre.subset hpW⟩)
      exact h.hasSeqLeft (l1b hn (h.side0.symm.rev.ess h.ha hpW hE))

theorem LocW.side_filter (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {δ : List ι} (nδ : δ.Nodup)
    (lδ : ∀ c ∈ δ, c ∈ Y₁.labels) {z : List α} {B : ℕ} (hz : Y₁.Side δ a z B) :
    ∃ z' B', Y₂.Side (δ.filter (fun c => decide (c ∈ W))) a z' B' ∧ z'.length = z.length := by
  have hmem : ∀ c, c ∈ δ.filter (fun c => decide (c ∈ W)) ↔ c ∈ δ ∧ c ∈ W := by
    intro c; simp [List.mem_filter]
  have haW := h.haW
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ haW
  have nδ₀ := nδ.filter (fun c => decide (c ∈ W))
  have lδ₀ : ∀ c ∈ δ.filter (fun c => decide (c ∈ W)), c ∈ Y₁.labels :=
    fun c hc => lδ c ((hmem c).mp hc).1
  obtain ⟨z₀, B₀, hz₀⟩ := h.ax₁.exists_side haL nδ₀
  have hpre : ∀ c, succOf c Y₁.labels = some a → c ∈ W := fun c hc =>
    succOf_append_mem h.nd₁ haW (by rw [← h.e₁]; exact hc)
  obtain ⟨-, hl⟩ := h.ax₁.congr haL nδ nδ₀ lδ lδ₀
    ⟨fun hm => (hmem a).mpr ⟨hm, haW⟩, fun hm => ((hmem a).mp hm).1⟩
    ⟨fun ⟨c, hc, hs⟩ => ⟨c, (hmem c).mpr ⟨hc, hpre c hs⟩, hs⟩,
      fun ⟨c, hc, hs⟩ => ⟨c, ((hmem c).mp hc).1, hs⟩⟩
    ⟨fun ⟨c, hc, hs⟩ => by
        have e : c = q := Option.some.inj (hs.symm.trans h.succ₁)
        exact ⟨c, (hmem c).mpr ⟨hc, by rw [e]; exact h.qW⟩, hs⟩,
      fun ⟨c, hc, hs⟩ => ⟨c, ((hmem c).mp hc).1, hs⟩⟩ hz hz₀
  refine ⟨z₀, B₀, (h.sideA _ nδ₀ (fun c hc => ((hmem c).mp hc).2) z₀ B₀).mp hz₀, hl.symm⟩

theorem LocW.lenU (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {N : ℕ}
    (H : Y₁.LenU lam m a N) : Y₂.LenU lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter hA.1 hA.2.1 hz
  exact ⟨_, z', B', h.adm hcert hA, hz', by rw [hl', hl]⟩

theorem LocW.lenV (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {N : ℕ}
    (H : Y₁.LenV lam m a N) : Y₂.LenV lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.haW
  have hδ : ∀ c ∈ a :: γ, c ∈ Y₁.labels := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact haL
    · exact hA.2.1 c hc
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter (List.nodup_cons.mpr ⟨hA.2.2.1, hA.1⟩) hδ hz
  rw [List.filter_cons_of_pos (by simpa using h.haW)] at hz'
  exact ⟨_, z', B', h.adm hcert hA, hz', by rw [hl', hl]⟩

theorem LocW.lenU_eq (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) :
    Y₁.LenU lam m a = Y₂.LenU lam m a := by
  funext N
  exact propext ⟨h.lenU hcert, h.symm.lenU (fun f => (hcert f).symm)⟩

theorem LocW.lenV_eq (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) :
    Y₁.LenV lam m a = Y₂.LenV lam m a := by
  funext N
  exact propext ⟨h.lenV hcert, h.symm.lenV (fun f => (hcert f).symm)⟩

theorem LocW.winsV (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) (t : Prop) :
    Y₁.WinsV lam m t a ↔ Y₂.WinsV lam m t a := by
  unfold SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [h.lenU_eq hcert, h.lenV_eq hcert]

theorem LocW.certR_iff (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hR : ∀ kind seq σ, Y₁.Cand lam m kind seq σ → seq[0]? = some a → Y₂.Cand lam m kind seq σ)
    (f : Bool) : Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f := by
  constructor
  · rintro ⟨seq, σ, c, h0, h1, hf⟩
    exact ⟨seq, σ, hR _ _ _ c h0, h0, h1, hf⟩
  · rintro ⟨seq, σ, c, h0, h1, hf⟩
    have hE₂ : Y₂.EssNonIso a q := c.common.c1 a q h0 h1
    have hE₁ : Y₁.EssNonIso a q := h.ess.mpr hE₂
    obtain ⟨seq', σ', kind', c', h0', h1', hf'⟩ :=
      SideSys.exists_cand h.ax₁ lam m h.succ₁ hE₁ f
    cases kind' with
    | true => exact ⟨seq', σ', c', h0', h1', hf'⟩
    | false =>
      exact (SideSys.not_certR_and_uncertR h.ax₂ ⟨seq, σ, c, h0, h1, hf⟩
        ⟨seq', σ', hR _ _ _ c' h0', h0', h1', hf'⟩).elim

theorem LocW.resetL (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {γ γ' : List ι} (H : Y₁.ResetL a γ γ') :
    Y₂.ResetL a (γ.filter (fun c => decide (c ∈ W))) (γ'.filter (fun c => decide (c ∈ W))) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have haW := h.haW
  refine ⟨h1.filter _, fun c hc => ?_, fun c hc hm => ?_, fun c hc => ?_⟩
  · rw [h.e₂]; exact List.mem_append_left _ (mem_filterW.mp hc).2
  · have hcW' : succOf c W = some a :=
      (succOf_append_iff W T₂ h.nd₂ haW).mp (by rw [← h.e₂]; exact hc)
    have hc1 : succOf c Y₁.labels = some a := by
      rw [h.e₁]; exact (succOf_append_iff W T₁ h.nd₁ haW).mpr hcW'
    exact h3 c hc1 (mem_filterW.mp hm).1
  · rw [mem_filterW, mem_filterW]
    by_cases hcW : c ∈ W
    · have hc1 : succOf c Y₁.labels ≠ some a := by
        intro e
        apply hc
        rw [h.e₂]
        rw [h.e₁] at e
        exact (succOf_append_iff W T₂ h.nd₂ haW).mpr ((succOf_append_iff W T₁ h.nd₁ haW).mp e)
      rw [h4 c hc1]
    · simp [hcW]

theorem LocW.markL (h : LocW Y₁ Y₂ W₀ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {NU NV LU LV : ℕ}
    (H : Y₁.MarkL lam m a NU NV LU LV) : Y₂.MarkL lam m a NU NV LU LV := by
  obtain ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, hA, hs1, hl1, hmU, hr1, hs2, hl2,
    hA', hs3, hl3, hmV, hr2, hs4, hl4⟩ := H
  have hnd₁ : Y₁.labels.Nodup := h.ax₁.nodup
  have hha : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.haW
  have consL : ∀ γ : List ι, (∀ c ∈ γ, c ∈ Y₁.labels) → ∀ c ∈ a :: γ, c ∈ Y₁.labels := by
    intro γ hγ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hha
    · exact hγ c hc
  have aV' := SideSys.NdAgree.notMem_reset hnd₁ hA'.2.2.1 hr2.2.2.2
  have hfa : ∀ γ : List ι, (a :: γ).filter (fun c => decide (c ∈ W)) =
      a :: γ.filter (fun c => decide (c ∈ W)) :=
    fun γ => List.filter_cons_of_pos (by simpa using h.haW)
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

end Abstract

section Words

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem tieData_locW (hC : C.Axioms) {A B : List α} (HA : C.WordHyp θ A) (HB : C.WordHyp θ B)
    {W₀ W T₁ T₂ : List ℕ} {a q : ℕ} {lam m : ℕ → ℕ}
    (h : LocW ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C) W₀ W T₁ T₂ a q)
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

theorem decision_of_locW [LinearOrder α] {lam idx : ℕ → ℕ} (ax : C.Axioms)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (idx 1)) {A B P u S S' : List α}
    (H : C.WordHyp θ A) (H' : C.WordHyp θ B)
    (hl : C.LongOcc θ A P u S) (hl' : C.LongOcc θ B P u S')
    {W₀ W T₁ T₂ : List ℕ} {q : ℕ}
    (loc : LocW ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C) W₀ W T₁ T₂ P.length q)
    (transfer : ∀ kind seq σ, ((TState.ofWord C θ A).sys C).Cand lam idx kind seq σ →
      seq[0]? = some P.length → ((TState.ofWord C θ B).sys C).Cand lam idx kind seq σ) :
    P.length ∈ C.canCfgW θ lam idx (C.tieC θ lam idx A) A ↔
    P.length ∈ C.canCfgW θ lam idx (C.tieC θ lam idx B) B := by
  let a := P.length
  have ha := (TState.ofWord_occ_of_long ax H hl).1
  have hb := (TState.ofWord_occ_of_long ax H' hl').1
  have cert := loc.certR_iff transfer
  have key : ∀ t, (((TState.ofWord C θ A).sys C).WinsV lam idx t a ↔
      ((TState.ofWord C θ B).sys C).WinsV lam idx t a) ∧
      C.tieC θ lam idx B a = C.tieC θ lam idx A a := by
    intro t
    refine ⟨loc.winsV cert t, ?_⟩
    unfold RankCtx.tieC
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨r, p, u₀, v₀, mark, win⟩
      exact ⟨r, p, u₀, v₀, tieData_locW ax H' H loc.symm (fun b => (cert b).symm) hlam hl' hl rfl
        mark, win⟩
    · rintro ⟨r, p, u₀, v₀, mark, win⟩
      exact ⟨r, p, u₀, v₀, tieData_locW ax H H' loc cert hlam hl hl' rfl mark, win⟩
  change a ∈ _ ↔ a ∈ _
  rw [mem_canCfgW_iff ax H _ ha, mem_canCfgW_iff ax H' _ hb, (key True).2]
  exact (key _).1

end Words

theorem fixed_candidateW {α : Type*} {Y₁ Y₂ : SideSys ℕ α} {W T₁ T₂ : List ℕ} {lam idx : ℕ → ℕ}
    (e₁ : Y₁.labels = W ++ T₁) (e₂ : Y₂.labels = W ++ T₂) (ax₁ : Y₁.Ax) (ax₂ : Y₂.Ax)
    (ord₁ : Y₁.labels.Pairwise (· < ·)) (ord₂ : Y₂.labels.Pairwise (· < ·))
    {z : ℕ} (zW : z ∈ W) (zmax : ∀ i ∈ W, i ≤ z) {v : Bool → Bool}
    (fix₁ : OwnVerdict Y₁ lam z v) (fix₂ : OwnVerdict Y₂ lam z v)
    (hs : ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ W) → ∀ i ∈ W, i ≠ z → ∀ (w : List α) (B : ℕ),
      Y₁.Side ρ i w B ↔ Y₂.Side ρ i w B)
    {a : ℕ} (aW : a ∈ W) (az : a ≠ z)
    (hE : succOf a Y₁.labels = some z → Y₁.EssNonIso a z → Y₂.EssNonIso a z)
    (hC3 : succOf a Y₁.labels = some z → ∀ σ : List ℕ, σ.Nodup → (∀ c ∈ σ, c = a ∨ c = z) →
      ∀ (w w' : List α) (B B' : ℕ), Y₁.Side σ z w B → Y₁.Side (toggle a σ) z w' B' →
        ∃ w₂ w₂', Y₂.Side σ z w₂ B ∧ Y₂.Side (toggle a σ) z w₂' B' ∧
          w₂.length + w'.length = w.length + w₂'.length)
    {kind : Bool} {seq σ : List ℕ} (c : Y₁.Cand lam idx kind seq σ) (h0 : seq[0]? = some a) :
    Y₂.Cand lam idx kind seq σ := by
  classical
  have nd₁ := ax₁.nodup
  have inW : ∀ {Y : SideSys ℕ α} {T : List ℕ}, Y.labels = W ++ T → Y.labels.Pairwise (· < ·) →
      ∀ t ∈ Y.labels, t ≤ z → t ∈ W := by
    intro Y T e o t ht htz
    rw [e] at ht o
    rcases List.mem_append.mp ht with h | h
    · exact h
    · have := (List.pairwise_append.mp o).2.2 z zW t h
      omega
  have zl₁ : z ∈ Y₁.labels := by rw [e₁]; exact List.mem_append_left _ zW
  have zl₂ : z ∈ Y₂.labels := by rw [e₂]; exact List.mem_append_left _ zW
  have zlast : ∀ p, seq[p]? = some z → seq.length = p + 1 := by
    intro p hp
    have p1 : 1 ≤ p := by
      rcases Nat.eq_zero_or_pos p with rfl | h
      · rw [h0] at hp
        exact absurd (Option.some.inj hp) az
      · exact h
    exact fixed_site_stops ax₁ fix₁ c hp p1
  have bound : ∀ p (hp : p < seq.length), seq[p] ∈ W := by
    intro p
    induction p with
    | zero =>
      intro hp
      rw [List.getElem?_eq_getElem hp, Option.some.injEq] at h0
      rw [h0]
      exact aW
    | succ p ih =>
      intro hp
      have prev := ih (by omega)
      have get₀ := List.getElem?_eq_getElem (show p < seq.length by omega)
      have get₁ := List.getElem?_eq_getElem hp
      have next := succOf_of_infix c.common.consecutive nd₁ get₀ get₁
      have pz : seq[p] ≠ z := by
        intro e
        rw [e] at get₀
        have := zlast p get₀
        omega
      have plt : seq[p] < z := lt_of_le_of_ne (zmax _ prev) pz
      obtain ⟨-, between⟩ := CertM.succOf_lt_le _ ord₁ next
      exact inW e₁ ord₁ _ (succOf_mem _ next) (between z zl₁ plt)
  have allIn : ∀ x ∈ seq, x ∈ W := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact bound j hj
  have hcons : seq <:+: W := by
    have ci := c.common.consecutive
    rw [e₁] at ci
    obtain ⟨u, v', e, hu, hv⟩ := Sp12C.infix_append_split ci
    have nd := nd₁
    rw [e₁] at nd
    have nv : v' = [] := by
      cases v' with
      | nil => rfl
      | cons x xs =>
        exfalso
        have xt := hv.subset (List.mem_cons_self ..)
        have xw := allIn x (by rw [e]; simp)
        exact List.disjoint_of_nodup_append nd xw xt
    simpa only [e, nv, List.append_nil] using (show u <:+: W from hu)
  have hσW : ∀ x ∈ σ, x ∈ W := fun x hx => allIn x (c.common.sub x hx)
  have nσ := c.common.nodup
  have gm : ∀ {p : ℕ} {x : ℕ}, seq[p]? = some x → x ∈ W :=
    fun hx => allIn _ (List.mem_of_getElem? hx)
  have tr : ∀ {ρ : List ℕ}, ρ.Nodup → (∀ c ∈ ρ, c ∈ W) → ∀ {i : ℕ}, i ∈ W → i ≠ z →
      ∀ {w : List α} {B : ℕ}, Y₁.Side ρ i w B → Y₂.Side ρ i w B :=
    fun {_} nρ hρ {_} hi hiz {_ _} s => (hs _ nρ hρ _ hi hiz _ _).mp s
  have second : ∀ a₁, seq[1]? = some a₁ → a₁ = z → succOf a Y₁.labels = some z := by
    intro a₁ h1 e
    rw [← e]
    exact succOf_of_infix c.common.consecutive nd₁ h0 h1
  have pairσ : ∀ a₁, seq[1]? = some a₁ → a₁ = z → ∀ x ∈ σ, x = a ∨ x = z := by
    intro a₁ h1 e x hx
    have hl2 : seq.length = 2 := zlast 1 (by rw [h1, e])
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp (c.common.sub x hx)
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · left
      have := List.getElem?_eq_getElem hj
      rw [h0, hjx] at this
      exact (Option.some.inj this).symm
    · right
      have := List.getElem?_eq_getElem hj
      rw [h1, hjx] at this
      rw [← e]; exact (Option.some.inj this).symm
  have notz : ∀ p x, seq[p]? = some x → p + 1 < seq.length → x ≠ z := by
    intro p x hx hp e
    rw [e] at hx
    have := zlast p hx
    omega
  have cm : Y₂.CertCommon lam idx seq σ := by
    refine ⟨?_, c.common.two, c.common.sub, nσ, ?_, ?_, ?_⟩
    · rw [e₂]
      exact hcons.trans (List.prefix_append W T₂).isInfix
    · intro a₀ a₁ h0' h1'
      have ea : a₀ = a := by rw [h0] at h0'; exact (Option.some.inj h0').symm
      subst ea
      by_cases a₁z : a₁ = z
      · subst a₁z
        exact hE (second _ h1' rfl) (c.common.c1 a₀ a₁ h0' h1')
      · obtain ⟨ρ, nρ, sρ, hc⟩ := c.common.c1 a₀ a₁ h0' h1'
        have hρ : ∀ x ∈ ρ, x ∈ W := fun x hx => by
          rcases sρ x hx with rfl | rfl
          · exact gm h0'
          · exact gm h1'
        refine ⟨ρ, nρ, sρ, ?_⟩
        rcases hc with ⟨w, w', B, B', s1, s2, s3⟩ | ⟨w, w', B, B', s1, s2, s3⟩
        · exact Or.inl ⟨w, w', B, B', tr nρ hρ (gm h1') a₁z s1,
            tr (toggle_nodup nρ) (toggle_sub (gm h0') hρ) (gm h1') a₁z s2, s3⟩
        · exact Or.inr ⟨w, w', B, B', tr nρ hρ (gm h0') az s1,
            tr (toggle_nodup nρ) (toggle_sub (gm h1') hρ) (gm h0') az s2, s3⟩
    · intro a₀ a₁ h0' h1'
      have ea : a₀ = a := by rw [h0] at h0'; exact (Option.some.inj h0').symm
      subst ea
      obtain ⟨w, w', B, B', s1, s2, l1, l2⟩ := c.common.c3 a₀ a₁ h0' h1'
      by_cases a₁z : a₁ = z
      · subst a₁z
        obtain ⟨w₂, w₂', t1, t2, hd⟩ := hC3 (second _ h1' rfl) σ nσ (pairσ _ h1' rfl) w w' B B' s1 s2
        obtain ⟨eB, hB⟩ := ax₁.root zl₁ nσ (toggle_nodup nσ) s1 s2
        subst eB
        refine ⟨w₂, w₂', B, B, t1, t2, ?_, ?_⟩
        · have := Nat.le_of_mul_le_mul_right l1 hB
          exact Nat.mul_le_mul_right _ (by omega)
        · intro e
          have e' := Nat.eq_of_mul_eq_mul_right hB e
          exact l2 (by rw [show w'.length = w.length by omega])
      · exact ⟨w, w', B, B', tr nσ hσW (gm h1') a₁z s1,
          tr (toggle_nodup nσ) (toggle_sub (gm h0') hσW) (gm h1') a₁z s2, l1, l2⟩
    · intro p a' a'' hp h1' h2'
      obtain ⟨w, B, s, l⟩ := c.common.c4 p a' a'' hp h1' h2'
      have hlen := lt_of_getElem? h1'
      exact ⟨w, B, tr (toggle_nodup nσ) (toggle_sub (gm h1') hσW) (gm h2')
        (notz _ _ h2' (by omega)) s, l⟩
  have internal : ∀ p b, 1 ≤ p → p + 1 < seq.length → seq[p]? = some b →
      ∃ w B, Y₂.Side σ b w B ∧ 2 * w.length ≤ lam (idx p) * B := by
    intro p b h1' h2' h3'
    obtain ⟨w, B, s, l⟩ := c.c2 p b h1' h2' h3'
    exact ⟨w, B, tr nσ hσW (gm h3') (notz _ _ h3' h2') s, l⟩
  have cfg₁ : Y₁.Cfg σ := ⟨nσ, fun j hj => c.common.consecutive.subset (c.common.sub j hj)⟩
  cases hl : seq.getLast? with
  | none =>
    exfalso
    have e := List.getLast?_eq_none_iff.mp hl
    have := c.common.two
    rw [e] at this
    simp at this
  | some a' =>
    by_cases a'z : a' = z
    · rw [a'z] at hl
      obtain ⟨w, B, s, l⟩ := c.last z hl
      have fv := fix₁ σ cfg₁ w B s (idx (seq.length - 1))
      have hk : kind = v (decide (z ∈ σ)) := by
        generalize v (decide (z ∈ σ)) = b at fv ⊢
        cases kind <;> cases b <;> first | rfl | (exfalso; simp only [Cmp] at l fv; omega)
      rw [hk]
      exact finish_fixed_site ax₂ ord₂ fix₂ cm hl internal
    · have aV : a' ∈ W := allIn _ (List.mem_of_getLast? hl)
      refine ⟨cm, internal, ?_, ?_⟩
      · intro b hb
        have eb : b = a' := Option.some.inj (hb.symm.trans hl)
        rw [eb]
        obtain ⟨w, B, s, l⟩ := c.last a' hl
        exact ⟨w, B, tr nσ hσW aV a'z s, l⟩
      · intro b ℓ hb hr
        have eb : b = a' := Option.some.inj (hb.symm.trans hl)
        rw [eb] at hr ⊢
        have am : a' ∈ Y₂.labels := by rw [e₂]; exact List.mem_append_left _ aV
        obtain ⟨ab, bm⟩ := rightOf_lt ord₂ hr
        have a'lt : a' < z := lt_of_le_of_ne (zmax a' aV) a'z
        by_cases bV : ℓ ∈ W
        · have hr₁ := CertM.rightOf_of_lt ord₁ (by rw [e₁]; exact List.mem_append_left _ aV)
            (by rw [e₁]; exact List.mem_append_left _ bV) ab
          obtain ⟨w, B, s, pass⟩ := c.c5 a' ℓ hl hr₁
          have nb := SideSys.NdAgree.not_mem_of_rightOf (ord₁.imp (fun lt => Nat.ne_of_lt lt))
            c.common.consecutive hl hr₁
          have nd : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨fun h => nb (c.common.sub _ h), nσ⟩
          exact ⟨w, B, tr nd (by simpa using And.intro bV hσW) aV a'z s, pass⟩
        · obtain ⟨w, B, s, pass⟩ := c.last a' hl
          have s₂ := tr nσ hσW aV a'z s
          have nb : ℓ ∉ σ := fun h => bV (hσW _ h)
          have cfg : Y₂.Cfg σ := ⟨nσ, fun x hx => by rw [e₂]; exact List.mem_append_left _ (hσW _ hx)⟩
          have cfg' : Y₂.Cfg (ℓ :: σ) :=
            ⟨List.nodup_cons.mpr ⟨nb, nσ⟩, by simpa using And.intro bm cfg.2⟩
          obtain ⟨w', B', side⟩ := ax₂.exists_side am cfg'.1
          have ℓz : z < ℓ := by
            by_contra hle
            push_neg at hle
            exact bV (inW e₂ ord₂ ℓ bm hle)
          have cmp := SideSys.slen_eq_of_iso ax₂ am cfg cfg' (by simp [Nat.ne_of_lt ab]) (by
            intro d adj dep
            by_cases same : d = ℓ
            · rw [same] at adj
              exfalso
              rcases adj with h | h
              · obtain ⟨-, between⟩ := CertM.succOf_lt_le _ ord₂ h
                have := between z zl₂ a'lt
                omega
              · have := ofWord_succOf_lt _ ord₂ h
                omega
            · simp [same])
          rw [SideSys.slen_eq ax₂ am cfg s₂, SideSys.slen_eq ax₂ am cfg' side] at cmp
          have base := (ax₂.root am nσ cfg'.1 s₂ side).1
          exact ⟨w', B', side, by rwa [← cmp, ← base]⟩

end BurnsideOdd.Sp12AH
