import BurnsideOdd.SideQC

namespace BurnsideOdd.SideQ

open RankCtx L510 S71 S71b S71c

section Abstract

variable {ι α : Type*} [DecidableEq ι] {Y₁ Y₂ : SideSys ι α}

private structure PairData (Y₁ Y₂ : SideSys ι α) (W T₁ T₂ : List ι) (a q : ι) : Prop where
  ax₁ : Y₁.Ax
  ax₂ : Y₂.Ax
  e₁ : Y₁.labels = W ++ T₁
  e₂ : Y₂.labels = W ++ T₂
  ha : a ∈ W
  hq : succOf a W = some q
  side : ∀ ρ : List ι, ρ.Nodup → (∀ c ∈ ρ, c ∈ W) → ∀ z B, Y₁.Side ρ a z B ↔ Y₂.Side ρ a z B
  ess : Y₁.EssNonIso a q ↔ Y₂.EssNonIso a q
  leftEss : ∀ p, succOf a Y₁.rev.labels = some p →
    (Y₁.rev.EssNonIso a p ↔ Y₂.rev.EssNonIso a p)
  leftSeq : ∀ {lam μ kind p f}, Y₁.rev.HasSeq lam μ kind a p f ↔ Y₂.rev.HasSeq lam μ kind a p f

variable {W T₁ T₂ : List ι} {a q : ι}

private theorem PairData.nd₁ (h : PairData Y₁ Y₂ W T₁ T₂ a q) : (W ++ T₁).Nodup := by rw [← h.e₁]; exact h.ax₁.nodup

private theorem PairData.nd₂ (h : PairData Y₁ Y₂ W T₁ T₂ a q) : (W ++ T₂).Nodup := by rw [← h.e₂]; exact h.ax₂.nodup

private theorem PairData.qW (h : PairData Y₁ Y₂ W T₁ T₂ a q) : q ∈ W := succOf_mem _ h.hq

private theorem PairData.succ₁ (h : PairData Y₁ Y₂ W T₁ T₂ a q) : succOf a Y₁.labels = some q := by
  rw [h.e₁]; exact (succOf_append_iff W T₁ h.nd₁ h.qW).mpr h.hq

private theorem PairData.succ₂ (h : PairData Y₁ Y₂ W T₁ T₂ a q) : succOf a Y₂.labels = some q := by
  rw [h.e₂]; exact (succOf_append_iff W T₂ h.nd₂ h.qW).mpr h.hq

private theorem PairData.pred (h : PairData Y₁ Y₂ W T₁ T₂ a q) {p : ι} (hp : succOf a Y₂.rev.labels = some p) :
    succOf a Y₁.rev.labels = some p ∧ p ∈ W := by
  have h1 : succOf p Y₂.labels = some a := (succOf_reverse h.ax₂.nodup).mp hp
  rw [h.e₂] at h1
  have h2 := (succOf_append_iff W T₂ h.nd₂ h.ha).mp h1
  refine ⟨(succOf_reverse h.ax₁.nodup).mpr ?_, succOf_mem_self _ h2⟩
  rw [h.e₁]
  exact (succOf_append_iff W T₁ h.nd₁ h.ha).mpr h2

private theorem PairData.symm (h : PairData Y₁ Y₂ W T₁ T₂ a q) :
    PairData Y₂ Y₁ W T₂ T₁ a q :=
  ⟨h.ax₂,h.ax₁,h.e₂,h.e₁,h.ha,h.hq,fun ρ n l z B => (h.side ρ n l z B).symm,
   h.ess.symm,fun p hp => (h.leftEss p (h.pred hp).1).symm,h.leftSeq.symm⟩

private theorem PairData.adm (h : PairData Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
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
      exact ⟨(h.leftEss p hp1).mp e1, h.leftSeq.mp e2⟩
    · have hn : p ∉ γ := fun hγ => hm ((hmem p).mpr ⟨hγ, hpW⟩)
      exact h.leftSeq.mp (l1b hn ((h.leftEss p hp1).mpr hE))

private theorem PairData.side_filter (h : PairData Y₁ Y₂ W T₁ T₂ a q) {δ : List ι} (nδ : δ.Nodup)
    (lδ : ∀ c ∈ δ, c ∈ Y₁.labels) {z : List α} {B : ℕ} (hz : Y₁.Side δ a z B) :
    ∃ z' B', Y₂.Side (δ.filter (fun c => decide (c ∈ W))) a z' B' ∧ z'.length = z.length := by
  have hmem : ∀ c, c ∈ δ.filter (fun c => decide (c ∈ W)) ↔ c ∈ δ ∧ c ∈ W := by
    intro c; simp [List.mem_filter]
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have nδ₀ := nδ.filter (fun c => decide (c ∈ W))
  have lδ₀ : ∀ c ∈ δ.filter (fun c => decide (c ∈ W)), c ∈ Y₁.labels :=
    fun c hc => lδ c ((hmem c).mp hc).1
  obtain ⟨z₀, B₀, hz₀⟩ := h.ax₁.exists_side haL nδ₀
  have hpre : ∀ c, succOf c Y₁.labels = some a → c ∈ W := fun c hc =>
    succOf_append_mem h.nd₁ h.ha (by rw [← h.e₁]; exact hc)
  obtain ⟨-, hl⟩ := h.ax₁.congr haL nδ nδ₀ lδ lδ₀
    ⟨fun hm => (hmem a).mpr ⟨hm, h.ha⟩, fun hm => ((hmem a).mp hm).1⟩
    ⟨fun ⟨c, hc, hs⟩ => ⟨c, (hmem c).mpr ⟨hc, hpre c hs⟩, hs⟩,
      fun ⟨c, hc, hs⟩ => ⟨c, ((hmem c).mp hc).1, hs⟩⟩
    ⟨fun ⟨c, hc, hs⟩ => by
        have e : c = q := Option.some.inj (hs.symm.trans h.succ₁)
        exact ⟨c, (hmem c).mpr ⟨hc, by rw [e]; exact h.qW⟩, hs⟩,
      fun ⟨c, hc, hs⟩ => ⟨c, ((hmem c).mp hc).1, hs⟩⟩ hz hz₀
  refine ⟨z₀, B₀, (h.side _ nδ₀ (fun c hc => ((hmem c).mp hc).2) z₀ B₀).mp hz₀, hl.symm⟩

private theorem PairData.lenU (h : PairData Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {N : ℕ}
    (H : Y₁.LenU lam m a N) : Y₂.LenU lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter hA.1 hA.2.1 hz
  exact ⟨_, z', B', h.adm hcert hA, hz', by rw [hl', hl]⟩

private theorem PairData.lenV (h : PairData Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) {N : ℕ}
    (H : Y₁.LenV lam m a N) : Y₂.LenV lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have hδ : ∀ c ∈ a :: γ, c ∈ Y₁.labels := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact haL
    · exact hA.2.1 c hc
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter (List.nodup_cons.mpr ⟨hA.2.2.1, hA.1⟩) hδ hz
  rw [List.filter_cons_of_pos (by simpa using h.ha)] at hz'
  exact ⟨_, z', B', h.adm hcert hA, hz', by rw [hl', hl]⟩

private theorem PairData.lenU_eq (h : PairData Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) :
    Y₁.LenU lam m a = Y₂.LenU lam m a := by
  funext N
  exact propext ⟨h.lenU hcert, h.symm.lenU (fun f => (hcert f).symm)⟩

private theorem PairData.lenV_eq (h : PairData Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) :
    Y₁.LenV lam m a = Y₂.LenV lam m a := by
  funext N
  exact propext ⟨h.lenV hcert, h.symm.lenV (fun f => (hcert f).symm)⟩

private theorem PairData.winsV (h : PairData Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hcert : ∀ f, Y₁.CertR lam m a q f ↔ Y₂.CertR lam m a q f) (t : Prop) :
    Y₁.WinsV lam m t a ↔ Y₂.WinsV lam m t a := by
  unfold SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [h.lenU_eq hcert, h.lenV_eq hcert]

private theorem PairData.certR_iff (h : PairData Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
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

private theorem PairData.resetL (h : PairData Y₁ Y₂ W T₁ T₂ a q) {γ γ' : List ι} (H : Y₁.ResetL a γ γ') :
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

private theorem PairData.markL (h : PairData Y₁ Y₂ W T₁ T₂ a q) {lam m : ℕ → ℕ}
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

end Abstract

section Word

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

private theorem tieData_pair (hC : C.Axioms) {A B : List α} (HA : C.WordHyp θ A) (HB : C.WordHyp θ B)
    {W T₁ T₂ : List ℕ} {a q : ℕ} {lam m : ℕ → ℕ}
    (h : PairData ((TState.ofWord C θ A).sys C) ((TState.ofWord C θ B).sys C) W T₁ T₂ a q)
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

private theorem canCfgW_pair (hC : C.Axioms) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) {a q : ℕ} {W T₁ T₂ : List ℕ}
    (h : PairData ((TState.ofWord C θ (X ++ R)).sys C) ((TState.ofWord C θ (X ++ R')).sys C)
      W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hR : ∀ kind seq σ, (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some a → (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ)
    {tie tie' : ℕ → Bool} (htie : tie' a = tie a) :
    a ∈ C.canCfgW θ lam m tie (X ++ R) ↔ a ∈ C.canCfgW θ lam m tie' (X ++ R') := by
  have ha₁ : a ∈ (TState.ofWord C θ (X ++ R)).labels := by
    have := h.e₁; show a ∈ ((TState.ofWord C θ (X ++ R)).sys C).labels
    rw [this]; exact List.mem_append_left _ h.ha
  have ha₂ : a ∈ (TState.ofWord C θ (X ++ R')).labels := by
    have := h.e₂; show a ∈ ((TState.ofWord C θ (X ++ R')).sys C).labels
    rw [this]; exact List.mem_append_left _ h.ha
  rw [mem_canCfgW_iff hC H tie ha₁, mem_canCfgW_iff hC H' tie' ha₂, htie]
  exact h.winsV (h.certR_iff (fun kind seq σ c h0 =>
    TState.cand_sys_iff.mp (hR kind seq σ (TState.cand_sys_iff.mpr c) h0))) _

private theorem tieC_pair [LinearOrder α] (hC : C.Axioms) {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R')) {a q : ℕ} {W T₁ T₂ : List ℕ}
    (h : PairData ((TState.ofWord C θ (X ++ R)).sys C) ((TState.ofWord C θ (X ++ R')).sys C)
      W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hR : ∀ kind seq σ, (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some a → (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ)
    {P u S S' : List α} (hl : C.LongOcc θ (X ++ R) P u S) (hl' : C.LongOcc θ (X ++ R') P u S')
    (hP : P.length = a) :
    C.tieC θ lam m (X ++ R') a = C.tieC θ lam m (X ++ R) a := by
  have hcert := h.certR_iff (fun kind seq σ c h0 =>
    TState.cand_sys_iff.mp (hR kind seq σ (TState.cand_sys_iff.mpr c) h0))
  unfold RankCtx.tieC
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨r, p, NU, NV, hd, hw⟩
    exact ⟨r, p, NU, NV, tieData_pair hC H' H h.symm (fun f => (hcert f).symm) hlam hl' hl hP hd, hw⟩
  · rintro ⟨r, p, NU, NV, hd, hw⟩
    exact ⟨r, p, NU, NV, tieData_pair hC H H' h hcert hlam hl hl' hP hd, hw⟩

private theorem pair_prefix (K : TC.Std C) (hS : C.S ≤ C.τ) {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R')) {a q : ℕ}
    (hq : succOf a (TState.ofWord C θ (X ++ R)).labels = some q)
    (hqX : EndIn C θ (X ++ R) X q) :
    ∃ W T₁ T₂, PairData ((TState.ofWord C θ (X ++ R)).sys C)
      ((TState.ofWord C θ (X ++ R')).sys C) W T₁ T₂ a q := by
  have hC := K.ax
  obtain ⟨W₀, T₁, T₂, e₁, e₂, hW⟩ := longStarts_split (R' := R') hqX
  have l₁' : (TState.ofWord C θ (X ++ R)).labels = W₀ ++ q :: T₁ := by
    rw [TState.ofWord_labels hC H, e₁]
  have l₁ : (TState.ofWord C θ (X ++ R)).labels = (W₀ ++ [q]) ++ T₁ := by
    rw [l₁']; simp
  have l₂ : (TState.ofWord C θ (X ++ R')).labels = (W₀ ++ [q]) ++ T₂ := by
    rw [TState.ofWord_labels hC H', e₂]; simp
  have hsort := TState.ofWord_sorted hC H
  have haq : a < q := ofWord_succOf_lt _ hsort hq
  have hT : ∀ x ∈ T₁, q < x := by
    have hs' := hsort
    rw [l₁', List.pairwise_append] at hs'
    exact (List.pairwise_cons.mp hs'.2.1).1
  have hWlt : ∀ c ∈ W₀ ++ [q], c ≤ q := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact ((hW c h).1).le
    · rw [List.mem_singleton.mp h]
  have hWL : ∀ c ∈ W₀ ++ [q], c ∈ (TState.ofWord C θ (X ++ R)).labels := by
    intro c hc; rw [l₁]; exact List.mem_append_left _ hc
  have aW : a ∈ W₀ ++ [q] := by
    have haL : a ∈ (TState.ofWord C θ (X ++ R)).labels := succOf_mem_self _ hq
    rw [l₁] at haL
    rcases List.mem_append.mp haL with h | h
    · exact h
    · have := hT a h; omega
  have hnd₁ : ((W₀ ++ [q]) ++ T₁).Nodup := by rw [← l₁]; exact TState.ofWord_nodup hC H
  have hqW : succOf a (W₀ ++ [q]) = some q :=
    (succOf_append_iff (W₀ ++ [q]) T₁ hnd₁ (by simp)).mp (by rw [← l₁]; exact hq)
  have ha : a ∈ W₀ := by
    rcases List.mem_append.mp aW with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) haq.ne
  have early : SideEqOn ((TState.ofWord C θ (X ++ R)).sys C)
      ((TState.ofWord C θ (X ++ R')).sys C) (· ∈ W₀) := by
    intro ρ nρ l i hi z B
    exact side_before K hS H H' hqX nρ
      (fun c hc => ⟨hWL c (List.mem_append_left _ (l c hc)), (hW c (l c hc)).1.le⟩)
      (hWL i (List.mem_append_left _ hi)) (hW i hi).1 z B
  have rev₁ : ((TState.ofWord C θ (X ++ R)).sys C).rev.labels = (q :: T₁).reverse ++ W₀.reverse := by
    change (TState.ofWord C θ (X ++ R)).labels.reverse = _
    rw [l₁',List.reverse_append]
  have rev₂ : ((TState.ofWord C θ (X ++ R')).sys C).rev.labels = (q :: T₂).reverse ++ W₀.reverse := by
    change (TState.ofWord C θ (X ++ R')).labels.reverse = _
    rw [TState.ofWord_labels hC H',e₂,List.reverse_append]
  have er := early.rev.mono (P' := fun c => c ∈ W₀.reverse) (fun _ hc => List.mem_reverse.mp hc)
  have nr₁ := List.nodup_reverse.mpr (TState.ofWord_nodup hC H)
  have nr₂ := List.nodup_reverse.mpr (TState.ofWord_nodup hC H')
  refine ⟨W₀ ++ [q],T₁,T₂,⟨H.sysAx hC,H'.sysAx hC,l₁,l₂,aW,hqW,?_,
    ess_prefix K hS H H' hq hqX,?_,?_⟩⟩
  · intro ρ n l z B
    exact side_before K hS H H' hqX n (fun c hc => ⟨hWL c (l c hc),hWlt c (l c hc)⟩)
      (hWL a aW) haq z B
  · intro p hp
    have hp' := (succOf_reverse (TState.ofWord_nodup hC H)).mp hp
    rw [l₁'] at hp'
    have mem := succOf_append_mem (l₁' ▸ TState.ofWord_nodup hC H) ha hp'
    exact ⟨early.rev.ess ha mem,early.symm.rev.ess ha mem⟩
  · intro lam μ kind p f
    exact ⟨hasSeq_suffix rev₁ rev₂ nr₁ nr₂ er (List.mem_reverse.mpr ha),
      hasSeq_suffix rev₂ rev₁ nr₂ nr₁ er.symm (List.mem_reverse.mpr ha)⟩

theorem decision_prefix [LinearOrder α] (K : TC.Std C) (hS : C.S ≤ C.τ)
    {L R R' : List α} (H : C.WordHyp θ (L ++ R)) (H' : C.WordHyp θ (L ++ R'))
    {a y : ℕ} (hy : succOf a (TState.ofWord C θ (L ++ R)).labels = some y)
    (hend : EndIn C θ (L ++ R) L y) {lam μ : ℕ → ℕ}
    (bound : C.n + 2*C.S + 4*(C.S+C.τ+1) ≤ lam (μ 1))
    (transfer : ∀ kind seq σ, (TState.ofWord C θ (L ++ R)).Cand C lam μ kind seq σ →
      seq[0]? = some a → (TState.ofWord C θ (L ++ R')).Cand C lam μ kind seq σ)
    {P u S S' : List α} (occ : C.LongOcc θ (L ++ R) P u S)
    (occ' : C.LongOcc θ (L ++ R') P u S') (pos : P.length = a) :
    a ∈ C.canCfgW θ lam μ (C.tieC θ lam μ (L ++ R)) (L ++ R) ↔
      a ∈ C.canCfgW θ lam μ (C.tieC θ lam μ (L ++ R')) (L ++ R') := by
  obtain ⟨W,T₁,T₂,h⟩ := pair_prefix K hS H H' hy hend
  exact canCfgW_pair K.ax H H' h transfer (tieC_pair K.ax H H' h bound transfer occ occ' pos)

end Word

end BurnsideOdd.SideQ
