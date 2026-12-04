import BurnsideOdd.Sp12URows

namespace BurnsideOdd.Sp12U

open RankCtx L510 Blk

variable {ι α : Type*} [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} {W T₁ T₂ : List ι} {a : ι}

structure SharedEnd (Y₁ Y₂ : SideSys ι α) (W T₁ T₂ : List ι) (a : ι) : Prop where
  ax₁ : Y₁.Ax
  ax₂ : Y₂.Ax
  e₁ : Y₁.labels = W ++ T₁
  e₂ : Y₂.labels = W ++ T₂
  side : SideEqOn Y₁ Y₂ (· ∈ W)
  ha : a ∈ W
  last : succOf a W = none

theorem SharedEnd.symm (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) : SharedEnd Y₂ Y₁ W T₂ T₁ a :=
  ⟨h.ax₂,h.ax₁,h.e₂,h.e₁,h.side.symm,h.ha,h.last⟩

theorem SharedEnd.nd₁ (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) : (W ++ T₁).Nodup := by
  rw [← h.e₁]; exact h.ax₁.nodup

theorem SharedEnd.nd₂ (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) : (W ++ T₂).Nodup := by
  rw [← h.e₂]; exact h.ax₂.nodup

theorem SharedEnd.succ_notW₁ (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {c : ι}
    (hc : succOf a Y₁.labels = some c) : c ∉ W := by
  intro hcW
  rw [h.e₁] at hc
  have := (succOf_append_iff W T₁ h.nd₁ hcW).mp hc
  rw [h.last] at this
  exact absurd this (by simp)

theorem SharedEnd.pred (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {p : ι} (hp : succOf a Y₂.rev.labels = some p) :
    succOf a Y₁.rev.labels = some p ∧ p ∈ W := by
  have h1 : succOf p Y₂.labels = some a := (succOf_reverse h.ax₂.nodup).mp hp
  rw [h.e₂] at h1
  have h2 := (succOf_append_iff W T₂ h.nd₂ h.ha).mp h1
  refine ⟨(succOf_reverse h.ax₁.nodup).mpr ?_, succOf_mem_self _ h2⟩
  rw [h.e₁]
  exact (succOf_append_iff W T₁ h.nd₁ h.ha).mpr h2

theorem SharedEnd.hasSeqLeft (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {kind : Bool} {p : ι}
    {f : Bool} (H : Y₁.rev.HasSeq lam m kind a p f) : Y₂.rev.HasSeq lam m kind a p f := by
  have e₁ : Y₁.rev.labels = T₁.reverse ++ W.reverse := by
    show Y₁.labels.reverse = _; rw [h.e₁, List.reverse_append]
  have e₂ : Y₂.rev.labels = T₂.reverse ++ W.reverse := by
    show Y₂.labels.reverse = _; rw [h.e₂, List.reverse_append]
  exact hasSeq_suffix e₁ e₂ (List.nodup_reverse.mpr h.ax₁.nodup)
    (List.nodup_reverse.mpr h.ax₂.nodup)
    (h.side.rev.mono (fun c hc => List.mem_reverse.mp hc)) (List.mem_reverse.mpr h.ha) H

theorem SharedEnd.adm (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {γ : List ι}
    (off : ∀ q, succOf a Y₂.labels=some q → Y₂.EssNonIso a q → Y₂.CertR lam m a q false)
    (hA : Y₁.Adm lam m a γ) : Y₂.Adm lam m a (γ.filter (fun c => decide (c ∈ W))) := by
  obtain ⟨n1, l1, a1, -, lf1⟩ := hA
  have hmem : ∀ c, c ∈ γ.filter (fun c => decide (c ∈ W)) ↔ c ∈ γ ∧ c ∈ W := by
    intro c; simp [List.mem_filter]
  refine ⟨n1.filter _, fun c hc => ?_, fun hc => a1 ((hmem a).mp hc).1, ?_, ?_⟩
  · rw [h.e₂]; exact List.mem_append_left _ ((hmem c).mp hc).2
  · intro q' hq'
    have hqW : q' ∉ W := h.symm.succ_notW₁ hq'
    refine ⟨fun hm => absurd ((hmem q').mp hm).2 hqW, fun _ hE => off q' hq' hE⟩
  · intro p hp
    obtain ⟨hp1, hpW⟩ := h.pred hp
    obtain ⟨l1a, l1b⟩ := lf1 p hp1
    refine ⟨fun hm => ?_, fun hm hE => ?_⟩
    · obtain ⟨e1, e2⟩ := l1a ((hmem p).mp hm).1
      exact ⟨h.side.rev.ess h.ha hpW e1, h.hasSeqLeft e2⟩
    · have hn : p ∉ γ := fun hγ => hm ((hmem p).mpr ⟨hγ, hpW⟩)
      exact h.hasSeqLeft (l1b hn (h.side.symm.rev.ess h.ha hpW hE))

theorem SharedEnd.side_filter (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {δ : List ι} (nδ : δ.Nodup)
    (lδ : ∀ c ∈ δ, c ∈ Y₁.labels) (hδ : ∀ c, succOf a Y₁.labels = some c → c ∉ δ)
    {z : List α} {B : ℕ} (hz : Y₁.Side δ a z B) :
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
    ⟨fun ⟨c, hc, hs⟩ => absurd hc (hδ c hs),
      fun ⟨c, hc, hs⟩ => absurd ((hmem c).mp hc).1 (hδ c hs)⟩ hz hz₀
  refine ⟨z₀, B₀, (h.side _ nδ₀ (fun c hc => ((hmem c).mp hc).2) a h.ha z₀ B₀).mp hz₀, hl.symm⟩

theorem SharedEnd.resetL (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {γ γ' : List ι} (H : Y₁.ResetL a γ γ') :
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

theorem SharedEnd.lenU (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {N : ℕ}
    (off : ∀ q, succOf a Y₂.labels=some q → Y₂.EssNonIso a q → Y₂.CertR lam m a q false)
    (iso : ∀ c, succOf a Y₁.labels=some c → ¬Y₁.EssNonIso a c)
    (H : Y₁.LenU lam m a N) : Y₂.LenU lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter hA.1 hA.2.1
    (fun c hq hc => iso c hq ((hA.2.2.2.1 c hq).1 hc).1) hz
  exact ⟨_, z', B', h.adm off hA, hz', by rw [hl', hl]⟩

theorem SharedEnd.lenV (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {N : ℕ}
    (off : ∀ q, succOf a Y₂.labels=some q → Y₂.EssNonIso a q → Y₂.CertR lam m a q false)
    (iso : ∀ c, succOf a Y₁.labels=some c → ¬Y₁.EssNonIso a c)
    (H : Y₁.LenV lam m a N) : Y₂.LenV lam m a N := by
  obtain ⟨γ, z, B, hA, hz, hl⟩ := H
  have haL : a ∈ Y₁.labels := by rw [h.e₁]; exact List.mem_append_left _ h.ha
  have hδ : ∀ c ∈ a :: γ, c ∈ Y₁.labels := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact haL
    · exact hA.2.1 c hc
  have hns : ∀ c, succOf a Y₁.labels = some c → c ∉ a :: γ := by
    intro c hc hm
    rcases List.mem_cons.mp hm with e | hm
    · exact succOf_ne _ h.ax₁.nodup hc e.symm
    · exact iso _ hc ((hA.2.2.2.1 c hc).1 hm).1
  obtain ⟨z', B', hz', hl'⟩ := h.side_filter (List.nodup_cons.mpr ⟨hA.2.2.1, hA.1⟩) hδ hns hz
  rw [List.filter_cons_of_pos (by simpa using h.ha)] at hz'
  exact ⟨_, z', B', h.adm off hA, hz', by rw [hl', hl]⟩

theorem SharedEnd.markL (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {NU NV LU LV : ℕ}
    (off : ∀ q, succOf a Y₂.labels=some q → Y₂.EssNonIso a q → Y₂.CertR lam m a q false)
    (iso : ∀ c, succOf a Y₁.labels=some c → ¬Y₁.EssNonIso a c)
    (minU : Y₂.MinU lam m a NU) (minV : Y₂.MinV lam m a NV)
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
  have consS : ∀ γ : List ι, (∀ c, succOf a Y₁.labels = some c → c ∉ γ) →
      ∀ c, succOf a Y₁.labels = some c → c ∉ a :: γ := by
    intro γ hγ c hc hm
    rcases List.mem_cons.mp hm with e | hm
    · exact succOf_ne _ hnd₁ hc e.symm
    · exact hγ c hc hm
  have sU : ∀ c, succOf a Y₁.labels = some c → c ∉ γU := fun c hc => fun hm => iso c hc ((hA.2.2.2.1 c hc).1 hm).1
  have sV : ∀ c, succOf a Y₁.labels = some c → c ∉ γV := fun c hc => fun hm => iso c hc ((hA'.2.2.2.1 c hc).1 hm).1
  have sU' : ∀ c, succOf a Y₁.labels = some c → c ∉ γU' :=
    fun c hc => Thin.succ_not_reset hnd₁ hr1 hc (sU c hc)
  have sV' : ∀ c, succOf a Y₁.labels = some c → c ∉ γV' :=
    fun c hc => Thin.succ_not_reset hnd₁ hr2 hc (sV c hc)
  obtain ⟨yU, c₁, t1, k1⟩ := h.side_filter hA.1 hA.2.1 sU hs1
  obtain ⟨yU', c₂, t2, k2⟩ := h.side_filter hr1.1 hr1.2.1 sU' hs2
  obtain ⟨yV, c₃, t3, k3⟩ := h.side_filter (List.nodup_cons.mpr ⟨hA'.2.2.1, hA'.1⟩)
    (consL _ hA'.2.1) (consS _ sV) hs3
  obtain ⟨yV', c₄, t4, k4⟩ := h.side_filter (List.nodup_cons.mpr ⟨aV', hr2.1⟩)
    (consL _ hr2.2.1) (consS _ sV') hs4
  rw [hfa] at t3 t4
  refine ⟨_, _, _, _, yU, yU', yV, yV', c₁, c₂, c₃, c₄, h.adm off hA, t1, by rw [k1, hl1], ?_,
    h.resetL hr1, t2, by rw [k2, hl2], h.adm off hA', t3, by rw [k3, hl3], ?_, h.resetL hr2, t4,
    by rw [k4, hl4]⟩
  · exact minU
  · exact minV

theorem SharedEnd.lenU_kept (h : SharedEnd Y₁ Y₂ W T₁ T₂ a) {lam m : ℕ → ℕ} {N : ℕ}
    (off : ∀ q, succOf a Y₂.labels=some q → Y₂.EssNonIso a q → Y₂.CertR lam m a q false)
    (keep : ∀ c, succOf a Y₁.labels=some c → ∀ γ z z' B B', γ.Nodup → a ∉ γ →
      Y₁.Side γ a z B → Y₁.Side (toggle c γ) a z' B' → z.length=z'.length)
    (H : Y₁.LenU lam m a N) : Y₂.LenU lam m a N := by
  obtain ⟨γ,z,b,adm,side,len⟩ := H
  have ha : a ∈ Y₁.labels := by rw [h.e₁];exact List.mem_append_left _ h.ha
  by_cases existsOn : ∃ q, succOf a Y₁.labels=some q ∧ q ∈ γ
  · obtain ⟨q,succ,on⟩ := existsOn
    have out := h.succ_notW₁ succ
    have nd := toggle_nodup (j:=q) adm.1
    obtain ⟨z',b',s'⟩ := h.ax₁.exists_side ha nd
    have same := keep q succ γ z z' b b' adm.1 adm.2.2.1 side s'
    have sub (i) (hi : i∈toggle q γ) : i∈Y₁.labels :=
      (mem_of_mem_toggle hi).elim (fun e => e ▸ succOf_mem _ succ) (adm.2.1 _)
    have no (c) (sc : succOf a Y₁.labels=some c) : c∉toggle q γ := by
      obtain rfl := Option.some.inj (sc.symm.trans succ)
      exact fun hh => (BurnsideOdd.mem_toggle_self adm.1).mp hh on
    obtain ⟨v,B,sv,lv⟩ := h.side_filter nd sub no s'
    have filter_eq : (toggle q γ).filter (fun c => decide (c ∈ W))=γ.filter (fun c => decide (c∈W)) := by
      rw [toggle,if_pos on,adm.1.erase_eq_filter,List.filter_filter]
      apply List.filter_congr
      intro i _
      by_cases iq : i=q
      · subst i;simp [out]
      · simp [iq,Ne.symm iq]
    rw [filter_eq] at sv
    exact ⟨_,_,_,h.adm off adm,sv,lv.trans (same.symm.trans len)⟩
  · obtain ⟨v,B,sv,lv⟩ := h.side_filter adm.1 adm.2.1 (fun c sc on => existsOn ⟨c,sc,on⟩) side
    exact ⟨_,_,_,h.adm off adm,sv,lv.trans len⟩

end BurnsideOdd.Sp12U
