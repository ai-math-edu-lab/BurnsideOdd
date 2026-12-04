import BurnsideOdd.FrameState

namespace BurnsideOdd

variable {α ι : Type*}

theorem SideSys.cfg_nil (Y : SideSys ι α) : Y.Cfg ([] : List ι) := ⟨List.nodup_nil, by simp⟩

theorem SideSys.Cfg.erase [DecidableEq ι] {Y : SideSys ι α} {γ : List ι} (h : Y.Cfg γ)
    (a : ι) : Y.Cfg (γ.erase a) :=
  ⟨h.1.erase a, fun c hc => h.2 c (List.mem_of_mem_erase hc)⟩

theorem SideSys.shift_nil_slen [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {γ : List ι} (hγ : Y.Cfg γ) :
    (Y.shift []).slen a γ = Y.slen a γ := by
  rw [shift_slen hY (cfg_nil Y) ha hγ]
  exact slen_mem hY ha ((cfg_nil Y).symm hγ) hγ (fun x => by rw [mem_symmDiffL]; simp)

theorem SideSys.core_V [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} {t : Prop} {a : ι} (ha : a ∈ Y.labels)
    (hW : Y.WinsV lam m t a) {γ : List ι} (hA : Y.Adm lam m a γ) {z : List α} {B : ℕ}
    (hz : Y.Side (a :: γ) a z B) : 2 * z.length < n * B + K * B + 2 * (E * B) := by
  obtain ⟨NU, NV, hU, hV, hwin⟩ := hW
  have hle : NV ≤ NU := by
    rcases hwin with h | ⟨h, -⟩
    · omega
    · omega
  have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
  have hc : Y.Cfg (a :: γ) := hγ.cons ha hA.2.2.1
  obtain ⟨u, Bu, hu⟩ := hY.exists_side ha hγ.1
  have hNU : NU ≤ u.length := hU.2 _ ⟨γ, u, Bu, hA, hu, rfl⟩
  obtain ⟨⟨γv, zv, Bv, hAv, hzv, hNV⟩, -⟩ := hV
  have hcv : Y.Cfg (a :: γv) := SideSys.Cfg.cons (Y := Y) ⟨hAv.1, hAv.2.1⟩ ha hAv.2.2.1
  have t1 := hQ.two ha hc.1 hcv.1 hc.2 hcv.2 ⟨fun _ => by simp, fun _ => by simp⟩ hz hzv
  have hu' : Y.Side ((a :: γ).erase a) a u Bu := by simpa using hu
  obtain ⟨-, cp⟩ := hQ.compl ha hc.1 hc.2 (by simp) hz hu'
  omega

theorem SideSys.core_U [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} {t : Prop} {a : ι} (ha : a ∈ Y.labels)
    (hW : Y.WinsU lam m t a) {γ : List ι} (hA : Y.Adm lam m a γ) {z : List α} {B : ℕ}
    (hz : Y.Side γ a z B) : 2 * z.length < n * B + K * B + 2 * (E * B) := by
  obtain ⟨NU, NV, hU, hV, hwin⟩ := hW
  have hle : NU ≤ NV := by
    rcases hwin with h | ⟨h, -⟩
    · omega
    · omega
  have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
  have hc : Y.Cfg (a :: γ) := hγ.cons ha hA.2.2.1
  obtain ⟨v, Bv, hv⟩ := hY.exists_side ha hc.1
  have hNV : NV ≤ v.length := hV.2 _ ⟨γ, v, Bv, hA, hv, rfl⟩
  obtain ⟨⟨γu, zu, Bu, hAu, hzu, hNU⟩, -⟩ := hU
  have t1 := hQ.two ha hγ.1 hAu.1 hγ.2 hAu.2.1
    ⟨fun h => absurd h hA.2.2.1, fun h => absurd h hAu.2.2.1⟩ hz hzu
  have hz' : Y.Side ((a :: γ).erase a) a z B := by simpa using hz
  obtain ⟨-, cp⟩ := hQ.compl ha hc.1 hc.2 (by simp) hv hz'
  have eB : Bv = B := (hY.root ha hc.1 hγ.1 hv hz).1
  rw [eB] at cp
  omega

theorem SideSys.adm_of_winners [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) (t : ι → Prop)
    {a : ι} {γ : List ι} (hγ : Y.Cfg γ) (haγ : a ∉ γ)
    (h1 : ∀ c, (succOf a Y.labels = some c ∨ succOf c Y.labels = some a) → c ∈ γ →
      Y.EssNonIso a c ∧ Y.WinsV lam m (t c) c)
    (h2 : ∀ c, (succOf a Y.labels = some c ∨ succOf c Y.labels = some a) → c ∉ γ →
      Y.EssNonIso a c → Y.WinsU lam m (t c) c) :
    Y.Adm lam m a γ := by
  refine ⟨hγ.1, hγ.2, haγ, ?_, ?_⟩
  · intro q hq
    constructor
    · intro hm
      obtain ⟨he, hw⟩ := h1 q (Or.inl hq) hm
      exact ⟨he, (lemma_5_17 hY hQ hlam hq he (t q)).2 hw⟩
    · intro hn he
      exact (lemma_5_17 hY hQ hlam hq he (t q)).1 (h2 q (Or.inl hq) hn he)
  · intro p hp
    have hp0 : succOf a Y.labels.reverse = some p := hp
    have hp' : succOf p Y.labels = some a := (succOf_reverse hY.nodup).mp hp0
    constructor
    · intro hm
      obtain ⟨he, hw⟩ := h1 p (Or.inr hp') hm
      exact ⟨he, (lemma_5_17_left hY hQ hlam hp' he (t p)).2 hw⟩
    · intro hn he
      exact (lemma_5_17_left hY hQ hlam hp' he (t p)).1 (h2 p (Or.inr hp') hn he)

open Classical in
noncomputable def SideSys.canCfg [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ)
    (tie : ι → Bool) : List ι :=
  Y.labels.filter (fun a => decide (Y.AbsWin lam m tie [] a true))

theorem SideSys.mem_canCfg [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ}
    {tie : ι → Bool} {a : ι} :
    a ∈ Y.canCfg lam m tie ↔ a ∈ Y.labels ∧ Y.AbsWin lam m tie [] a true := by
  unfold SideSys.canCfg
  simp only [List.mem_filter, decide_eq_true_eq]

theorem SideSys.canCfg_cfg [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) (lam m : ℕ → ℕ)
    (tie : ι → Bool) : Y.Cfg (Y.canCfg lam m tie) :=
  ⟨hY.nodup.filter _, fun _ hc => (mem_canCfg.mp hc).1⟩

theorem SideSys.absWin_nil_true [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ}
    {tie : ι → Bool} {a : ι} :
    Y.AbsWin lam m tie [] a true ↔
      (Y.shift []).WinsV lam m (tie a = decide (a ∈ ([] : List ι))) a := by
  have hd : decide (a ∈ ([] : List ι)) = false := by simp
  unfold SideSys.AbsWin
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · rw [hd] at h
      exact absurd h (by simp)
    · exact h
  · intro h
    exact Or.inr ⟨h, by rw [hd]; simp⟩

theorem SideSys.mem_canCfg_iff_winsV [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ}
    {tie : ι → Bool} {a : ι} (ha : a ∈ Y.labels) :
    a ∈ Y.canCfg lam m tie ↔
      (Y.shift []).WinsV lam m (tie a = decide (a ∈ ([] : List ι))) a :=
  ⟨fun h => absWin_nil_true.mp (mem_canCfg.mp h).2,
    fun h => mem_canCfg.mpr ⟨ha, absWin_nil_true.mpr h⟩⟩

theorem SideSys.winsU_of_not_mem_canCfg [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {n E K : ℕ} (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1))
    {tie : ι → Bool} {a : ι} (ha : a ∈ Y.labels) (h : a ∉ Y.canCfg lam m tie) :
    (Y.shift []).WinsU lam m (tie a = decide (a ∈ ([] : List ι))) a := by
  rcases winner_exists (hY.shift (cfg_nil Y)) (hQ.shift hY (cfg_nil Y)) hlam ha
    (tie a = decide (a ∈ ([] : List ι))) with hU | hV
  · exact hU
  · exact absurd ((mem_canCfg_iff_winsV ha).mpr hV) h

theorem SideSys.can_adm_of [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) (tie : ι → Bool)
    {a : ι} {γ : List ι} (hγ : Y.Cfg γ) (haγ : a ∉ γ)
    (hsub : ∀ c, (succOf a Y.labels = some c ∨ succOf c Y.labels = some a) → c ∈ γ →
      c ∈ Y.canCfg lam m tie ∧ (Y.shift []).EssNonIso a c)
    (hsup : ∀ c, (succOf a Y.labels = some c ∨ succOf c Y.labels = some a) →
      (Y.shift []).EssNonIso a c → c ∈ Y.canCfg lam m tie → c ∈ γ) :
    (Y.shift []).Adm lam m a γ := by
  refine adm_of_winners (hY.shift (cfg_nil Y)) (hQ.shift hY (cfg_nil Y)) hlam
    (fun c => tie c = decide (c ∈ ([] : List ι))) hγ haγ ?_ ?_
  · intro c hadj hm
    have hadj' : succOf a Y.labels = some c ∨ succOf c Y.labels = some a := hadj
    obtain ⟨hK, he⟩ := hsub c hadj' hm
    exact ⟨he, (mem_canCfg_iff_winsV (adj_mem hadj')).mp hK⟩
  · intro c hadj hn he
    have hadj' : succOf a Y.labels = some c ∨ succOf c Y.labels = some a := hadj
    exact winsU_of_not_mem_canCfg hY hQ hlam (adj_mem hadj') (fun hK => hn (hsup c hadj' he hK))

def SideSys.IsoNb [DecidableEq ι] (Y : SideSys ι α) (a c : ι) : Prop :=
  (succOf a Y.labels = some c ∨ succOf c Y.labels = some a) ∧ ¬ (Y.shift []).EssNonIso a c

open Classical in
noncomputable def SideSys.dropIso [DecidableEq ι] (Y : SideSys ι α) (a : ι) (σ : List ι) :
    List ι :=
  σ.filter (fun c => decide (¬ Y.IsoNb a c))

theorem SideSys.mem_dropIso [DecidableEq ι] {Y : SideSys ι α} {a c : ι} {σ : List ι} :
    c ∈ Y.dropIso a σ ↔ c ∈ σ ∧ ¬ Y.IsoNb a c := by
  unfold SideSys.dropIso
  simp only [List.mem_filter, decide_eq_true_eq]

theorem SideSys.Cfg.dropIso [DecidableEq ι] {Y : SideSys ι α} {σ : List ι} (h : Y.Cfg σ)
    (a : ι) : Y.Cfg (Y.dropIso a σ) :=
  ⟨h.1.filter _, fun c hc => h.2 c (mem_dropIso.mp hc).1⟩

theorem SideSys.can_adm_drop [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) (tie : ι → Bool)
    (a : ι) :
    (Y.shift []).Adm lam m a (Y.dropIso a ((Y.canCfg lam m tie).erase a)) := by
  have hKc := canCfg_cfg hY lam m tie
  refine can_adm_of hY hQ hlam tie ((hKc.erase a).dropIso a)
    (fun hm => not_mem_erase_self hKc.1 a (mem_dropIso.mp hm).1) ?_ ?_
  · intro c hadj hm
    obtain ⟨h1, h2⟩ := mem_dropIso.mp hm
    refine ⟨List.mem_of_mem_erase h1, ?_⟩
    by_contra he
    exact h2 ⟨hadj, he⟩
  · intro c hadj he hc
    refine mem_dropIso.mpr ⟨(List.mem_erase_of_ne (ne_of_adj hY hadj).symm).mpr hc, ?_⟩
    rintro ⟨-, hne⟩
    exact hne he

theorem SideSys.slen_eq_of_neutral [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {γ : List ι} (hγ : Y.Cfg γ) :
    ∀ L : List ι, (∀ c ∈ L, c ≠ a ∧ c ∈ Y.labels ∧
      ∀ ρ, Y.Cfg ρ → Y.slen a (toggle c ρ) = Y.slen a ρ) →
    ∀ σ, Y.Cfg σ → (a ∈ σ ↔ a ∈ γ) →
      (∀ c, (succOf a Y.labels = some c ∨ succOf c Y.labels = some a) →
        (c ∈ σ ↔ c ∈ γ) ∨ c ∈ L) →
      Y.slen a σ = Y.slen a γ := by
  intro L
  induction L with
  | nil =>
    intro _ σ hσ h0 hn
    apply slen_congr hY ha hσ hγ h0
    · intro p hp
      rcases hn p (Or.inr hp) with h | h
      · exact h
      · simp at h
    · intro q hq
      rcases hn q (Or.inl hq) with h | h
      · exact h
      · simp at h
  | cons c L ih =>
    intro hL σ hσ h0 hn
    obtain ⟨hca, hcl, hneu⟩ := hL c (by simp)
    have hL' : ∀ d ∈ L, d ≠ a ∧ d ∈ Y.labels ∧
        ∀ ρ, Y.Cfg ρ → Y.slen a (toggle d ρ) = Y.slen a ρ :=
      fun d hd => hL d (List.mem_cons_of_mem _ hd)
    by_cases hc : c ∈ σ ↔ c ∈ γ
    · apply ih hL' σ hσ h0
      intro d hd
      rcases hn d hd with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with e | h'
        · rw [e]
          exact Or.inl hc
        · exact Or.inr h'
    · rw [← hneu σ hσ]
      apply ih hL' (toggle c σ) (hσ.tog hcl) ((mem_toggle_of_ne (Ne.symm hca)).trans h0)
      intro d hd
      by_cases hdc : d = c
      · left
        rw [hdc, mem_toggle_self hσ.1]
        tauto
      · rcases hn d hd with h | h
        · exact Or.inl ((mem_toggle_of_ne hdc).trans h)
        · rcases List.mem_cons.mp h with e | h'
          · exact absurd e hdc
          · exact Or.inr h'

open Classical in
theorem SideSys.slen_eq_of_iso [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {σ γ : List ι} (hσ : Y.Cfg σ)
    (hγ : Y.Cfg γ) (h0 : a ∈ σ ↔ a ∈ γ)
    (hn : ∀ c, (succOf a Y.labels = some c ∨ succOf c Y.labels = some a) →
      ¬ Y.IsoNb a c → (c ∈ σ ↔ c ∈ γ)) :
    Y.slen a σ = Y.slen a γ := by
  refine slen_eq_of_neutral hY ha hγ (Y.labels.filter (fun c => decide (Y.IsoNb a c)))
    ?_ σ hσ h0 ?_
  · intro c hc
    simp only [List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨hcl, hadj, hne⟩ := hc
    refine ⟨(ne_of_adj hY hadj).symm, hcl, fun ρ hρ => ?_⟩
    obtain ⟨z, B, hz⟩ := hY.exists_side ha hρ.1
    obtain ⟨z', B', hz'⟩ := hY.exists_side ha (toggle_nodup hρ.1)
    rw [slen_eq hY ha (hρ.tog hcl) hz', slen_eq hY ha hρ hz]
    exact (isoInert hY (cfg_nil Y) c a hadj hne ρ z z' B B' hρ hz hz').symm
  · intro c hadj
    by_cases h : Y.IsoNb a c
    · right
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨adj_mem hadj, h⟩
    · exact Or.inl (hn c hadj h)

theorem SideSys.bound_of_adm [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) (tie : ι → Bool)
    {a : ι} (ha : a ∈ Y.labels) {γ : List ι} (hA : (Y.shift []).Adm lam m a γ)
    (e1 : Y.slen a γ = Y.slen a ((Y.canCfg lam m tie).erase a))
    (e2 : Y.slen a (a :: γ) = Y.slen a (a :: (Y.canCfg lam m tie).erase a))
    {z : List α} {B : ℕ} (hz : Y.Side (Y.canCfg lam m tie) a z B) :
    2 * z.length < n * B + K * B + 2 * (E * B) := by
  have h0 := cfg_nil Y
  have hY' := hY.shift h0
  have hQ' := hQ.shift hY h0
  have hK := canCfg_cfg hY lam m tie
  have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
  have haγ : a ∉ γ := hA.2.2.1
  have hc : Y.Cfg (a :: γ) := hγ.cons ha haγ
  have hzl : Y.slen a (Y.canCfg lam m tie) = z.length := slen_eq hY ha hK hz
  have hzB : Y.rootOf a = B := root_eq hY ha hK hz
  have hrt : (Y.shift []).rootOf a = Y.rootOf a := shift_root hY h0 ha
  by_cases haK : a ∈ Y.canCfg lam m tie
  · have hW := (mem_canCfg_iff_winsV ha).mp haK
    obtain ⟨z', B', hz'⟩ := hY'.exists_side ha hc.1
    have k := core_V hY' hQ' ha hW hA hz'
    have l1 : (Y.shift []).slen a (a :: γ) = z'.length := slen_eq hY' ha hc hz'
    have r1 : (Y.shift []).rootOf a = B' := root_eq hY' ha hc hz'
    rw [shift_nil_slen hY ha hc, e2] at l1
    have hm : Y.slen a (a :: (Y.canCfg lam m tie).erase a) = Y.slen a (Y.canCfg lam m tie) := by
      apply slen_mem hY ha ((hK.erase a).cons ha (not_mem_erase_self hK.1 a)) hK
      intro x
      rw [List.mem_cons, hK.1.mem_erase_iff]
      constructor
      · rintro (e | ⟨-, h⟩)
        · rw [e]
          exact haK
        · exact h
      · intro h
        by_cases e : x = a
        · exact Or.inl e
        · exact Or.inr ⟨e, h⟩
    have ez : z'.length = z.length := by rw [← l1, hm, hzl]
    have eB : B' = B := by rw [← r1, hrt, hzB]
    rw [ez, eB] at k
    exact k
  · have hW := winsU_of_not_mem_canCfg hY hQ hlam ha haK
    obtain ⟨z', B', hz'⟩ := hY'.exists_side ha hγ.1
    have k := core_U hY' hQ' ha hW hA hz'
    have l1 : (Y.shift []).slen a γ = z'.length := slen_eq hY' ha hγ hz'
    have r1 : (Y.shift []).rootOf a = B' := root_eq hY' ha hγ hz'
    rw [shift_nil_slen hY ha hγ, e1, List.erase_of_not_mem haK] at l1
    have ez : z'.length = z.length := by rw [← l1, hzl]
    have eB : B' = B := by rw [← r1, hrt, hzB]
    rw [ez, eB] at k
    exact k

theorem SideSys.lemma_5_19 [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {n E K : ℕ}
    (hQ : Y.Quant n E K) {lam m : ℕ → ℕ} (hlam : n + K + 4 * E ≤ lam (m 1)) (tie : ι → Bool)
    {a : ι} (ha : a ∈ Y.labels) {z : List α} {B : ℕ}
    (hz : Y.Side (Y.canCfg lam m tie) a z B) :
    2 * z.length < n * B + K * B + 2 * (E * B) := by
  have hK := canCfg_cfg hY lam m tie
  have hKe := hK.erase a
  have haKe : a ∉ (Y.canCfg lam m tie).erase a := not_mem_erase_self hK.1 a
  have hD := hKe.dropIso a
  have haD : a ∉ Y.dropIso a ((Y.canCfg lam m tie).erase a) :=
    fun hm => haKe (mem_dropIso.mp hm).1
  refine bound_of_adm hY hQ hlam tie ha (can_adm_drop hY hQ hlam tie a) ?_ ?_ hz
  · refine slen_eq_of_iso hY ha hD hKe ⟨fun h => absurd h haD, fun h => absurd h haKe⟩ ?_
    intro c _ hn
    rw [mem_dropIso]
    tauto
  · refine slen_eq_of_iso hY ha (hD.cons ha haD) (hKe.cons ha haKe) (by simp) ?_
    intro c hadj hn
    have hca : c ≠ a := (ne_of_adj hY hadj).symm
    rw [mem_cons_iff_of_ne hca, mem_cons_iff_of_ne hca, mem_dropIso]
    tauto

noncomputable def TState.canWord [DecidableEq ι] (C : RankCtx α) (s : TState ι α)
    (lam m : ℕ → ℕ) (tie : ι → Bool) : List α :=
  (s.run C ((s.sys C).canCfg lam m tie)).word

theorem TState.lemma_5_19 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup) (hBd : s.Bounded C)
    {lam m : ℕ → ℕ} (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) (tie : ι → Bool) {a : ι}
    (ha : a ∈ s.labels)
    {z : List α} {B : ℕ} (hz : s.Side C ((s.sys C).canCfg lam m tie) a z B) :
    2 * z.length < C.n * B + 2 * C.S * B + 2 * ((C.S + C.τ + 1) * B) :=
  SideSys.lemma_5_19 (TState.sys_ax hC hS1 hSle hτS hs hnd hBd) (TState.sys_quant hC hS1 hSle hτS hs hnd hBd)
    hlam tie ha hz

end BurnsideOdd
