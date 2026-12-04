import BurnsideOdd.TieBreak4

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace BurnsideOdd

section Cons5

variable {ι α : Type*} [DecidableEq ι]

def tb5Cons : Bool → ι → List ι → List ι
  | true, a, γ => a :: γ
  | false, _, γ => γ

theorem tb5Cons_ne {t : Bool} {a x : ι} {γ : List ι} (h : x ≠ a) :
    x ∈ tb5Cons t a γ ↔ x ∈ γ := by
  cases t
  · exact Iff.rfl
  · exact mem_cons_iff_of_ne h

theorem tb5Cons_self {t : Bool} {a : ι} {γ : List ι} (h : a ∉ γ) :
    a ∈ tb5Cons t a γ ↔ t = true := by
  cases t
  · simp [tb5Cons, h]
  · simp [tb5Cons]

theorem tb5Cons_nodup {t : Bool} {a : ι} {γ : List ι} (hγ : γ.Nodup) (h : a ∉ γ) :
    (tb5Cons t a γ).Nodup := by
  cases t
  · exact hγ
  · exact List.nodup_cons.mpr ⟨h, hγ⟩

theorem tb5Cons_cfg {Y : SideSys ι α} {t : Bool} {a : ι} {γ : List ι} (hγ : Y.Cfg γ)
    (ha : a ∈ Y.labels) (h : a ∉ γ) : Y.Cfg (tb5Cons t a γ) := by
  cases t
  · exact hγ
  · exact hγ.cons ha h

theorem tb5Cons_map {κ : Type*} (e : ι ≃ κ) (t : Bool) (a : ι) (γ : List ι) :
    (tb5Cons t a γ).map e = tb5Cons t (e a) (γ.map e) := by
  cases t <;> rfl

theorem tb5_mem_toggle_cons {t : Bool} {a f x : ι} {γ : List ι} (hγ : γ.Nodup) (haγ : a ∉ γ)
    (hfa : f ≠ a) : x ∈ toggle f (tb5Cons t a (toggle f γ)) ↔ x ∈ tb5Cons t a γ := by
  have haγ' : a ∉ toggle f γ := fun h => haγ ((mem_toggle_of_ne (Ne.symm hfa)).mp h)
  rw [mem_toggle_iff (tb5Cons_nodup (toggle_nodup hγ) haγ')]
  by_cases hxa : x = a
  · rw [hxa, tb5Cons_self haγ', tb5Cons_self haγ]
    have : ¬ a = f := fun e => hfa e.symm
    tauto
  · rw [tb5Cons_ne hxa, tb5Cons_ne hxa, mem_toggle_iff hγ]
    tauto

theorem tb5_mem_toggle_self {t : Bool} {a x : ι} {γ : List ι} (hγ : γ.Nodup) (haγ : a ∉ γ) :
    x ∈ toggle a (tb5Cons t a γ) ↔ x ∈ tb5Cons (!t) a γ := by
  rw [mem_toggle_iff (tb5Cons_nodup hγ haγ)]
  by_cases hxa : x = a
  · rw [hxa, tb5Cons_self haγ, tb5Cons_self haγ]
    cases t <;> simp
  · rw [tb5Cons_ne hxa, tb5Cons_ne hxa]
    tauto

end Cons5

section OvDefs

variable {ι α : Type*} [DecidableEq ι]

def SideSys.OvTot (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (t : Bool) (N : ℕ) : Prop :=
  ∃ γ z B, Y.Adm lam m a γ ∧ Y.Side (tb5Cons t a γ) a z B ∧ z.length = N

def SideSys.OvLen (Y : SideSys ι α) (lam m : ℕ → ℕ) (a : ι) (t : Bool) (N : ℕ) : Prop :=
  ∃ γ γ' z B, Y.Adm lam m a γ ∧ Y.ResetL a γ γ' ∧ Y.Side (tb5Cons t a γ') a z B ∧
    z.length = N

theorem SideSys.resetL_filter {Y : SideSys ι α} {a : ι} {γ : List ι} (hγ : Y.Cfg γ) :
    Y.ResetL a γ (γ.filter (fun c => decide (succOf c Y.labels ≠ some a))) := by
  refine ⟨hγ.1.filter _, fun c hc => hγ.2 c (List.mem_filter.mp hc).1, fun c hc hm => ?_,
    fun c hc => ?_⟩
  · simp only [List.mem_filter, decide_eq_true_eq] at hm
    exact hm.2 hc
  · simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩

theorem SideSys.ResetL.not_mem {Y : SideSys ι α} (hnd : Y.labels.Nodup) {a : ι}
    {γ γ' : List ι} (r : Y.ResetL a γ γ') (ha : a ∉ γ) : a ∉ γ' :=
  fun hm => ha ((r.2.2.2 a (fun e => succOf_ne _ hnd e rfl)).mp hm)

theorem SideSys.Ax.ovLen_least {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {a : ι}
    (ha : a ∈ Y.labels) (t : Bool) {N : ℕ} (hmin : LeastOf (Y.OvTot lam m a t) N)
    {γ γ' : List ι} {z z' : List α} {B B' : ℕ} (hγ : Y.Adm lam m a γ)
    (s : Y.Side (tb5Cons t a γ) a z B) (e : z.length = N) (r : Y.ResetL a γ γ')
    (s' : Y.Side (tb5Cons t a γ') a z' B') : LeastOf (Y.OvLen lam m a t) z'.length := by
  have hnd := hY.nodup
  have hna : succOf a Y.labels ≠ some a := fun h => succOf_ne _ hnd h rfl
  refine ⟨⟨γ, γ', z', B', hγ, r, s', rfl⟩, ?_⟩
  rintro k ⟨δ, δ', w, C, hδ, rδ, sδ, hk⟩
  have hμ := SideSys.adm_mixR hnd hδ hγ
  have hν := SideSys.adm_mixR hnd hγ hδ
  set μ := mixR Y.labels a δ γ with hμdef
  set ν := mixR Y.labels a γ δ with hνdef
  have aγ := hγ.2.2.1
  have aδ := hδ.2.2.1
  have aμ := hμ.2.2.1
  have aν := hν.2.2.1
  have aγ' : a ∉ γ' := r.not_mem hnd aγ
  have aδ' : a ∉ δ' := rδ.not_mem hnd aδ
  have cγ : Y.Cfg (tb5Cons t a γ) := tb5Cons_cfg ⟨hγ.1, hγ.2.1⟩ ha aγ
  have cδ : Y.Cfg (tb5Cons t a δ) := tb5Cons_cfg ⟨hδ.1, hδ.2.1⟩ ha aδ
  have cμ : Y.Cfg (tb5Cons t a μ) := tb5Cons_cfg ⟨hμ.1, hμ.2.1⟩ ha aμ
  have cν : Y.Cfg (tb5Cons t a ν) := tb5Cons_cfg ⟨hν.1, hν.2.1⟩ ha aν
  have cγ' : Y.Cfg (tb5Cons t a γ') := tb5Cons_cfg ⟨r.1, r.2.1⟩ ha aγ'
  have cδ' : Y.Cfg (tb5Cons t a δ') := tb5Cons_cfg ⟨rδ.1, rδ.2.1⟩ ha aδ'
  obtain ⟨zμ, Bμ, sμ⟩ := hY.exists_side ha cμ.1
  obtain ⟨zν, Bν, sν⟩ := hY.exists_side ha cν.1
  obtain ⟨zδ, Bδ, sδ0⟩ := hY.exists_side ha cδ.1
  have m2 := hmin.2 _ ⟨ν, zν, Bν, hν, sν, rfl⟩
  have neL : ∀ x, succOf x Y.labels = some a → x ≠ a := fun x hx e => by
    subst e; exact hna hx
  have neR : ∀ x, succOf a Y.labels = some x → x ≠ a := fun x hx e => by
    subst e; exact hna hx
  have μL : ∀ x, succOf x Y.labels = some a → (x ∈ μ ↔ x ∈ δ) := by
    intro x hx
    have hne : succOf a Y.labels ≠ some x := succOf_asymm _ hnd hx
    rw [hμdef, mem_mixR]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact absurd h.2 hne
    · intro h
      exact Or.inl ⟨h, hne⟩
  have μR : ∀ x, succOf a Y.labels = some x → (x ∈ μ ↔ x ∈ γ) := by
    intro x hx
    rw [hμdef, mem_mixR]
    constructor
    · rintro (h | h)
      · exact absurd hx h.2
      · exact h.1
    · intro h
      exact Or.inr ⟨h, hx⟩
  have νL : ∀ x, succOf x Y.labels = some a → (x ∈ ν ↔ x ∈ γ) := by
    intro x hx
    have hne : succOf a Y.labels ≠ some x := succOf_asymm _ hnd hx
    rw [hνdef, mem_mixR]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact absurd h.2 hne
    · intro h
      exact Or.inl ⟨h, hne⟩
  have νR : ∀ x, succOf a Y.labels = some x → (x ∈ ν ↔ x ∈ δ) := by
    intro x hx
    rw [hνdef, mem_mixR]
    constructor
    · rintro (h | h)
      · exact absurd hx h.2
      · exact h.1
    · intro h
      exact Or.inr ⟨h, hx⟩
  have add1 := hY.add_gen ha cδ.1 cν.1 cμ.1 cγ.1 cδ.2 cν.2 cμ.2 cγ.2
    ((tb5Cons_self aδ).trans (tb5Cons_self aν).symm)
    ((tb5Cons_self aδ).trans (tb5Cons_self aμ).symm)
    ((tb5Cons_self aδ).trans (tb5Cons_self aγ).symm)
    (fun x hx => by
      simp only [tb5Cons_ne (neL x hx)]
      exact ⟨(μL x hx).symm, νL x hx⟩)
    (fun x hx => by
      simp only [tb5Cons_ne (neR x hx)]
      exact ⟨(νR x hx).symm, μR x hx⟩)
    sδ0 sν sμ s
  have add2 := hY.add_gen ha cμ.1 cγ'.1 cδ.1 cδ'.1 cμ.2 cγ'.2 cδ.2 cδ'.2
    ((tb5Cons_self aμ).trans (tb5Cons_self aγ').symm)
    ((tb5Cons_self aμ).trans (tb5Cons_self aδ).symm)
    ((tb5Cons_self aμ).trans (tb5Cons_self aδ').symm)
    (fun x hx => by
      simp only [tb5Cons_ne (neL x hx)]
      exact ⟨μL x hx, iff_of_false (r.2.2.1 x hx) (rδ.2.2.1 x hx)⟩)
    (fun x hx => by
      simp only [tb5Cons_ne (neR x hx)]
      have hne : succOf x Y.labels ≠ some a := succOf_asymm _ hnd hx
      exact ⟨(μR x hx).trans (r.2.2.2 x hne).symm, (rδ.2.2.2 x hne).symm⟩)
    sμ s' sδ0 sδ
  omega

theorem SideSys.Ax.markL_least {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {a : ι}
    (ha : a ∈ Y.labels) {NU NV LU LV : ℕ} (h : Y.MarkL lam m a NU NV LU LV) :
    LeastOf (Y.OvLen lam m a false) LU ∧ LeastOf (Y.OvLen lam m a true) LV := by
  obtain ⟨γU, γU', γV, γV', zU, zU', zV, zV', b₁, b₂, b₃, b₄, hA, hs1, hl1, hmU, hr1, hs2, hl2,
    hA', hs3, hl3, hmV, hr2, hs4, hl4⟩ := h
  refine ⟨?_, ?_⟩
  · have k := hY.ovLen_least ha false (N := NU) hmU (γ := γU) (z := zU) (B := b₁) hA hs1 hl1 hr1
      (z' := zU') (B' := b₂) hs2
    rwa [hl2] at k
  · have k := hY.ovLen_least ha true (N := NV) hmV (γ := γV) (z := zV) (B := b₃) hA' hs3 hl3 hr2
      (z' := zV') (B' := b₄) hs4
    rwa [hl4] at k

end OvDefs

section Carry

variable {ι α : Type*} [DecidableEq ι]

namespace SideSys

theorem NdAgree.ovLen {Y Y' : SideSys ι α} (h : Y.NdAgree Y') (hnd : Y.labels.Nodup)
    {lam m : ℕ → ℕ} {a : ι} {t : Bool} {N : ℕ} (H : Y.OvLen lam m a t N) :
    Y'.OvLen lam m a t N := by
  obtain ⟨γ, γ', z, B, hA, r, s, hN⟩ := H
  have aγ' : a ∉ γ' := r.not_mem hnd hA.2.2.1
  exact ⟨γ, γ', z, B, h.adm hnd hA, h.resetL r, (h.side _ (tb5Cons_nodup r.1 aγ') _ _ _).mp s,
    hN⟩

theorem NdAgree.ovLen_eq {Y Y' : SideSys ι α} (h : Y.NdAgree Y') (hnd : Y.labels.Nodup)
    (lam m : ℕ → ℕ) (a : ι) (t : Bool) : Y'.OvLen lam m a t = Y.OvLen lam m a t := by
  have hnd' : Y'.labels.Nodup := by rw [h.labels]; exact hnd
  funext N
  exact propext ⟨h.symm.ovLen hnd', h.ovLen hnd⟩

theorem ovLen_transfer {Y : SideSys ι α} (hY : Y.Ax) {β : List ι} (hβ : Y.Cfg β) {f a : ι}
    (hf : f ∈ Y.labels) (ha : a ∈ Y.labels) (hfa : f ≠ a) (hfl : succOf f Y.labels ≠ some a)
    (hE : Y.EssStable β f a)
    (hiso : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      ¬ (Y.shift β).EssNonIso a f → ∀ γ, Y.Cfg γ → Y.slen a (toggle f γ) = Y.slen a γ)
    {lam m : ℕ → ℕ} (t : Bool) (N : ℕ) (H : (Y.shift β).OvLen lam m a t N) :
    (Y.shift (toggle f β)).OvLen lam m a t N := by
  obtain ⟨γ, γr, z, B, hA, r, s, hN⟩ := H
  have hnd := hY.nodup
  have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
  have haγ : a ∉ γ := hA.2.2.1
  have hγr : Y.Cfg γr := ⟨r.1, r.2.1⟩
  have haγr : a ∉ γr := r.not_mem hnd haγ
  have A₁ := hY.shift hβ
  have A₂ := hY.shift (hβ.tog hf)
  have cr : Y.Cfg (tb5Cons t a γr) := tb5Cons_cfg hγr ha haγr
  have hz : (Y.shift β).slen a (tb5Cons t a γr) = N := by rw [slen_eq A₁ ha cr s, hN]
  by_cases hC : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) ∧
      (Y.shift β).EssNonIso a f
  · have haγ' : a ∉ toggle f γ := fun h => haγ ((mem_toggle_of_ne (Ne.symm hfa)).mp h)
    have haγr' : a ∉ toggle f γr := fun h => haγr ((mem_toggle_of_ne (Ne.symm hfa)).mp h)
    have hA' := adm_shift_toggle hY hβ hf hE hA (hγ.tog hf) haγ'
      (fun x _ hxf => mem_toggle_of_ne hxf) (fun _ _ => mem_toggle_self hγ.1)
      (fun _ hne => absurd hC.2 hne)
    have r' : (Y.shift (toggle f β)).ResetL a (toggle f γ) (toggle f γr) := by
      refine ⟨toggle_nodup r.1, (hγr.tog hf).2, fun x hx hm => ?_, fun x hx => ?_⟩
      · have hxf : x ≠ f := fun e => hfl (by rw [← e]; exact hx)
        exact r.2.2.1 x hx ((mem_toggle_of_ne hxf).mp hm)
      · rw [mem_toggle_iff r.1, mem_toggle_iff hγ.1, r.2.2.2 x hx]
    have cr' : Y.Cfg (tb5Cons t a (toggle f γr)) := tb5Cons_cfg (hγr.tog hf) ha haγr'
    obtain ⟨z', B', s'⟩ := A₂.exists_side ha cr'.1
    refine ⟨toggle f γ, toggle f γr, z', B', hA', r', s', ?_⟩
    rw [← slen_eq A₂ ha cr' s', shift_toggle_slen hY hβ hf ha cr', ← hz]
    exact slen_mem A₁ ha (cr'.tog hf) cr (fun x => tb5_mem_toggle_cons r.1 haγr hfa)
  · have hD : ∀ ρ, Y.Cfg ρ → (Y.shift β).slen a (toggle f ρ) = (Y.shift β).slen a ρ := by
      intro ρ hρ
      rw [shift_slen hY hβ ha (hρ.tog hf), shift_slen hY hβ ha hρ]
      have e : Y.slen a (symmDiffL β (toggle f ρ)) = Y.slen a (toggle f (symmDiffL β ρ)) := by
        apply slen_mem hY ha (hβ.symm (hρ.tog hf)) ((hβ.symm hρ).tog hf)
        intro x
        rw [mem_symmDiffL, mem_toggle_iff hρ.1, mem_toggle_iff (symmDiffL_nodup hβ.1 hρ.1),
          mem_symmDiffL]
        tauto
      rw [e]
      by_cases hadj : succOf a Y.labels = some f ∨ succOf f Y.labels = some a
      · exact hiso hadj (fun he => hC ⟨hadj, he⟩) _ (hβ.symm hρ)
      · exact slen_toggle_far hY ha hf (hβ.symm hρ) hfa (fun h => hadj (Or.inr h))
          (fun h => hadj (Or.inl h))
    have hA' := adm_shift_toggle hY hβ hf hE hA hγ haγ (fun _ _ _ => Iff.rfl)
      (fun hadj he => absurd ⟨hadj, he⟩ hC) (fun _ _ => Iff.rfl)
    have r' : (Y.shift (toggle f β)).ResetL a γ γr := r
    obtain ⟨z', B', s'⟩ := A₂.exists_side ha cr.1
    refine ⟨γ, γr, z', B', hA', r', s', ?_⟩
    rw [← slen_eq A₂ ha cr s', shift_toggle_slen hY hβ hf ha cr, hD _ cr, hz]

theorem ovLen_shift_toggle {Y : SideSys ι α} (hY : Y.Ax) {β : List ι} (hβ : Y.Cfg β) {f a : ι}
    (hf : f ∈ Y.labels) (ha : a ∈ Y.labels) (hfa : f ≠ a) (hfl : succOf f Y.labels ≠ some a)
    (hE : Y.EssStable β f a)
    (hiso : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      ¬ (Y.shift β).EssNonIso a f → ∀ γ, Y.Cfg γ → Y.slen a (toggle f γ) = Y.slen a γ)
    {lam m : ℕ → ℕ} (t : Bool) :
    (Y.shift (toggle f β)).OvLen lam m a t = (Y.shift β).OvLen lam m a t := by
  have hE' : Y.EssStable (toggle f β) f a := by
    intro x hx
    rw [shift_toggle_toggle Y hβ.1 f]
    exact (hE x hx).symm
  have hiso' : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      ¬ (Y.shift (toggle f β)).EssNonIso a f → ∀ γ, Y.Cfg γ →
        Y.slen a (toggle f γ) = Y.slen a γ :=
    fun hadj hne => hiso hadj (fun he => hne ((hE f hadj).mp he))
  have u1 := ovLen_transfer hY hβ hf ha hfa hfl hE hiso (lam := lam) (m := m) t
  have u2 := ovLen_transfer hY (hβ.tog hf) hf ha hfa hfl hE' hiso' (lam := lam) (m := m) t
  rw [shift_toggle_toggle Y hβ.1 f] at u2
  exact funext fun N => propext ⟨u2 N, u1 N⟩

theorem ovLen_shift_toggle_self {Y : SideSys ι α} (hY : Y.Ax) {β : List ι} (hβ : Y.Cfg β)
    {a : ι} (ha : a ∈ Y.labels) (hE : Y.EssStable β a a) {lam m : ℕ → ℕ} (t : Bool) :
    (Y.shift (toggle a β)).OvLen lam m a t = (Y.shift β).OvLen lam m a (!t) := by
  have hnd := hY.nodup
  have A₁ := hY.shift hβ
  have A₂ := hY.shift (hβ.tog ha)
  have noadj : ¬ (succOf a Y.labels = some a ∨ succOf a Y.labels = some a) := by
    rintro (h | h) <;> exact succOf_ne _ hnd h rfl
  have hE' : Y.EssStable (toggle a β) a a := by
    intro x hx
    rw [shift_toggle_toggle Y hβ.1 a]
    exact (hE x hx).symm
  have adm1 : ∀ γ, (Y.shift β).Adm lam m a γ → (Y.shift (toggle a β)).Adm lam m a γ :=
    fun γ hA => adm_shift_toggle hY hβ ha hE hA ⟨hA.1, hA.2.1⟩ hA.2.2.1
      (fun _ _ _ => Iff.rfl) (fun hadj _ => absurd hadj noadj) (fun _ _ => Iff.rfl)
  have adm2 : ∀ γ, (Y.shift (toggle a β)).Adm lam m a γ → (Y.shift β).Adm lam m a γ := by
    intro γ hA
    have := adm_shift_toggle hY (hβ.tog ha) ha hE' hA ⟨hA.1, hA.2.1⟩ hA.2.2.1
      (fun _ _ _ => Iff.rfl) (fun hadj _ => absurd hadj noadj) (fun _ _ => Iff.rfl)
    rwa [shift_toggle_toggle Y hβ.1 a] at this
  have L : ∀ γ, Y.Cfg γ → a ∉ γ →
      (Y.shift (toggle a β)).slen a (tb5Cons t a γ) = (Y.shift β).slen a (tb5Cons (!t) a γ) := by
    intro γ hγ haγ
    rw [shift_toggle_slen hY hβ ha ha (tb5Cons_cfg hγ ha haγ)]
    exact slen_mem A₁ ha ((tb5Cons_cfg hγ ha haγ).tog ha) (tb5Cons_cfg hγ ha haγ)
      (fun x => tb5_mem_toggle_self hγ.1 haγ)
  funext N
  apply propext
  constructor
  · rintro ⟨γ, γr, z, B, hA, r, s, hN⟩
    have hγr : Y.Cfg γr := ⟨r.1, r.2.1⟩
    have haγr : a ∉ γr := r.not_mem hnd hA.2.2.1
    have c1 := tb5Cons_cfg (t := t) hγr ha haγr
    have c2 := tb5Cons_cfg (t := !t) hγr ha haγr
    obtain ⟨z', B', s'⟩ := A₁.exists_side ha c2.1
    have r' : (Y.shift β).ResetL a γ γr := r
    refine ⟨γ, γr, z', B', adm2 γ hA, r', s', ?_⟩
    rw [← slen_eq A₁ ha c2 s', ← L γr hγr haγr, slen_eq A₂ ha c1 s, hN]
  · rintro ⟨γ, γr, z, B, hA, r, s, hN⟩
    have hγr : Y.Cfg γr := ⟨r.1, r.2.1⟩
    have haγr : a ∉ γr := r.not_mem hnd hA.2.2.1
    have c1 := tb5Cons_cfg (t := t) hγr ha haγr
    have c2 := tb5Cons_cfg (t := !t) hγr ha haγr
    obtain ⟨z', B', s'⟩ := A₂.exists_side ha c1.1
    have r' : (Y.shift (toggle a β)).ResetL a γ γr := r
    refine ⟨γ, γr, z', B', adm1 γ hA, r', s', ?_⟩
    rw [← slen_eq A₂ ha c1 s', L γr hγr haγr, slen_eq A₁ ha c2 s, hN]

theorem ovLen_eq_ovTot {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ} {a : ι}
    (ha : a ∈ Y.labels) (t : Bool)
    (h : ∀ γ γr, Y.Adm lam m a γ → Y.ResetL a γ γr →
      Y.slen a (tb5Cons t a γr) = Y.slen a (tb5Cons t a γ)) :
    Y.OvLen lam m a t = Y.OvTot lam m a t := by
  have hnd := hY.nodup
  funext N
  apply propext
  constructor
  · rintro ⟨γ, γr, z, B, hA, r, s, hN⟩
    have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
    have c1 := tb5Cons_cfg (t := t) hγ ha hA.2.2.1
    have c2 := tb5Cons_cfg (t := t) ⟨r.1, r.2.1⟩ ha (r.not_mem hnd hA.2.2.1)
    obtain ⟨z', B', s'⟩ := hY.exists_side ha c1.1
    refine ⟨γ, z', B', hA, s', ?_⟩
    rw [← slen_eq hY ha c1 s', ← h γ γr hA r, slen_eq hY ha c2 s, hN]
  · rintro ⟨γ, z, B, hA, s, hN⟩
    have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
    have r := resetL_filter (Y := Y) (a := a) hγ
    have c1 := tb5Cons_cfg (t := t) hγ ha hA.2.2.1
    have c2 := tb5Cons_cfg (t := t) ⟨r.1, r.2.1⟩ ha (r.not_mem hnd hA.2.2.1)
    obtain ⟨z', B', s'⟩ := hY.exists_side ha c2.1
    refine ⟨γ, _, z', B', hA, r, s', ?_⟩
    rw [← slen_eq hY ha c2 s', h γ _ hA r, slen_eq hY ha c1 s, hN]

theorem ovLen_without_left {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ}
    {c a : ι} (hS : Y.Short lam m c) (hcl : succOf c Y.labels = some a) (t : Bool) :
    Y.OvLen lam m a t = (Y.without c).OvLen lam m a t := by
  have hnd := hY.nodup
  have hac : a ≠ c := (succOf_ne _ hnd hcl).symm
  have haL : a ∈ Y.labels := succOf_mem _ hcl
  have ha : a ∈ (Y.without c).labels := hnd.mem_erase_iff.mpr ⟨hac, haL⟩
  have hY' := hY.without c
  have hcl' : succOf a Y.rev.labels = some c := (succOf_reverse hnd).mpr hcl
  have hna : succOf a Y.labels ≠ some a := fun e => succOf_ne _ hnd e rfl
  have e1 : Y.OvLen lam m a t = Y.OvTot lam m a t := by
    apply ovLen_eq_ovTot hY haL t
    intro γ γr hA r
    have hcγ : c ∉ γ := (admSide_short hY.rev hD.rev hS.rev hcl' γ).1.mp hA.2.2.2.2
    have haγ := hA.2.2.1
    have haγr : a ∉ γr := r.not_mem hnd haγ
    apply slen_mem hY haL (tb5Cons_cfg ⟨r.1, r.2.1⟩ haL haγr) (tb5Cons_cfg ⟨hA.1, hA.2.1⟩ haL haγ)
    intro x
    by_cases hxa : x = a
    · rw [hxa, tb5Cons_self haγr, tb5Cons_self haγ]
    · rw [tb5Cons_ne hxa, tb5Cons_ne hxa]
      by_cases hxc : succOf x Y.labels = some a
      · have hx : x = c := succOf_inj _ hnd hxc hcl
        rw [hx]
        exact iff_of_false (r.2.2.1 c hcl) hcγ
      · exact r.2.2.2 x hxc
  have e2 : (Y.without c).OvLen lam m a t = (Y.without c).OvTot lam m a t := by
    apply ovLen_eq_ovTot hY' ha t
    intro γ γr hA r
    have hcγ : c ∉ γ := without_not_mem hY hA.2.1
    have hcγr : c ∉ γr := without_not_mem hY r.2.1
    have haγ := hA.2.2.1
    have haγr : a ∉ γr := r.not_mem (hnd.erase c) haγ
    have cY1 : Y.Cfg (tb5Cons t a γr) :=
      tb5Cons_cfg ⟨r.1, fun x hx => List.mem_of_mem_erase (r.2.1 x hx)⟩ haL haγr
    have cY2 : Y.Cfg (tb5Cons t a γ) :=
      tb5Cons_cfg ⟨hA.1, fun x hx => List.mem_of_mem_erase (hA.2.1 x hx)⟩ haL haγ
    have hc1 : c ∉ tb5Cons t a γr := fun hm => hcγr ((tb5Cons_ne (Ne.symm hac)).mp hm)
    have hc2 : c ∉ tb5Cons t a γ := fun hm => hcγ ((tb5Cons_ne (Ne.symm hac)).mp hm)
    rw [without_slen hY ha cY1 hc1, without_slen hY ha cY2 hc2]
    apply slen_congr hY haL cY1 cY2
    · rw [tb5Cons_self haγr, tb5Cons_self haγ]
    · intro p hp
      have hp' : p = c := succOf_inj _ hnd hp hcl
      rw [hp']
      exact iff_of_false hc1 hc2
    · intro q hq
      have hqa : q ≠ a := fun e => hna (by rw [← e] at hq ⊢; exact hq)
      rw [tb5Cons_ne hqa, tb5Cons_ne hqa]
      apply r.2.2.2 q
      intro hq'
      have hqc : q ≠ c := fun e => succOf_asymm _ hnd hcl (by rw [← e]; exact hq)
      have hW : succOf a (Y.labels.erase c) = some q := p520_succOf_erase_of_ne (Ne.symm hac) hq hqc
      exact succOf_asymm _ (hnd.erase c) hq' hW
  have e3 := lenUV_without hY hD hS ha (lam := lam) (m := m)
  rw [e1, e2]
  cases t
  · exact funext fun N => propext (e3.1 N)
  · exact funext fun N => propext (e3.2 N)

def Keep5 (L : List ι) (a c x : ι) : Prop :=
  x ≠ c ∧ ¬ (succOf a L = some c ∧ succOf c L = some x)

instance Keep5.dec (L : List ι) (a c x : ι) : Decidable (Keep5 L a c x) := by
  unfold Keep5
  infer_instance

theorem ovLen_without_aux {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ}
    {c a : ι} (hS : Y.Short lam m c) (ha : a ∈ (Y.without c).labels)
    (hcl : succOf c Y.labels ≠ some a) (t : Bool) (N : ℕ) :
    Y.OvLen lam m a t N ↔ (Y.without c).OvLen lam m a t N := by
  have hnd := hY.nodup
  have hY' := hY.without c
  obtain ⟨hac, haL⟩ := without_mem hY ha
  have hRrev : succOf a Y.rev.labels ≠ some c := fun e => hcl ((succOf_reverse hnd).mp e)
  have hrevA : ∀ γ, Y.rev.AdmSide lam m a γ ↔ (Y.without c).rev.AdmSide lam m a γ := by
    intro γ
    rw [rev_without hY c]
    exact admSide_without hY.rev hS.rev hac hRrev γ
  have predW : ∀ x, succOf x (Y.without c).labels = some a → succOf x Y.labels = some a := by
    intro x hx
    have hxc : x ≠ c := by
      intro e
      have h1 : x ∈ Y.labels.erase c := succOf_mem_self _ hx
      rw [e] at h1
      exact not_mem_erase_self hnd c h1
    rcases p520_succOf_of_erase hnd hxc hx with h | ⟨-, h⟩
    · exact h
    · exact absurd h hcl
  have predY : ∀ x, x ≠ c → succOf x Y.labels = some a →
      succOf x (Y.without c).labels = some a :=
    fun x hxc hx => p520_succOf_erase_of_ne (Ne.symm hxc) hx hac
  constructor
  · rintro ⟨γ, γr, z, B, hA, r, s, hN⟩
    obtain ⟨n, l, haγ, hR, hL⟩ := hA
    have hγ : Y.Cfg γ := ⟨n, l⟩
    have haγr : a ∉ γr := r.not_mem hnd haγ
    have mem' : ∀ (ρ : List ι) x, x ∈ ρ.filter (fun x => decide (Keep5 Y.labels a c x)) ↔
        x ∈ ρ ∧ Keep5 Y.labels a c x := by
      intro ρ x
      simp only [List.mem_filter, decide_eq_true_eq]
    have hcγ : succOf a Y.labels = some c → c ∉ γ := fun hC =>
      (admSide_short hY hD hS hC γ).1.mp hR
    have keepL : ∀ x, succOf x Y.labels = some a → Keep5 Y.labels a c x := by
      intro x hx
      refine ⟨fun e => hcl (by rw [← e]; exact hx), ?_⟩
      rintro ⟨hC, e⟩
      exact p520_no_cycle3 hnd hx hC e
    have keepR : ∀ x, succOf a Y.labels = some x → x ≠ c → Keep5 Y.labels a c x := by
      intro x hx hxc
      refine ⟨hxc, ?_⟩
      rintro ⟨hC, -⟩
      exact hxc (Option.some.inj (hx.symm.trans hC))
    set γ' := γ.filter (fun x => decide (Keep5 Y.labels a c x)) with hγ'def
    set γr' := γr.filter (fun x => decide (Keep5 Y.labels a c x)) with hγr'def
    have hγ'Y : Y.Cfg γ' := ⟨n.filter _, fun x hx => l x ((mem' γ x).mp hx).1⟩
    have hcγ' : c ∉ γ' := fun hm => ((mem' γ c).mp hm).2.1 rfl
    have haγ' : a ∉ γ' := fun hm => haγ ((mem' γ a).mp hm).1
    have hA' : (Y.without c).Adm lam m a γ' := by
      refine ⟨hγ'Y.1, (cfg_without hY hγ'Y hcγ').2, haγ', ?_, ?_⟩
      · by_cases hC : succOf a Y.labels = some c
        · exact (admSide_short hY hD hS hC γ').2.mpr
            (fun q hq hm => ((mem' γ q).mp hm).2.2 ⟨hC, hq⟩)
        · refine (admSide_without hY hS hac hC _).mp ((admSide_congr ?_).mp hR)
          intro q hq
          rw [mem' γ q]
          have hk := keepR q hq (fun e => hC (by rw [← e]; exact hq))
          exact ⟨fun h => ⟨h, hk⟩, fun h => h.1⟩
      · refine (hrevA γ').mp ((admSide_congr ?_).mp hL)
        intro q hq
        have hq' := (succOf_reverse hnd).mp hq
        rw [mem' γ q]
        exact ⟨fun h => ⟨h, keepL q hq'⟩, fun h => h.1⟩
    have r' : (Y.without c).ResetL a γ' γr' := by
      refine ⟨r.1.filter _, fun x hx => ?_, fun x hx hm => ?_, fun x hx => ?_⟩
      · obtain ⟨h1, h2⟩ := (mem' γr x).mp hx
        exact hnd.mem_erase_iff.mpr ⟨h2.1, r.2.1 x h1⟩
      · exact r.2.2.1 x (predW x hx) ((mem' γr x).mp hm).1
      · rw [mem' γr x, mem' γ x]
        by_cases hk : Keep5 Y.labels a c x
        · have hxY : succOf x Y.labels ≠ some a := fun h => hx (predY x hk.1 h)
          exact and_congr_left (fun _ => r.2.2.2 x hxY)
        · exact iff_of_false (fun h => hk h.2) (fun h => hk h.2)
    have haγr' : a ∉ γr' := fun hm => haγr ((mem' γr a).mp hm).1
    have hγr'Y : Y.Cfg γr' := ⟨r.1.filter _, fun x hx => r.2.1 x ((mem' γr x).mp hx).1⟩
    have hcγr' : c ∉ γr' := fun hm => ((mem' γr c).mp hm).2.1 rfl
    have cY := tb5Cons_cfg (t := t) hγr'Y haL haγr'
    have cZ := tb5Cons_cfg (t := t) (⟨r.1, r.2.1⟩ : Y.Cfg γr) haL haγr
    have hc' : c ∉ tb5Cons t a γr' := fun hm => hcγr' ((tb5Cons_ne (Ne.symm hac)).mp hm)
    obtain ⟨z', B', s'⟩ := hY'.exists_side ha cY.1
    refine ⟨γ', γr', z', B', hA', r', s', ?_⟩
    rw [← slen_eq hY' ha (cfg_without hY cY hc') s', without_slen hY ha cY hc', ← hN,
      ← slen_eq hY haL cZ s]
    apply slen_congr hY haL cY cZ
    · rw [tb5Cons_self haγr', tb5Cons_self haγr]
    · intro p hp
      have hpa : p ≠ a := fun e => by
        rw [e] at hp
        exact succOf_ne _ hnd hp rfl
      rw [tb5Cons_ne hpa, tb5Cons_ne hpa, mem' γr p]
      exact ⟨fun h => h.1, fun h => ⟨h, keepL p hp⟩⟩
    · intro q hq
      have hqa : q ≠ a := fun e => by
        rw [e] at hq
        exact succOf_ne _ hnd hq rfl
      rw [tb5Cons_ne hqa, tb5Cons_ne hqa, mem' γr q]
      by_cases hqc : q = c
      · have hC : succOf a Y.labels = some c := by rw [← hqc]; exact hq
        have hcγr : c ∉ γr := fun hm => hcγ hC ((r.2.2.2 c hcl).mp hm)
        rw [hqc]
        exact iff_of_false (fun h => h.2.1 rfl) hcγr
      · exact ⟨fun h => h.1, fun h => ⟨h, keepR q hq hqc⟩⟩
  · rintro ⟨γ, γr, z, B, hA, r, s, hN⟩
    obtain ⟨n, l, haγ, hR, hL⟩ := hA
    have hcγ : c ∉ γ := without_not_mem hY l
    have hcγr : c ∉ γr := without_not_mem hY r.2.1
    have hAY : Y.Adm lam m a γ := by
      refine ⟨n, fun x hx => List.mem_of_mem_erase (l x hx), haγ, ?_, (hrevA γ).mpr hL⟩
      by_cases hC : succOf a Y.labels = some c
      · exact (admSide_short hY hD hS hC γ).1.mpr hcγ
      · exact (admSide_without hY hS hac hC γ).mpr hR
    have rY : Y.ResetL a γ γr := by
      refine ⟨r.1, fun x hx => List.mem_of_mem_erase (r.2.1 x hx), fun x hx hm => ?_,
        fun x hx => ?_⟩
      · have hxc : x ≠ c := fun e => hcγr (by rw [← e]; exact hm)
        exact r.2.2.1 x (predY x hxc hx) hm
      · by_cases hxc : x = c
        · rw [hxc]
          exact iff_of_false hcγr hcγ
        · exact r.2.2.2 x (fun h => hx (predW x h))
    have haγr : a ∉ γr := rY.not_mem hnd haγ
    have hc' : c ∉ tb5Cons t a γr := fun hm => hcγr ((tb5Cons_ne (Ne.symm hac)).mp hm)
    exact ⟨γ, γr, z, B, hAY, rY, (without_side_iff Y hc').mp s, hN⟩

theorem ovLen_without {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ}
    {c a : ι} (hS : Y.Short lam m c) (ha : a ∈ (Y.without c).labels) (t : Bool) :
    Y.OvLen lam m a t = (Y.without c).OvLen lam m a t := by
  by_cases hcl : succOf c Y.labels = some a
  · exact ovLen_without_left hY hD hS hcl t
  · exact funext fun N => propext (ovLen_without_aux hY hD hS ha hcl t N)

theorem ovLen_withoutAll {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ} :
    ∀ (D : List ι), (∀ d ∈ D, Y.Short lam m d) → ∀ (a : ι), a ∈ (Y.withoutAll D).labels →
      ∀ t, Y.OvLen lam m a t = (Y.withoutAll D).OvLen lam m a t := by
  intro D
  induction D generalizing Y with
  | nil =>
    intro _ a _ t
    rfl
  | cons c D ih =>
    intro hS a ha t
    have hS' : ∀ d ∈ D, (Y.without c).Short lam m d :=
      fun d hd => (hS d (List.mem_cons_of_mem _ hd)).without hY c
    have e1 := ih (hY.without c) (hD.without hY c) hS' a ha t
    have ha1 : a ∈ (Y.without c).labels := (withoutAll_mem (hY.without c) D ha).1
    rw [ovLen_without hY hD (hS c (by simp)) ha1 t, e1]
    rfl

theorem Rel.ovLen {κ : Type*} [DecidableEq κ] {Y₁ : SideSys ι α} {Y₂ : SideSys κ α}
    {e : ι ≃ κ} (R : Rel Y₁ Y₂ e) (hnd : Y₁.labels.Nodup) {lam m : ℕ → ℕ} {a : ι}
    (ha : a ∈ Y₁.labels) {t : Bool} {N : ℕ} (h : Y₁.OvLen lam m a t N) :
    Y₂.OvLen lam m (e a) t N := by
  obtain ⟨γ, γr, z, B, hA, r, s, hN⟩ := h
  have haγr : a ∉ γr := r.not_mem hnd hA.2.2.1
  refine ⟨γ.map e, γr.map e, z, B, R.adm ha hA, ?_, ?_, hN⟩
  · refine ⟨r.1.map e.injective, fun x hx => ?_, fun x hx hm => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact R.mem.mpr (r.2.1 y hy)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      rw [R.1, p520_succOf_map] at hx
      obtain ⟨w, hw1, hw2⟩ := Option.map_eq_some_iff.mp hx
      have hwa : w = a := e.injective hw2
      rw [hwa] at hw1
      exact r.2.2.1 y hw1 hy
    · obtain ⟨y, rfl⟩ := e.surjective x
      rw [p520_mem_map_equiv, p520_mem_map_equiv]
      apply r.2.2.2 y
      intro hy
      apply hx
      rw [R.1, p520_succOf_map, hy]
      rfl
  · have hl : ∀ x ∈ tb5Cons t a γr, x ∈ Y₁.labels := (tb5Cons_cfg (t := t) ⟨r.1, r.2.1⟩ ha haγr).2
    have k := (R.2 (tb5Cons t a γr) hl a ha z B).mp s
    rw [tb5Cons_map] at k
    exact k

theorem Rel.ovLen_eq {κ : Type*} [DecidableEq κ] {Y₁ : SideSys ι α} {Y₂ : SideSys κ α}
    {e : ι ≃ κ} (R : Rel Y₁ Y₂ e) (hnd : Y₁.labels.Nodup) {lam m : ℕ → ℕ} {a : ι}
    (ha : a ∈ Y₁.labels) (t : Bool) : Y₂.OvLen lam m (e a) t = Y₁.OvLen lam m a t := by
  have hnd2 : Y₂.labels.Nodup := by rw [R.1]; exact hnd.map e.injective
  have ha' : e a ∈ Y₂.labels := R.mem.mpr ha
  funext N
  refine propext ⟨fun h => ?_, R.ovLen hnd ha⟩
  have k := R.symm.ovLen hnd2 ha' h
  rwa [Equiv.symm_apply_apply] at k

theorem withoutAll_rev {Y : SideSys ι α} (hY : Y.Ax) :
    ∀ D : List ι, (Y.withoutAll D).rev = Y.rev.withoutAll D := by
  intro D
  induction D generalizing Y with
  | nil => rfl
  | cons c D ih =>
    show ((Y.without c).withoutAll D).rev = (Y.rev.without c).withoutAll D
    rw [ih (hY.without c), rev_without hY c]

theorem ovLen_chain {Y₁ Y₂ : SideSys ι α} (h₁ : Y₁.Ax) (d₁ : Y₁.LenDetect) (h₂ : Y₂.Ax)
    (d₂ : Y₂.LenDetect) {lam m : ℕ → ℕ} {u : ι} (huL : u ∈ Y₁.labels) {e : ι ≃ ι}
    {Down Up : List ι} (sD : ∀ d ∈ Down, (Y₁.shift [u]).Short lam m d)
    (sU : ∀ d ∈ Up, (Y₂.shift []).Short lam m d)
    (R : Rel ((Y₁.shift [u]).withoutAll Down) ((Y₂.shift []).withoutAll Up) e)
    {a : ι} (ha : a ∈ Y₁.labels) (haD : a ∉ Down) (t : Bool) :
    (a = u → (Y₂.shift []).OvLen lam m (e a) t = (Y₁.shift []).OvLen lam m a (!t)) ∧
    (a ≠ u → succOf u Y₁.labels ≠ some a →
      (Y₂.shift []).OvLen lam m (e a) t = (Y₁.shift []).OvLen lam m a t) := by
  have hcfg : Y₁.Cfg [u] := ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact huL⟩
  have hZ := h₁.shift hcfg
  have dZ := d₁.shift hcfg
  have hW := h₂.shift (cfg_nil Y₂)
  have dW := d₂.shift (cfg_nil Y₂)
  have ha' : a ∈ ((Y₁.shift [u]).withoutAll Down).labels := by
    rw [withoutAll_labels hZ Down, List.mem_filter, decide_eq_true_eq]
    exact ⟨ha, haD⟩
  have hea : e a ∈ ((Y₂.shift []).withoutAll Up).labels := R.mem.mpr ha'
  have LZ := ovLen_withoutAll hZ dZ Down sD a ha' t
  have LW := ovLen_withoutAll hW dW Up sU (e a) hea t
  have RR := R.ovLen_eq (hZ.withoutAll Down).nodup ha' (lam := lam) (m := m) t
  have eU : (Y₂.shift []).OvLen lam m (e a) t = (Y₁.shift [u]).OvLen lam m a t := by
    rw [LW, RR, ← LZ]
  have htog : toggle u ([] : List ι) = [u] := by simp [toggle]
  have hE := essStable_of_detect h₁ d₁ (cfg_nil Y₁) huL ha
  refine ⟨fun hau => ?_, fun hau hul => ?_⟩
  · subst hau
    have f := ovLen_shift_toggle_self h₁ (cfg_nil Y₁) huL hE (lam := lam) (m := m) t
    rw [htog] at f
    rw [eU, f]
  · have hiso' : (succOf a Y₁.labels = some u ∨ succOf u Y₁.labels = some a) →
        ¬ (Y₁.shift []).EssNonIso a u → ∀ γ, Y₁.Cfg γ →
          Y₁.slen a (toggle u γ) = Y₁.slen a γ := by
      intro hadj hne γ hγ
      obtain ⟨z, B, hz⟩ := h₁.exists_side ha hγ.1
      obtain ⟨z', B', hz'⟩ := h₁.exists_side ha (toggle_nodup hγ.1)
      rw [slen_eq h₁ ha (hγ.tog huL) hz', slen_eq h₁ ha hγ hz]
      exact (isoInert h₁ (cfg_nil Y₁) u a hadj hne γ z z' B B' hγ hz hz').symm
    have f := ovLen_shift_toggle h₁ (cfg_nil Y₁) huL ha (Ne.symm hau) hul hE hiso'
      (lam := lam) (m := m) t
    rw [htog] at f
    rw [eU, f]

end SideSys

end Carry

section WordCarry

variable {α : Type*} {C : RankCtx α}

theorem tb5_not_succ_of_lt {l : List ℕ} (hs : l.Pairwise (· < ·)) {x y : ℕ} (h : y < x) :
    succOf x l ≠ some y := by
  intro hxy
  have := TC.lt_of_before l hs (before_of_succOf l hxy)
  omega

theorem RankCtx.TurnCorr.ovLen (hC : C.Axioms) {θ : ℕ} {A B : List α} (HA : C.WordHyp θ A)
    (HB : C.WordHyp θ B)
    {lam m : ℕ → ℕ} (hlo : ∀ p, 2 * θ + 4 * (C.S + C.τ + 1) ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * (2 * C.S) + 4 * (C.S + C.τ + 1) + 2 * θ ≤ 2 * C.n)
    {u : ℕ} {e : ℕ ≃ ℕ} {Down Up : List ℕ} (corr : C.TurnCorr θ A B u e Down Up)
    {a : ℕ} (ha : a ∈ (TState.ofWord C θ A).labels) (haD : a ∉ Down) (t : Bool) :
    e a ∈ (TState.ofWord C θ B).labels ∧
    (a = u → ((TState.ofWord C θ B).sys C).OvLen lam m (e a) t =
        ((TState.ofWord C θ A).sys C).OvLen lam m a (!t)) ∧
    (a < u → ((TState.ofWord C θ B).sys C).OvLen lam m (e a) t =
        ((TState.ofWord C θ A).sys C).OvLen lam m a t) ∧
    (u < a → ((TState.ofWord C θ B).sys C).rev.OvLen lam m (e a) t =
        ((TState.ofWord C θ A).sys C).rev.OvLen lam m a t) := by
  set Y₁ := (TState.ofWord C θ A).sys C with hY₁
  set Y₂ := (TState.ofWord C θ B).sys C with hY₂
  have h₁ := HA.sysAx hC
  have h₂ := HB.sysAx hC
  have d₁ := HA.sysDetect hC
  have d₂ := HB.sysDetect hC
  have q₁ := HA.sysQuant hC
  have q₂ := HB.sysQuant hC
  have huL : u ∈ (TState.ofWord C θ A).labels := corr.u_mem
  have heu : e u ∈ (TState.ofWord C θ B).labels ∧ e u ∉ Up := by
    have h1 : e u ∈ ((TState.ofWord C θ A).labels.filter (fun x => decide (x ∉ Down))).map e :=
      List.mem_map_of_mem (by rw [List.mem_filter, decide_eq_true_eq]; exact ⟨huL, corr.u_down⟩)
    rw [corr.labels, List.mem_filter, decide_eq_true_eq] at h1
    exact h1
  have sD : ∀ d ∈ Down, Y₁.Short lam m d := by
    intro d hd
    obtain ⟨hdL, z, b, hz, hsm⟩ := corr.down_small d hd
    have hdu : d ∉ [u] := by
      intro hm
      rw [List.mem_singleton.mp hm] at hd
      exact corr.u_down hd
    exact SideSys.short_of_small h₁ q₁ hlo hhi hdL
      ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact huL⟩ hdu hz hsm
  have sU : ∀ d ∈ Up, Y₂.Short lam m d := by
    intro d hd
    obtain ⟨hdL, z, b, hz, hsm⟩ := corr.up_small d hd
    have hdu : d ∉ [e u] := by
      intro hm
      rw [List.mem_singleton.mp hm] at hd
      exact heu.2 hd
    exact SideSys.short_of_small h₂ q₂ hlo hhi hdL
      ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact heu.1⟩ hdu hz hsm
  have hcfg : Y₁.Cfg [u] := ⟨by simp, fun x hx => by rw [List.mem_singleton.mp hx]; exact huL⟩
  have sDZ : ∀ d ∈ Down, (Y₁.shift [u]).Short lam m d := by
    intro d hd
    refine (sD d hd).shift hcfg ?_
    intro hm
    rw [List.mem_singleton.mp hm] at hd
    exact corr.u_down hd
  have sUW : ∀ d ∈ Up, (Y₂.shift []).Short lam m d :=
    fun d hd => (sU d hd).shift (SideSys.cfg_nil Y₂) (by simp)
  have R := corr.rel hC HA HB
  have hZ := h₁.shift hcfg
  have ha' : a ∈ ((Y₁.shift [u]).withoutAll Down).labels := by
    rw [SideSys.withoutAll_labels hZ Down, List.mem_filter, decide_eq_true_eq]
    exact ⟨ha, haD⟩
  have hea : e a ∈ (TState.ofWord C θ B).labels :=
    (SideSys.withoutAll_mem (h₂.shift (SideSys.cfg_nil Y₂)) Up (R.mem.mpr ha')).1
  have nA := TState.ndAgree_shift_nil hC HA
  have nB := TState.ndAgree_shift_nil hC HB
  have sortA : (TState.ofWord C θ A).labels.Pairwise (· < ·) := TState.ofWord_sorted hC HA
  have K := SideSys.ovLen_chain h₁ d₁ h₂ d₂ huL sDZ sUW R ha haD t
  have R' : SideSys.Rel ((Y₁.rev.shift [u]).withoutAll Down) ((Y₂.rev.shift []).withoutAll Up)
      e := by
    have k := R.rev
    rw [SideSys.withoutAll_rev hZ Down, SideSys.withoutAll_rev (h₂.shift (SideSys.cfg_nil Y₂)) Up]
      at k
    exact k
  have K' := SideSys.ovLen_chain h₁.rev d₁.rev h₂.rev d₂.rev (SideSys.mem_rev_of_mem huL)
    (fun d hd => (sDZ d hd).rev) (fun d hd => (sUW d hd).rev) R' (SideSys.mem_rev_of_mem ha)
    haD t
  refine ⟨hea, fun hau => ?_, fun hau => ?_, fun hau => ?_⟩
  · rw [← nA.ovLen_eq h₁.nodup, ← nB.ovLen_eq h₂.nodup]
    exact K.1 hau
  · rw [← nA.ovLen_eq h₁.nodup, ← nB.ovLen_eq h₂.nodup]
    exact K.2 (by omega) (tb5_not_succ_of_lt sortA hau)
  · have nA' := nA.rev
    have nB' := nB.rev
    rw [← nA'.ovLen_eq h₁.rev.nodup, ← nB'.ovLen_eq h₂.rev.nodup]
    refine K'.2 (by omega) ?_
    intro hs
    have hs' : succOf a Y₁.labels = some u := (succOf_reverse h₁.nodup).mp hs
    exact tb5_not_succ_of_lt sortA hau hs'

end WordCarry

namespace RankR

variable {m n τ k : ℕ}

section Assembly5

variable (T : TowerFull m n τ 0 (k : ℕ∞))

theorem overhangAt_of (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {A B : Wd m} {u : ℕ} {e : ℕ ≃ ℕ}
    {Down Up : List ℕ} (HA : (ctxR T).WordHyp (5 * τ + 3) A)
    (HB : (ctxR T).WordHyp (5 * τ + 3) B)
    (corr : (ctxR T).TurnCorr (5 * τ + 3) A B u e Down Up) : OverhangAt T A B u e Down := by
  intro a ha haD
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨-, h2, h3⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have L := fun t => corr.ovLen hC HA HB h2 h3 ha haD t
  have h₁ := HA.sysAx hC
  have h₂ := HB.sysAx hC
  have hea := (L false).1
  refine ⟨fun hau => ?_, fun hau => ?_, fun hau => ?_⟩
  · intro NU NV LU LV NU' NV' LU' LV' hm hm'
    obtain ⟨k1, k2⟩ := h₁.markL_least ha hm
    obtain ⟨k1', k2'⟩ := h₂.markL_least hea hm'
    rw [(L false).2.1 hau] at k1'
    rw [(L true).2.1 hau] at k2'
    exact ⟨LeastOf.unique k1' k2, LeastOf.unique k2' k1⟩
  · intro NU NV LU LV NU' NV' LU' LV' hm hm'
    obtain ⟨k1, k2⟩ := h₁.markL_least ha hm
    obtain ⟨k1', k2'⟩ := h₂.markL_least hea hm'
    rw [(L false).2.2.1 hau] at k1'
    rw [(L true).2.2.1 hau] at k2'
    exact ⟨LeastOf.unique k1' k1, LeastOf.unique k2' k2⟩
  · intro NU NV RU RV NU' NV' RU' RV' hm hm'
    obtain ⟨k1, k2⟩ := h₁.rev.markL_least (SideSys.mem_rev_of_mem ha)
      (SideSys.markL_rev_of h₁.nodup hm)
    obtain ⟨k1', k2'⟩ := h₂.rev.markL_least (SideSys.mem_rev_of_mem hea)
      (SideSys.markL_rev_of h₂.nodup hm')
    rw [(L false).2.2.2 hau] at k1'
    rw [(L true).2.2.2 hau] at k2'
    exact ⟨LeastOf.unique k1' k1, LeastOf.unique k2' k2⟩

theorem tieCorrOverWH_holds (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) : TieCorrOverWH T :=
  fun _ _ _ _ _ _ HA HB corr _ => overhangAt_of T hτ hn HA HB corr

theorem tieCorrEx_tieCR_done (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (h1 : k = 0 → Rank1Sides T) :
    TieCorrEx T (tieCR T) :=
  tieCorrEx_tieCR_over T hτ hn hodd hT h1 (tieCorrOverWH_holds T hτ hn)

theorem f_prop520_tieCR_done (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) (h1 : k = 0 → Rank1Sides T) :
    ∀ A B q, A ∈ (ctx6 T (tieCR T)).SCan (ctx6 T (tieCR T)).mu →
      B ∈ (ctx6 T (tieCR T)).SCan (ctx6 T (tieCR T)).mu → (ctx6 T (tieCR T)).turn A B q →
      ((ctx6 T (tieCR T)).τ : ℚ) + 1 ≤ q →
      (ctx6 T (tieCR T)).canR A = (ctx6 T (tieCR T)).canR B :=
  f_prop520_tieCR_over T hτ hn hodd hT h1 (tieCorrOverWH_holds T hτ hn)

end Assembly5

end RankR

end BurnsideOdd
