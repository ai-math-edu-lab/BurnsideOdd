import BurnsideOdd.Winner

namespace BurnsideOdd

variable {α ι : Type*}

def symmDiffL [DecidableEq ι] (β γ : List ι) : List ι :=
  β.filter (fun x => decide (x ∉ γ)) ++ γ.filter (fun x => decide (x ∉ β))

theorem mem_symmDiffL [DecidableEq ι] {β γ : List ι} {x : ι} :
    x ∈ symmDiffL β γ ↔ ¬ (x ∈ β ↔ x ∈ γ) := by
  simp only [symmDiffL, List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

theorem symmDiffL_nodup [DecidableEq ι] {β γ : List ι} (hβ : β.Nodup) (hγ : γ.Nodup) :
    (symmDiffL β γ).Nodup := by
  refine List.Nodup.append (hβ.filter _) (hγ.filter _) ?_
  intro x h1 h2
  simp only [List.mem_filter, decide_eq_true_eq] at h1 h2
  exact h1.2 h2.1

theorem mem_toggle_iff [DecidableEq ι] {j x : ι} {σ : List ι} (h : σ.Nodup) :
    x ∈ toggle j σ ↔ ¬ (x = j ↔ x ∈ σ) := by
  by_cases hx : x = j
  · rw [hx, mem_toggle_self h]
    simp
  · rw [mem_toggle_of_ne hx]
    simp [hx]

theorem mem_toggle_toggle [DecidableEq ι] {j x : ι} {σ : List ι} (h : σ.Nodup) :
    x ∈ toggle j (toggle j σ) ↔ x ∈ σ := by
  rw [mem_toggle_iff (toggle_nodup h), mem_toggle_iff h]
  tauto

theorem mem_toggle_comm [DecidableEq ι] {i j x : ι} {σ : List ι} (h : σ.Nodup) :
    x ∈ toggle i (toggle j σ) ↔ x ∈ toggle j (toggle i σ) := by
  rw [mem_toggle_iff (toggle_nodup h), mem_toggle_iff h, mem_toggle_iff (toggle_nodup h),
    mem_toggle_iff h]
  tauto

theorem mem_toggle_congr [DecidableEq ι] {j x : ι} {σ γ : List ι} (hσ : σ.Nodup)
    (hγ : γ.Nodup) (h : ∀ y, y ∈ σ ↔ y ∈ γ) : x ∈ toggle j σ ↔ x ∈ toggle j γ := by
  rw [mem_toggle_iff hσ, mem_toggle_iff hγ, h x]

theorem mem_of_rightOf {l : List ι} {a ℓ : ι} (h : RightOf l a ℓ) : ℓ ∈ l := by
  obtain ⟨l₁, l₂, l₃, e⟩ := h
  rw [e]
  simp

theorem rightOf_not_pred [DecidableEq ι] {l : List ι} (hnd : l.Nodup) {i : ℕ} {a ℓ : ι}
    (ha : l[i]? = some a) (hr : RightOf l a ℓ) : ℓ ≠ a ∧ succOf ℓ l ≠ some a := by
  obtain ⟨j, hj, hjl⟩ := rightOf_index hnd ha hr
  refine ⟨fun e => ?_, fun h => ?_⟩
  · rw [e] at hjl
    have := nodup_getElem?_inj l _ _ hnd hjl ha
    omega
  · have k := getElem?_succ_of_succOf l j hnd hjl h
    have := nodup_getElem?_inj l _ _ hnd k ha
    omega

theorem seq_not_rightOf {l seq : List ι} (hnd : l.Nodup) {d : ℕ}
    (hd : ∀ (p : ℕ) (a : ι), seq[p]? = some a → l[d + p]? = some a) {c ℓ : ι}
    (hl : seq.getLast? = some c) (hr : RightOf l c ℓ) : ℓ ∉ seq := by
  rw [List.getLast?_eq_getElem?] at hl
  obtain ⟨j, hj, hjl⟩ := rightOf_index hnd (hd _ c hl) hr
  intro hm
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hm
  have e := nodup_getElem?_inj l _ _ hnd (hd q ℓ hq) hjl
  have h1 := lt_of_getElem? hq
  have h2 := lt_of_getElem? hl
  omega

theorem seq_succ [DecidableEq ι] {l seq : List ι} (hnd : l.Nodup) {d : ℕ}
    (hd : ∀ (p : ℕ) (a : ι), seq[p]? = some a → l[d + p]? = some a) {p : ℕ} {a a' : ι}
    (hp : seq[p]? = some a) (hp' : seq[p + 1]? = some a') : succOf a l = some a' := by
  apply succOf_of_getElem? l (d + p) hnd (hd p a hp)
  have e : d + p + 1 = d + (p + 1) := by omega
  rw [e]
  exact hd (p + 1) a' hp'

theorem seq_idx_inj {l seq : List ι} (hnd : l.Nodup) {d : ℕ}
    (hd : ∀ (p : ℕ) (a : ι), seq[p]? = some a → l[d + p]? = some a) {p q : ℕ} {a : ι}
    (hp : seq[p]? = some a) (hq : seq[q]? = some a) : p = q := by
  have := nodup_getElem?_inj l _ _ hnd (hd p a hp) (hd q a hq)
  omega

theorem getLast_getElem? {seq : List ι} {a : ι} (h : seq.getLast? = some a) :
    seq[seq.length - 1]? = some a := by
  rw [List.getLast?_eq_getElem?] at h
  exact h

theorem bool_eq_not_iff (u v : Bool) : (u = !v) ↔ ¬ (u = v) := by
  cases u <;> cases v <;> simp

def SideSys.Cfg (Y : SideSys ι α) (γ : List ι) : Prop := γ.Nodup ∧ ∀ c ∈ γ, c ∈ Y.labels

theorem SideSys.Cfg.tog [DecidableEq ι] {Y : SideSys ι α} {γ : List ι} (h : Y.Cfg γ) {j : ι}
    (hj : j ∈ Y.labels) : Y.Cfg (toggle j γ) :=
  ⟨toggle_nodup h.1, fun c hc =>
    (mem_of_mem_toggle hc).elim (fun e => by rw [e]; exact hj) (h.2 c)⟩

theorem SideSys.Cfg.symm [DecidableEq ι] {Y : SideSys ι α} {β γ : List ι} (hβ : Y.Cfg β)
    (hγ : Y.Cfg γ) : Y.Cfg (symmDiffL β γ) := by
  refine ⟨symmDiffL_nodup hβ.1 hγ.1, fun c hc => ?_⟩
  have h := mem_symmDiffL.mp hc
  by_cases h1 : c ∈ β
  · exact hβ.2 c h1
  · exact hγ.2 c (by tauto)

theorem SideSys.Cfg.cons {Y : SideSys ι α} {γ : List ι} (h : Y.Cfg γ) {j : ι}
    (hj : j ∈ Y.labels) (hn : j ∉ γ) : Y.Cfg (j :: γ) :=
  ⟨List.nodup_cons.mpr ⟨hn, h.1⟩, fun c hc =>
    (List.mem_cons.mp hc).elim (fun e => by rw [e]; exact hj) (h.2 c)⟩

theorem SideSys.cfg_of_frame {Y : SideSys ι α} {β γ δ : List ι}
    (hβ : ∀ c ∈ β, c ∈ Y.labels) (hγ : ∀ c ∈ γ, c ∈ Y.labels) (nδ : δ.Nodup)
    (mδ : ∀ x, x ∈ δ ↔ ¬ (x ∈ β ↔ x ∈ γ)) : Y.Cfg δ := by
  refine ⟨nδ, fun c hc => ?_⟩
  have h := (mδ c).mp hc
  by_cases h1 : c ∈ β
  · exact hβ c h1
  · exact hγ c (by tauto)

theorem SideSys.Ax.congr3 [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {σ γ : List ι} (hσ : Y.Cfg σ) (hγ : Y.Cfg γ) (h0 : a ∈ σ ↔ a ∈ γ)
    (hp : ∀ p, succOf p Y.labels = some a → (p ∈ σ ↔ p ∈ γ))
    (hq : ∀ q, succOf a Y.labels = some q → (q ∈ σ ↔ q ∈ γ))
    {z₁ z₂ : List α} {B₁ B₂ : ℕ} (h₁ : Y.Side σ a z₁ B₁) (h₂ : Y.Side γ a z₂ B₂) :
    B₁ = B₂ ∧ z₁.length = z₂.length := by
  refine hY.congr ha hσ.1 hγ.1 hσ.2 hγ.2 h0 ⟨?_, ?_⟩ ⟨?_, ?_⟩ h₁ h₂
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, (hp c hs).mp hc, hs⟩
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, (hp c hs).mpr hc, hs⟩
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, (hq c hs).mp hc, hs⟩
  · rintro ⟨c, hc, hs⟩
    exact ⟨c, (hq c hs).mpr hc, hs⟩

open Classical in
noncomputable def SideSys.slen (Y : SideSys ι α) (a : ι) (γ : List ι) : ℕ :=
  if h : ∃ z B, Y.Side γ a z B then (Classical.choose h).length else 0

open Classical in
noncomputable def SideSys.rootOf (Y : SideSys ι α) (a : ι) : ℕ :=
  if h : ∃ z B, Y.Side [] a z B then Classical.choose (Classical.choose_spec h) else 0

theorem SideSys.slen_eq [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {γ : List ι} (hγ : Y.Cfg γ) {z : List α} {B : ℕ}
    (h : Y.Side γ a z B) : Y.slen a γ = z.length := by
  have hex : ∃ z B, Y.Side γ a z B := ⟨z, B, h⟩
  unfold SideSys.slen
  rw [dif_pos hex]
  obtain ⟨B0, h0⟩ := Classical.choose_spec hex
  exact (hY.congr ha hγ.1 hγ.1 hγ.2 hγ.2 Iff.rfl Iff.rfl Iff.rfl h0 h).2

theorem SideSys.root_eq [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {γ : List ι} (hγ : Y.Cfg γ) {z : List α} {B : ℕ}
    (h : Y.Side γ a z B) : Y.rootOf a = B := by
  obtain ⟨z0, B0, h0⟩ := hY.exists_side ha (γ := []) List.nodup_nil
  have hex : ∃ z B, Y.Side [] a z B := ⟨z0, B0, h0⟩
  unfold SideSys.rootOf
  rw [dif_pos hex]
  have h1 := Classical.choose_spec (Classical.choose_spec hex)
  exact (hY.root ha List.nodup_nil hγ.1 h1 h).1

theorem SideSys.root_pos [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) : 0 < Y.rootOf a := by
  obtain ⟨z0, B0, h0⟩ := hY.exists_side ha (γ := []) List.nodup_nil
  have hc : Y.Cfg ([] : List ι) := ⟨List.nodup_nil, by simp⟩
  rw [root_eq hY ha hc h0]
  exact (hY.root ha List.nodup_nil List.nodup_nil h0 h0).2

theorem SideSys.of_ex [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {γ : List ι} (hγ : Y.Cfg γ) (P : ℕ → ℕ → Prop)
    (h : ∃ z B, Y.Side γ a z B ∧ P z.length B) : P (Y.slen a γ) (Y.rootOf a) := by
  obtain ⟨z, B, hz, hP⟩ := h
  rw [slen_eq hY ha hγ hz, root_eq hY ha hγ hz]
  exact hP

theorem SideSys.ex_of [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {γ : List ι} (hγ : Y.Cfg γ) (P : ℕ → ℕ → Prop)
    (h : P (Y.slen a γ) (Y.rootOf a)) : ∃ z B, Y.Side γ a z B ∧ P z.length B := by
  obtain ⟨z, B, hz⟩ := hY.exists_side ha hγ.1
  refine ⟨z, B, hz, ?_⟩
  rw [← slen_eq hY ha hγ hz, ← root_eq hY ha hγ hz]
  exact h

theorem SideSys.slen_congr [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {σ γ : List ι} (hσ : Y.Cfg σ) (hγ : Y.Cfg γ) (h0 : a ∈ σ ↔ a ∈ γ)
    (hp : ∀ p, succOf p Y.labels = some a → (p ∈ σ ↔ p ∈ γ))
    (hq : ∀ q, succOf a Y.labels = some q → (q ∈ σ ↔ q ∈ γ)) :
    Y.slen a σ = Y.slen a γ := by
  obtain ⟨z₁, B₁, h₁⟩ := hY.exists_side ha hσ.1
  obtain ⟨z₂, B₂, h₂⟩ := hY.exists_side ha hγ.1
  rw [slen_eq hY ha hσ h₁, slen_eq hY ha hγ h₂]
  exact (hY.congr3 ha hσ hγ h0 hp hq h₁ h₂).2

theorem SideSys.slen_mem [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {σ γ : List ι} (hσ : Y.Cfg σ) (hγ : Y.Cfg γ)
    (h : ∀ x, x ∈ σ ↔ x ∈ γ) : Y.slen a σ = Y.slen a γ :=
  slen_congr hY ha hσ hγ (h a) (fun p _ => h p) (fun q _ => h q)

theorem SideSys.slen_toggle_toggle [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {ε : List ι} (hε : Y.Cfg ε) {j : ι} (hj : j ∈ Y.labels) :
    Y.slen a (toggle j (toggle j ε)) = Y.slen a ε :=
  slen_mem hY ha ((hε.tog hj).tog hj) hε (fun _ => mem_toggle_toggle hε.1)

theorem SideSys.slen_comm [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a : ι}
    (ha : a ∈ Y.labels) {ε : List ι} (hε : Y.Cfg ε) {i j : ι} (hi : i ∈ Y.labels)
    (hj : j ∈ Y.labels) :
    Y.slen a (toggle i (toggle j ε)) = Y.slen a (toggle j (toggle i ε)) :=
  slen_mem hY ha ((hε.tog hj).tog hi) ((hε.tog hi).tog hj) (fun _ => mem_toggle_comm hε.1)

theorem SideSys.slen_toggle_far [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a f : ι}
    (ha : a ∈ Y.labels) (hf : f ∈ Y.labels) {ε : List ι} (hε : Y.Cfg ε) (hfa : f ≠ a)
    (h1 : succOf f Y.labels ≠ some a) (h2 : succOf a Y.labels ≠ some f) :
    Y.slen a (toggle f ε) = Y.slen a ε := by
  refine slen_congr hY ha (hε.tog hf) hε (mem_toggle_of_ne (Ne.symm hfa)) ?_ ?_
  · intro p hp
    have hpf : p ≠ f := fun e => h1 (e ▸ hp)
    exact mem_toggle_of_ne hpf
  · intro q hq
    have hqf : q ≠ f := fun e => h2 (e ▸ hq)
    exact mem_toggle_of_ne hqf

theorem SideSys.slen_add_pq [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {p a q : ι}
    (hpa : succOf p Y.labels = some a) (haq : succOf a Y.labels = some q) {ε : List ι}
    (hε : Y.Cfg ε) :
    Y.slen a ε + Y.slen a (toggle p (toggle q ε)) =
      Y.slen a (toggle p ε) + Y.slen a (toggle q ε) := by
  have hnd := hY.nodup
  have ha : a ∈ Y.labels := succOf_mem _ hpa
  have hp : p ∈ Y.labels := succOf_mem_self _ hpa
  have hq : q ∈ Y.labels := succOf_mem _ haq
  have hpa' : p ≠ a := succOf_ne _ hnd hpa
  have haq' : a ≠ q := succOf_ne _ hnd haq
  have hpq : p ≠ q := by
    intro e
    rw [e] at hpa
    exact succOf_asymm _ hnd hpa haq
  have c₂ := hε.tog hp
  have c₃ := hε.tog hq
  have c₄ := (hε.tog hq).tog hp
  obtain ⟨z₁, B₁, h₁⟩ := hY.exists_side ha hε.1
  obtain ⟨z₂, B₂, h₂⟩ := hY.exists_side ha c₂.1
  obtain ⟨z₃, B₃, h₃⟩ := hY.exists_side ha c₃.1
  obtain ⟨z₄, B₄, h₄⟩ := hY.exists_side ha c₄.1
  rw [slen_eq hY ha hε h₁, slen_eq hY ha c₂ h₂, slen_eq hY ha c₃ h₃, slen_eq hY ha c₄ h₄]
  have p24 : p ∈ toggle p ε ↔ p ∈ toggle p (toggle q ε) :=
    (mem_toggle_self hε.1).trans ((not_congr (mem_toggle_of_ne hpq)).symm.trans
      (mem_toggle_self (toggle_nodup hε.1)).symm)
  exact hY.additive hpa haq hε.1 c₂.1 c₃.1 c₄.1 hε.2 c₂.2 c₃.2 c₄.2
    (mem_toggle_of_ne (Ne.symm hpa')).symm (mem_toggle_of_ne haq').symm
    ((mem_toggle_of_ne (Ne.symm hpa')).trans (mem_toggle_of_ne haq')).symm
    (mem_toggle_of_ne hpq).symm p24
    (mem_toggle_of_ne (Ne.symm hpq)).symm (mem_toggle_of_ne (Ne.symm hpq)).symm
    h₁ h₂ h₃ h₄

theorem SideSys.slen_add [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a x y : ι}
    (ha : a ∈ Y.labels) (hx : x ∈ Y.labels) (hy : y ∈ Y.labels) (hxa : x ≠ a) (hya : y ≠ a)
    (hxy : x ≠ y) {ε : List ι} (hε : Y.Cfg ε) :
    Y.slen a ε + Y.slen a (toggle x (toggle y ε)) =
      Y.slen a (toggle x ε) + Y.slen a (toggle y ε) := by
  have hnd := hY.nodup
  have hcomm := slen_comm hY ha hε hx hy
  by_cases hxn : succOf x Y.labels = some a ∨ succOf a Y.labels = some x
  · by_cases hyn : succOf y Y.labels = some a ∨ succOf a Y.labels = some y
    · rcases hxn with hx1 | hx1 <;> rcases hyn with hy1 | hy1
      · exact absurd (succOf_inj _ hnd hx1 hy1) hxy
      · exact slen_add_pq hY hx1 hy1 hε
      · have := slen_add_pq hY hy1 hx1 hε
        omega
      · exact absurd (Option.some.inj (hx1.symm.trans hy1)) hxy
    · have e1 : Y.slen a (toggle y (toggle x ε)) = Y.slen a (toggle x ε) :=
        slen_toggle_far hY ha hy (hε.tog hx) hya (fun h => hyn (Or.inl h))
          (fun h => hyn (Or.inr h))
      have e2 : Y.slen a (toggle y ε) = Y.slen a ε :=
        slen_toggle_far hY ha hy hε hya (fun h => hyn (Or.inl h)) (fun h => hyn (Or.inr h))
      omega
  · have e1 : Y.slen a (toggle x (toggle y ε)) = Y.slen a (toggle y ε) :=
      slen_toggle_far hY ha hx (hε.tog hy) hxa (fun h => hxn (Or.inl h))
        (fun h => hxn (Or.inr h))
    have e2 : Y.slen a (toggle x ε) = Y.slen a ε :=
      slen_toggle_far hY ha hx hε hxa (fun h => hxn (Or.inl h)) (fun h => hxn (Or.inr h))
    omega

def SideSys.shift (Y : SideSys ι α) (β : List ι) : SideSys ι α where
  labels := Y.labels
  Side γ a z B := ∃ δ : List ι, δ.Nodup ∧ (∀ x, x ∈ δ ↔ ¬ (x ∈ β ↔ x ∈ γ)) ∧ Y.Side δ a z B

theorem SideSys.shift_side_of [DecidableEq ι] {Y : SideSys ι α} {β γ : List ι}
    (hβ : β.Nodup) (hγ : γ.Nodup) {a : ι} {z : List α} {B : ℕ}
    (h : Y.Side (symmDiffL β γ) a z B) : (Y.shift β).Side γ a z B :=
  ⟨symmDiffL β γ, symmDiffL_nodup hβ hγ, fun _ => mem_symmDiffL, h⟩

theorem SideSys.shift_congr (Y : SideSys ι α) {β β' : List ι} (h : ∀ x, x ∈ β ↔ x ∈ β') :
    Y.shift β = Y.shift β' := by
  unfold SideSys.shift
  congr 1
  funext γ a z B
  apply propext
  constructor
  · rintro ⟨δ, hδ, hm, hs⟩
    exact ⟨δ, hδ, fun x => by rw [hm x, h x], hs⟩
  · rintro ⟨δ, hδ, hm, hs⟩
    exact ⟨δ, hδ, fun x => by rw [hm x, h x], hs⟩

theorem SideSys.shift_toggle_toggle [DecidableEq ι] (Y : SideSys ι α) {β : List ι}
    (hβ : β.Nodup) (f : ι) : Y.shift (toggle f (toggle f β)) = Y.shift β :=
  Y.shift_congr (fun _ => mem_toggle_toggle hβ)

theorem SideSys.Ax.shift [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {β : List ι}
    (hβ : Y.Cfg β) : (Y.shift β).Ax where
  nodup := hY.nodup
  exists_side := by
    intro a ha γ hγ
    obtain ⟨z, B, h⟩ := hY.exists_side ha (symmDiffL_nodup hβ.1 hγ)
    exact ⟨z, B, shift_side_of hβ.1 hγ h⟩
  root := by
    intro a ha γ γ' z z' B B' _ _ h h'
    obtain ⟨δ, nδ, -, hδ⟩ := h
    obtain ⟨δ', nδ', -, hδ'⟩ := h'
    exact hY.root ha nδ nδ' hδ hδ'
  congr := by
    intro a ha σ γ nσ nγ lσ lγ h0 hL hR z₁ z₂ B₁ B₂ h₁ h₂
    have hnd := hY.nodup
    obtain ⟨δ₁, n₁, m₁, s₁⟩ := h₁
    obtain ⟨δ₂, n₂, m₂, s₂⟩ := h₂
    have hp : ∀ p, succOf p Y.labels = some a → (p ∈ σ ↔ p ∈ γ) := fun p hp =>
      (exists_pred_iff hnd hp).symm.trans (hL.trans (exists_pred_iff hnd hp))
    have hq : ∀ q, succOf a Y.labels = some q → (q ∈ σ ↔ q ∈ γ) := fun q hq =>
      (exists_succ_iff hq).symm.trans (hR.trans (exists_succ_iff hq))
    exact hY.congr3 ha (cfg_of_frame hβ.2 lσ n₁ m₁) (cfg_of_frame hβ.2 lγ n₂ m₂)
      (by rw [m₁, m₂, h0]) (fun p hpa => by rw [m₁, m₂, hp p hpa])
      (fun q hqa => by rw [m₁, m₂, hq q hqa]) s₁ s₂
  additive := by
    intro p a q hpa haq c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄ l₁ l₂ l₃ l₄ a12 aUpper aTop pUpper p24 q12 q34
      z₁ z₂ z₃ z₄ B₁ B₂ B₃ B₄ h₁ h₂ h₃ h₄
    obtain ⟨δ₁, k₁, m₁, s₁⟩ := h₁
    obtain ⟨δ₂, k₂, m₂, s₂⟩ := h₂
    obtain ⟨δ₃, k₃, m₃, s₃⟩ := h₃
    obtain ⟨δ₄, k₄, m₄, s₄⟩ := h₄
    exact hY.additive hpa haq k₁ k₂ k₃ k₄ (cfg_of_frame hβ.2 l₁ k₁ m₁).2
      (cfg_of_frame hβ.2 l₂ k₂ m₂).2 (cfg_of_frame hβ.2 l₃ k₃ m₃).2
      (cfg_of_frame hβ.2 l₄ k₄ m₄).2
      (by rw [m₁, m₂, a12]) (by rw [m₁, m₃, aUpper]) (by rw [m₁, m₄, aTop])
      (by rw [m₁, m₃, pUpper]) (by rw [m₂, m₄, p24]) (by rw [m₁, m₂, q12])
      (by rw [m₃, m₄, q34]) s₁ s₂ s₃ s₄

theorem SideSys.Quant.shift [DecidableEq ι] {Y : SideSys ι α} {n E K : ℕ} (hQ : Y.Quant n E K)
    (hY : Y.Ax) {β : List ι} (hβ : Y.Cfg β) : (Y.shift β).Quant n E K where
  two := by
    intro a ha σ γ nσ nγ lσ lγ h0 z₁ z₂ B₁ B₂ h₁ h₂
    obtain ⟨δ₁, k₁, m₁, s₁⟩ := h₁
    obtain ⟨δ₂, k₂, m₂, s₂⟩ := h₂
    exact hQ.two ha k₁ k₂ (cfg_of_frame hβ.2 lσ k₁ m₁).2 (cfg_of_frame hβ.2 lγ k₂ m₂).2
      (by rw [m₁, m₂, h0]) s₁ s₂
  compl := by
    intro a ha ρ nρ lρ haρ z u B B' hz hu
    obtain ⟨δ₁, k₁, m₁, s₁⟩ := hz
    obtain ⟨δ₂, k₂, m₂, s₂⟩ := hu
    have lρe : ∀ c ∈ ρ.erase a, c ∈ Y.labels := fun c hc => lρ c (List.mem_of_mem_erase hc)
    have c₁ := cfg_of_frame hβ.2 lρ k₁ m₁
    have c₂ := cfg_of_frame hβ.2 lρe k₂ m₂
    have eB : B = B' := (hY.root ha k₁ k₂ s₁ s₂).1
    subst eB
    by_cases haβ : a ∈ β
    · have ha2 : a ∈ δ₂ := by
        rw [m₂, nρ.mem_erase_iff]
        simp [haβ]
      have ce : Y.Cfg (δ₂.erase a) :=
        ⟨k₂.erase a, fun c hc => c₂.2 c (List.mem_of_mem_erase hc)⟩
      obtain ⟨z', Bz, hz'⟩ := hY.exists_side ha ce.1
      have hm : ∀ c, c ∈ δ₂.erase a ↔ c ∈ δ₁ := by
        intro c
        rw [k₂.mem_erase_iff, m₂, m₁, nρ.mem_erase_iff]
        by_cases hc : c = a
        · simp [hc, haβ, haρ]
        · simp [hc]
      have e := (hY.congr3 ha ce c₁ (hm a) (fun p _ => hm p) (fun q _ => hm q) hz' s₁).2
      obtain ⟨k1, k2⟩ := hQ.compl ha k₂ c₂.2 ha2 s₂ hz'
      constructor <;> omega
    · have ha1 : a ∈ δ₁ := by
        rw [m₁]
        simp [haβ, haρ]
      have ce : Y.Cfg (δ₁.erase a) :=
        ⟨k₁.erase a, fun c hc => c₁.2 c (List.mem_of_mem_erase hc)⟩
      obtain ⟨u', Bu, hu'⟩ := hY.exists_side ha ce.1
      have hm : ∀ c, c ∈ δ₁.erase a ↔ c ∈ δ₂ := by
        intro c
        rw [k₁.mem_erase_iff, m₂, m₁, nρ.mem_erase_iff]
        by_cases hc : c = a
        · simp [hc, haβ]
        · simp [hc]
      have e := (hY.congr3 ha ce c₂ (hm a) (fun p _ => hm p) (fun q _ => hm q) hu' s₂).2
      obtain ⟨k1, k2⟩ := hQ.compl ha k₁ c₁.2 ha1 s₁ hu'
      constructor <;> omega

theorem SideSys.shift_slen [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {β : List ι}
    (hβ : Y.Cfg β) {a : ι} (ha : a ∈ Y.labels) {γ : List ι} (hγ : Y.Cfg γ) :
    (Y.shift β).slen a γ = Y.slen a (symmDiffL β γ) := by
  have hc := hβ.symm hγ
  obtain ⟨z, B, hz⟩ := hY.exists_side ha hc.1
  rw [slen_eq (hY.shift hβ) ha hγ (shift_side_of hβ.1 hγ.1 hz), slen_eq hY ha hc hz]

theorem SideSys.shift_root [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {β : List ι}
    (hβ : Y.Cfg β) {a : ι} (ha : a ∈ Y.labels) : (Y.shift β).rootOf a = Y.rootOf a := by
  have hn : Y.Cfg ([] : List ι) := ⟨List.nodup_nil, by simp⟩
  have hc := hβ.symm hn
  obtain ⟨z, B, hz⟩ := hY.exists_side ha hc.1
  rw [root_eq (hY.shift hβ) ha hn (shift_side_of hβ.1 hn.1 hz), root_eq hY ha hc hz]

theorem SideSys.shift_toggle_slen [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {f : ι} (hf : f ∈ Y.labels) {a : ι} (ha : a ∈ Y.labels)
    {γ : List ι} (hγ : Y.Cfg γ) :
    (Y.shift (toggle f β)).slen a γ = (Y.shift β).slen a (toggle f γ) := by
  rw [shift_slen hY (hβ.tog hf) ha hγ, shift_slen hY hβ ha (hγ.tog hf)]
  apply slen_mem hY ha ((hβ.tog hf).symm hγ) (hβ.symm (hγ.tog hf))
  intro x
  rw [mem_symmDiffL, mem_symmDiffL, mem_toggle_iff hβ.1, mem_toggle_iff hγ.1]
  tauto

theorem SideSys.cfg_rev {Y : SideSys ι α} {γ : List ι} (h : Y.rev.Cfg γ) : Y.Cfg γ :=
  ⟨h.1, fun c hc => SideSys.mem_of_mem_rev (h.2 c hc)⟩

structure SideSys.LC [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (kind : Bool)
    (seq δ : List ι) : Prop where
  c3 : ∀ a₀ a₁, seq[0]? = some a₀ → seq[1]? = some a₁ →
    Y.slen a₁ δ ≤ Y.slen a₁ (toggle a₀ δ)
  c4 : ∀ (p : ℕ) (a a' : ι), 2 ≤ p → seq[p]? = some a → seq[p - 1]? = some a' →
    lam (m (p - 1)) * Y.rootOf a' < 2 * Y.slen a' (toggle a δ)
  c2 : ∀ (p : ℕ) (a : ι), 1 ≤ p → p + 1 < seq.length → seq[p]? = some a →
    2 * Y.slen a δ ≤ lam (m p) * Y.rootOf a
  last : ∀ a, seq.getLast? = some a →
    Cmp kind (2 * Y.slen a δ) (lam (m (seq.length - 1)) * Y.rootOf a)
  c5 : ∀ a ℓ, seq.getLast? = some a → RightOf Y.labels a ℓ →
    Cmp kind (2 * Y.slen a (toggle ℓ δ)) (lam (m (seq.length - 1)) * Y.rootOf a)

theorem SideSys.Cand.lc [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ}
    {kind : Bool} {seq σ : List ι} (h : Y.Cand lam m kind seq σ) :
    Y.LC lam m kind seq σ ∧ ∀ a₀ a₁, seq[0]? = some a₀ → seq[1]? = some a₁ →
      Y.slen a₁ (toggle a₀ σ) = Y.slen a₁ σ → a₀ ∉ σ := by
  have hlnd := hY.nodup
  have hcons := h.common.consecutive
  obtain ⟨d, hd⟩ := getElem?_of_infix hcons
  have hσ : Y.Cfg σ := ⟨h.common.nodup, fun c hc => hcons.subset (h.common.sub c hc)⟩
  have hml : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y.labels :=
    fun p a hp => hcons.subset (List.mem_of_getElem? hp)
  have hlast : ∀ a, seq.getLast? = some a → a ∈ Y.labels :=
    fun a hl => hml _ a (getLast_getElem? hl)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a₀ a₁ h0 h1
    have ha₁ := hml 1 a₁ h1
    have ht := hσ.tog (hml 0 a₀ h0)
    obtain ⟨z, z', B, B', hz, hz', hle, -⟩ := h.common.c3 a₀ a₁ h0 h1
    rw [← slen_eq hY ha₁ hσ hz, ← slen_eq hY ha₁ ht hz', ← root_eq hY ha₁ hσ hz,
      ← root_eq hY ha₁ ht hz'] at hle
    exact Nat.le_of_mul_le_mul_right hle (root_pos hY ha₁)
  · intro p a a' hp ha ha'
    exact of_ex hY (hml _ _ ha') (hσ.tog (hml _ _ ha))
      (fun l B => lam (m (p - 1)) * B < 2 * l) (h.common.c4 p a a' hp ha ha')
  · intro p a hp hlt ha
    exact of_ex hY (hml _ _ ha) hσ (fun l B => 2 * l ≤ lam (m p) * B) (h.c2 p a hp hlt ha)
  · intro a hl
    exact of_ex hY (hlast a hl) hσ
      (fun l B => Cmp kind (2 * l) (lam (m (seq.length - 1)) * B)) (h.last a hl)
  · intro a ℓ hl hr
    have hℓ : ℓ ∉ σ := fun hm => seq_not_rightOf hlnd hd hl hr (h.common.sub ℓ hm)
    have e : toggle ℓ σ = ℓ :: σ := by simp [toggle, hℓ]
    rw [e]
    exact of_ex hY (hlast a hl) (hσ.cons (mem_of_rightOf hr) hℓ)
      (fun l B => Cmp kind (2 * l) (lam (m (seq.length - 1)) * B)) (h.c5 a ℓ hl hr)
  · intro a₀ a₁ h0 h1 heq
    have ha₁ := hml 1 a₁ h1
    have ht := hσ.tog (hml 0 a₀ h0)
    obtain ⟨z, z', B, B', hz, hz', -, hne⟩ := h.common.c3 a₀ a₁ h0 h1
    apply hne
    rw [← slen_eq hY ha₁ hσ hz, ← slen_eq hY ha₁ ht hz', ← root_eq hY ha₁ hσ hz,
      ← root_eq hY ha₁ ht hz', heq]

theorem SideSys.cand_of_lc [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ}
    {kind : Bool} {seq σ : List ι} (hcons : seq <:+: Y.labels) (htwo : 2 ≤ seq.length)
    (hsub : ∀ a ∈ σ, a ∈ seq) (hnd : σ.Nodup)
    (hc1 : ∀ a₀ a₁, seq[0]? = some a₀ → seq[1]? = some a₁ → Y.EssNonIso a₀ a₁)
    (hL : Y.LC lam m kind seq σ)
    (htie : ∀ a₀ a₁, seq[0]? = some a₀ → seq[1]? = some a₁ →
      Y.slen a₁ (toggle a₀ σ) = Y.slen a₁ σ → a₀ ∉ σ) :
    Y.Cand lam m kind seq σ := by
  have hlnd := hY.nodup
  obtain ⟨d, hd⟩ := getElem?_of_infix hcons
  have hσ : Y.Cfg σ := ⟨hnd, fun c hc => hcons.subset (hsub c hc)⟩
  have hml : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y.labels :=
    fun p a hp => hcons.subset (List.mem_of_getElem? hp)
  have hlast : ∀ a, seq.getLast? = some a → a ∈ Y.labels :=
    fun a hl => hml _ a (getLast_getElem? hl)
  refine ⟨⟨hcons, htwo, hsub, hnd, hc1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a₀ a₁ h0 h1
    have ha₁ := hml 1 a₁ h1
    have ht := hσ.tog (hml 0 a₀ h0)
    obtain ⟨z, B, hz⟩ := hY.exists_side ha₁ hσ.1
    obtain ⟨z', B', hz'⟩ := hY.exists_side ha₁ ht.1
    refine ⟨z, z', B, B', hz, hz', ?_, ?_⟩
    · rw [← slen_eq hY ha₁ hσ hz, ← slen_eq hY ha₁ ht hz', ← root_eq hY ha₁ hσ hz,
        ← root_eq hY ha₁ ht hz']
      exact Nat.mul_le_mul_right _ (hL.c3 a₀ a₁ h0 h1)
    · rw [← slen_eq hY ha₁ hσ hz, ← slen_eq hY ha₁ ht hz', ← root_eq hY ha₁ hσ hz,
        ← root_eq hY ha₁ ht hz']
      intro e
      exact htie a₀ a₁ h0 h1 (Nat.eq_of_mul_eq_mul_right (root_pos hY ha₁) e)
  · intro p a a' hp ha ha'
    exact ex_of hY (hml _ _ ha') (hσ.tog (hml _ _ ha))
      (fun l B => lam (m (p - 1)) * B < 2 * l) (hL.c4 p a a' hp ha ha')
  · intro p a hp hlt ha
    exact ex_of hY (hml _ _ ha) hσ (fun l B => 2 * l ≤ lam (m p) * B) (hL.c2 p a hp hlt ha)
  · intro a hl
    exact ex_of hY (hlast a hl) hσ
      (fun l B => Cmp kind (2 * l) (lam (m (seq.length - 1)) * B)) (hL.last a hl)
  · intro a ℓ hl hr
    have hℓ : ℓ ∉ σ := fun hm => seq_not_rightOf hlnd hd hl hr (hsub ℓ hm)
    have e : toggle ℓ σ = ℓ :: σ := by simp [toggle, hℓ]
    have k := hL.c5 a ℓ hl hr
    rw [e] at k
    exact ex_of hY (hlast a hl) (hσ.cons (mem_of_rightOf hr) hℓ)
      (fun l B => Cmp kind (2 * l) (lam (m (seq.length - 1)) * B)) k

theorem SideSys.LC.mem [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {lam m : ℕ → ℕ}
    {kind : Bool} {seq δ δ' : List ι} (hL : Y.LC lam m kind seq δ)
    (hcons : seq <:+: Y.labels) (hδ : Y.Cfg δ) (hδ' : Y.Cfg δ')
    (he : ∀ x, x ∈ δ ↔ x ∈ δ') : Y.LC lam m kind seq δ' := by
  have hml : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y.labels :=
    fun p a hp => hcons.subset (List.mem_of_getElem? hp)
  have hlast : ∀ a, seq.getLast? = some a → a ∈ Y.labels :=
    fun a hl => hml _ a (getLast_getElem? hl)
  have et : ∀ j, j ∈ Y.labels → ∀ a, a ∈ Y.labels →
      Y.slen a (toggle j δ') = Y.slen a (toggle j δ) :=
    fun j hj a ha => slen_mem hY ha (hδ'.tog hj) (hδ.tog hj)
      (fun _ => mem_toggle_congr hδ'.1 hδ.1 (fun y => (he y).symm))
  have e0 : ∀ a, a ∈ Y.labels → Y.slen a δ' = Y.slen a δ :=
    fun a ha => slen_mem hY ha hδ' hδ (fun x => (he x).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a₀ a₁ h0 h1
    rw [e0 _ (hml _ _ h1), et _ (hml _ _ h0) _ (hml _ _ h1)]
    exact hL.c3 a₀ a₁ h0 h1
  · intro p a a' hp ha ha'
    rw [et _ (hml _ _ ha) _ (hml _ _ ha')]
    exact hL.c4 p a a' hp ha ha'
  · intro p a hp hlt ha
    rw [e0 _ (hml _ _ ha)]
    exact hL.c2 p a hp hlt ha
  · intro a hl
    rw [e0 _ (hlast a hl)]
    exact hL.last a hl
  · intro a ℓ hl hr
    rw [et _ (mem_of_rightOf hr) _ (hlast a hl)]
    exact hL.c5 a ℓ hl hr

theorem SideSys.LC.toggle_out [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} {kind : Bool} {seq δ : List ι} (hL : Y.LC lam m kind seq δ)
    (hcons : seq <:+: Y.labels) (htwo : 2 ≤ seq.length) (hδ : Y.Cfg δ) {f : ι}
    (hf : f ∈ Y.labels) (hfs : f ∉ seq) : Y.LC lam m kind seq (toggle f δ) := by
  have hnd := hY.nodup
  obtain ⟨d, hd⟩ := getElem?_of_infix hcons
  have hml : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y.labels :=
    fun p a hp => hcons.subset (List.mem_of_getElem? hp)
  have hne : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ≠ f :=
    fun p a hp e => hfs (by rw [← e]; exact List.mem_of_getElem? hp)
  have hnp : ∀ (p : ℕ) (a : ι), 1 ≤ p → seq[p]? = some a → succOf f Y.labels ≠ some a := by
    intro p a hp ha hs
    obtain ⟨a', ha'⟩ : ∃ c, seq[p - 1]? = some c :=
      ⟨_, List.getElem?_eq_getElem (by have := lt_of_getElem? ha; omega)⟩
    have hs' : succOf a' Y.labels = some a := by
      apply seq_succ hnd hd ha'
      have e : p - 1 + 1 = p := by omega
      rw [e]
      exact ha
    exact hne _ _ ha' (succOf_inj _ hnd hs hs').symm
  have hfδ := hδ.tog hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a₀ a₁ h0 h1
    have h01 : succOf a₀ Y.labels = some a₁ := seq_succ hnd hd h0 h1
    have hadd := slen_add hY (hml 1 a₁ h1) (hml 0 a₀ h0) hf (succOf_ne _ hnd h01)
      (hne 1 a₁ h1).symm (hne 0 a₀ h0) hδ
    have old := hL.c3 a₀ a₁ h0 h1
    omega
  · intro p a a' hp ha ha'
    have hp1 : p - 1 + 1 = p := by omega
    have hs : succOf a' Y.labels = some a := by
      apply seq_succ hnd hd ha'
      rw [hp1]
      exact ha
    have e1 := slen_comm hY (hml _ _ ha') hδ (hml _ _ ha) hf
    have e2 : Y.slen a' (toggle f (toggle a δ)) = Y.slen a' (toggle a δ) :=
      slen_toggle_far hY (hml _ _ ha') hf (hδ.tog (hml _ _ ha)) (hne _ _ ha').symm
        (hnp (p - 1) a' (by omega) ha') (fun h => hne _ _ ha (Option.some.inj (hs.symm.trans h)))
    rw [e1, e2]
    exact hL.c4 p a a' hp ha ha'
  · intro p a hp hlt ha
    obtain ⟨a'', ha''⟩ : ∃ c, seq[p + 1]? = some c := ⟨_, List.getElem?_eq_getElem hlt⟩
    have hs := seq_succ hnd hd ha ha''
    rw [slen_toggle_far hY (hml _ _ ha) hf hδ (hne _ _ ha).symm (hnp p a hp ha)
      (fun h => hne _ _ ha'' (Option.some.inj (hs.symm.trans h)))]
    exact hL.c2 p a hp hlt ha
  · intro a hl
    have hla := getLast_getElem? hl
    have hal := hml _ _ hla
    by_cases hsf : succOf a Y.labels = some f
    · have hr : RightOf Y.labels a f := rightOf_of_getElem? Y.labels _ (hd _ _ hla)
        (getElem?_succ_of_succOf Y.labels _ hnd (hd _ _ hla) hsf)
      exact hL.c5 a f hl hr
    · rw [slen_toggle_far hY hal hf hδ (hne _ _ hla).symm (hnp _ a (by omega) hla) hsf]
      exact hL.last a hl
  · intro a ℓ hl hr
    have hla := getLast_getElem? hl
    have hal := hml _ _ hla
    have hℓl := mem_of_rightOf hr
    obtain ⟨hℓa, hℓp⟩ := rightOf_not_pred hnd (hd _ _ hla) hr
    by_cases hsf : succOf a Y.labels = some f
    · have hrf : RightOf Y.labels a f := rightOf_of_getElem? Y.labels _ (hd _ _ hla)
        (getElem?_succ_of_succOf Y.labels _ hnd (hd _ _ hla) hsf)
      by_cases hℓf : ℓ = f
      · rw [hℓf, slen_toggle_toggle hY hal hδ hf]
        exact hL.last a hl
      · rw [slen_toggle_far hY hal hℓl hfδ hℓa hℓp
          (fun h => hℓf (Option.some.inj (hsf.symm.trans h)).symm)]
        exact hL.c5 a f hl hrf
    · rw [slen_comm hY hal hδ hℓl hf, slen_toggle_far hY hal hf (hδ.tog hℓl) (hne _ _ hla).symm
        (hnp _ a (by omega) hla) hsf]
      exact hL.c5 a ℓ hl hr

theorem SideSys.LC.toggle_zero [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {lam m : ℕ → ℕ} {kind : Bool} {seq δ : List ι} (hL : Y.LC lam m kind seq δ)
    (hcons : seq <:+: Y.labels) (htwo : 2 ≤ seq.length) (hδ : Y.Cfg δ) {a₀ a₁ : ι}
    (h0 : seq[0]? = some a₀) (h1 : seq[1]? = some a₁)
    (heq : Y.slen a₁ (toggle a₀ δ) = Y.slen a₁ δ) : Y.LC lam m kind seq (toggle a₀ δ) := by
  have hnd := hY.nodup
  obtain ⟨d, hd⟩ := getElem?_of_infix hcons
  have hml : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y.labels :=
    fun p a hp => hcons.subset (List.mem_of_getElem? hp)
  have ha₀ := hml 0 a₀ h0
  have ha₁ := hml 1 a₁ h1
  have h01 : succOf a₀ Y.labels = some a₁ := seq_succ hnd hd h0 h1
  have hfar : ∀ (p : ℕ) (a : ι), 2 ≤ p → seq[p]? = some a → ∀ ε, Y.Cfg ε →
      Y.slen a (toggle a₀ ε) = Y.slen a ε := by
    intro p a hp ha ε hε
    apply slen_toggle_far hY (hml _ _ ha) ha₀ hε
    · intro e
      rw [e] at h0
      have := seq_idx_inj hnd hd h0 ha
      omega
    · intro h
      have e := Option.some.inj (h01.symm.trans h)
      rw [e] at h1
      have := seq_idx_inj hnd hd h1 ha
      omega
    · intro h
      have k := getElem?_succ_of_succOf Y.labels (d + p) hnd (hd p a ha) h
      have := nodup_getElem?_inj Y.labels _ _ hnd k (hd 0 a₀ h0)
      omega
  have hkey0 : ∀ (p : ℕ) (a : ι), 1 ≤ p → seq[p]? = some a →
      Y.slen a (toggle a₀ δ) = Y.slen a δ := by
    intro p a hp ha
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · have e : p = 1 := by omega
      rw [e] at ha
      have e' : a = a₁ := Option.some.inj (ha.symm.trans h1)
      rw [e']
      exact heq
    · exact hfar p a hp2 ha δ hδ
  have hkeyx : ∀ (p : ℕ) (a : ι), 1 ≤ p → seq[p]? = some a → ∀ x, x ∈ Y.labels →
      x ≠ a₀ → x ≠ a → Y.slen a (toggle a₀ (toggle x δ)) = Y.slen a (toggle x δ) := by
    intro p a hp ha x hx hx0 hxa
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · have e : p = 1 := by omega
      rw [e] at ha
      have e' : a = a₁ := Option.some.inj (ha.symm.trans h1)
      rw [e'] at hxa ⊢
      have hadd := slen_add hY ha₁ ha₀ hx (succOf_ne _ hnd h01) hxa (Ne.symm hx0) hδ
      omega
    · exact hfar p a hp2 ha _ (hδ.tog hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b₀ b₁ g0 g1
    have e0 : b₀ = a₀ := Option.some.inj (g0.symm.trans h0)
    have e1 : b₁ = a₁ := Option.some.inj (g1.symm.trans h1)
    have e2 := slen_toggle_toggle hY ha₁ hδ ha₀
    rw [e0, e1]
    omega
  · intro p a a' hp ha ha'
    rw [slen_comm hY (hml _ _ ha') hδ (hml _ _ ha) ha₀]
    rw [hkeyx (p - 1) a' (by omega) ha' a (hml _ _ ha)
      (fun e => by rw [e] at ha; have := seq_idx_inj hnd hd ha h0; omega)
      (fun e => by rw [e] at ha; have := seq_idx_inj hnd hd ha ha'; omega)]
    exact hL.c4 p a a' hp ha ha'
  · intro p a hp hlt ha
    rw [hkey0 p a hp ha]
    exact hL.c2 p a hp hlt ha
  · intro a hl
    rw [hkey0 _ a (by omega) (getLast_getElem? hl)]
    exact hL.last a hl
  · intro a ℓ hl hr
    have hla := getLast_getElem? hl
    have hal := hml _ _ hla
    obtain ⟨j, hj, hjl⟩ := rightOf_index hnd (hd _ _ hla) hr
    have hℓ0 : ℓ ≠ a₀ := fun e => by
      rw [e] at hjl
      have := nodup_getElem?_inj _ _ _ hnd hjl (hd 0 a₀ h0)
      omega
    have hℓa : ℓ ≠ a := (rightOf_not_pred hnd (hd _ _ hla) hr).1
    rw [slen_comm hY hal hδ (mem_of_rightOf hr) ha₀,
      hkeyx _ a (by omega) hla ℓ (mem_of_rightOf hr) hℓ0 hℓa]
    exact hL.c5 a ℓ hl hr

theorem SideSys.lc_of_twist [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} (h₁ : Y₁.Ax)
    (hl : Y₂.labels = Y₁.labels) {f : ι} (hf : f ∈ Y₁.labels)
    (htw : ∀ a ∈ Y₁.labels, ∀ γ, Y₁.Cfg γ → Y₂.slen a γ = Y₁.slen a (toggle f γ))
    (hr : ∀ a ∈ Y₁.labels, Y₂.rootOf a = Y₁.rootOf a)
    {lam m : ℕ → ℕ} {kind : Bool} {seq γ : List ι} (hcons : seq <:+: Y₁.labels)
    (hγ : Y₁.Cfg γ) (hL : Y₁.LC lam m kind seq (toggle f γ)) : Y₂.LC lam m kind seq γ := by
  have hml : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y₁.labels :=
    fun p a hp => hcons.subset (List.mem_of_getElem? hp)
  have hlast : ∀ a, seq.getLast? = some a → a ∈ Y₁.labels :=
    fun a hl => hml _ a (getLast_getElem? hl)
  have hT : ∀ a, a ∈ Y₁.labels → ∀ x, x ∈ Y₁.labels →
      Y₂.slen a (toggle x γ) = Y₁.slen a (toggle x (toggle f γ)) := by
    intro a ha x hx
    rw [htw a ha _ (hγ.tog hx)]
    exact slen_comm h₁ ha hγ hf hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a₀ a₁ g0 g1
    rw [htw _ (hml _ _ g1) γ hγ, hT _ (hml _ _ g1) _ (hml _ _ g0)]
    exact hL.c3 a₀ a₁ g0 g1
  · intro p a a' hp ha ha'
    rw [hT _ (hml _ _ ha') _ (hml _ _ ha), hr _ (hml _ _ ha')]
    exact hL.c4 p a a' hp ha ha'
  · intro p a hp hlt ha
    rw [htw _ (hml _ _ ha) γ hγ, hr _ (hml _ _ ha)]
    exact hL.c2 p a hp hlt ha
  · intro a hl
    rw [htw _ (hlast a hl) γ hγ, hr _ (hlast a hl)]
    exact hL.last a hl
  · intro a ℓ hla hr'
    have hr1 : RightOf Y₁.labels a ℓ := by rw [← hl]; exact hr'
    rw [hT _ (hlast a hla) _ (mem_of_rightOf hr1), hr _ (hlast a hla)]
    exact hL.c5 a ℓ hla hr1

theorem SideSys.cand_twist [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} (h₁ : Y₁.Ax) (h₂ : Y₂.Ax)
    (hl : Y₂.labels = Y₁.labels) {f : ι} (hf : f ∈ Y₁.labels)
    (htw : ∀ a ∈ Y₁.labels, ∀ γ, Y₁.Cfg γ → Y₂.slen a γ = Y₁.slen a (toggle f γ))
    (hr : ∀ a ∈ Y₁.labels, Y₂.rootOf a = Y₁.rootOf a)
    {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ι} (h : Y₁.Cand lam m kind seq σ)
    {a₀ a₁ : ι} (h0 : seq[0]? = some a₀) (h1 : seq[1]? = some a₁)
    (hE : Y₂.EssNonIso a₀ a₁) :
    ∃ σ', Y₂.Cand lam m kind seq σ' ∧ (a₁ ∈ σ' ↔ (a₁ ∈ σ ↔ a₁ ≠ f)) := by
  have hnd := h₁.nodup
  have hcons := h.common.consecutive
  have htwo := h.common.two
  have hσ : Y₁.Cfg σ := ⟨h.common.nodup, fun c hc => hcons.subset (h.common.sub c hc)⟩
  have hml : ∀ (p : ℕ) (a : ι), seq[p]? = some a → a ∈ Y₁.labels :=
    fun p a hp => hcons.subset (List.mem_of_getElem? hp)
  have ha₀ := hml 0 a₀ h0
  have ha₁ := hml 1 a₁ h1
  obtain ⟨d, hd⟩ := getElem?_of_infix hcons
  have h01 : succOf a₀ Y₁.labels = some a₁ := seq_succ hnd hd h0 h1
  have hcons₂ : seq <:+: Y₂.labels := by rw [hl]; exact hcons
  have hc1 : ∀ b₀ b₁, seq[0]? = some b₀ → seq[1]? = some b₁ → Y₂.EssNonIso b₀ b₁ := by
    intro b₀ b₁ g0 g1
    rw [Option.some.inj (g0.symm.trans h0), Option.some.inj (g1.symm.trans h1)]
    exact hE
  obtain ⟨hL, htie⟩ := h.lc h₁
  have T2 : ∀ γ, Y₁.Cfg γ → Y₂.slen a₁ γ = Y₁.slen a₁ (toggle f γ) :=
    fun γ hγ => htw a₁ ha₁ γ hγ
  have mk : ∀ σ', Y₁.Cfg σ' → (∀ a ∈ σ', a ∈ seq) → Y₁.LC lam m kind seq (toggle f σ') →
      (Y₂.slen a₁ (toggle a₀ σ') = Y₂.slen a₁ σ' → a₀ ∉ σ') →
      Y₂.Cand lam m kind seq σ' := by
    intro σ' hσ' hsub hL' htie'
    apply cand_of_lc h₂ hcons₂ htwo hsub hσ'.1 hc1 (lc_of_twist h₁ hl hf htw hr hcons hσ' hL')
    intro b₀ b₁ g0 g1
    rw [Option.some.inj (g0.symm.trans h0), Option.some.inj (g1.symm.trans h1)]
    exact htie'
  by_cases hfs : f ∈ seq
  · by_cases hz : f = a₀ ∧ Y₁.slen a₁ (toggle a₀ σ) = Y₁.slen a₁ σ
    · obtain ⟨hfa, heq⟩ := hz
      refine ⟨σ, mk σ hσ h.common.sub ?_ ?_, ?_⟩
      · rw [hfa]
        exact hL.toggle_zero h₁ hcons htwo hσ h0 h1 heq
      · intro _
        exact htie a₀ a₁ h0 h1 heq
      · have : a₁ ≠ f := by rw [hfa]; exact (succOf_ne _ hnd h01).symm
        simp [this]
    · refine ⟨toggle f σ, mk (toggle f σ) (hσ.tog hf) ?_ ?_ ?_, ?_⟩
      · intro a ha
        rcases mem_of_mem_toggle ha with e | ha'
        · rw [e]
          exact hfs
        · exact h.common.sub a ha'
      · exact hL.mem h₁ hcons hσ ((hσ.tog hf).tog hf) (fun x => (mem_toggle_toggle hσ.1).symm)
      · intro e
        rw [T2 _ ((hσ.tog hf).tog ha₀), T2 _ (hσ.tog hf)] at e
        have e1 : Y₁.slen a₁ (toggle f (toggle a₀ (toggle f σ))) = Y₁.slen a₁ (toggle a₀ σ) := by
          apply slen_mem h₁ ha₁ (((hσ.tog hf).tog ha₀).tog hf) (hσ.tog ha₀)
          intro x
          rw [mem_toggle_iff (toggle_nodup (toggle_nodup hσ.1)),
            mem_toggle_iff (toggle_nodup hσ.1), mem_toggle_iff hσ.1, mem_toggle_iff hσ.1]
          tauto
        have e2 := slen_toggle_toggle h₁ ha₁ hσ hf
        have e3 : Y₁.slen a₁ (toggle a₀ σ) = Y₁.slen a₁ σ := by omega
        by_cases hfa : f = a₀
        · exact absurd ⟨hfa, e3⟩ hz
        · rw [mem_toggle_of_ne (Ne.symm hfa)]
          exact htie a₀ a₁ h0 h1 e3
      · rw [mem_toggle_iff hσ.1]
        tauto
  · have hfa₁ : f ≠ a₁ := fun e => hfs (by rw [e]; exact List.mem_of_getElem? h1)
    have hfa₀ : f ≠ a₀ := fun e => hfs (by rw [e]; exact List.mem_of_getElem? h0)
    refine ⟨σ, mk σ hσ h.common.sub (hL.toggle_out h₁ hcons htwo hσ hf hfs) ?_, ?_⟩
    · intro e
      rw [T2 _ (hσ.tog ha₀), T2 _ hσ] at e
      have hadd := slen_add h₁ ha₁ ha₀ hf (succOf_ne _ hnd h01) hfa₁ (Ne.symm hfa₀) hσ
      have e1 := slen_comm h₁ ha₁ hσ hf ha₀
      exact htie a₀ a₁ h0 h1 (by omega)
    · simp [Ne.symm hfa₁]

theorem SideSys.ess_of_hasSeq [DecidableEq ι] {Y : SideSys ι α} {lam m : ℕ → ℕ}
    {kind : Bool} {a q : ι} {s : Bool} (h : Y.HasSeq lam m kind a q s) : Y.EssNonIso a q := by
  obtain ⟨seq, σ, hc, h0, h1, -⟩ := h
  exact hc.common.c1 a q h0 h1

theorem SideSys.hasSeq_twist [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} (h₁ : Y₁.Ax) (h₂ : Y₂.Ax)
    (hl : Y₂.labels = Y₁.labels) {f : ι} (hf : f ∈ Y₁.labels)
    (htw : ∀ a ∈ Y₁.labels, ∀ γ, Y₁.Cfg γ → Y₂.slen a γ = Y₁.slen a (toggle f γ))
    (hr : ∀ a ∈ Y₁.labels, Y₂.rootOf a = Y₁.rootOf a)
    {lam m : ℕ → ℕ} {kind : Bool} {a q : ι} {s : Bool}
    (h : Y₁.HasSeq lam m kind a q s) (hE : Y₂.EssNonIso a q) :
    Y₂.HasSeq lam m kind a q (if q = f then !s else s) := by
  obtain ⟨seq, σ, hc, h0, h1, hs⟩ := h
  obtain ⟨σ', hc', hq⟩ := cand_twist h₁ h₂ hl hf htw hr hc h0 h1 hE
  refine ⟨seq, σ', hc', h0, h1, ?_⟩
  rw [hq, hs]
  by_cases hqf : q = f
  · rw [if_pos hqf]
    cases s <;> simp [hqf]
  · rw [if_neg hqf]
    simp [hqf]

theorem SideSys.shift_twist [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {β : List ι}
    (hβ : Y.Cfg β) {f : ι} (hf : f ∈ Y.labels) :
    (∀ a ∈ Y.labels, ∀ γ, Y.Cfg γ →
      (Y.shift (toggle f β)).slen a γ = (Y.shift β).slen a (toggle f γ)) ∧
    (∀ a ∈ Y.labels, ∀ γ, Y.Cfg γ →
      (Y.shift β).slen a γ = (Y.shift (toggle f β)).slen a (toggle f γ)) ∧
    (∀ a ∈ Y.labels, (Y.shift (toggle f β)).rootOf a = (Y.shift β).rootOf a) := by
  refine ⟨fun a ha γ hγ => shift_toggle_slen hY hβ hf ha hγ, fun a ha γ hγ => ?_,
    fun a ha => by rw [shift_root hY (hβ.tog hf) ha, shift_root hY hβ ha]⟩
  rw [shift_toggle_slen hY hβ hf ha (hγ.tog hf)]
  exact (slen_toggle_toggle (hY.shift hβ) ha hγ hf).symm

theorem SideSys.hasSeq_shift_toggle [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {f : ι} (hf : f ∈ Y.labels) {lam m : ℕ → ℕ}
    {kind : Bool} {a q : ι} {s : Bool}
    (hE : (Y.shift β).EssNonIso a q ↔ (Y.shift (toggle f β)).EssNonIso a q) :
    (Y.shift β).HasSeq lam m kind a q s ↔
      (Y.shift (toggle f β)).HasSeq lam m kind a q (if q = f then !s else s) := by
  obtain ⟨t1, t2, t3⟩ := shift_twist hY hβ hf
  have A₁ := hY.shift hβ
  have A₂ := hY.shift (hβ.tog hf)
  constructor
  · intro h
    exact hasSeq_twist A₁ A₂ rfl hf t1 t3 h (hE.mp (ess_of_hasSeq h))
  · intro h
    have h' := hasSeq_twist A₂ A₁ rfl hf t2 (fun a ha => (t3 a ha).symm) h
      (hE.mpr (ess_of_hasSeq h))
    by_cases hqf : q = f
    · rw [if_pos hqf, if_pos hqf, Bool.not_not] at h'
      exact h'
    · rw [if_neg hqf, if_neg hqf] at h'
      exact h'

theorem SideSys.hasSeq_rev_shift_toggle [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {f : ι} (hf : f ∈ Y.labels) {lam m : ℕ → ℕ}
    {kind : Bool} {a p : ι} {s : Bool}
    (hE : (Y.shift β).EssNonIso a p ↔ (Y.shift (toggle f β)).EssNonIso a p) :
    (Y.shift β).rev.HasSeq lam m kind a p s ↔
      (Y.shift (toggle f β)).rev.HasSeq lam m kind a p (if p = f then !s else s) := by
  obtain ⟨t1, t2, t3⟩ := shift_twist hY hβ hf
  have A₁ := (hY.shift hβ).rev
  have A₂ := (hY.shift (hβ.tog hf)).rev
  have hf' : f ∈ (Y.shift β).rev.labels := SideSys.mem_rev_of_mem hf
  have r1 : ∀ a ∈ (Y.shift β).rev.labels, ∀ γ, (Y.shift β).rev.Cfg γ →
      (Y.shift (toggle f β)).rev.slen a γ = (Y.shift β).rev.slen a (toggle f γ) :=
    fun a ha γ hγ => t1 a (SideSys.mem_of_mem_rev ha) γ (cfg_rev hγ)
  have r2 : ∀ a ∈ (Y.shift (toggle f β)).rev.labels, ∀ γ, (Y.shift (toggle f β)).rev.Cfg γ →
      (Y.shift β).rev.slen a γ = (Y.shift (toggle f β)).rev.slen a (toggle f γ) :=
    fun a ha γ hγ => t2 a (SideSys.mem_of_mem_rev ha) γ (cfg_rev hγ)
  have r3 : ∀ a ∈ (Y.shift β).rev.labels,
      (Y.shift (toggle f β)).rev.rootOf a = (Y.shift β).rev.rootOf a :=
    fun a ha => t3 a (SideSys.mem_of_mem_rev ha)
  constructor
  · intro h
    exact hasSeq_twist A₁ A₂ rfl hf' r1 r3 h (hE.mp (ess_of_hasSeq (Y := (Y.shift β).rev) h))
  · intro h
    have h' := hasSeq_twist A₂ A₁ rfl hf' r2 (fun a ha => (r3 a ha).symm) h
      (hE.mpr (ess_of_hasSeq (Y := (Y.shift (toggle f β)).rev) h))
    by_cases hqf : p = f
    · rw [if_pos hqf, if_pos hqf, Bool.not_not] at h'
      exact h'
    · rw [if_neg hqf, if_neg hqf] at h'
      exact h'

theorem foldr_toggle_nodup [DecidableEq ι] {ε : List ι} (hε : ε.Nodup) :
    ∀ L : List ι, (L.foldr toggle ε).Nodup := by
  intro L
  induction L with
  | nil => exact hε
  | cons c L ih => exact toggle_nodup ih

theorem SideSys.Cfg.foldr_toggle [DecidableEq ι] {Y : SideSys ι α} {ε : List ι}
    (hε : Y.Cfg ε) : ∀ L : List ι, (∀ c ∈ L, c ∈ Y.labels) → Y.Cfg (L.foldr toggle ε) := by
  intro L
  induction L with
  | nil => intro _; exact hε
  | cons c L ih =>
    intro hL
    exact (ih (fun d hd => hL d (List.mem_cons_of_mem _ hd))).tog (hL c (by simp))

theorem mem_foldr_toggle [DecidableEq ι] {ε : List ι} (hε : ε.Nodup) :
    ∀ L : List ι, L.Nodup → ∀ x, x ∈ L.foldr toggle ε ↔ ¬ (x ∈ L ↔ x ∈ ε) := by
  intro L
  induction L with
  | nil => intro _ x; simp
  | cons c L ih =>
    intro hL x
    obtain ⟨hc, hL'⟩ := List.nodup_cons.mp hL
    show x ∈ toggle c (L.foldr toggle ε) ↔ _
    rw [mem_toggle_iff (foldr_toggle_nodup hε L), ih hL' x, List.mem_cons]
    by_cases hx : x = c
    · have hxL : x ∉ L := by rw [hx]; exact hc
      tauto
    · tauto

theorem SideSys.toggle_change_iff_one [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {t u y : ι} (ht : t ∈ Y.labels) (hu : u ∈ Y.labels) (hy : y ∈ Y.labels) (hut : u ≠ t)
    (hyt : y ≠ t) {ε : List ι} (hε : Y.Cfg ε) :
    (Y.slen t (toggle u (toggle y ε)) = Y.slen t (toggle y ε) ↔
      Y.slen t (toggle u ε) = Y.slen t ε) := by
  by_cases hyu : y = u
  · rw [hyu, slen_toggle_toggle hY ht hε hu]
    exact eq_comm
  · have := slen_add hY ht hu hy hut hyt (fun e => hyu e.symm) hε
    constructor <;> intro h <;> omega

theorem SideSys.toggle_change_iff_foldr [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {t u : ι} (ht : t ∈ Y.labels) (hu : u ∈ Y.labels) (hut : u ≠ t) :
    ∀ L : List ι, (∀ c ∈ L, c ∈ Y.labels ∧ c ≠ t) → ∀ ε, Y.Cfg ε →
      (Y.slen t (toggle u (L.foldr toggle ε)) = Y.slen t (L.foldr toggle ε) ↔
        Y.slen t (toggle u ε) = Y.slen t ε) := by
  intro L
  induction L with
  | nil => intro _ ε _; exact Iff.rfl
  | cons c L ih =>
    intro hL ε hε
    have hL' : ∀ d ∈ L, d ∈ Y.labels ∧ d ≠ t := fun d hd => hL d (List.mem_cons_of_mem _ hd)
    have hF := hε.foldr_toggle L (fun d hd => (hL' d hd).1)
    have hc := hL c (by simp)
    exact (toggle_change_iff_one hY ht hu hc.1 hut hc.2 hF).trans (ih hL' ε hε)

theorem SideSys.toggle_change_iff [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {t u : ι} (ht : t ∈ Y.labels) (hu : u ∈ Y.labels) (hut : u ≠ t) {δ δ' : List ι}
    (hδ : Y.Cfg δ) (hδ' : Y.Cfg δ') (h0 : t ∈ δ ↔ t ∈ δ') :
    (Y.slen t (toggle u δ) = Y.slen t δ ↔ Y.slen t (toggle u δ') = Y.slen t δ') := by
  have hL := hδ.symm hδ'
  have hF := hδ.foldr_toggle (symmDiffL δ δ') hL.2
  have hmem : ∀ x, x ∈ (symmDiffL δ δ').foldr toggle δ ↔ x ∈ δ' := by
    intro x
    rw [mem_foldr_toggle hδ.1 _ hL.1 x, mem_symmDiffL]
    tauto
  have e1 : Y.slen t ((symmDiffL δ δ').foldr toggle δ) = Y.slen t δ' :=
    slen_mem hY ht hF hδ' hmem
  have e2 : Y.slen t (toggle u ((symmDiffL δ δ').foldr toggle δ)) = Y.slen t (toggle u δ') :=
    slen_mem hY ht (hF.tog hu) (hδ'.tog hu) (fun _ => mem_toggle_congr hF.1 hδ'.1 hmem)
  have hside : ∀ c ∈ symmDiffL δ δ', c ∈ Y.labels ∧ c ≠ t := by
    intro c hc
    refine ⟨hL.2 c hc, fun e => ?_⟩
    rw [e, mem_symmDiffL] at hc
    exact hc h0
  have key := toggle_change_iff_foldr hY ht hu hut (symmDiffL δ δ') hside δ hδ
  rw [e1, e2] at key
  exact key.symm

theorem xor_swap_iff (A B C : Prop) : ¬ (A ↔ ¬ (B ↔ C)) ↔ ¬ (B ↔ ¬ (A ↔ C)) := by
  tauto

theorem exists_two_choice [DecidableEq ι] {a f : ι} (haf : a ≠ f) (P Q : Prop) :
    ∃ ρ : List ι, ρ.Nodup ∧ (∀ x ∈ ρ, x = a ∨ x = f) ∧ (a ∈ ρ ↔ P) ∧ (f ∈ ρ ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q
  · exact ⟨[a, f], by simp [haf], by simp, by simp [hP], by simp [hQ]⟩
  · refine ⟨[a], by simp, by simp, by simp [hP], ?_⟩
    simp only [List.mem_singleton]
    exact ⟨fun e => absurd e.symm haf, fun h => absurd h hQ⟩
  · refine ⟨[f], by simp, by simp, ?_, by simp [hQ]⟩
    simp only [List.mem_singleton]
    exact ⟨fun e => absurd e haf, fun h => absurd h hP⟩
  · exact ⟨[], by simp, by simp, by simp [hP], by simp [hQ]⟩

theorem SideSys.ne_of_adj [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {a f : ι}
    (hadj : succOf a Y.labels = some f ∨ succOf f Y.labels = some a) : a ≠ f := by
  rcases hadj with h | h
  · exact succOf_ne _ hY.nodup h
  · exact (succOf_ne _ hY.nodup h).symm

theorem SideSys.adj_mem [DecidableEq ι] {Y : SideSys ι α} {a c : ι}
    (h : succOf a Y.labels = some c ∨ succOf c Y.labels = some a) : c ∈ Y.labels :=
  h.elim (fun h => succOf_mem _ h) (fun h => succOf_mem_self _ h)

theorem SideSys.adj_mem_self [DecidableEq ι] {Y : SideSys ι α} {a c : ι}
    (h : succOf a Y.labels = some c ∨ succOf c Y.labels = some a) : a ∈ Y.labels :=
  h.elim (fun h => succOf_mem_self _ h) (fun h => succOf_mem _ h)

theorem SideSys.ess_clause_of_change [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {t u : ι} (ht : t ∈ Y.labels) (hu : u ∈ Y.labels)
    (htu : t ≠ u) {γ : List ι} (hγ : Y.Cfg γ) (c : Y.slen t (toggle u γ) ≠ Y.slen t γ) :
    ∃ ρ : List ι, ρ.Nodup ∧ (∀ x ∈ ρ, x = t ∨ x = u) ∧
      ∃ z z' B B', (Y.shift β).Side ρ t z B ∧ (Y.shift β).Side (toggle u ρ) t z' B' ∧
        z ≠ z' := by
  obtain ⟨ρ, nρ, sρ, htρ, -⟩ := exists_two_choice htu (¬ (t ∈ β ↔ t ∈ γ)) False
  have hρ : Y.Cfg ρ :=
    ⟨nρ, fun c hc => (sρ c hc).elim (fun e => by rw [e]; exact ht) (fun e => by rw [e]; exact hu)⟩
  have A := hY.shift hβ
  have hD := hβ.symm hρ
  have mt : t ∈ symmDiffL β ρ ↔ t ∈ γ := by
    rw [mem_symmDiffL, htρ]
    tauto
  have s0 : (Y.shift β).slen t ρ = Y.slen t (symmDiffL β ρ) := shift_slen hY hβ ht hρ
  have s1 : (Y.shift β).slen t (toggle u ρ) = Y.slen t (toggle u (symmDiffL β ρ)) := by
    rw [shift_slen hY hβ ht (hρ.tog hu)]
    apply slen_mem hY ht (hβ.symm (hρ.tog hu)) (hD.tog hu)
    intro x
    rw [mem_symmDiffL, mem_toggle_iff hρ.1, mem_toggle_iff hD.1, mem_symmDiffL]
    exact xor_swap_iff _ _ _
  have d : Y.slen t (toggle u (symmDiffL β ρ)) ≠ Y.slen t (symmDiffL β ρ) := fun e =>
    c ((toggle_change_iff hY ht hu (Ne.symm htu) hD hγ mt).mp e)
  obtain ⟨z, B, s⟩ := A.exists_side ht hρ.1
  obtain ⟨z', B', s'⟩ := A.exists_side ht (hρ.tog hu).1
  refine ⟨ρ, nρ, sρ, z, z', B, B', s, s', fun e => d ?_⟩
  rw [← s1, ← s0, slen_eq A ht (hρ.tog hu) s', slen_eq A ht hρ s, e]

theorem SideSys.essNonIso_of_change [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {a f : ι} (ha : a ∈ Y.labels) (hf : f ∈ Y.labels)
    (haf : a ≠ f) {γ : List ι} (hγ : Y.Cfg γ) (c : Y.slen a (toggle f γ) ≠ Y.slen a γ) :
    (Y.shift β).EssNonIso a f := by
  obtain ⟨ρ, nρ, sρ, h⟩ := ess_clause_of_change hY hβ ha hf haf hγ c
  exact ⟨ρ, nρ, sρ, Or.inr h⟩

def SideSys.EssStable [DecidableEq ι] (Y : SideSys ι α) (β : List ι) (f a : ι) : Prop :=
  ∀ x, (succOf a Y.labels = some x ∨ succOf x Y.labels = some a) →
    ((Y.shift β).EssNonIso a x ↔ (Y.shift (toggle f β)).EssNonIso a x)

def SideSys.IsoInert [DecidableEq ι] (Y : SideSys ι α) (β : List ι) (f a : ι) : Prop :=
  (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
    ¬ (Y.shift β).EssNonIso a f →
    ∀ (γ : List ι) (z z' : List α) (B B' : ℕ), Y.Cfg γ → Y.Side γ a z B →
      Y.Side (toggle f γ) a z' B' → z.length = z'.length

theorem SideSys.isoInert [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {β : List ι}
    (hβ : Y.Cfg β) (f a : ι) : Y.IsoInert β f a := by
  intro hadj hne γ z z' B B' hγ hz hz'
  have haf := ne_of_adj hY hadj
  have ha : a ∈ Y.labels := adj_mem_self hadj
  have hf : f ∈ Y.labels := adj_mem hadj
  rw [← slen_eq hY ha hγ hz, ← slen_eq hY ha (hγ.tog hf) hz']
  by_contra hc
  exact hne (essNonIso_of_change hY hβ ha hf haf hγ (fun e => hc e.symm))

theorem SideSys.admSide_transfer [DecidableEq ι] {Y₁ Y₂ : SideSys ι α}
    (hl : Y₂.labels = Y₁.labels) {lam m : ℕ → ℕ} {a f : ι}
    (hcert : ∀ q, succOf a Y₁.labels = some q → ∀ s, Y₁.CertR lam m a q s →
      Y₂.CertR lam m a q (if q = f then !s else s))
    (hess : ∀ q, succOf a Y₁.labels = some q → (Y₁.EssNonIso a q ↔ Y₂.EssNonIso a q))
    {γ γ' : List ι}
    (g1 : ∀ q, succOf a Y₁.labels = some q → q ≠ f → (q ∈ γ' ↔ q ∈ γ))
    (g2 : succOf a Y₁.labels = some f → Y₁.EssNonIso a f → (f ∈ γ' ↔ f ∉ γ))
    (g3 : succOf a Y₁.labels = some f → ¬ Y₁.EssNonIso a f → (f ∈ γ' ↔ f ∈ γ))
    (hA : Y₁.AdmSide lam m a γ) : Y₂.AdmSide lam m a γ' := by
  intro q hq
  rw [hl] at hq
  obtain ⟨hin, hout⟩ := hA q hq
  by_cases hqf : q = f
  · rw [← hqf] at g2 g3
    by_cases he : Y₁.EssNonIso a q
    · have hmq := g2 hq he
      constructor
      · intro hm
        have hn : q ∉ γ := hmq.mp hm
        refine ⟨(hess q hq).mp he, ?_⟩
        have := hcert q hq false (hout hn he)
        rw [if_pos hqf] at this
        exact this
      · intro hm _
        have hn : q ∈ γ := by
          by_contra hc
          exact hm (hmq.mpr hc)
        have := hcert q hq true (hin hn).2
        rw [if_pos hqf] at this
        exact this
    · have hmq := g3 hq he
      constructor
      · intro hm
        exact absurd (hin (hmq.mp hm)).1 he
      · intro _ he'
        exact absurd ((hess q hq).mpr he') he
  · have hmq := g1 q hq hqf
    have hc : ∀ s, Y₁.CertR lam m a q s → Y₂.CertR lam m a q s := fun s h => by
      have := hcert q hq s h
      rw [if_neg hqf] at this
      exact this
    constructor
    · intro hm
      obtain ⟨e1, e2⟩ := hin (hmq.mp hm)
      exact ⟨(hess q hq).mp e1, hc true e2⟩
    · intro hm he'
      exact hc false (hout (fun h => hm (hmq.mpr h)) ((hess q hq).mpr he'))

theorem SideSys.adm_shift_toggle [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {f a : ι} (hf : f ∈ Y.labels) (hE : Y.EssStable β f a)
    {lam m : ℕ → ℕ} {γ γ' : List ι} (hA : (Y.shift β).Adm lam m a γ)
    (hγ' : Y.Cfg γ') (haγ' : a ∉ γ')
    (g1 : ∀ x, (succOf a Y.labels = some x ∨ succOf x Y.labels = some a) → x ≠ f →
      (x ∈ γ' ↔ x ∈ γ))
    (g2 : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      (Y.shift β).EssNonIso a f → (f ∈ γ' ↔ f ∉ γ))
    (g3 : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      ¬ (Y.shift β).EssNonIso a f → (f ∈ γ' ↔ f ∈ γ)) :
    (Y.shift (toggle f β)).Adm lam m a γ' := by
  obtain ⟨-, -, -, hR, hL⟩ := hA
  have rv : ∀ p, succOf a (Y.shift β).rev.labels = some p → succOf p Y.labels = some a :=
    fun p hp => (succOf_reverse (l := Y.labels) hY.nodup).mp hp
  refine ⟨hγ'.1, hγ'.2, haγ', ?_, ?_⟩
  · exact admSide_transfer (Y₁ := Y.shift β) (Y₂ := Y.shift (toggle f β)) (f := f) rfl
      (fun q hq s h => (hasSeq_shift_toggle hY hβ hf (hE q (Or.inl hq))).mp h)
      (fun q hq => hE q (Or.inl hq)) (fun q hq hqf => g1 q (Or.inl hq) hqf)
      (fun h he => g2 (Or.inl h) he) (fun h he => g3 (Or.inl h) he) hR
  · exact admSide_transfer (Y₁ := (Y.shift β).rev) (Y₂ := (Y.shift (toggle f β)).rev) (f := f)
      rfl (fun p hp s h => (hasSeq_rev_shift_toggle hY hβ hf (hE p (Or.inr (rv p hp)))).mp h)
      (fun p hp => hE p (Or.inr (rv p hp))) (fun p hp hpf => g1 p (Or.inr (rv p hp)) hpf)
      (fun h he => g2 (Or.inr (rv f h)) he) (fun h he => g3 (Or.inr (rv f h)) he) hL

theorem SideSys.adm_len_transfer [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {f a : ι} (hf : f ∈ Y.labels) (ha : a ∈ Y.labels)
    (hfa : f ≠ a) (hE : Y.EssStable β f a)
    (hiso : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      ¬ (Y.shift β).EssNonIso a f → ∀ γ, Y.Cfg γ → Y.slen a (toggle f γ) = Y.slen a γ)
    {lam m : ℕ → ℕ} {γ : List ι} (hA : (Y.shift β).Adm lam m a γ) :
    ∃ γ', (Y.shift (toggle f β)).Adm lam m a γ' ∧
      (Y.shift (toggle f β)).slen a γ' = (Y.shift β).slen a γ ∧
      (Y.shift (toggle f β)).slen a (a :: γ') = (Y.shift β).slen a (a :: γ) := by
  have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
  have haγ : a ∉ γ := hA.2.2.1
  have A₁ := hY.shift hβ
  by_cases hC : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) ∧
      (Y.shift β).EssNonIso a f
  · have haγ' : a ∉ toggle f γ := fun h => haγ ((mem_toggle_of_ne (Ne.symm hfa)).mp h)
    refine ⟨toggle f γ, adm_shift_toggle hY hβ hf hE hA (hγ.tog hf) haγ'
      (fun x _ hxf => mem_toggle_of_ne hxf) (fun _ _ => mem_toggle_self hγ.1)
      (fun _ hne => absurd hC.2 hne), ?_, ?_⟩
    · rw [shift_toggle_slen hY hβ hf ha (hγ.tog hf)]
      exact slen_toggle_toggle A₁ ha hγ hf
    · rw [shift_toggle_slen hY hβ hf ha ((hγ.tog hf).cons ha haγ')]
      apply slen_mem A₁ ha (((hγ.tog hf).cons ha haγ').tog hf) (hγ.cons ha haγ)
      intro x
      have hxa : x = a → ¬ x = f := fun h1 h2 => hfa (h2.symm.trans h1)
      rw [mem_toggle_iff (List.nodup_cons.mpr ⟨haγ', toggle_nodup hγ.1⟩), List.mem_cons,
        List.mem_cons, mem_toggle_iff hγ.1]
      tauto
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
    refine ⟨γ, adm_shift_toggle hY hβ hf hE hA hγ haγ (fun _ _ _ => Iff.rfl)
      (fun hadj he => absurd ⟨hadj, he⟩ hC) (fun _ _ => Iff.rfl), ?_, ?_⟩
    · rw [shift_toggle_slen hY hβ hf ha hγ]
      exact hD γ hγ
    · rw [shift_toggle_slen hY hβ hf ha (hγ.cons ha haγ)]
      exact hD _ (hγ.cons ha haγ)

theorem SideSys.lenUV_transfer [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {f a : ι} (hf : f ∈ Y.labels) (ha : a ∈ Y.labels)
    (hfa : f ≠ a) (hE : Y.EssStable β f a)
    (hiso : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      ¬ (Y.shift β).EssNonIso a f → ∀ γ, Y.Cfg γ → Y.slen a (toggle f γ) = Y.slen a γ)
    {lam m : ℕ → ℕ} :
    (∀ N, (Y.shift β).LenU lam m a N → (Y.shift (toggle f β)).LenU lam m a N) ∧
    (∀ N, (Y.shift β).LenV lam m a N → (Y.shift (toggle f β)).LenV lam m a N) := by
  have A₁ := hY.shift hβ
  have A₂ := hY.shift (hβ.tog hf)
  constructor
  · rintro N ⟨γ, z, B, hA, hz, hN⟩
    have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
    obtain ⟨γ', hA', e1, -⟩ := adm_len_transfer hY hβ hf ha hfa hE hiso hA
    have hγ' : Y.Cfg γ' := ⟨hA'.1, hA'.2.1⟩
    obtain ⟨z', B', hz'⟩ := A₂.exists_side ha hγ'.1
    refine ⟨γ', z', B', hA', hz', ?_⟩
    rw [← slen_eq A₂ ha hγ' hz', e1, slen_eq A₁ ha hγ hz, hN]
  · rintro N ⟨γ, z, B, hA, hz, hN⟩
    have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
    obtain ⟨γ', hA', -, e2⟩ := adm_len_transfer hY hβ hf ha hfa hE hiso hA
    have hγ' : Y.Cfg γ' := ⟨hA'.1, hA'.2.1⟩
    have c' := hγ'.cons ha hA'.2.2.1
    obtain ⟨z', B', hz'⟩ := A₂.exists_side ha c'.1
    refine ⟨γ', z', B', hA', hz', ?_⟩
    rw [← slen_eq A₂ ha c' hz', e2, slen_eq A₁ ha (hγ.cons ha hA.2.2.1) hz, hN]

theorem SideSys.lenUV_shift_toggle [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {f a : ι} (hf : f ∈ Y.labels) (ha : a ∈ Y.labels)
    (hfa : f ≠ a) (hE : Y.EssStable β f a)
    (hiso : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      ¬ (Y.shift β).EssNonIso a f → ∀ γ, Y.Cfg γ → Y.slen a (toggle f γ) = Y.slen a γ)
    {lam m : ℕ → ℕ} :
    (Y.shift (toggle f β)).LenU lam m a = (Y.shift β).LenU lam m a ∧
      (Y.shift (toggle f β)).LenV lam m a = (Y.shift β).LenV lam m a := by
  have hE' : Y.EssStable (toggle f β) f a := by
    intro x hx
    rw [shift_toggle_toggle Y hβ.1 f]
    exact (hE x hx).symm
  have hiso' : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
      ¬ (Y.shift (toggle f β)).EssNonIso a f → ∀ γ, Y.Cfg γ →
        Y.slen a (toggle f γ) = Y.slen a γ :=
    fun hadj hne => hiso hadj (fun he => hne ((hE f hadj).mp he))
  obtain ⟨u1, v1⟩ := lenUV_transfer hY hβ hf ha hfa hE hiso (lam := lam) (m := m)
  obtain ⟨u2, v2⟩ := lenUV_transfer hY (hβ.tog hf) hf ha hfa hE' hiso' (lam := lam) (m := m)
  rw [shift_toggle_toggle Y hβ.1 f] at u2 v2
  exact ⟨funext fun N => propext ⟨u2 N, u1 N⟩, funext fun N => propext ⟨v2 N, v1 N⟩⟩

theorem SideSys.lenUV_shift_toggle_self [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {a : ι} (ha : a ∈ Y.labels) (hE : Y.EssStable β a a)
    {lam m : ℕ → ℕ} :
    (Y.shift (toggle a β)).LenU lam m a = (Y.shift β).LenV lam m a ∧
      (Y.shift (toggle a β)).LenV lam m a = (Y.shift β).LenU lam m a := by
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
  have L1 : ∀ γ, Y.Cfg γ → a ∉ γ →
      (Y.shift (toggle a β)).slen a γ = (Y.shift β).slen a (a :: γ) := by
    intro γ hγ haγ
    rw [shift_toggle_slen hY hβ ha ha hγ]
    have e : toggle a γ = a :: γ := by simp [toggle, haγ]
    rw [e]
  have L2 : ∀ γ, Y.Cfg γ → a ∉ γ →
      (Y.shift (toggle a β)).slen a (a :: γ) = (Y.shift β).slen a γ := by
    intro γ hγ haγ
    rw [shift_toggle_slen hY hβ ha ha (hγ.cons ha haγ)]
    have e : toggle a (a :: γ) = γ := by simp [toggle]
    rw [e]
  constructor
  · funext N
    apply propext
    constructor
    · rintro ⟨γ, z, B, hA, hz, hN⟩
      have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
      have c := hγ.cons ha hA.2.2.1
      obtain ⟨z', B', hz'⟩ := A₁.exists_side ha c.1
      refine ⟨γ, z', B', adm2 γ hA, hz', ?_⟩
      rw [← slen_eq A₁ ha c hz', ← L1 γ hγ hA.2.2.1, slen_eq A₂ ha hγ hz, hN]
    · rintro ⟨γ, z, B, hA, hz, hN⟩
      have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
      have c := hγ.cons ha hA.2.2.1
      obtain ⟨z', B', hz'⟩ := A₂.exists_side ha hγ.1
      refine ⟨γ, z', B', adm1 γ hA, hz', ?_⟩
      rw [← slen_eq A₂ ha hγ hz', L1 γ hγ hA.2.2.1, slen_eq A₁ ha c hz, hN]
  · funext N
    apply propext
    constructor
    · rintro ⟨γ, z, B, hA, hz, hN⟩
      have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
      have c := hγ.cons ha hA.2.2.1
      obtain ⟨z', B', hz'⟩ := A₁.exists_side ha hγ.1
      refine ⟨γ, z', B', adm2 γ hA, hz', ?_⟩
      rw [← slen_eq A₁ ha hγ hz', ← L2 γ hγ hA.2.2.1, slen_eq A₂ ha c hz, hN]
    · rintro ⟨γ, z, B, hA, hz, hN⟩
      have hγ : Y.Cfg γ := ⟨hA.1, hA.2.1⟩
      have c := hγ.cons ha hA.2.2.1
      obtain ⟨z', B', hz'⟩ := A₂.exists_side ha c.1
      refine ⟨γ, z', B', adm1 γ hA, hz', ?_⟩
      rw [← slen_eq A₂ ha c hz', L2 γ hγ hA.2.2.1, slen_eq A₁ ha hγ hz, hN]

theorem SideSys.winsU_congr [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} {lam m : ℕ → ℕ} {a : ι}
    (eU : Y₂.LenU lam m a = Y₁.LenU lam m a) (eV : Y₂.LenV lam m a = Y₁.LenV lam m a)
    (t : Prop) : Y₂.WinsU lam m t a ↔ Y₁.WinsU lam m t a := by
  unfold SideSys.WinsU SideSys.MinU SideSys.MinV
  rw [eU, eV]

theorem SideSys.winsV_congr [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} {lam m : ℕ → ℕ} {a : ι}
    (eU : Y₂.LenU lam m a = Y₁.LenU lam m a) (eV : Y₂.LenV lam m a = Y₁.LenV lam m a)
    (t : Prop) : Y₂.WinsV lam m t a ↔ Y₁.WinsV lam m t a := by
  unfold SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [eU, eV]

theorem SideSys.winsU_swap [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} {lam m : ℕ → ℕ} {a : ι}
    (eU : Y₂.LenU lam m a = Y₁.LenV lam m a) (eV : Y₂.LenV lam m a = Y₁.LenU lam m a)
    {t₁ t₂ : Prop} (ht : t₂ ↔ ¬ t₁) : Y₂.WinsU lam m t₂ a ↔ Y₁.WinsV lam m t₁ a := by
  unfold SideSys.WinsU SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [eU, eV]
  constructor
  · rintro ⟨NU, NV, hU, hV, h⟩
    refine ⟨NV, NU, hV, hU, ?_⟩
    rcases h with h | ⟨h, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, ht.mp h2⟩
  · rintro ⟨NU, NV, hU, hV, h⟩
    refine ⟨NV, NU, hV, hU, ?_⟩
    rcases h with h | ⟨h, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, ht.mpr h1⟩

theorem SideSys.winsV_swap [DecidableEq ι] {Y₁ Y₂ : SideSys ι α} {lam m : ℕ → ℕ} {a : ι}
    (eU : Y₂.LenU lam m a = Y₁.LenV lam m a) (eV : Y₂.LenV lam m a = Y₁.LenU lam m a)
    {t₁ t₂ : Prop} (ht : t₂ ↔ ¬ t₁) : Y₂.WinsV lam m t₂ a ↔ Y₁.WinsU lam m t₁ a := by
  unfold SideSys.WinsU SideSys.WinsV SideSys.MinU SideSys.MinV
  rw [eU, eV]
  constructor
  · rintro ⟨NU, NV, hU, hV, h⟩
    refine ⟨NV, NU, hV, hU, ?_⟩
    rcases h with h | ⟨h, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, ?_⟩
      by_contra hc
      exact h2 (ht.mpr hc)
  · rintro ⟨NU, NV, hU, hV, h⟩
    refine ⟨NV, NU, hV, hU, ?_⟩
    rcases h with h | ⟨h, h1⟩
    · exact Or.inl h
    · exact Or.inr ⟨h.symm, fun h2 => ht.mp h2 h1⟩

def SideSys.AbsWin [DecidableEq ι] (Y : SideSys ι α) (lam m : ℕ → ℕ) (tie : ι → Bool)
    (β : List ι) (a : ι) (x : Bool) : Prop :=
  ((Y.shift β).WinsU lam m (tie a = decide (a ∈ β)) a ∧ x = decide (a ∈ β)) ∨
    ((Y.shift β).WinsV lam m (tie a = decide (a ∈ β)) a ∧ x = !decide (a ∈ β))

theorem SideSys.absWin_self [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) {β : List ι}
    (hβ : Y.Cfg β) {a : ι} (ha : a ∈ Y.labels) (hE : Y.EssStable β a a) {lam m : ℕ → ℕ}
    (tie : ι → Bool) (x : Bool) :
    Y.AbsWin lam m tie β a x ↔ Y.AbsWin lam m tie (toggle a β) a x := by
  obtain ⟨eU, eV⟩ := lenUV_shift_toggle_self hY hβ ha hE (lam := lam) (m := m)
  have hd : decide (a ∈ toggle a β) = !decide (a ∈ β) := by
    rw [decide_eq_decide.mpr (mem_toggle_self hβ.1), decide_not]
  have ht : (tie a = !decide (a ∈ β)) ↔ ¬ (tie a = decide (a ∈ β)) := bool_eq_not_iff _ _
  unfold SideSys.AbsWin
  rw [hd, winsU_swap eU eV ht, winsV_swap eU eV ht, Bool.not_not]
  exact or_comm

theorem SideSys.absWin_shift_toggle [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    {β : List ι} (hβ : Y.Cfg β) {f a : ι} (hf : f ∈ Y.labels) (ha : a ∈ Y.labels)
    (hE : Y.EssStable β f a) {lam m : ℕ → ℕ}
    (tie : ι → Bool) (x : Bool) :
    Y.AbsWin lam m tie β a x ↔ Y.AbsWin lam m tie (toggle f β) a x := by
  by_cases hfa : f = a
  · rw [hfa] at hE ⊢
    exact absWin_self hY hβ ha hE tie x
  · have hiso' : (succOf a Y.labels = some f ∨ succOf f Y.labels = some a) →
        ¬ (Y.shift β).EssNonIso a f → ∀ γ, Y.Cfg γ → Y.slen a (toggle f γ) = Y.slen a γ := by
      intro hadj hne γ hγ
      obtain ⟨z, B, hz⟩ := hY.exists_side ha hγ.1
      obtain ⟨z', B', hz'⟩ := hY.exists_side ha (toggle_nodup hγ.1)
      rw [slen_eq hY ha (hγ.tog hf) hz', slen_eq hY ha hγ hz]
      exact (isoInert hY hβ f a hadj hne γ z z' B B' hγ hz hz').symm
    obtain ⟨eU, eV⟩ := lenUV_shift_toggle hY hβ hf ha hfa hE hiso' (lam := lam) (m := m)
    have hd : decide (a ∈ toggle f β) = decide (a ∈ β) :=
      decide_eq_decide.mpr (mem_toggle_of_ne (Ne.symm hfa))
    unfold SideSys.AbsWin
    rw [hd, winsU_congr eU eV, winsV_congr eU eV]

theorem SideSys.shift_side_congr {Y : SideSys ι α} {β β' γ γ' : List ι}
    (h : ∀ c, ¬ (c ∈ β' ↔ c ∈ γ') ↔ ¬ (c ∈ β ↔ c ∈ γ)) {a : ι} {z : List α} {B : ℕ}
    (hs : (Y.shift β).Side γ a z B) : (Y.shift β').Side γ' a z B := by
  obtain ⟨δ, nδ, mδ, sδ⟩ := hs
  exact ⟨δ, nδ, fun c => (mδ c).trans (h c).symm, sδ⟩

theorem SideSys.essNonIso_shift_toggle_mem [DecidableEq ι] {Y : SideSys ι α} {β : List ι}
    (hβ : β.Nodup) {f x y : ι} (hfxy : f = x ∨ f = y) (h : (Y.shift β).EssNonIso x y) :
    (Y.shift (toggle f β)).EssNonIso x y := by
  obtain ⟨ρ, nρ, sρ, hc⟩ := h
  have m0 : ∀ c, ¬ (c ∈ toggle f β ↔ c ∈ toggle f ρ) ↔ ¬ (c ∈ β ↔ c ∈ ρ) := by
    intro c
    rw [mem_toggle_iff hβ, mem_toggle_iff nρ]
    tauto
  have mt : ∀ u, ∀ c, ¬ (c ∈ toggle f β ↔ c ∈ toggle u (toggle f ρ)) ↔
      ¬ (c ∈ β ↔ c ∈ toggle u ρ) := by
    intro u c
    rw [mem_toggle_iff hβ, mem_toggle_iff (toggle_nodup nρ), mem_toggle_iff nρ,
      mem_toggle_iff nρ]
    tauto
  refine ⟨toggle f ρ, toggle_nodup nρ, ?_, ?_⟩
  · intro c hc
    rcases mem_of_mem_toggle hc with e | hc'
    · rw [e]
      exact hfxy
    · exact sρ c hc'
  · rcases hc with ⟨z₁, z₁', B₁, B₁', h₁, h₁', n₁⟩ | ⟨z₂, z₂', B₂, B₂', h₂, h₂', n₂⟩
    · exact Or.inl ⟨z₁, z₁', B₁, B₁', shift_side_congr m0 h₁, shift_side_congr (mt x) h₁', n₁⟩
    · exact Or.inr ⟨z₂, z₂', B₂, B₂', shift_side_congr m0 h₂, shift_side_congr (mt y) h₂', n₂⟩

def SideSys.LenDetect [DecidableEq ι] (Y : SideSys ι α) : Prop :=
  ∀ (t u : ι), t ∈ Y.labels → u ≠ t → ∀ (ρ ρ' : List ι), Y.Cfg ρ → Y.Cfg ρ' →
    (∀ c, c ≠ u → (c ∈ ρ ↔ c ∈ ρ')) → ¬ (u ∈ ρ ↔ u ∈ ρ') →
    ∀ (z z' : List α) (B B' : ℕ), Y.Side ρ t z B → Y.Side ρ' t z' B' →
      z.length = z'.length → z = z'

theorem SideSys.ess_clause [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax) (hD : Y.LenDetect)
    {β : List ι} (hβ : Y.Cfg β) {f : ι} (hf : f ∈ Y.labels) {t u : ι} (ht : t ∈ Y.labels)
    (hu : u ∈ Y.labels) (htu : u ≠ t) {ρ : List ι} (hρ : Y.Cfg ρ) (hft : f ≠ t)
    (hfu : f ≠ u)
    (h : ∃ z z' B B', (Y.shift β).Side ρ t z B ∧ (Y.shift β).Side (toggle u ρ) t z' B' ∧
      z ≠ z') :
    ∃ z z' B B', (Y.shift (toggle f β)).Side ρ t z B ∧
      (Y.shift (toggle f β)).Side (toggle u ρ) t z' B' ∧ z ≠ z' := by
  obtain ⟨z, z', B, B', ⟨δ₁, n₁, m₁, s₁⟩, ⟨δ₂, n₂, m₂, s₂⟩, hne⟩ := h
  have c₁ : Y.Cfg δ₁ := cfg_of_frame hβ.2 hρ.2 n₁ m₁
  have c₂ : Y.Cfg δ₂ := cfg_of_frame hβ.2 (hρ.tog hu).2 n₂ m₂
  have hlen : z.length ≠ z'.length := by
    intro e
    refine hne (hD t u ht htu δ₁ δ₂ c₁ c₂ (fun c hc => ?_) ?_ z z' B B' s₁ s₂ e)
    · rw [m₁, m₂, mem_toggle_of_ne hc]
    · rw [m₁, m₂, mem_toggle_self hρ.1]
      tauto
  have hDc : Y.Cfg (symmDiffL β ρ) := hβ.symm hρ
  have e1 : Y.slen t δ₁ = Y.slen t (symmDiffL β ρ) :=
    slen_mem hY ht c₁ hDc (fun x => by rw [m₁, mem_symmDiffL])
  have e2 : Y.slen t δ₂ = Y.slen t (toggle u (symmDiffL β ρ)) := by
    apply slen_mem hY ht c₂ (hDc.tog hu)
    intro x
    rw [m₂, mem_toggle_iff hρ.1, mem_toggle_iff hDc.1, mem_symmDiffL]
    tauto
  have L₁ : Y.slen t (symmDiffL β ρ) ≠ Y.slen t (toggle u (symmDiffL β ρ)) := by
    rw [← e1, ← e2, slen_eq hY ht c₁ s₁, slen_eq hY ht c₂ s₂]
    exact hlen
  have hβ' := hβ.tog hf
  have f1 : Y.slen t (symmDiffL (toggle f β) ρ) = Y.slen t (toggle f (symmDiffL β ρ)) := by
    apply slen_mem hY ht (hβ'.symm hρ) (hDc.tog hf)
    intro c
    rw [mem_symmDiffL, mem_toggle_iff hβ.1, mem_toggle_iff hDc.1, mem_symmDiffL]
    tauto
  have f2 : Y.slen t (symmDiffL (toggle f β) (toggle u ρ)) =
      Y.slen t (toggle u (toggle f (symmDiffL β ρ))) := by
    apply slen_mem hY ht (hβ'.symm (hρ.tog hu)) ((hDc.tog hf).tog hu)
    intro c
    rw [mem_symmDiffL, mem_toggle_iff hβ.1, mem_toggle_iff hρ.1,
      mem_toggle_iff (toggle_nodup hDc.1), mem_toggle_iff hDc.1, mem_symmDiffL]
    tauto
  have hadd := slen_add hY ht hu hf htu hft (Ne.symm hfu) hDc
  have A₂ := hY.shift hβ'
  obtain ⟨w, Bw, hw⟩ := A₂.exists_side ht hρ.1
  obtain ⟨w', Bw', hw'⟩ := A₂.exists_side ht (toggle_nodup hρ.1)
  refine ⟨w, w', Bw, Bw', hw, hw', fun e => ?_⟩
  have k1 := slen_eq A₂ ht hρ hw
  have k2 := slen_eq A₂ ht (hρ.tog hu) hw'
  rw [shift_slen hY hβ' ht hρ, f1] at k1
  rw [shift_slen hY hβ' ht (hρ.tog hu), f2] at k2
  rw [e] at k1
  omega

theorem SideSys.essNonIso_shift_toggle [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    (hD : Y.LenDetect) {β : List ι} (hβ : Y.Cfg β) {f : ι} (hf : f ∈ Y.labels) {x y : ι}
    (hx : x ∈ Y.labels) (hy : y ∈ Y.labels) (hxy : x ≠ y)
    (h : (Y.shift β).EssNonIso x y) : (Y.shift (toggle f β)).EssNonIso x y := by
  by_cases hfxy : f = x ∨ f = y
  · exact essNonIso_shift_toggle_mem hβ.1 hfxy h
  · obtain ⟨ρ, nρ, sρ, hc⟩ := h
    have hρ : Y.Cfg ρ := ⟨nρ, fun c hc => (sρ c hc).elim (fun e => by rw [e]; exact hx)
      (fun e => by rw [e]; exact hy)⟩
    have h1 : f ≠ x := fun e => hfxy (Or.inl e)
    have h2 : f ≠ y := fun e => hfxy (Or.inr e)
    exact ⟨ρ, nρ, sρ, hc.imp (ess_clause hY hD hβ hf hy hx hxy hρ h2 h1)
      (ess_clause hY hD hβ hf hx hy (Ne.symm hxy) hρ h1 h2)⟩

theorem SideSys.essStable_of_detect [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    (hD : Y.LenDetect) {β : List ι} (hβ : Y.Cfg β) {f : ι} (hf : f ∈ Y.labels) {a : ι}
    (ha : a ∈ Y.labels) : Y.EssStable β f a := by
  intro x hx
  have hxl : x ∈ Y.labels := hx.elim (fun h => succOf_mem _ h) (fun h => succOf_mem_self _ h)
  have hax : a ≠ x :=
    hx.elim (fun h => succOf_ne _ hY.nodup h) (fun h => (succOf_ne _ hY.nodup h).symm)
  constructor
  · exact essNonIso_shift_toggle hY hD hβ hf ha hxl hax
  · intro h
    have := essNonIso_shift_toggle hY hD (hβ.tog hf) hf ha hxl hax h
    rwa [shift_toggle_toggle Y hβ.1 f] at this

theorem SideSys.absWin_frame_indep [DecidableEq ι] {Y : SideSys ι α} (hY : Y.Ax)
    (hD : Y.LenDetect) {lam m : ℕ → ℕ} (tie : ι → Bool) :
    ∀ β, Y.Cfg β → ∀ a ∈ Y.labels, ∀ x,
      Y.AbsWin lam m tie β a x ↔ Y.AbsWin lam m tie [] a x := by
  intro β
  induction β with
  | nil => intro _ a _ x; exact Iff.rfl
  | cons b β₀ ih =>
    intro hβ a ha x
    obtain ⟨hb, hn⟩ := List.nodup_cons.mp hβ.1
    have hβ₀ : Y.Cfg β₀ := ⟨hn, fun c hc => hβ.2 c (List.mem_cons_of_mem _ hc)⟩
    have hbl : b ∈ Y.labels := hβ.2 b (by simp)
    have e : toggle b β₀ = b :: β₀ := by simp [toggle, hb]
    rw [← e, ← absWin_shift_toggle hY hβ₀ hbl ha (essStable_of_detect hY hD hβ₀ hbl ha) tie x]
    exact ih hβ₀ a ha x

end BurnsideOdd
