import BurnsideOdd.CertD
import BurnsideOdd.TieBreak4

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

variable {α : Type*} {C : RankCtx α}

theorem cand_frame_toggle {Y : SideSys ℕ α} (hY : Y.Ax) (hD : Y.LenDetect) {β : List ℕ}
    (hβ : Y.Cfg β) {f : ℕ} (hf : f ∈ Y.labels) {lam m : ℕ → ℕ} {kind : Bool}
    {seq σ : List ℕ} (h : (Y.shift β).Cand lam m kind seq σ) :
    ∃ σ', (Y.shift (toggle f β)).Cand lam m kind seq σ' := by
  have hcons : seq <:+: Y.labels := h.common.consecutive
  have htwo := h.common.two
  obtain ⟨a₀, h0⟩ : ∃ a, seq[0]? = some a := ⟨seq[0], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨a₁, h1⟩ : ∃ a, seq[1]? = some a := ⟨seq[1], List.getElem?_eq_getElem (by omega)⟩
  have hnd := hY.nodup
  obtain ⟨d, hd⟩ := getElem?_of_infix hcons
  have h01 : succOf a₀ Y.labels = some a₁ := seq_succ hnd hd h0 h1
  have hx : a₀ ∈ Y.labels := hcons.subset (List.mem_of_getElem? h0)
  have hy : a₁ ∈ Y.labels := hcons.subset (List.mem_of_getElem? h1)
  obtain ⟨t1, -, t3⟩ := SideSys.shift_twist hY hβ hf
  have hE := SideSys.essNonIso_shift_toggle hY hD hβ hf hx hy (succOf_ne _ hnd h01)
    (h.common.c1 a₀ a₁ h0 h1)
  obtain ⟨σ', hc', -⟩ := SideSys.cand_twist (hY.shift hβ) (hY.shift (hβ.tog hf)) rfl hf t1 t3 h
    h0 h1 hE
  exact ⟨σ', hc'⟩

theorem cand_frame_append {Y : SideSys ℕ α} (hY : Y.Ax) (hD : Y.LenDetect) {lam m : ℕ → ℕ}
    {kind : Bool} {seq : List ℕ} :
    ∀ (l β : List ℕ), Y.Cfg β → l.Nodup → (∀ x ∈ l, x ∈ Y.labels ∧ x ∉ β) →
      (∃ σ, (Y.shift β).Cand lam m kind seq σ) →
      ∃ σ, (Y.shift (β ++ l)).Cand lam m kind seq σ := by
  intro l
  induction l with
  | nil =>
    intro β _ _ _ h
    simpa using h
  | cons f l ih =>
    intro β hβ hl hlx h
    obtain ⟨σ, hc⟩ := h
    have hf := (hlx f List.mem_cons_self).1
    have hfβ := (hlx f List.mem_cons_self).2
    obtain ⟨σ', hc'⟩ := cand_frame_toggle hY hD hβ hf hc
    have heq : Y.shift (toggle f β) = Y.shift (β ++ [f]) := by
      apply Y.shift_congr
      intro x
      simp only [toggle, hfβ, ↓reduceIte, List.mem_cons, List.mem_append]
      tauto
    have hβ' : Y.Cfg (β ++ [f]) := by
      refine ⟨nodup_append_single hβ.1 hfβ, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact hβ.2 x hx
      · rw [List.mem_singleton.mp hx]
        exact hf
    have hl' := List.nodup_cons.mp hl
    have := ih (β ++ [f]) hβ' hl'.2 (fun x hx => by
      refine ⟨(hlx x (List.mem_cons_of_mem _ hx)).1, ?_⟩
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact (hlx x (List.mem_cons_of_mem _ hx)).2 hm
      · rw [List.mem_singleton.mp hm] at hx
        exact hl'.1 hx) ⟨σ', heq ▸ hc'⟩
    simpa [List.append_assoc] using this

theorem cand_frame (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X) {σ : List ℕ}
    (hσ : σ.Nodup) (hσX : ∀ x ∈ σ, x ∈ (TState.ofWord C θ X).labels) {lam m : ℕ → ℕ}
    {kind : Bool} {seq σ' : List ℕ} (h : (TState.ofWord C θ X).Cand C lam m kind seq σ') :
    ∃ γ, (((TState.ofWord C θ X).sys C).shift σ).Cand lam m kind seq γ := by
  have hY := HX.sysAx hC
  have h0 : (((TState.ofWord C θ X).sys C).shift []).Cand lam m kind seq σ' :=
    (TState.ndAgree_shift_nil hC HX).cand hY.nodup (TState.cand_sys_iff.mp h)
  have := cand_frame_append hY (HX.sysDetect hC) σ [] (SideSys.cfg_nil _) hσ
    (fun x hx => ⟨hσX x hx, by simp⟩) ⟨σ', h0⟩
  simpa using this

def NewLab (C : RankCtx α) (θ : ℕ) (W : List α) (E : ℕ ≃ ℕ) (L : ℕ → Prop) (y : ℕ) : Prop :=
  y ∈ (TState.ofWord C θ W).labels ∧ ¬ ∃ x, L x ∧ E x = y

theorem prefix_of_convex : ∀ (l M : List ℕ), l.Pairwise (· < ·) → M.Pairwise (· < ·) →
    (∀ y ∈ M, y ∈ l) → (∀ y ∈ l, (∃ b ∈ M, y ≤ b) → y ∈ M) → M <+: l := by
  intro l
  induction l with
  | nil =>
    intro M _ _ hM _
    cases M with
    | nil => exact List.prefix_refl _
    | cons d M => exact absurd (hM d List.mem_cons_self) (by simp)
  | cons c l ih =>
    intro M hl hMs hM hcv
    cases M with
    | nil => exact List.nil_prefix
    | cons d M =>
      rw [List.pairwise_cons] at hl hMs
      have hdl := hM d List.mem_cons_self
      have hcd : c ≤ d := by
        rcases List.mem_cons.mp hdl with e | e
        · omega
        · exact le_of_lt (hl.1 d e)
      have hcM := hcv c List.mem_cons_self ⟨d, List.mem_cons_self, hcd⟩
      have hcd' : c = d := by
        rcases List.mem_cons.mp hcM with e | e
        · exact e
        · have := hMs.1 c e
          omega
      subst hcd'
      apply List.prefix_cons_inj c |>.mpr
      apply ih M hl.2 hMs.2
      · intro y hy
        rcases List.mem_cons.mp (hM y (List.mem_cons_of_mem _ hy)) with e | e
        · have := hMs.1 y hy
          omega
        · exact e
      · intro y hy ⟨b, hb, hyb⟩
        have hy' := hcv y (List.mem_cons_of_mem _ hy) ⟨b, List.mem_cons_of_mem _ hb, hyb⟩
        rcases List.mem_cons.mp hy' with e | e
        · have := hl.1 y hy
          omega
        · exact e

theorem infix_of_convex : ∀ (l M : List ℕ), l.Pairwise (· < ·) → M.Pairwise (· < ·) →
    (∀ y ∈ M, y ∈ l) → (∀ y ∈ l, (∃ a ∈ M, a ≤ y) → (∃ b ∈ M, y ≤ b) → y ∈ M) → M <:+: l := by
  intro l
  induction l with
  | nil =>
    intro M _ _ hM _
    cases M with
    | nil => exact List.infix_refl _
    | cons d M => exact absurd (hM d List.mem_cons_self) (by simp)
  | cons c l ih =>
    intro M hl hMs hM hcv
    cases M with
    | nil => exact List.nil_infix
    | cons d M =>
      have hl' := List.pairwise_cons.mp hl
      have hdl := hM d List.mem_cons_self
      by_cases hcd : c = d
      · apply List.IsPrefix.isInfix
        apply prefix_of_convex (c :: l) (d :: M) hl hMs hM
        intro y hy hb
        exact hcv y hy ⟨d, List.mem_cons_self, by
          rcases List.mem_cons.mp hy with e | e
          · omega
          · have := hl'.1 y e
            omega⟩ hb
      · have hcd' : c < d := by
          rcases List.mem_cons.mp hdl with e | e
          · exact absurd e.symm hcd
          · exact hl'.1 d e
        have hMs' := List.pairwise_cons.mp hMs
        have h1 : d :: M <:+: l := by
          apply ih (d :: M) hl'.2 hMs
          · intro y hy
            rcases List.mem_cons.mp (hM y hy) with e | e
            · exfalso
              rcases List.mem_cons.mp hy with e' | e'
              · omega
              · have := hMs'.1 y e'
                omega
            · exact e
          · intro y hy ha hb
            exact hcv y (List.mem_cons_of_mem _ hy) ha hb
        exact h1.trans (List.infix_cons (List.infix_refl l))

theorem le_last_of_sorted {seq : List ℕ} (hs : seq.Pairwise (· < ·)) {a x : ℕ}
    (ha : seq.getLast? = some a) (hx : x ∈ seq) : x ≤ a := by
  obtain ⟨l0, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  rw [List.pairwise_append] at hs
  rcases List.mem_append.mp hx with hx | hx
  · exact le_of_lt (hs.2.2 x hx a (by simp))
  · rw [List.mem_singleton.mp hx]

theorem rightOf_of_lt : ∀ {l : List ℕ}, l.Pairwise (· < ·) → ∀ {a b : ℕ}, a ∈ l → b ∈ l →
    a < b → RightOf l a b := by
  intro l
  induction l with
  | nil => intro _ a b ha; simp at ha
  | cons c l ih =>
    intro hs a b ha hb hab
    have hs' := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with e | e
    · subst e
      have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with e | e
        · omega
        · exact e
      obtain ⟨l₂, l₃, hl⟩ := List.append_of_mem hb'
      exact ⟨[], l₂, l₃, by rw [hl]; simp⟩
    · have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with e' | e'
        · have := hs'.1 a e
          omega
        · exact e'
      obtain ⟨l₁, l₂, l₃, hl⟩ := ih hs'.2 e hb' hab
      exact ⟨c :: l₁, l₂, l₃, by rw [hl]; simp⟩

theorem succOf_lt_le {a q : ℕ} : ∀ l : List ℕ, l.Pairwise (· < ·) → succOf a l = some q →
    a < q ∧ ∀ y ∈ l, a < y → q ≤ y := by
  intro l
  induction l with
  | nil => intro _ h; simp [succOf] at h
  | cons c l ih =>
    intro hs h
    have hs' := List.pairwise_cons.mp hs
    by_cases hca : c = a
    · subst hca
      simp only [succOf, ↓reduceIte] at h
      cases l with
      | nil => simp at h
      | cons d l =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        have hs2 := List.pairwise_cons.mp hs'.2
        refine ⟨hs'.1 _ List.mem_cons_self, fun y hy hcy => ?_⟩
        rcases List.mem_cons.mp hy with e | e
        · omega
        · rcases List.mem_cons.mp e with e' | e'
          · omega
          · exact le_of_lt (hs2.1 y e')
    · simp only [succOf, hca, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih hs'.2 h
      have hal : a ∈ l := succOf_mem_self _ h
      have hca' := hs'.1 a hal
      refine ⟨h1, fun y hy hay => ?_⟩
      rcases List.mem_cons.mp hy with e | e
      · omega
      · exact h2 y e hay

theorem shift_side_iff (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X)
    {σ γ : List ℕ} (hσ : σ.Nodup) (hγ : γ.Nodup) {a : ℕ} {z : List α} {B : ℕ} :
    (((TState.ofWord C θ X).sys C).shift σ).Side γ a z B ↔
      (TState.ofWord C θ X).Side C (sdiff σ γ) a z B := by
  constructor
  · rintro ⟨δ, nδ, mδ, hs⟩
    have hp : δ.Perm (sdiff σ γ) := (List.perm_ext_iff_of_nodup nδ (sdiff_nodup hσ hγ)).mpr
      (fun x => by rw [mδ x, mem_sdiff]; tauto)
    exact (TState.side_perm hC HX.S_pos HX.S_le HX.τ_le (TState.ofWord_invG hC HX) hp nδ).mp hs
  · intro h
    exact ⟨sdiff σ γ, sdiff_nodup hσ hγ, fun x => by rw [mem_sdiff]; tauto, h⟩

theorem getElem?_map_some {seq : List ℕ} {E : ℕ ≃ ℕ} {p b : ℕ}
    (h : (seq.map E)[p]? = some b) : ∃ a, seq[p]? = some a ∧ E a = b := by
  rw [List.getElem?_map] at h
  cases hp : seq[p]? with
  | none => simp [hp] at h
  | some a =>
    simp only [hp, Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

end CertM

end BurnsideOdd
