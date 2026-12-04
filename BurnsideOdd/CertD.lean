import BurnsideOdd.TurnCorrC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

variable {α : Type*} {C : RankCtx α}

open TC

def RunWordHyp (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tie : ℕ → Bool) (X : List α) : Prop :=
  ∀ j ≤ (C.canCfgW θ lam m tie X).length,
    C.WordHyp θ ((TState.ofWord C θ X).run C ((C.canCfgW θ lam m tie X).take j)).word

def sdiff (γ₀ γ : List ℕ) : List ℕ :=
  γ₀.filter (fun x => decide (x ∉ γ)) ++ γ.filter (fun x => decide (x ∉ γ₀))

theorem mem_sdiff {γ₀ γ : List ℕ} {x : ℕ} :
    x ∈ sdiff γ₀ γ ↔ (x ∈ γ₀ ∧ x ∉ γ) ∨ (x ∈ γ ∧ x ∉ γ₀) := by
  simp [sdiff, List.mem_filter]

theorem sdiff_nodup {γ₀ γ : List ℕ} (h₀ : γ₀.Nodup) (h : γ.Nodup) : (sdiff γ₀ γ).Nodup := by
  unfold sdiff
  rw [List.nodup_append]
  refine ⟨h₀.filter _, h.filter _, ?_⟩
  intro a ha b hb hab
  subst hab
  simp only [List.mem_filter, decide_eq_true_eq] at ha hb
  exact hb.2 ha.1

theorem sdiff_nil_left (γ : List ℕ) : sdiff [] γ = γ := by
  simp [sdiff]

theorem sdiff_nil_right (γ₀ : List ℕ) : sdiff γ₀ [] = γ₀ := by
  simp [sdiff]

theorem nodup_append_single {γ₀ : List ℕ} {c : ℕ} (h₀ : γ₀.Nodup) (hc : c ∉ γ₀) :
    (γ₀ ++ [c]).Nodup :=
  (List.perm_append_singleton c γ₀).nodup_iff.mpr (List.nodup_cons.mpr ⟨hc, h₀⟩)

theorem not_mem_of_nodup_append_single {γ₀ : List ℕ} {c : ℕ} (h : (γ₀ ++ [c]).Nodup) :
    c ∉ γ₀ :=
  (List.nodup_cons.mp ((List.perm_append_singleton c γ₀).nodup_iff.mp h)).1

theorem sdiff_step_perm {γ₀ γ : List ℕ} {c : ℕ} (h₀ : γ₀.Nodup) (h : γ.Nodup) (hc : c ∉ γ₀) :
    (sdiff (γ₀ ++ [c]) γ).Perm (sdiff γ₀ (toggle c γ)) := by
  rw [List.perm_ext_iff_of_nodup (sdiff_nodup (nodup_append_single h₀ hc) h)
    (sdiff_nodup h₀ (toggle_nodup h))]
  intro x
  rw [mem_sdiff, mem_sdiff]
  by_cases hxc : x = c
  · subst hxc
    rw [mem_toggle_self h]
    simp [hc]
  · rw [mem_toggle_of_ne hxc]
    simp [hxc]

theorem sdiff_single_perm {γ₀ : List ℕ} {c : ℕ} (h₀ : γ₀.Nodup) (hc : c ∉ γ₀) :
    (sdiff γ₀ [c]).Perm (γ₀ ++ [c]) := by
  rw [List.perm_ext_iff_of_nodup (sdiff_nodup h₀ (List.nodup_singleton c))
    (nodup_append_single h₀ hc)]
  intro x
  rw [mem_sdiff]
  by_cases hxc : x = c
  · subst hxc
    simp [hc]
  · simp [hxc]

theorem map_toggle (E : ℕ ≃ ℕ) (c : ℕ) (γ : List ℕ) :
    (toggle c γ).map E = toggle (E c) (γ.map E) := by
  unfold toggle
  by_cases h : c ∈ γ
  · have h' : E c ∈ γ.map E := List.mem_map_of_mem h
    simp only [h, h', ↓reduceIte, List.map_erase E.injective]
  · have h' : E c ∉ γ.map E := by
      intro hm
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      exact h (E.injective hxe ▸ hx)
    simp only [h, h', ↓reduceIte, List.map_cons]

theorem lt_of_pairwise_both {l : List ℕ} {f : ℕ → ℕ} (h1 : l.Pairwise (· < ·))
    (h2 : l.Pairwise (fun a b => f a < f b)) {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x < y) : f x < f y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.pairwise_cons] at h1 h2
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · omega
      · exact h2.1 y hy'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have := h1.1 x hx'
        omega
      · exact ih h1.2 h2.2 hx' hy'

theorem mono_of_filter_map {l l' : List ℕ} {p q : ℕ → Bool} {e : ℕ ≃ ℕ}
    (hl : l.Pairwise (· < ·)) (hl' : l'.Pairwise (· < ·))
    (h : (l.filter p).map e = l'.filter q) {x y : ℕ} (hx : x ∈ l.filter p)
    (hy : y ∈ l.filter p) (hxy : x < y) : e x < e y := by
  have h2 : ((l.filter p).map e).Pairwise (· < ·) := by
    rw [h]
    exact hl'.filter _
  rw [List.pairwise_map] at h2
  exact lt_of_pairwise_both (hl.filter _) h2 hx hy hxy

theorem side_nil_long (hC : C.Axioms) {θ : ℕ} {B : List α} (HB : C.WordHyp θ B) {d : ℕ}
    {z : List α} {b : ℕ} (h : (TState.ofWord C θ B).Side C [] d z b) : θ * b ≤ z.length := by
  rw [TState.side_of_not_mem (by simp)] at h
  obtain ⟨P, x, k, y, S, c, ho, rfl, rfl⟩ := h
  obtain ⟨-, hlong⟩ := TState.ofWord_occ hC HB ho
  obtain ⟨-, -, a₀, ha₀, hfa₀, hθa⟩ := hlong
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ ho
  have e : a₀.length = c.length := hC.root_length_eq hb ha₀ (RankCtx.fracPower_core hfb)
    (RankCtx.fracPower_core hfa₀) hkb
  rw [e] at hθa
  exact hθa

def Live (C : RankCtx α) (θ : ℕ) (X : List α) (σ : List ℕ) (j x : ℕ) : Prop :=
  x ∈ (TState.ofWord C θ X).labels ∧ ∀ i, 1 ≤ i → i ≤ j → ∀ (z : List α) (b : ℕ),
    (TState.ofWord C θ X).Side C (σ.take i) x z b → θ * b ≤ z.length

theorem live_zero {C : RankCtx α} {θ : ℕ} {X : List α} {σ : List ℕ} {x : ℕ} :
    Live C θ X σ 0 x ↔ x ∈ (TState.ofWord C θ X).labels :=
  ⟨fun h => h.1, fun h => ⟨h, fun i hi1 hi2 => absurd hi2 (by omega)⟩⟩

theorem live_succ {C : RankCtx α} {θ : ℕ} {X : List α} {σ : List ℕ} {j x : ℕ} :
    Live C θ X σ (j + 1) x ↔ Live C θ X σ j x ∧ ∀ (z : List α) (b : ℕ),
      (TState.ofWord C θ X).Side C (σ.take (j + 1)) x z b → θ * b ≤ z.length := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun i hi1 hi2 => h2 i hi1 (by omega)⟩, h2 (j + 1) (by omega) le_rfl⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun i hi1 hi2 => ?_⟩
    by_cases hi : i = j + 1
    · rw [hi]
      exact h3
    · exact h2 i hi1 (by omega)

structure Corr (C : RankCtx α) (θ : ℕ) (X : List α) (γ₀ : List ℕ) (W : List α) (E : ℕ ≃ ℕ)
    (L : ℕ → Prop) : Prop where
  mem : ∀ x, L x → x ∈ (TState.ofWord C θ X).labels ∧ E x ∈ (TState.ofWord C θ W).labels
  mono : ∀ x y, L x → L y → x < y → E x < E y
  side : ∀ γ : List ℕ, γ.Nodup → (∀ x ∈ γ, L x) → ∀ a, L a → ∀ (z : List α) (b : ℕ),
    ((TState.ofWord C θ X).Side C (sdiff γ₀ γ) a z b ↔
      (TState.ofWord C θ W).Side C (γ.map E) (E a) z b)
  word : ∀ γ : List ℕ, γ.Nodup → (∀ x ∈ γ, L x) →
    ((TState.ofWord C θ X).run C (sdiff γ₀ γ)).word = ((TState.ofWord C θ W).run C (γ.map E)).word
  pos : ∀ a, L a → a ∉ γ₀ → ∀ P x k y S b,
    ((TState.ofWord C θ X).run C γ₀).Occ C a P x k y S b → E a = P.length

theorem corr_zero (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X) (σ : List ℕ) :
    Corr C θ X (σ.take 0) ((TState.ofWord C θ X).run C (σ.take 0)).word (Equiv.refl ℕ)
      (Live C θ X σ 0) := by
  have hw : ((TState.ofWord C θ X).run C (σ.take 0)).word = X := by
    rw [List.take_zero]
    exact TState.ofWord_word C θ X
  rw [hw, List.take_zero]
  refine ⟨fun x hx => ⟨live_zero.mp hx, live_zero.mp hx⟩, fun x y _ _ h => h, ?_, ?_, ?_⟩
  · intro γ _ _ a _ z b
    rw [sdiff_nil_left]
    simp
  · intro γ _ _
    rw [sdiff_nil_left]
    simp
  · intro a _ _ P x k y S b ho
    exact (TState.ofWord_occ hC HX ho).1.symm

theorem live_canCfg (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {tie : ℕ → Bool} {X : List α}
    (HX : C.WordHyp θ X)
    (hlo : ∀ p, 2 * θ + 4 * (C.S + C.τ + 1) ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * (2 * C.S) + 4 * (C.S + C.τ + 1) + 2 * θ ≤ 2 * C.n)
    {j c : ℕ} (hc : (C.canCfgW θ lam m tie X)[j]? = some c) :
    Live C θ X (C.canCfgW θ lam m tie X) j c := by
  have hY := HX.sysAx hC
  have hcfg := SideSys.canCfg_cfg hY lam m tie
  have hcm : c ∈ C.canCfgW θ lam m tie X := List.mem_of_getElem? hc
  have hcX : c ∈ (TState.ofWord C θ X).labels := hcfg.2 c hcm
  refine ⟨hcX, fun i hi1 hij z bb hz => ?_⟩
  by_contra hsm
  have hcnot : c ∉ (C.canCfgW θ lam m tie X).take i := by
    intro hm
    have hd : c ∈ (C.canCfgW θ lam m tie X).drop i := by
      have : ((C.canCfgW θ lam m tie X).drop i)[j - i]? = some c := by
        rw [List.getElem?_drop, show i + (j - i) = j by omega]
        exact hc
      exact List.mem_of_getElem? this
    exact List.disjoint_take_drop hcfg.1 le_rfl hm hd
  have hci : ((TState.ofWord C θ X).sys C).Cfg ((C.canCfgW θ lam m tie X).take i) :=
    ⟨hcfg.1.sublist (List.take_sublist _ _),
      fun x hx => hcfg.2 x (List.mem_of_mem_take hx)⟩
  have hS := SideSys.short_of_small hY (HX.sysQuant hC) hlo hhi hcX hci hcnot hz (by omega)
  exact SideSys.short_not_mem_canCfg hY hS tie hcm

theorem RunWordHyp.canR {θ : ℕ} {lam m : ℕ → ℕ} {tie : ℕ → Bool} {X : List α}
    (HR : RunWordHyp C θ lam m tie X) : C.WordHyp θ (C.canR θ lam m tie X) := by
  have h := HR _ le_rfl
  rw [List.take_length] at h
  exact h

theorem RunWordHyp.self {θ : ℕ} {lam m : ℕ → ℕ} {tie : ℕ → Bool} {X : List α}
    (HR : RunWordHyp C θ lam m tie X) : C.WordHyp θ X := by
  have h := HR 0 (Nat.zero_le _)
  rw [List.take_zero] at h
  rw [← TState.ofWord_word C θ X]
  exact h

end CertM

end BurnsideOdd
