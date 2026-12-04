import BurnsideOdd.Lemma519
import BurnsideOdd.Section47f

namespace BurnsideOdd

namespace L519

variable {α : Type*} {C : RankCtx α}

theorem maxOcc_common_prefix {X R R' P u S : List α} (hA : X ++ R = P ++ u ++ S)
    (hM : C.MaxOcc P u S) (hlt : P.length + u.length < X.length) :
    ∃ S', X ++ R' = P ++ u ++ S' ∧ C.MaxOcc P u S' := by
  set T := X.drop (P.length + u.length) with hT
  have hX : X = P ++ u ++ T := by
    have h1 : X.take (P.length + u.length) = P ++ u := by
      have e := congrArg (List.take (P.length + u.length)) hA
      rw [List.take_append_of_le_length (by omega)] at e
      rw [e]
      exact List.take_left' (by simp)
    rw [← List.take_append_drop (P.length + u.length) X, h1]
  have hS : S = T ++ R := by
    have : P ++ u ++ S = P ++ u ++ (T ++ R) := by
      rw [← hA, hX]
      simp [List.append_assoc]
    exact List.append_cancel_left this
  have hTne : T ≠ [] := by
    intro h
    have := congrArg List.length hX
    rw [h] at this
    simp only [List.length_append, List.length_nil] at this
    omega
  obtain ⟨t₀, T', hT'⟩ := List.exists_cons_of_ne_nil hTne
  refine ⟨T ++ R', by rw [hX]; simp [List.append_assoc], hM.1, ?_⟩
  intro x y L₀ R₀ hP hy hfr
  by_cases hy0 : y = []
  · subst hy0
    exact hM.2 x [] L₀ S hP (by simp) hfr
  · exfalso
    obtain ⟨y₀, y', hy'⟩ := List.exists_cons_of_ne_nil hy0
    have hyt : y₀ = t₀ := by
      rw [hT', hy'] at hy
      simp only [List.cons_append, List.cons.injEq] at hy
      exact hy.1.symm
    have hfr' : C.IsFrac (x ++ u ++ [t₀]) := by
      apply RankCtx.isFrac_infix hfr
      rw [hy', ← hyt]
      exact ⟨[], y', by simp [List.append_assoc]⟩
    have := (hM.2 x [t₀] L₀ (T' ++ R) hP (by rw [hS, hT']; simp) hfr').2
    simp at this

theorem longOcc_common_prefix {θ : ℕ} {X R R' P u S : List α}
    (h : C.LongOcc θ (X ++ R) P u S) (hlt : P.length + u.length < X.length) :
    ∃ S', C.LongOcc θ (X ++ R') P u S' := by
  obtain ⟨hA, hM, a, ha, hfa, hθ⟩ := h
  obtain ⟨S', hA', hM'⟩ := maxOcc_common_prefix (R' := R') hA hM hlt
  exact ⟨S', hA', hM', a, ha, hfa, hθ⟩

theorem tracked_common_prefix (hC : C.Axioms) {θ : ℕ} {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R')) {p : ℕ}
    {P x k y S b : List α} (ho : (TState.ofWord C θ (X ++ R)).Occ C p P x k y S b)
    (hlt : P.length + (x ++ k ++ y).length < X.length) :
    p ∈ (TState.ofWord C θ (X ++ R')).labels ∧
      ∃ x' k' y' S' b', (TState.ofWord C θ (X ++ R')).Occ C p P x' k' y' S' b' ∧
        x' ++ k' ++ y' = x ++ k ++ y := by
  obtain ⟨hp, hlong⟩ := TState.ofWord_occ hC H ho
  obtain ⟨S', hlong'⟩ := longOcc_common_prefix (R' := R') hlong hlt
  obtain ⟨hm, x', k', y', b', hu, ho'⟩ := TState.ofWord_occ_of_long hC H' hlong'
  rw [hp] at hm ho'
  exact ⟨hm, x', k', y', S', b', ho', hu.symm⟩

section NoNew

variable {ι : Type*} [DecidableEq ι]

theorem split3_eq {P w S P' w' S' : List α} (h : P ++ w ++ S = P' ++ w' ++ S')
    (h1 : P.length = P'.length) (h2 : w.length = w'.length) : P = P' ∧ w = w' ∧ S = S' := by
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨e1, e2⟩ := List.append_inj h h1
  obtain ⟨e3, e4⟩ := List.append_inj e2 h2
  exact ⟨e1, e3, e4⟩

theorem noNew_of_invG (K : TC.Std C) {t : TState ι α} (ht : t.InvG C) (hnd : t.labels.Nodup)
    (hBd : t.Bounded C) {θ : ℕ} (hθ : 1 ≤ θ)
    (hclean : ∀ i l c, Oc C t.word i l c →
      (∀ d ∈ t.labels, ∀ P x k y S b, t.Occ C d P x k y S b →
        ¬ (P.length ≤ i ∧ i + l ≤ P.length + (x ++ k ++ y).length)) → l < θ * c.length) :
    S47f.NoNew C t.labels t ((θ : ℚ) + 2 * ((C.S : ℚ) + C.τ + 1)) := by
  intro σ hσ hσl P w S c hW hM hc hf hlen
  have hlen' : (θ + 2 * (C.S + C.τ + 1)) * c.length ≤ w.length := by
    have : (((θ + 2 * (C.S + C.τ + 1)) * c.length : ℕ) : ℚ) ≤ w.length := by
      push_cast
      exact hlen
    exact_mod_cast this
  obtain ⟨b, hb, hps⟩ := untracked_bound K ht hnd hBd hθ hclean hσ (mx_of hW hM)
    (oc_of hW hc hf) hlen'
  by_cases hbσ : b ∈ σ
  · left
    simp only [PSideAt, hbσ, ↓reduceIte] at hps
    obtain ⟨P₀, x, k, y, S₀, c₀, P', z, S', ho, hh, hj, hm⟩ := hps
    have hs' := TState.invG_run K.ax K.S1 K.Sle K.τS (σ.erase b) t ht
    have hbd := occ_bound_run K ht hnd hBd (hσ.erase b) (not_mem_erase_self hσ b) ho
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hW₂⟩ :=
      hat_pic K hs' ho hbd hh
    rw [← run_erase_step K ht hσ hbσ, hW] at hW₂
    obtain ⟨e1, e2, e3⟩ := split3_eq hW₂ hj hm
    refine ⟨b, hbσ, P₀, x, k, y, S₀, c₀, ho, ?_⟩
    rw [e1, e2, e3]
    exact hh
  · right
    simp only [PSideAt, hbσ, ↓reduceIte] at hps
    obtain ⟨P₀, x, k, y, S₀, c₀, ho, hj, hm⟩ := hps
    have hw0 := TState.occ_word ho
    rw [hW] at hw0
    obtain ⟨e1, e2, e3⟩ := split3_eq hw0 hj hm
    refine ⟨b, hb, hbσ, x, k, y, c₀, ?_, e2⟩
    rw [e1, e3]
    exact ho

variable {A : List α}

theorem clean_full {s : TState ℕ α} (hC : C.Axioms) (hs : S47f.FullState C A s) :
    ∀ i l c, Oc C s.word i l c →
      (∀ d ∈ s.labels, ∀ P x k y S b, s.Occ C d P x k y S b →
        ¬ (P.length ≤ i ∧ i + l ≤ P.length + (x ++ k ++ y).length)) →
      l < (5 * C.τ + 3) * c.length := by
  intro i l c hc hout
  rw [hs.word] at hc
  by_contra hcon
  have hcl := (hC.root_primitive c hc.1).length_pos
  have hil := hc.2.1
  have hW := seg_split hil
  obtain ⟨P₀, x, w, S₀, hP, hS, hM⟩ := C.exists_maxOcc ⟨c, hc.1, hc.2.2⟩ (A.take i)
    (A.drop (i + l))
  obtain ⟨c', hc', hfc'⟩ := hM.1
  have hsl : (seg A i l).length = l := seg_length hil
  have hτl : (C.τ + 1) * c.length ≤ (seg A i l).length := by
    rw [hsl]
    have : (C.τ + 1) * c.length ≤ (5 * C.τ + 3) * c.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have hcc : c'.length = c.length :=
    hC.root_length_eq hc.1 hc' hc.2.2 (S47.frac_sub hfc' ⟨x, w, rfl⟩) hτl
  have hA : A = P₀ ++ (x ++ seg A i l ++ w) ++ S₀ := by
    conv_lhs => rw [hW]
    rw [hP, hS]
    simp [List.append_assoc]
  obtain ⟨m, hm, x', k', y', b', ho, hu⟩ := hs.complete P₀ _ S₀ ⟨hA, hM, c', hc', hfc', by
    rw [hcc]; simp only [List.length_append]; omega⟩
  apply hout m hm P₀ x' k' y' S₀ b' ho
  have e1 := congrArg List.length hP
  have e2 := congrArg List.length hu
  rw [List.length_take, List.length_append] at e1
  simp only [List.length_append] at e2 ⊢
  rw [hsl] at e2
  constructor <;> omega

end NoNew

end L519

end BurnsideOdd
