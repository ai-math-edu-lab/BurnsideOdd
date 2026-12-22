import BurnsideOdd.Cnt4B
import BurnsideOdd.Splice12C

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

set_option linter.style.haveILetI false

namespace BurnsideOdd.TenSplice

open RankCtx L510 S71 S71b S71c LemFR Splice12

section Context

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

def NoReach3 (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (X : List α) : Prop :=
  ∀ (W Pre Post u : List α) (N p : ℕ) (kind : Bool) (seq σ : List ℕ),
    W = Pre ++ (List.replicate N X).flatten ++ Post → C.WordHyp θ W → OccAt C θ W p u →
    Pre.length < p → p + u.length + 3 * X.length < Pre.length + N * X.length →
    (TState.ofWord C θ W).Cand C lam m kind seq σ → seq[0]? = some p →
    ∀ ut, seq.getLast? = some ut → ut < p + 3 * X.length

def Right3At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) : Prop :=
  ∀ (P u M R Pre₀ E : List α) (N : ℕ), C.WordHyp θ (P ++ u ++ (M ++ R)) →
    C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R) →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    P ++ u ++ (M ++ R) = Pre₀ ++ (List.replicate N X).flatten ++ E → Pre₀.length < P.length →
    P.length + u.length + 3 * X.length < Pre₀.length + N * X.length →
    P.length + u.length + 3 * X.length < (P ++ u ++ M).length →
    C.RightContext θ lam m lo hi P u M R

def Left3At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) : Prop :=
  ∀ (L M u R E Suf : List α) (N : ℕ), C.WordHyp θ (L ++ M ++ u ++ R) →
    C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    L ++ M ++ u ++ R = E ++ (List.replicate N X).flatten ++ Suf → Suf.length < R.length →
    R.length + u.length + 3 * X.length < Suf.length + N * X.length →
    R.length + u.length + 3 * X.length < (M ++ u ++ R).length →
    LeftContext C θ lam m lo hi L M u R

theorem right3_core (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X : List α}
    (hNoReach : NoReach3 C θ lam m X) {Xc R Pre₀ E u : List α} {N p : ℕ}
    (H : C.WordHyp θ (Xc ++ R))
    (hW : Xc ++ R = Pre₀ ++ (List.replicate N X).flatten ++ E) (ho : OccAt C θ (Xc ++ R) p u)
    (hpre : Pre₀.length < p) (hReserve : p + u.length + 3 * X.length < Pre₀.length + N * X.length)
    (hGuard : p + u.length + 3 * X.length < Xc.length) {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ (Xc ++ R)).Cand C lam m kind seq σ) (h0 : seq[0]? = some p) :
    (∀ i ∈ seq, ∃ v S', C.LongOcc θ (Xc ++ R) ((Xc ++ R).take i) v S' ∧
      i + v.length < Xc.length) ∧
    ∀ R' : List α, C.WordHyp θ (Xc ++ R') →
      (TState.ofWord C θ (Xc ++ R')).Cand C lam m kind seq σ := by
  have hXl : 0 < X.length := by
    rcases Nat.eq_zero_or_pos X.length with h | h
    · rw [h] at hReserve; omega
    · exact h
  have og : OccAt C θ (Xc ++ R) (p + 3 * X.length) u :=
    ho.shift hW hpre (by omega) (by omega) (by omega) (Nat.add_mul_mod_self_right _ _ _)
  have hsort := TState.ofWord_sorted hC H
  have hcm := hc.common
  have hseqs : seq.Pairwise (· < ·) := hsort.sublist hcm.consecutive.sublist
  have hne : seq ≠ [] := by intro e; subst e; simp at h0
  obtain ⟨ut, hlast⟩ : ∃ ut, seq.getLast? = some ut :=
    ⟨seq.getLast hne, List.getLast?_eq_some_getLast hne⟩
  have hut := hNoReach _ Pre₀ E u N p kind seq σ hW H ho hpre hReserve hc h0 ut hlast
  have hmemle : ∀ a ∈ seq, a ≤ ut := fun a ha => le_of_getLast hseqs hlast ha
  have hseql : ∀ a ∈ seq, a ∈ (TState.ofWord C θ (Xc ++ R)).labels :=
    fun a ha => hcm.consecutive.subset ha
  have hgl : p + 3 * X.length ∈ (TState.ofWord C θ (Xc ++ R)).labels := og.mem_labels hC H
  have hend : ∀ i ∈ (TState.ofWord C θ (Xc ++ R)).labels, i ≤ p + 3 * X.length →
      ∃ v S', C.LongOcc θ (Xc ++ R) ((Xc ++ R).take i) v S' ∧ i + v.length < Xc.length := by
    intro i hi hig
    obtain ⟨Pi, v, S, hl, hP⟩ := RankR.ofWord_label_occ hC H hi
    obtain ⟨P₂, S₂, hl₂, hP₂⟩ := og
    have hm := end_mono hl hl₂ (by omega)
    refine ⟨v, S, ?_, by omega⟩
    rw [← hP, hl.prefix_eq]; exact hl
  refine ⟨fun i hi => hend i (hseql i hi) (by have := hmemle i hi; omega), fun R' H' => ?_⟩
  have hutS : ut ∈ seq := List.mem_of_getLast? hlast
  obtain ⟨y, hy, hyg⟩ := succ_le_of_lt hsort (hseql ut hutS) hgl hut
  obtain ⟨v, S', hv, hlt⟩ := hend y (succOf_mem _ hy) hyg
  have hyX : InX C θ (Xc ++ R) Xc y := inX_of_endIn hC H ⟨v, S', hv, hlt⟩
  exact cand_transfer_last hC hSτ H H' hc hlast hy hyX

theorem right3_of_noReach (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X : List α}
    (hNoReach : NoReach3 C θ lam m X) {lo hi : ℕ} : Right3At C θ lam m lo hi X := by
  intro P u M R Pre₀ E N H hlong hmeas hW hpre hReserve hGuard
  have e : ∀ Q : List α, P ++ u ++ (M ++ Q) = (P ++ u ++ M) ++ Q := fun Q => by
    simp [List.append_assoc]
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have ho : OccAt C θ (P ++ u ++ (M ++ R)) P.length u := ⟨P, M ++ R, hlong, rfl⟩
  rw [e] at H hW ho hc
  obtain ⟨h1, h2⟩ := right3_core hC hSτ hNoReach H hW ho hpre hReserve hGuard hc h0
  constructor
  · intro i hi
    obtain ⟨v, S', hv, hlt⟩ := h1 i hi
    exact ⟨v, S', by rw [e]; exact hv, hlt⟩
  · intro R' H'
    rw [e] at H' ⊢
    exact h2 R' H'

section Mirror

open RankR

theorem left3_of_right (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {lo hi : ℕ} {X : List α}
    (hR : Right3At C θ lam m lo hi (winv C.inv X)) :
    Left3At C θ lam m lo hi X := by
  have hC := K.ax
  have hww := winv_winv hC.inv_inv
  intro L M u R E Suf N H hlong hmeas hW hsuf hReserve hGuard

  have eA : ∀ L₀ : List α, winv C.inv (L₀ ++ M ++ u ++ R) =
      winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀
    simp [winv_append, List.append_assoc]
  have Hi : C.WordHyp θ (winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L)) := by
    rw [← eA]; exact wordHyp_winv hC hcan H
  have hlongi : C.LongOcc θ (winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L))
      (winv C.inv R) (winv C.inv u) (winv C.inv M ++ winv C.inv L) := by
    have := longOcc_winv hC hlong
    rw [eA, winv_append] at this
    exact this
  have hmeasi : ∃ a ∈ C.Root, FracPower a (winv C.inv u) ∧
      lo * a.length < 2 * (winv C.inv u).length ∧ 2 * (winv C.inv u).length < hi * a.length := by
    obtain ⟨a, ha, hf, h1, h2⟩ := hmeas
    exact ⟨winv C.inv a, hC.root_inv a ha, fracPower_winv C.inv hf,
      by rw [winv_length, winv_length]; exact h1, by rw [winv_length, winv_length]; exact h2⟩
  have hWi : winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L) =
      winv C.inv Suf ++ (List.replicate N (winv C.inv X)).flatten ++ winv C.inv E := by
    rw [← eA, hW, ← winv_pow]
    simp [winv_append, List.append_assoc]
  have hRC := hR _ _ _ _ (winv C.inv Suf) (winv C.inv E) N Hi hlongi hmeasi hWi
    (by rw [winv_length, winv_length]; exact hsuf)
    (by rw [winv_length, winv_length, winv_length, winv_length]; exact hReserve)
    (by
      simp only [List.length_append, winv_length] at hGuard ⊢
      omega)
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩

  have Hw := wordHyp_winv hC hcan H
  have I := mirror_iso K hcan htri H Hw
  set φ := mirLab C θ (L ++ M ++ u ++ R) with hφ
  have hci : (TState.ofWord C θ (winv C.inv R ++ winv C.inv u ++
      (winv C.inv M ++ winv C.inv L))).Cand C lam m kind (seq.map φ) (σ.map φ) := by
    rw [← eA]
    exact TState.cand_sys_iff.mpr (I.cand hc)
  have h0i : (seq.map φ)[0]? = some (winv C.inv R).length := by
    rw [List.getElem?_map, h0, Option.map_some, winv_length, hφ]
    exact congrArg some (mirLab_eq hlong)
  obtain ⟨hin, htr⟩ := hRC.2.2 kind (seq.map φ) (σ.map φ) hci h0i
  have hsl : ∀ i ∈ seq, i ∈ (TState.ofWord C θ (L ++ M ++ u ++ R)).labels :=
    fun i hi => List.mem_reverse.mp (hc.common.consecutive.subset hi)

  have hocc : ∀ i ∈ seq, ∃ Pi ui Si, C.LongOcc θ (L ++ M ++ u ++ R) Pi ui Si ∧
      Pi.length = i ∧ φ i = Si.length ∧
      Si.length + ui.length < (winv C.inv R ++ winv C.inv u ++ winv C.inv M).length := by
    intro i hi
    obtain ⟨Pi, ui, Si, h, hP⟩ := RankR.ofWord_label_occ hC H (hsl i hi)
    have hφi : φ i = Si.length := by rw [hφ, ← hP]; exact mirLab_eq h
    obtain ⟨v, S', hv, hlt⟩ := hin (φ i) (List.mem_map_of_mem hi)
    have h' := longOcc_winv hC h
    rw [eA] at h'
    have hlen : (winv C.inv Si).length =
        ((winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L)).take (φ i)).length := by
      rw [List.length_take, winv_length, hφi]
      have := congrArg List.length h'.1
      simp only [List.length_append, winv_length] at this ⊢
      omega
    obtain ⟨-, hvu, -⟩ := RankCtx.maxOcc_eq_of_start h'.1 hv.1 h'.2.1 hv.2.1 hlen
    rw [← hvu, winv_length] at hlt
    exact ⟨Pi, ui, Si, h, hP, hφi, by rw [← hφi]; exact hlt⟩
  refine ⟨fun i hi => ?_, fun L' H' => ?_⟩
  · obtain ⟨Pi, ui, Si, h, hP, -, hlt⟩ := hocc i hi
    have := congrArg List.length h.1
    simp only [List.length_append, winv_length] at this hlt
    omega
  ·
    have Hi' : C.WordHyp θ (winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L')) := by
      rw [← eA]; exact wordHyp_winv hC hcan H'
    have hc'' := htr (winv C.inv L') Hi'
    have Hw' := wordHyp_winv hC hcan H'
    have I' := (mirror_iso K hcan htri H' Hw').symm
    rw [← eA] at hc''
    have hcl := I'.cand (TState.cand_sys_iff.mp hc'')
    have hmap : ∀ i ∈ seq, mirLab C θ (winv C.inv (L' ++ M ++ u ++ R)) (φ i) =
        i + L'.length - L.length := by
      intro i hi
      obtain ⟨Pi, ui, Si, h, hP, hφi, hlt⟩ := hocc i hi
      have h' := longOcc_winv hC h
      rw [eA] at h'
      have h'a : C.LongOcc θ ((winv C.inv R ++ winv C.inv u ++ winv C.inv M) ++ winv C.inv L)
          (winv C.inv Si) (winv C.inv ui) (winv C.inv Pi) := by
        simpa only [List.append_assoc] using h'
      obtain ⟨S'', h₃⟩ := L519.longOcc_common_prefix (R' := winv C.inv L') h'a
        (by rw [winv_length, winv_length]; exact hlt)
      have h'' : C.LongOcc θ (winv C.inv (L' ++ M ++ u ++ R)) (winv C.inv Si) (winv C.inv ui)
          S'' := by
        rw [eA]; simpa only [List.append_assoc] using h₃
      rw [hφi, ← winv_length C.inv Si, mirLab_eq h'']
      have l1 := congrArg List.length h''.1
      have l2 := congrArg List.length h.1
      simp only [List.length_append, winv_length] at l1 l2 hlt
      omega
    have hσseq : ∀ i ∈ σ, i ∈ seq := hc.common.sub
    have e1 : (seq.map φ).map (mirLab C θ (winv C.inv (L' ++ M ++ u ++ R))) =
        seq.map (fun i => i + L'.length - L.length) := by
      rw [List.map_map]
      exact List.map_congr_left (fun i hi => hmap i hi)
    have e2 : (σ.map φ).map (mirLab C θ (winv C.inv (L' ++ M ++ u ++ R))) =
        σ.map (fun i => i + L'.length - L.length) := by
      rw [List.map_map]
      exact List.map_congr_left (fun i hi => hmap i (hσseq i hi))
    rw [e1, e2] at hcl
    exact hcl

end Mirror

theorem decide_eq3 [LinearOrder α] (K₀ : TC.Std C)
    (hcan : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) {lo hi : ℕ}
    {X : List α} (hR3 : Right3At C θ lam m lo hi X) (hL3 : Left3At C θ lam m lo hi X)
    {W W' Pre₀ E E' Suf' : List α} {N N' s e s' a : ℕ} {u : List α}
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hw : win W s (e - s) = win W' s' (e - s)) (hs : s < a) (hae : a + u.length < e)
    (he : e ≤ W.length) (he' : s' + (e - s) ≤ W'.length)
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hWb : W = Pre₀ ++ (List.replicate N X).flatten ++ E) (hp1 : Pre₀.length < a)
    (hpReserve : a + u.length + 3 * X.length < Pre₀.length + N * X.length)
    (hpGuard : a + u.length + 3 * X.length < e)
    (hWb' : W' = E' ++ (List.replicate N' X).flatten ++ Suf')
    (hq1 : E'.length + 3 * X.length < s' + (a - s))
    (hq2 : s' + (a - s) + u.length < E'.length + N' * X.length)
    (hqGuard : s' + 3 * X.length < s' + (a - s))
    (hbR : TwoAfterW C θ W a e) (hbL : TwoBeforeW C θ W' s' (s' + (a - s))) :
    (a ∈ C.canCfgW θ lam m (C.tieC θ lam m W) W ↔
      s' + (a - s) ∈ C.canCfgW θ lam m (C.tieC θ lam m W') W') := by
  have hC := K₀.ax
  obtain ⟨b0, hb0, hfb0, hlo0, hhi0⟩ := hmeas
  have ho' := ho.transfer hw (le_of_lt hs) (le_of_lt hae) he he' (Or.inl hs) (Or.inl hae)
  have hu : win W a u.length = u := ho.win
  have hu' : win W' (s' + (a - s)) u.length = u := ho'.win
  have hcM := win_congr (j := 0) (m := a - s) hw (by omega) he' (by omega)
  have hcM' := win_congr (j := a + u.length - s) (m := e - (a + u.length)) hw (by omega) he'
    (by omega)
  simp only [Nat.add_zero] at hcM
  rw [show s + (a + u.length - s) = a + u.length by omega,
    show s' + (a + u.length - s) = s' + (a - s) + u.length by omega] at hcM'
  have dec : ∀ (V : List α) (t b : ℕ), win V b u.length = u → t ≤ b → b + u.length ≤ t + (e - s) →
      t + (e - s) ≤ V.length →
      V = V.take t ++ win V t (b - t) ++ u ++ (win V (b + u.length) (t + (e - s) - (b + u.length)) ++
        V.drop (t + (e - s))) := by
    intro V t b hub h1 h2 h3
    have e1 := take_win V t (b - t)
    rw [Nat.add_sub_cancel' h1] at e1
    have e2 := win_drop (W := V) (i := b + u.length) (l := t + (e - s) - (b + u.length)) (by omega)
    rw [Nat.add_sub_cancel' h2] at e2
    rw [e1, e2]
    have e3 := take_win_drop (W := V) (s := b) (e := b + u.length) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left, hub] at e3
    exact e3
  have hWd := dec W s a hu (le_of_lt hs) (by omega) (by omega)
  have hW'd := dec W' s' (s' + (a - s)) hu' (by omega) (by omega) he'
  rw [show s' + (a - s) - s' = a - s by omega, ← hcM,
    show s' + (e - s) - (s' + (a - s) + u.length) = e - (a + u.length) by omega, ← hcM'] at hW'd
  rw [show s + (e - s) = e by omega] at hWd
  have hWl := congrArg List.length hWb
  have hW'l := congrArg List.length hWb'
  simp only [List.length_append, length_flatten_replicate] at hWl hW'l
  set L := W.take s with hLdef
  set M := win W s (a - s) with hMdef
  set M' := win W (a + u.length) (e - (a + u.length)) with hM'def
  set R := W.drop e with hRdef
  set L' := W'.take s' with hL'def
  set R' := W'.drop (s' + (e - s)) with hR'def
  have hLl : L.length = s := by rw [hLdef, List.length_take]; omega
  have hL'l : L'.length = s' := by rw [hL'def, List.length_take]; omega
  have hMl : M.length = a - s := win_length (by omega)
  have hM'l : M'.length = e - (a + u.length) := win_length (by omega)
  have hRl : R.length = W.length - e := by rw [hRdef, List.length_drop]
  have hR'l : R'.length = W'.length - (s' + (e - s)) := by rw [hR'def, List.length_drop]
  have hLM : (L ++ M).length = a := by rw [List.length_append, hLl, hMl]; omega
  have hL'M : (L' ++ M).length = s' + (a - s) := by rw [List.length_append, hL'l, hMl]
  have hX : (L ++ M ++ u ++ M').length = e := by
    simp only [List.length_append]; rw [hLl, hMl, hM'l]; omega
  have hlong : ∀ (V P Q : List α), V = P ++ u ++ Q → OccAt C θ V P.length u →
      C.LongOcc θ V P u Q := by
    intro V P Q hV hoV
    obtain ⟨P₁, Q₁, hl₁, hP₁⟩ := hoV
    have h1 : P₁ = P := by
      rw [← hl₁.prefix_eq, hP₁, hV, List.append_assoc, List.take_left' rfl]
    have h2 : Q₁ = Q := by
      have := hl₁.1.symm.trans hV
      rw [h1] at this
      simpa [List.append_assoc] using this
    rw [← h1, ← h2]
    exact hl₁
  have hlW := hlong W (L ++ M) (M' ++ R) (by rw [hWd]) (by rw [hLM]; exact ho)
  have hlW' := hlong W' (L' ++ M) (M' ++ R') (by rw [hW'd]) (by rw [hL'M]; exact ho')
  have HW : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R)) := by rw [← hWd]; exact H
  have HW' : C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')) := by rw [← hW'd]; exact H'
  have hlW2 : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R) := by
    rw [← hWd]; exact hlW
  have hlW2' : C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R') := by
    rw [← hW'd]; exact hlW'
  clear_value L M M' R L' R'

  have hRC : C.RightContext θ lam m lo hi (L ++ M) u M' R :=
    hR3 (L ++ M) u M' R Pre₀ E N HW hlW2 ⟨b0, hb0, hfb0, hlo0, hhi0⟩ (by rw [← hWd]; exact hWb)
      (by rw [hLM]; exact hp1) (by rw [hLM]; exact hpReserve) (by rw [hLM, hX]; exact hpGuard)
  have hLC : S71c.LeftContext C θ lam m lo hi L' M u (M' ++ R') :=
    hL3 L' M u (M' ++ R') E' Suf' N' HW' hlW2' ⟨b0, hb0, hfb0, hlo0, hhi0⟩
      (by rw [← hW'd]; exact hWb')
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append]; omega)

  have hTA : L510.TwoAfter C θ L M u M' R := by
    obtain ⟨q, j, hq, hj, v, S', hv, hlt⟩ := hbR
    refine ⟨q, j, ?_, ?_, v, S', ?_, ?_⟩
    · rw [← hWd, hLM]; exact hq
    · rw [← hWd]; exact hj
    · rw [← hWd]; exact hv
    · rw [hX]; exact hlt
  have hTB : L510.TwoBefore C θ L' M u (M' ++ R') := by
    obtain ⟨p, p₂, hp, hp₂, hlt⟩ := hbL
    have e : L' ++ M ++ u ++ (M' ++ R') = W' := hW'd.symm
    refine ⟨p, p₂, ?_, ?_, ?_⟩
    · rw [e, hL'M]; exact hp
    · rw [e]; exact hp₂
    · rw [hL'l]; exact hlt
  have ht := tie_two K₀ hcan htri h2n hlam HW HW' hlW2 hlW2' hRC hTA hLC hTB
  have key := L510.decide_local (lo := lo) (hi := hi) K₀ hcan htri HW HW' hlW2 hlW2'
    (Or.inr ⟨hRC, hTA⟩) (Or.inr ⟨hLC, hTB⟩) ht
  rw [← hWd, ← hW'd, hLM, hL'M] at key
  exact key

section Word

variable [LinearOrder α] {X : List α}

set_option maxHeartbeats 1000000 in
theorem cor_7_16_word11 (hC : C.Axioms) (hX0 : 0 < X.length) (hcom : Rank2.CommonLt2 C θ X)
    (NB : Blk.NamedBL C θ lam m 0 (2 * C.n + 1) X (C.tieC θ lam m))
    (h2n : 2 ≤ C.n) (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hR3 : Right3At C θ lam m 0 (2 * C.n + 1) X) (hL3 : Left3At C θ lam m 0 (2 * C.n + 1) X)
    {L₁ R₁ L₂ R₂ : List α} {S : ℕ}
    (hτ : 10 ≤ C.τ) (hS : C.τ ≤ S)
    (H₁ : C.WordHyp θ (L₁ ++ (List.replicate C.τ X).flatten ++ R₁))
    (H₂ : C.WordHyp θ (L₂ ++ (List.replicate C.τ X).flatten ++ R₂))
    (HY : C.WordHyp θ (L₁ ++ (List.replicate S X).flatten ++ R₂))
    (h₁ : C.canCfgW θ lam m (C.tieC θ lam m (L₁ ++ (List.replicate C.τ X).flatten ++ R₁))
      (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) = [])
    (h₂ : C.canCfgW θ lam m (C.tieC θ lam m (L₂ ++ (List.replicate C.τ X).flatten ++ R₂))
      (L₂ ++ (List.replicate C.τ X).flatten ++ R₂) = []) :
    C.canCfgW θ lam m (C.tieC θ lam m (L₁ ++ (List.replicate S X).flatten ++ R₂))
        (L₁ ++ (List.replicate S X).flatten ++ R₂) = [] ∧
      C.canR θ lam m (C.tieC θ lam m (L₁ ++ (List.replicate S X).flatten ++ R₂))
        (L₁ ++ (List.replicate S X).flatten ++ R₂) = L₁ ++ (List.replicate S X).flatten ++ R₂ := by
  have DB := fun {W W' : List α} {s e s' a : ℕ} {u : List α} =>
    @Blk.decide_eqBL α C θ lam m 0 (2 * C.n + 1) X (C.tieC θ lam m) hC NB.std0 NB.can_inv
      NB.tri_inv NB.right712 NB.left712 NB.tie NB.thinR NB.thinL W W' s e s' a u
  have hnil : C.canCfgW θ lam m (C.tieC θ lam m (L₁ ++ (List.replicate S X).flatten ++ R₂))
      (L₁ ++ (List.replicate S X).flatten ++ R₂) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    have hXl := hX0
    obtain ⟨u, ho⟩ := OccAt.of_label hC HY (mem_labels_of_canCfg ha)
    have hmeas := meas_all hC HY ho
    have hYl := pow_len (W := L₁ ++ (List.replicate S X).flatten ++ R₂) rfl
    have h1l := pow_len (W := L₁ ++ (List.replicate C.τ X).flatten ++ R₁) rfl
    have h2l := pow_len (W := L₂ ++ (List.replicate C.τ X).flatten ++ R₂) rfl
    have hend := ho.end_le
    have hτS : C.τ * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hS
    classical
    have hex : ∃ j, a ≤ L₁.length + j * X.length :=
      ⟨a, by have := Nat.le_mul_of_pos_right a hXl; omega⟩
    set j := Nat.find hex with hjdef
    have hj : a ≤ L₁.length + j * X.length := Nat.find_spec hex
    have hjmin : ∀ i, i < j → L₁.length + i * X.length < a := by
      intro i hi
      have := Nat.find_min hex hi
      omega
    by_cases hP : j + 7 ≤ C.τ
    ·
      have e2 : (j + 2) * X.length = j * X.length + 2 * X.length := by ring
      have m2 : (j + 2) * X.length ≤ C.τ * X.length := Nat.mul_le_mul_right _ (by omega)
      have e7 : (C.τ - 7) * X.length + 7 * X.length = C.τ * X.length := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have m7 : j * X.length ≤ (C.τ - 7) * X.length := Nat.mul_le_mul_right _ (by omega)
      have hendu : a + u.length < L₁.length + j * X.length + 2 * X.length := by
        by_contra hc
        have := hcom _ _ _ _ _ (max a L₁.length) (L₁.length + j * X.length + 2 * X.length) _ rfl
          ho (le_max_left _ _) (le_max_right _ _) (by omega) (by omega) (by omega)
        omega
      have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂) 0
          ((L₁.length + C.τ * X.length) - 0) =
          win (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) 0
            ((L₁.length + C.τ * X.length) - 0) := by
        simp only [Nat.sub_zero]
        unfold win
        simp only [List.drop_zero]
        rw [pow_take rfl hS, pow_take rfl le_rfl]
      have hX7 : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
          (L₁.length + (C.τ - 7) * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
        pow_win rfl (by omega)
      have hX8 : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
          (L₁.length + (C.τ - 8) * X.length) (8 * X.length) = (List.replicate 8 X).flatten :=
        pow_win rfl (by omega)
      have f1 : (C.τ - 8) * X.length + X.length = (C.τ - 7) * X.length := by
        rw [← Nat.succ_mul]; congr 1; omega
      have f2 : (C.τ - 8) * X.length + 8 * X.length = C.τ * X.length := by
        rw [← Nat.add_mul]; congr 1; omega
      have key := DB HY H₁ ho hw (Nat.zero_le _) (by omega) (by omega) (by omega)
        (by rcases Nat.eq_zero_or_pos a with h | h
            · exact Or.inr ⟨h, rfl⟩
            · exact Or.inl h) (Or.inl (by omega)) hmeas (Or.inl ⟨rfl, rfl⟩)
        (Or.inr ⟨L₁.length + (C.τ - 7) * X.length, by omega, Nat.zero_le _, by omega, hX7⟩)
        (Or.inr ⟨L₁.length + (C.τ - 8) * X.length, by omega, Nat.zero_le _, by omega, hX8⟩)
        (Or.inl ⟨rfl, rfl⟩)
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
      simp only [Nat.zero_add, Nat.sub_zero] at key
      rw [h₁] at key
      exact List.not_mem_nil (key.mp ha)
    · have hj1 := hjmin (j - 1) (by omega)
      set j' := Nat.findGreatest (fun i => L₁.length + i * X.length ≤ a + u.length) S with hj'def
      have hj'1 : L₁.length + j' * X.length ≤ a + u.length :=
        Nat.findGreatest_spec (P := fun i => L₁.length + i * X.length ≤ a + u.length)
          (Nat.zero_le S) (by omega)
      have hj'S : j' ≤ S := Nat.findGreatest_le S
      have hj'max : j' < S → a + u.length < L₁.length + (j' + 1) * X.length := by
        intro hlt
        have := Nat.findGreatest_is_greatest (P := fun i => L₁.length + i * X.length ≤ a + u.length)
          (n := S) (k := j' + 1) (by omega) (by omega)
        omega
      have hj'Sx : j' * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hj'S
      by_cases hSc : S - j' + 7 ≤ C.τ
      ·
        have hj'7 : 7 ≤ j' := by omega
        have e7 : (S - C.τ) * X.length + 7 * X.length = (S - C.τ + 7) * X.length := by ring
        have m7 : (S - C.τ + 7) * X.length ≤ j' * X.length := Nat.mul_le_mul_right _ (by omega)
        have eS : (S - C.τ) * X.length + C.τ * X.length = S * X.length := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hS]
        have hst : L₁.length + (S - C.τ) * X.length < a := by
          by_contra hc
          have := hcom _ _ _ _ _ (max a L₁.length) (L₁.length + j' * X.length) _ rfl ho
            (le_max_left _ _) (le_max_right _ _) (by omega) hj'1 (by omega)
          omega
        have hd1 : (L₁ ++ (List.replicate S X).flatten ++ R₂).drop
            (L₁.length + (S - C.τ) * X.length) = (List.replicate C.τ X).flatten ++ R₂ := by
          rw [pow_drop rfl (by omega), show S - (S - C.τ) = C.τ by omega]
        have hd2 : (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).drop L₂.length =
            (List.replicate C.τ X).flatten ++ R₂ := by
          rw [List.append_assoc, List.drop_left]
        have hle : L₂.length + ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
            (L₁.length + (S - C.τ) * X.length)) =
            (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).length := by omega
        have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length)
            ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length)) =
            win (L₂ ++ (List.replicate C.τ X).flatten ++ R₂) L₂.length
            ((L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length)) := by
          have hlen : (L₁ ++ (List.replicate S X).flatten ++ R₂).length -
              (L₁.length + (S - C.τ) * X.length) =
              (L₂ ++ (List.replicate C.τ X).flatten ++ R₂).length - L₂.length := by omega
          rw [win_full, hlen, win_full, hd1, hd2]
        have hX7 : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length) (7 * X.length) = (List.replicate 7 X).flatten :=
          pow_win rfl (by omega)
        have hLE : LeftEnd7 X (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length) a u.length := by
          refine ⟨win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length + 7 * X.length)
            (a + u.length - (L₁.length + (S - C.τ) * X.length) - 7 * X.length), ?_⟩
          rw [← hX7, ← win_add]
          congr 1
          omega
        have hX8r : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (S - C.τ) * X.length) (8 * X.length) = (List.replicate 8 X).flatten :=
          pow_win rfl (by omega)
        have f3 : (S - C.τ) * X.length + 8 * X.length ≤ S * X.length := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have key := DB HY H₂ ho hw (by omega) (by omega) le_rfl (by omega) (Or.inl hst)
          (by
            rcases Nat.lt_or_ge (a + u.length) (L₁ ++ (List.replicate S X).flatten ++ R₂).length
              with h | h
            · exact Or.inl h
            · exact Or.inr ⟨by omega, hle⟩) hmeas (Or.inr hLE) (Or.inl ⟨rfl, hle⟩)
          (Or.inl ⟨rfl, hle⟩) (Or.inr ⟨by omega, hX8r⟩) (Or.inl ⟨rfl, hle⟩)
          (Or.inr (Or.inr ⟨rfl, hle⟩))
        rw [h₂] at key
        exact List.not_mem_nil (key.mp ha)
      ·
        have hj'lt : j' < S := by omega
        have hm := hj'max hj'lt
        have hj'5 : j' + 4 ≤ S := by omega
        have hj5 : 4 ≤ j := by omega
        have hjj : j ≤ j' + 1 := by
          have h3 : (j - 1) * X.length < (j' + 1) * X.length := by omega
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        have e2 : (j + 2) * X.length = j * X.length + 2 * X.length := by ring
        have m2 : (j + 2) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ (by omega)
        have hendu : a + u.length < L₁.length + j * X.length + 2 * X.length := by
          by_contra hc
          have := hcom _ _ _ _ _ (max a L₁.length) (L₁.length + j * X.length + 2 * X.length) _ rfl
            ho (le_max_left _ _) (le_max_right _ _) (by omega) (by omega) (by omega)
          omega
        have hj'j : j' ≤ j + 1 := by
          have h3 : j' * X.length < (j + 2) * X.length := by omega
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        obtain ⟨wd, hwd⟩ : ∃ wd, wd = j' + 8 - j := ⟨_, rfl⟩
        have ej1 : (j - 1) * X.length + X.length = j * X.length := by
          rw [← Nat.succ_mul, show (j - 1).succ = j by omega]
        have ej3 : (j - 1 + 3) * X.length = j * X.length + 2 * X.length := by
          rw [show j - 1 + 3 = j + 2 by omega]; ring
        have ej4 : (j + 1) * X.length = j * X.length + X.length := by ring
        have e5 : (j - 4) * X.length + 3 * X.length = (j - 1) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have e6 : (j' + 4) * X.length = (j' + 1) * X.length + 3 * X.length := by ring
        have e6' : (j' + 4) * X.length = (j' + 1) * X.length + 3 * X.length := by ring
        have m6 : (j' + 4) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hj'5
        have ewd : (j - 4) * X.length + wd * X.length = (j' + 4) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have e8 : (j' + 1) * X.length ≤ (j - 4) * X.length + 6 * X.length := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have mwd : wd * X.length ≤ 9 * X.length := Nat.mul_le_mul_right _ (by omega)
        have mτ : 10 * X.length ≤ C.τ * X.length := Nat.mul_le_mul_right _ hτ
        have e1v : 1 * X.length = X.length := Nat.one_mul _

        have sh := fun (p' : ℕ) (hp' : p' + 3 ≤ S) =>
          occ_shift (C := C) (θ := θ) (X := X) (W := L₁ ++ (List.replicate S X).flatten ++ R₂)
            (W' := L₁ ++ (List.replicate S X).flatten ++ R₂) (p := j - 1) (w := 3) (p' := p')
            rfl rfl ho (by omega) hp' (by omega) (by omega)
        have sh₁ := fun (p' : ℕ) (hp' : p' + 3 ≤ C.τ) =>
          occ_shift (C := C) (θ := θ) (X := X) (W := L₁ ++ (List.replicate S X).flatten ++ R₂)
            (W' := L₁ ++ (List.replicate C.τ X).flatten ++ R₁) (p := j - 1) (w := 3) (p' := p')
            rfl rfl ho (by omega) hp' (by omega) (by omega)
        have o1 := sh j (by omega)
        have o2 : OccAt C θ (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (a + X.length + X.length) u := by
          apply ho.shift (Pre := L₁) (X := X) (N := S) (Post := R₂) rfl
          · omega
          · omega
          · omega
          · omega
          · simp
        have c0 := sh₁ 4 (by omega)
        have c1 := sh₁ 3 (by omega)
        have c2 := sh₁ 2 (by omega)
        rw [show L₁.length + j * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length by omega] at o1
        rw [show L₁.length + 4 * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) by omega] at c0
        rw [show L₁.length + 3 * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) - X.length
          by omega] at c1
        rw [show L₁.length + 2 * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) - X.length
            - X.length by omega] at c2
        clear sh sh₁
        have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j - 4) * X.length)
            ((L₁.length + (j' + 4) * X.length) - (L₁.length + (j - 4) * X.length)) =
            win (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) (L₁.length + 1 * X.length)
            ((L₁.length + (j' + 4) * X.length) - (L₁.length + (j - 4) * X.length)) := by
          rw [show (L₁.length + (j' + 4) * X.length) - (L₁.length + (j - 4) * X.length) =
            wd * X.length by omega, pow_win rfl (by omega), pow_win rfl (by omega)]
        have r1 : L₁.length + (j - 4) * X.length < a := by clear * - e5 hj1; omega
        have r2 : a + u.length < L₁.length + (j' + 4) * X.length := by clear * - hm e6; omega
        have r3 : L₁.length + (j' + 4) * X.length ≤
            (L₁ ++ (List.replicate S X).flatten ++ R₂).length := by
          clear * - e6 e6' m6 hYl; omega
        have r4 : L₁.length + 1 * X.length + ((L₁.length + (j' + 4) * X.length) -
            (L₁.length + (j - 4) * X.length)) ≤
            (L₁ ++ (List.replicate C.τ X).flatten ++ R₁).length := by
          clear * - ewd mwd mτ h1l e1v; omega
        have r5 : L₁.length < a := by clear * - hj1; omega
        have r6 : a + u.length + 3 * X.length < L₁.length + S * X.length := by
          clear * - hm e6' m6; omega
        have r7 : a + u.length + 3 * X.length < L₁.length + (j' + 4) * X.length := by
          clear * - hm e6; omega
        have r8 : L₁.length + 3 * X.length <
            L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) := by
          clear * - e5 hj1 e1v; omega
        have rBase : L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) + u.length <
            L₁.length + C.τ * X.length := by
          clear * - e5 hj1 e1v hm e8 mτ; omega
        have rMid : L₁.length + 1 * X.length + 3 * X.length <
            L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) := by
          clear * - e5 hj1; omega
        have r11 : a + X.length + X.length + u.length < L₁.length + (j' + 4) * X.length := by
          clear * - hm e6; omega
        have r12 : L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) - X.length
            - X.length < L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length))
              - X.length := by clear * - e5 hj1 hXl; omega
        have rUpper : L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) - X.length
            < L₁.length + 1 * X.length + (a - (L₁.length + (j - 4) * X.length)) := by
          clear * - e5 hj1 hXl; omega
        have rTop : L₁.length + 1 * X.length < L₁.length + 1 * X.length +
            (a - (L₁.length + (j - 4) * X.length)) - X.length - X.length := by
          clear * - e5 hj1 hXl; omega
        have r15 : a < a + X.length := by clear * - hXl; omega
        have rLarge : a + X.length < a + X.length + X.length := by clear * - hXl; omega
        have key := decide_eq3 NB.std0 NB.can_inv NB.tri_inv h2n hlam hR3 hL3
          (Pre₀ := L₁) (E := R₂) (N := S) (E' := L₁) (Suf' := R₁) (N' := C.τ)
          HY H₁ ho hw r1 r2 r3 r4 hmeas rfl r5 r6 r7 rfl r8 rBase rMid
          (twoAfter_of hC HY (occAt_mem hC HY ho) o1 o2 r15 rLarge r11)
          (twoBefore_of hC H₁ (occAt_mem hC H₁ c0) c1 c2 rUpper r12 rTop)
        rw [h₁] at key
        exact List.not_mem_nil (key.mp ha)
  exact ⟨hnil, canR_of_nil hnil⟩

end Word

end Context

section Tower

open RankR Ind S71d GapMid TurnProp Sh719 RunCls Cnt4

variable {m n τ k : ℕ}

theorem noReach3_ctxR (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hn : 36 * τ + 16 ≤ n)
    {Y : Wd m} (hprim : Primitive Y) :
    NoReach3 (ctxR T) (5 * τ + 3) (thr n τ) mSeq Y := by
  intro W Pre Post u Nw p kind seq σ hW H ho hPre hreserve hc hfirst ut hfinal
  by_contra hcon
  have hn1 : 1 ≤ n := by omega
  have hτn : τ ≤ n := by omega
  have hp0 : pt seq 0 = p := pt_of_get hfirst
  have h0 : pt seq 0 ≤ p := hp0.le
  have hlast : p + 3 * Y.length ≤ pt seq (seq.length - 1) := by
    have h : pt seq (seq.length - 1) = ut := by
      apply pt_of_get
      rw [← List.getLast?_eq_getElem?]
      exact hfinal
    omega
  have hend : p + 3 * Y.length + u.length < Pre.length + Nw * Y.length := by
    have := hprim.length_pos
    omega
  have hocc : ∀ s, s ≤ 3 → OccAt (ctxR T) (5 * τ + 3) W (p + s * Y.length) u := by
    intro s hs
    have hs3 : s * Y.length ≤ 3 * Y.length := Nat.mul_le_mul_right _ hs
    exact ho.shift hW hPre (by omega) (by omega) (by omega) (Nat.add_mul_mod_self_right _ _ _)
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T hn1 hτ hτn
  obtain ⟨hm, h21, hlam, hgap, hbbb⟩ := params T hn
  have hYl := hprim.length_pos
  have hs := TState.ofWord_sorted hC H
  have hcons := hc.common.consecutive
  have hsq : seq.Pairwise (· < ·) := hs.sublist hcons.sublist
  have h2 := hc.common.two
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by
    show τ + 1 ≤ 5 * τ + 3
    omega
  have hA : W = Pre ++ (List.replicate Nw Y).flatten ++ Post := hW
  have hmem : ∀ s, s ≤ 3 → ∃ i, i < seq.length ∧ pt seq i = p + s * Y.length := by
    intro s hs3
    have : s * Y.length ≤ 3 * Y.length := Nat.mul_le_mul_right _ hs3
    exact exists_pt_of_between hcons hs (by omega) (occAt_mem hC H (hocc s hs3)) (by omega)
      (by omega)
  have hv := mSeq_first

  obtain ⟨i1, hi1, hpi1⟩ := hmem 1 (by norm_num)
  rw [Nat.one_mul] at hpi1
  have hi1pos : 0 < i1 := lt_of_pt_lt hsq (by omega) (by rw [hpi1]; omega)
  have hpt1le : pt seq 1 ≤ p + Y.length := by
    have := pt_le hsq (show 1 ≤ i1 by omega) hi1
    omega
  rcases Nat.lt_or_ge (pt seq 1) (p + Y.length) with hlt1 | hge1
  ·
    have hk2 : 1 < i1 := lt_of_pt_lt hsq (by omega) (by rw [hpi1]; omega)
    have hendW : ∀ (c : ℕ) (w : Wd m), OccAt (RankR.ctxR T) (5 * τ + 3) W c w →
        c ≤ pt seq 0 + 2 * Y.length → c + Y.length + w.length < Pre.length + Nw * Y.length := by
      intro c w ow hc2
      obtain ⟨P₁, S₁, hl₁, hP₁⟩ := ow
      obtain ⟨P₂, S₂, hl₂, hP₂⟩ := hocc 2 (by norm_num)
      have := end_mono hl₁ hl₂ (by omega)
      omega
    have hper := period_start hC H hθ hcons hA hYl (k := i1) hi1pos hi1 (by omega) (by omega)
      hendW (by omega)
    rcases (show i1 = 2 ∨ i1 = 3 ∨ 4 ≤ i1 by omega) with e | e | e
    · subst e
      have := orbit_label hC H hm h21 hlam hgap hc hSτ hA hper (by omega) hendW (j := 1) le_rfl
        (by omega)
      exact CovWider.mSeq_24 (by simpa using this)
    · subst e
      have := orbit_label hC H hm h21 hlam hgap hc hSτ hA hper (by omega) hendW (j := 2)
        (by omega) (by omega)
      have e3 : RankR.mSeq 3 = 1 := hv.2.2.2.1
      have e6 : RankR.mSeq 6 = 2 := hv.2.2.2.2.2.2.1
      have h36 : RankR.mSeq 3 = RankR.mSeq 6 := by simpa using this
      omega
    · apply hbbb 2 i1 (by omega)
      intro j' hj'
      have := orbit_label hC H hm h21 hlam hgap hc hSτ hA hper (by omega) hendW (j := 1 + j')
        (by omega) (by omega)
      rw [show 1 + j' + 1 = 2 + j' by omega, show i1 + (2 + j') = 2 + j' + i1 by omega] at this
      exact this

  have hpt1 : pt seq 1 = p + Y.length := by omega
  obtain ⟨i2, hi2, hpi2⟩ := hmem 2 (by norm_num)
  have o2' : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (0 + 1) + Y.length) u := by
    rw [Nat.zero_add, hpt1, show p + Y.length + Y.length = p + 2 * Y.length by omega]
    exact hocc 2 (by norm_num)
  obtain ⟨hl2, hpt2⟩ := next_shift hC H hθ hcons hA (j := 0) (u := u) (by omega)
    (by simp only [Nat.zero_add]; omega)
    ⟨i2, hi2, by simp only [Nat.zero_add]; omega⟩ o2' (by omega)
    (by simp only [Nat.zero_add]; omega)
  simp only [Nat.zero_add] at hl2 hpt2
  obtain ⟨i3, hi3, hpi3⟩ := hmem 3 le_rfl
  have o3' : OccAt (RankR.ctxR T) (5 * τ + 3) W (pt seq (1 + 1) + Y.length) u := by
    rw [hpt2, hpt1, show p + Y.length + Y.length + Y.length = p + 3 * Y.length by omega]
    exact hocc 3 le_rfl
  have f1 : pt seq 1 + Y.length = pt seq (1 + 1) := by rw [hpt2]
  have f2 : pt seq i3 = pt seq (1 + 1) + Y.length := by rw [hpt2]; omega
  have f3 : pt seq (1 + 1) + Y.length + u.length < Pre.length + Nw * Y.length := by
    rw [hpt2]; omega
  obtain ⟨hl3, hpt3⟩ := next_shift hC H hθ hcons hA (j := 1) (u := u) (by omega)
    f1 ⟨i3, hi3, f2⟩ o3' (by omega) f3
  have e3 : pt seq 3 = p + 3 * Y.length := by
    have : pt seq 3 = pt seq 2 + Y.length := hpt3
    omega
  have e2 : pt seq 2 = p + 2 * Y.length := by omega
  exact run4_start hC H hm h21 hlam hgap hc hSτ hA (u := u) hv.2.1 hv.2.2.1 (by omega)
    (by omega) (by omega) (by omega)
    (by rw [hp0]; simpa using hocc 0 (by norm_num))
    (by rw [hpt1]; simpa using hocc 1 (by norm_num))
    (by rw [e2]; exact hocc 2 (by norm_num))
    (by rw [e3]; exact hocc 3 le_rfl) (by omega) (by omega)

end Tower

section Assembly

open RankR Ind

variable {m n τ k : ℕ}

theorem ih11_of_parts11 (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (N37.ctx6B T (tieCR T))) (hT : T.toTower.RelSpecUpTo k)
    (hτ : 10 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hp : Primitive A)
    (hthinR : ThinR (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A (tieCR T))
    (hthinL : ThinL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A (tieCR T))
    (hR7 : Blk.Right712AtL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A)
    (hL7 : Blk.Left712AtL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A)
    (hcom : Rank2.CommonLt2 (ctxR T) (5 * τ + 3) A)
    (h717 : ∀ (L₁ R₁ L₂ R₂ : Wd m) (S : ℕ), τ ≤ S →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) →
      L₁ ++ (List.replicate S A).flatten ++ R₂ ∈
        S47.SCan (ctxR T) ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1))) :
    ∀ (L₁ R₁ L₂ R₂ : Wd m),
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can := by
  intro L₁ R₁ L₂ R₂ h1 h2 N hN
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T (by omega) (by omega : 2 ≤ τ) (by omega)
  rw [N37.S.S71c.memCan_iff_H T (tieCR T) dec H (by omega) (by omega) hT] at h1 h2 ⊢
  obtain ⟨hs1, hf1⟩ := h1
  obtain ⟨hs2, hf2⟩ := h2
  have K₀ := ctxR_std T (by omega) (by omega)
  letI := fbOrd m
  have NB : Blk.NamedBL (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A
      ((ctxR T).tieC (5 * τ + 3) (thr n τ) mSeq) :=
    ⟨K₀, ctxR_can_winv T, ctxR_tri_winv T, hR7, hL7,
      L510.tieAgree_tieCR T (by omega) (by omega) 0 _, hthinR, hthinL⟩
  have hκ : ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) +
      ((7 * (ctxR T).τ + 4 : ℕ) : ℚ) ≤ ((ctxR T).n : ℚ) := by
    rw [ctxR_τ, ctxR_n]
    push_cast
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  have hY := h717 L₁ R₁ L₂ R₂ N hN hs1 hs2
  have hτ1 : 1 ≤ (ctxR T).τ := by rw [ctxR_τ]; omega
  have H₁ := wordHyp_of_scan rfl hτ1 hκ hs1
  have H₂ := wordHyp_of_scan rfl hτ1 hκ hs2
  have HY := wordHyp_of_scan rfl hτ1 hκ hY
  have hfix := L510.noTurnOfFixed (θ := 5 * (ctxR T).τ + 3) (lam := thr n τ) (m := mSeq)
    (tieW := tieCR T) hC (rootNotInv_ctxR T (by omega) hC)
  have hpi : Primitive (winv (ctxR T).inv A) := by
    rw [ctxR_winv]; exact S41.primitive_invRev hp
  have hNoReach := noReach3_ctxR T (by omega) hn hp
  have hNoReachInv := noReach3_ctxR T (by omega) hn hpi
  have hR3 : Right3At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A :=
    right3_of_noReach hC hSτ hNoReach
  have hL3 : Left3At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) A :=
    left3_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) (right3_of_noReach hC hSτ hNoReachInv)
  obtain ⟨hl1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have r := cor_7_16_word11 (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (X := A)
    hC hp.length_pos hcom NB (by rw [ctxR_n]; omega)
    (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact hl1) hR3 hL3 (S := N) (by rw [ctxR_τ]; exact hτ)
    (by rw [ctxR_τ]; exact hN) H₁ H₂ HY (hfix _ H₁ hf1) (hfix _ H₂ hf2)
  exact ⟨hY, r.2⟩

theorem ih11_std11 (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)
    (H : Sec6.Hyp (N37.ctx6B T (tieCR T))) (hT : T.toTower.RelSpecUpTo k)
    (hτ : 10 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hp : Primitive A) (hc : CycRed A)
    (hrel : ∀ j, j ≤ k → (List.replicate n A).flatten ∉ T.Rel j)
    (K : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq A)
    (Ki : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv A)) :
    ∀ (L₁ R₁ L₂ R₂ : Wd m),
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (rankData T (tieCR T) dec).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (rankData T (tieCR T) dec).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈
        (rankData T (tieCR T) dec).Can := by
  obtain ⟨hC, -, hSτ⟩ := RankR.hyps T (by omega) (by omega : 2 ≤ τ) (by omega)
  have K₀ := ctxR_std T (by omega) (by omega)
  refine ih11_of_parts11 T dec H hT hτ hn hp
    (Thin.thinR_tower T (by omega) (by omega) K 0 _)
    (Thin.thinL_tower T (by omega) (by omega) Ki 0 _)
    (Blk.right712L_done hC hSτ K)
    (Blk.left712AtL_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T)
      (Blk.right712L_done hC hSτ Ki))
    (Rank2.commonLt2_of_std hC K) ?_
  intro L₁ R₁ L₂ R₂ S hS hs1 hs2
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := K.r78
  have hak : (List.replicate (ctxR T).τ (a₀ ++ a₁)).flatten <:+: A.rotate kr := by
    rw [hrot]
    exact (pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
  exact lemma_7_17 hC (by rw [ctxR_τ]; omega) K.prim K.notRoot ha hak (ih11Prev_of T hp hc hrel)
    hs1 hs2 le_rfl le_rfl (by rw [ctxR_τ]; exact hS)

theorem ih11_ge3_11 (T : TowerFull m n τ 0 (k : ℕ∞)) (hk : 2 ≤ k) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n % 2 = 1) (hτ : 10 ≤ τ) (hn : 36 * τ + 17 ≤ n) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  have H := R557.Floor.N37.W.N37.S.N37.hyp_tieCRBWider T (by omega) hn hodd hT
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hr78 : k < 2 → ∀ X : Wd m, Primitive X → CycRed X →
      (∀ j, 1 ≤ j → j ≤ k → (List.replicate n X).flatten ∉ T.Rel j) →
      (List.replicate n X).flatten ∉ relDef T → R78 (ctxR T) X :=
    fun hk2 => absurd hk2 (by omega)
  have hrelk : ∀ j, j ≤ k → (List.replicate n A).flatten ∉ T.Rel j := by
    intro j hj
    have := hrel j (by omega)
    rwa [setData_rel_of_le T _ hj] at this
  have htop : (List.replicate n A).flatten ∉ relDef T := by
    have := hrel (k + 1) le_rfl
    rwa [setData_rel_succ] at this
  have h1' := h1
  rw [N37.S.S71c.memCan_iff_H T (tieCR T) (T.dec k) H (by omega) (by omega) hT] at h1'
  have hW : L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ T.Can k := by
    have := h1'.1.1; rwa [ctxR_Can] at this
  have hXW : (List.replicate τ A).flatten <:+: L₁ ++ (List.replicate τ A).flatten ++ R₁ :=
    ⟨L₁, R₁, rfl⟩
  have hlow : ∀ j, 1 ≤ j → j ≤ k → (List.replicate n A).flatten ∉ T.Rel j :=
    fun j _ hj => hrelk j hj
  have h78 : R78 (ctxR T) A := r78_of' T hr78 hC (by omega) (by omega) hp hc hW hXW hlow htop
  have K := std_of T (by omega) (by omega) hp htop h78
  have Ki := std_inv T hr78 hC (by omega) (by omega) hp hc hW hXW hlow htop
  exact ih11_std11 T (T.dec k) H hT hτ (by omega) hp hc hrelk K Ki L₁ R₁ L₂ R₂ h1 h2 N hN

theorem ih11_rank2_11 (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
    (hcan1 : ∀ X, T.can 1 X = Low.can1 n X) (hodd : n % 2 = 1) (hτ : 10 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) :
    ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
      (∀ j, j ≤ 1 + 1 → (List.replicate n A).flatten ∉ (setData T (Final.DF T)).Rel j) →
      L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (Final.DF T).Can →
      L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (Final.DF T).Can →
      ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (Final.DF T).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  have hL := Rank2.letterCase_holds T hT hcan1 hodd (by omega) (by omega)
  have H := R557.Floor.N37.W.N37.S.N37.hyp_tieCRBWider T (by omega) hn hodd hT
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have K₀ := ctxR_std T (by omega) (by omega)
  have hrelk : ∀ j, j ≤ 1 → (List.replicate n A).flatten ∉ T.Rel j := fun j hj => by
    have := hrel j (by omega)
    rwa [setData_rel_of_le T _ hj] at this
  have htop : (List.replicate n A).flatten ∉ relDef T := by
    have := hrel (1 + 1) le_rfl
    rwa [setData_rel_succ] at this
  by_cases hroot : ∃ c ∈ (ctxR T).Root, CycContains A (List.replicate τ c).flatten
  · obtain ⟨c, hcR, hcc⟩ := hroot
    have h78 := Rank2.r78_of_cyc T hC hcR (by omega) hcc
    have hci : CycContains (FreeGroup.invRev A)
        (List.replicate τ (FreeGroup.invRev c)).flatten := by
      have := cycContains_invRev hcc
      rwa [S41.invRev_pow] at this
    have hcR' : FreeGroup.invRev c ∈ (ctxR T).Root := by
      have := hC.root_inv _ hcR
      rwa [ctxR_winv] at this
    have h78i := Rank2.r78_of_cyc T hC hcR' (by omega) hci
    have K := std_of T (by omega) (by omega) hp htop h78
    have Ki : Std (ctxR T) (5 * τ + 3) (thr n τ) mSeq (winv (ctxR T).inv A) := by
      rw [ctxR_winv]
      exact std_of T (by omega) (by omega) (S41.primitive_invRev hp) (IH11F.htop_inv T hC htop)
        h78i
    exact ih11_std11 T (T.dec 1) H hT hτ (by omega) hp hc hrelk K Ki L₁ R₁ L₂ R₂ h1 h2 N hN
  · simp only [not_exists, not_and] at hroot
    have hs1 := ((N37.S.S71c.memCan_iff_H T (tieCR T) (T.dec 1) H (by omega) (by omega) hT).1
      h1).1
    have hW : L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ T.Can 1 := by
      have := hs1.1
      rwa [ctxR_Can] at this
    have hX := cycl_of T le_rfl (by omega) hp hc hW ⟨L₁, R₁, rfl⟩ (fun j _ hj => hrelk j hj)
    rcases Low.r78_or_letter_two T hT hC (by omega) (by omega) hX hp (fun j _ hj => hrelk j hj)
        htop with h78 | ⟨d, hd⟩
    · obtain ⟨c, hcR, hcc⟩ := Rank2.cyc_of_r78 T h78
      exact absurd hcc (hroot c hcR)
    have hLW : Rank2.LetterWord T A :=
      ⟨hp, hc, fun h => htop ((mem_root T).1 h), ⟨d, hd⟩, hroot⟩
    obtain ⟨hR7, hTR, hTL⟩ := hL A hLW
    have hR7i := (hL _ (Rank2.letterWord_inv T hC hLW)).1
    have hL7 := L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T)
      (by rw [ctxR_winv]; exact hR7i)
    obtain ⟨kd, hkd⟩ := hd
    have hfree : ∀ c ∈ (ctxR T).Root, ∀ w, FracPower c w →
        ¬ List.replicate (ctxR T).τ d <:+: w :=
      fun c hc w hw => Rank2.root_no_letter T (by omega) hc hw d
    refine ih11_of_parts11 T (T.dec 1) H hT hτ (by omega) hp hTR hTL
      (right712L_of_7 hR7) (left712L_of_7 hL7)
      (Rank2.commonLt2_letter (C := ctxR T) hkd hfree) ?_ L₁ R₁ L₂ R₂ h1 h2 N hN
    intro L₁ R₁ L₂ R₂ S hS hs1 hs2
    exact Rank2.lemma_7_17_letter (C := ctxR T) (by rw [ctxR_τ]; omega) hkd hfree
      (ih11Prev_of T hp hc hrelk) hs1 hs2 le_rfl le_rfl hS

theorem splice_of {m n τ : ℕ} (hτ : 10 ≤ τ) (hodd : n % 2 = 1) (hn : 36 * τ + 17 ≤ n) :
    ∀ k (s : Final5.Stage3 m n τ (k + 1)), BurnsideOdd.Final.IH11C s.val := by
  intro k s
  obtain ⟨T, hT, hI⟩ := s
  cases k with
  | zero => exact ih11_rank2_11 T hT (hI.2 rfl) hodd hτ hn
  | succ k => exact ih11_ge3_11 T (by omega) hT hodd hτ hn

end Assembly

end BurnsideOdd.TenSplice

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

namespace BurnsideOdd.TenLetter

open Low RankR Ind RankCtx S71 S71b S71c S71d L510 Thin Rank2 Blk LetterY6 GapMid GapMid2 Letter6 RunCls

private theorem phaseInside {α : Type*} {X : List α} {d : α} {τ : ℕ}
    (htau : 0 < τ) (hd : List.replicate τ d <:+: X) :
    ∃ t, t < X.length ∧ t + τ ≤ X.length ∧ ∀ i, i < τ → pw X (t+i) = some d := by
  obtain ⟨P,Q,h⟩ := hd
  subst X
  refine ⟨P.length, by simp; omega, by simp, ?_⟩
  intro i hi
  rw [pw_of_lt (by simp; omega)]
  simp [List.append_assoc, List.getElem?_append_right, List.getElem?_append_left, hi]

section Block

variable {m : ℕ}

theorem gap3 {τ : ℕ} (hτ1 : 1 ≤ τ) {X : Wd m} {d : Fin m × Bool} (hXr : CycRed X)
    (hnd : ∃ z ∈ X, z ≠ d) {t : ℕ} (ht : t < X.length) (hfit : t + τ ≤ X.length)
    (htd : ∀ i, i < τ → pw X (t + i) = some d) (hXτ : τ ≤ X.length)
    {W Pre R₀ : Wd m} (hW : W = Pre ++ (List.replicate 3 X).flatten ++ R₀) {q q' : ℕ}
    (hq : q ≤ Pre.length + t + τ) (hq' : Pre.length + t + 2 * X.length ≤ q')
    (hqW : q' ≤ W.length) : LBlock τ (win W q (q' - q)) := by
  have hWl := pow_len hW
  obtain ⟨q₀, h01, h02, h03⟩ : ∃ q₀, q ≤ q₀ ∧ Pre.length ≤ q₀ ∧ q₀ ≤ Pre.length + t + τ :=
    ⟨q + (Pre.length - q), by omega, by omega, by omega⟩
  obtain ⟨e, he1, he2, he3⟩ : ∃ e, e ≤ q' ∧ e ≤ Pre.length + 3 * X.length ∧
      Pre.length + t + 2 * X.length ≤ e :=
    ⟨q' - (q' - (Pre.length + 3 * X.length)), by omega, by omega, by omega⟩
  have hsplit : win W q (q' - q) = win W q (q₀ - q) ++ win W q₀ (e - q₀) ++ win W e (q' - e) := by
    have a1 := win_add W q (q₀ - q) (e - q₀)
    have a2 := win_add W q ((q₀ - q) + (e - q₀)) (q' - e)
    rw [show q + (q₀ - q) = q₀ by omega] at a1
    rw [show q + ((q₀ - q) + (e - q₀)) = e by omega,
      show (q₀ - q) + (e - q₀) + (q' - e) = q' - q by omega, a1] at a2
    exact a2
  rw [hsplit]
  have hX4 : 3 * X.length = (List.replicate 3 X).flatten.length := (length_flatten_replicate _ _).symm
  have hfr : FracPower X (win W q₀ (e - q₀)) := by
    refine ⟨3, ?_⟩
    have h4 := pow_win hW (p := 0) (w := 3) (by norm_num)
    simp only [Nat.zero_mul, Nat.add_zero] at h4
    rw [← h4]
    exact win_sub W (by omega) (by omega) (by omega)
  have hGl : (win W q₀ (e - q₀)).length = e - q₀ := win_length (by omega)
  refine lblock_at hτ1 hXr hnd hfr (j := Pre.length + t + X.length - q₀) ?_ (by omega)
    (by rw [hGl]; omega) _ _
  intro i hi
  have hk : t + i + 1 * X.length < 3 * X.length := by omega
  rw [LetterY6.win_get (by omega), show q₀ + (Pre.length + t + X.length - q₀ + i) =
    Pre.length + (t + i + 1 * X.length) by omega, win_letter hW hk, pw_add_mul, htd i hi]

end Block

section Occ

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

theorem classify3 (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ} (hθ : 5 * τ + 3 ≤ θ)
    {X : Wd m} {d : Fin m × Bool} (hd : List.replicate τ d <:+: X)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten)
    {t : ℕ} (_ht : t < X.length) (hfit : t + τ ≤ X.length) (htd : ∀ i, i < τ → pw X (t + i) = some d)
    {W Pre R₀ : Wd m} (hW : W = Pre ++ (List.replicate 3 X).flatten ++ R₀)
    {a : ℕ} {v : Wd m} (ho : OccAt (ctxR T) θ W a v) :
    (a < Pre.length ∧ a + v.length < Pre.length + t + τ) ∨
      Pre.length + t + 2 * X.length < a := by
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate] at this
    exact this
  have hdW : ∀ k i, k ≤ 2 → i < τ → W[Pre.length + t + k * X.length + i]? = some d := by
    intro k i hk hi
    have hk' : k * X.length ≤ 2 * X.length := Nat.mul_le_mul_right _ hk
    rw [show Pre.length + t + k * X.length + i = Pre.length + ((t + i) + k * X.length) by omega,
      win_letter hW (by omega), pw_add_mul, htd i hi]
  by_cases h1 : a < Pre.length
  · left
    refine ⟨h1, ?_⟩
    by_contra hc
    exact occ_noD T (by omega) ho (p := Pre.length + t) (by omega) (by omega)
      (fun i hi => by simpa using hdW 0 i (by omega) hi)
  · right
    by_contra h2
    by_cases h3 : a + v.length ≤ Pre.length + 3 * X.length
    · exact no_occ_inside T hτ hτn hθ (kd := 0) (by simpa using hd) hno hW ho (by omega) h3
    · exact occ_noD T (by omega) ho (p := Pre.length + t + 2 * X.length) (by omega) (by omega)
        (fun i hi => hdW 2 i le_rfl hi)

end Occ

section C712

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem right712_letter3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ}
    (hθ : 5 * τ + 3 ≤ θ) {lam mm : ℕ → ℕ} {lo hi : ℕ}
    {X : Wd m} {d : Fin m × Bool} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X) (hnd : ∃ z ∈ X, z ≠ d)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) :
    Right712At (ctxR T) θ lam mm lo hi X 3 := by
  intro P u M R Pre H hlong hmeas hreg hpre
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate] at this
    exact this
  obtain ⟨t, ht, hfit, htd⟩ := phaseInside (by omega) hd
  set W := P ++ u ++ (M ++ R) with hWdef
  have hWl4 : (List.replicate 3 X).flatten.length = 3 * X.length := length_flatten_replicate _ _
  have hPuM : (P ++ u ++ M).length = Pre.length + 3 * X.length := by
    rw [← hreg, List.length_append, hWl4]
  have eA : ∀ R₀ : Wd m, P ++ u ++ (M ++ R₀) = Pre ++ (List.replicate 3 X).flatten ++ R₀ := by
    intro R₀; rw [← List.append_assoc, hreg]
  have eB : ∀ R₀ : Wd m, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
    simp [List.append_assoc]
  have hW : W = Pre ++ (List.replicate 3 X).flatten ++ R := eA R
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hnli := noLetterIso_of_cand T hT hcan1 hodd hτ hτn H hc

  have hmem : ∀ j, j < seq.length → ∃ v, OccAt (ctxR T) θ W (pt seq j) v ∧
      pt seq j < Pre.length ∧ pt seq j + v.length < Pre.length + t + τ := by
    intro j
    induction j with
    | zero =>
      intro _
      have ho : OccAt (ctxR T) θ W (pt seq 0) u := ⟨P, M ++ R, hlong, hpt0.symm⟩
      refine ⟨u, ho, ?_⟩
      rcases classify3 T hτ hτn hθ hd hno ht hfit htd hW ho with h | h
      · exact h
      · rw [hpt0] at h; omega
    | succ j ih =>
      intro hj
      obtain ⟨v, hov, hv1, hv2⟩ := ih (by omega)
      obtain ⟨v', hov'⟩ := OccAt.of_label hC H
        (hc.common.consecutive.subset (pt_mem (show j + 1 < seq.length by omega)))
      refine ⟨v', hov', ?_⟩
      rcases classify3 T hτ hτn hθ hd hno ht hfit htd hW hov' with h | h
      · exact h
      · exfalso
        have hle : pt seq j + v.length ≤ pt seq (j + 1) := by omega
        exact hnli j hj v hov (gap3 (by omega) hXr hnd ht hfit htd hXτ hW (by omega) (by omega)
          (by have := hov'.end_le; omega))
  refine ⟨fun i hi => ?_, fun R' H' => ?_⟩
  · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov, -, hend⟩ := hmem j hj
    rw [hpj] at hov hend
    obtain ⟨P', S', hl', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl'.prefix_eq]
    exact hl'
  ·
    have H₀ : (ctxR T).WordHyp θ ((P ++ u ++ M) ++ R) := by rw [← eB]; exact H
    have H₀' : (ctxR T).WordHyp θ ((P ++ u ++ M) ++ R') := by rw [← eB]; exact H'
    have hc₀ : (TState.ofWord (ctxR T) θ ((P ++ u ++ M) ++ R)).Cand (ctxR T) lam mm kind seq σ := by
      rw [← eB]; exact hc
    set ul := pt seq (seq.length - 1) with hul
    have hlast : seq.getLast? = some ul := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    have hW₀ : (P ++ u ++ M) ++ R = Pre ++ (List.replicate 3 X).flatten ++ R := by
      rw [← eB]; exact eA R
    have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ (List.replicate 3 X).flatten ++ R' := by
      rw [← eB]; exact eA R'
    have hends : ∀ i ∈ seq, ∃ v, OccAt (ctxR T) θ ((P ++ u ++ M) ++ R) i v ∧
        i + v.length ≤ Pre.length + t + τ := by
      intro i hi
      obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
      have hpj : pt seq j = i := by rw [pt_eq hj, hji]
      obtain ⟨v, hov, -, hend⟩ := hmem j hj
      rw [hpj] at hov hend
      exact ⟨v, by rw [← eB]; exact hov, by omega⟩
    have hiso : LBlock τ (win ((P ++ u ++ M) ++ R) (Pre.length + t + τ)
        ((P ++ u ++ M).length - (Pre.length + t + τ))) := by
      rw [hPuM]
      exact gap3 (by omega) hXr hnd ht hfit htd hXτ hW₀ le_rfl (by omega)
        (by have := pow_len hW₀; omega)
    have hut : ul < Pre.length := by
      obtain ⟨-, -, h, -⟩ := hmem (seq.length - 1) (by omega)
      exact h
    have hsucc : ∀ q', succOf ul (TState.ofWord (ctxR T) θ ((P ++ u ++ M) ++ R')).labels = some q' →
        ¬ InX (ctxR T) θ ((P ++ u ++ M) ++ R') (P ++ u ++ M) q' →
        ∀ v, OccAt (ctxR T) θ ((P ++ u ++ M) ++ R') ul v →
        LBlock τ (win ((P ++ u ++ M) ++ R') (ul + v.length) (q' - (ul + v.length))) := by
      intro q' hq' hqX v hv
      have hv1 : ul + v.length < Pre.length + t + τ := by
        rcases classify3 T hτ hτn hθ hd hno ht hfit htd hW₀' hv with h | h
        · exact h.2
        · omega
      obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
      have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
        by_contra hcon
        exact hqX (inX_of_occAt hC H₀' how' (by omega))
      have hq5 : Pre.length + t + 2 * X.length < q' := by
        rcases classify3 T hτ hτn hθ hd hno ht hfit htd hW₀' how' with h | h
        · omega
        · exact h
      exact gap3 (by omega) hXr hnd ht hfit htd hXτ hW₀' (by omega) (by omega)
        (by have := how'.end_le; omega)
    rw [eB]
    exact cand_transfer_letter T hT hcan1 hodd hτ hτn H₀ H₀' hc₀ hlast hends (by omega) hiso hsucc

include hT hcan1 in
theorem thinData3_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n)
    {X : Wd m} {d : Fin m × Bool} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X) (hnd : ∃ z ∈ X, z ≠ d)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) :
    ∃ B, ThinDataN (ctxR T) (5 * τ + 3) X (LetterBlk τ) 3 B := by
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate] at this
    exact this
  obtain ⟨t, ht, hfit, htd⟩ := phaseInside (by omega) hd
  refine ⟨t + τ, ⟨hXl, by omega, ?_, ?_, ?_, ?_⟩⟩
  · intro W Pre R₀ b v hW ho hb
    rcases classify3 T hτ hτn le_rfl hd hno ht hfit htd hW ho with h | h
    · omega
    · omega
  · intro W Pre R₀ b v hW ho hb hend
    exact no_occ_inside T hτ hτn le_rfl (kd := 0) (by simpa using hd) hno hW ho (by omega) (by omega)
  · intro Pre e he
    have hW₀ : Pre ++ (List.replicate 3 X).flatten = Pre ++ (List.replicate 3 X).flatten ++ [] := by
      simp
    have hl4 : (Pre ++ (List.replicate 3 X).flatten).length = Pre.length + 3 * X.length := by
      rw [List.length_append, length_flatten_replicate]
    obtain ⟨M₁, M₂, x, e', hW, he', hM₁, -, hl, -⟩ := gap3 (by omega) hXr hnd ht hfit htd hXτ hW₀
      (q := e) (q' := Pre.length + 3 * X.length) (by omega) (by omega) (by rw [hl4])
    refine ⟨M₁ ++ List.replicate e' x, M₂, ⟨M₁, x, e', rfl, he', hM₁, hl⟩, fun Q => ?_⟩
    have hdrop : (Pre ++ (List.replicate 3 X).flatten).drop e =
        win (Pre ++ (List.replicate 3 X).flatten) e (Pre.length + 3 * X.length - e) := by
      unfold win
      rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]
    rw [List.drop_append_of_le_length (by omega), hdrop, hW]
    simp [List.append_assoc]
  · intro s t' hs hnd' ht' hndt hBs D Z h γ hγ hγD mm hm hmγ hbefγ P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀'
      S₀' b₀' ho₀ ho₀' Bk Z₁ Z₂ hBk hS₀ hS₀' P x k y S b x' k' y' S' b' ho ho' hu P₁ w₁ S₁ P₂ w₂
      S₂ H₁ H₂
    obtain ⟨N₁, x0, e, rfl, he, hN₁, hl⟩ := hBk
    exact hat_transfer_letter T hT hcan1 hodd hτ hτn hs hnd' ht' hndt hBs h hγ hγD hm hmγ hbefγ
      ho₀ ho₀' he hN₁ hl hS₀ hS₀' ho ho' hu H₁ H₂

include hT hcan1 in
theorem letter_tools3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {d : Fin m × Bool} (hd : List.replicate τ d <:+: X) :
    Right712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 3 ∧
    Left712At (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 3 ∧
    ThinRN (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 3 (tieCR T) ∧
    ThinLN (ctxR T) (5 * τ + 3) (thr n τ) mSeq 0 (2 * (ctxR T).n + 1) X 3 (tieCR T) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hLWi := letterWord_inv T hC hX
  obtain ⟨hp, hc, -, _, hno⟩ := hX
  have hXr : CycRed X := hc
  have hnd := not_rep_of_letter hτ hp (kd := 0) (by simpa using hd)
  obtain ⟨hpi, hci, -, _, hnoi⟩ := hLWi
  have hdi := RankR.invRev_infix hd
  rw [invRev_replicate] at hdi
  have hndi := not_rep_of_letter hτ hpi (kd := 0) (by simpa using hdi)
  obtain ⟨B, D⟩ := thinData3_letter T hT hcan1 hodd hτ hn hXr hd hnd hno
  obtain ⟨Bi, Di⟩ := thinData3_letter T hT hcan1 hodd hτ hn hci hdi hndi hnoi
  have Di' : ThinDataN (ctxR T) (5 * τ + 3) (winv (ctxR T).inv X) (LetterBlk τ) 3 Bi := by
    rw [ctxR_winv]; exact Di
  let := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have K₀ := ctxR_std T (by omega) (by omega)
  have hRi := right712_letter3 T hT hcan1 hodd hτ hn le_rfl (lam := thr n τ) (mm := mSeq)
    (lo := 0) (hi := 2 * (ctxR T).n + 1) hci hdi hndi hnoi
  refine ⟨right712_letter3 T hT hcan1 hodd hτ hn le_rfl hXr hd hnd hno,
    L510.left712At_of_right K₀ (ctxR_can_winv T) (ctxR_tri_winv T) ?_, ?_, ?_⟩
  · rw [ctxR_winv]; exact hRi
  · exact thinR_tieC_gN (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) D
      (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) _ _
  · exact thinL_tieC_gN (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ]) Di'
      (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) (ctxR_can_winv T) (ctxR_tri_winv T)
      (by rw [ctxR_n]; omega) _ _

end C712

section Letter

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem decLetterL3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {d : Fin m × Bool} (hd : List.replicate τ d <:+: X) {P u M' R R' Pre : Wd m}
    (H : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ R)))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ R')))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ R)) P u (M' ++ R))
    (hreg : Pre ++ (List.replicate 3 X).flatten = P ++ u ++ M')
    (hpre : P.length + u.length ≤ Pre.length) :
    (P.length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (P ++ u ++ (M' ++ R)))
        (P ++ u ++ (M' ++ R)) ↔
      P.length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (P ++ u ++ (M' ++ R')))
        (P ++ u ++ (M' ++ R'))) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hR7, hL7, hTR, hTL⟩ := letter_tools3 T hT hcan1 hodd hτ hn hX hd
  have K₀ := ctxR_std T (by omega) (by omega)
  have hXl : 0 < X.length := hX.1.length_pos
  have e7 : ((List.replicate 3 X).flatten).length = 3 * X.length := length_flatten_replicate _ _
  have hQl : (P ++ u ++ M').length = Pre.length + 3 * X.length := by
    rw [← hreg, List.length_append, e7]
  have eW : ∀ Q : Wd m, P ++ u ++ (M' ++ Q) = (P ++ u ++ M') ++ Q := fun Q => by
    simp only [List.append_assoc]
  have hwin : ∀ Q : Wd m, win (P ++ u ++ (M' ++ Q)) 0 ((P ++ u ++ M').length - 0) = P ++ u ++ M' := by
    intro Q
    rw [eW, Nat.sub_zero]
    simp only [win, List.drop_zero]
    exact List.take_left' rfl
  have ho : OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ (M' ++ R)) P.length u := ⟨P, M' ++ R, hl, rfl⟩
  have hX7 : win (P ++ u ++ (M' ++ R)) Pre.length (3 * X.length) = (List.replicate 3 X).flatten := by
    have e : P ++ u ++ (M' ++ R) = Pre ++ (List.replicate 3 X).flatten ++ R := by
      rw [eW, ← hreg]
    rw [← e7]; exact win_of_eq e
  have hlenW : ∀ Q : Wd m, (P ++ u ++ (M' ++ Q)).length = (P ++ u ++ M').length + Q.length := by
    intro Q; simp only [List.length_append]; omega
  have key := decide_eqBN (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (lo := 0)
    (hi := 2 * (ctxR T).n + 1) (X := X) (tieW := tieCR T) hC K₀ (ctxR_can_winv T)
    (ctxR_tri_winv T) hR7 hL7 (L510.tieAgree_tieCR T (by omega) (by omega) 0 _) hTR hTL
    (W := P ++ u ++ (M' ++ R)) (W' := P ++ u ++ (M' ++ R')) (s := 0) (e := (P ++ u ++ M').length)
    (s' := 0) (a := P.length) (u := u) H H' ho (by rw [hwin R, hwin R']) (Nat.zero_le _)
    (by simp only [List.length_append]; omega) (by rw [hlenW]; omega) (by rw [hlenW]; omega)
    (by rcases Nat.eq_zero_or_pos P.length with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h)
    (Or.inl (by omega)) (meas_all hC H ho) (Or.inl ⟨rfl, rfl⟩)
    (Or.inr ⟨Pre.length, by omega, Nat.zero_le _, by omega, hX7⟩)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
  simpa using key

include hT hcan1 in
theorem decLetterR3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {X : Wd m}
    (hX : Rank2.LetterWord T X) {d : Fin m × Bool} (hd : List.replicate τ d <:+: X) {L L' M u R Suf : Wd m}
    (H : (ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ R))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (L' ++ M ++ u ++ R))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M) u R)
    (hreg : (List.replicate 3 X).flatten ++ Suf = M ++ u) (hM : 0 < M.length) :
    ((L ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (L ++ M ++ u ++ R))
        (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T (L' ++ M ++ u ++ R))
        (L' ++ M ++ u ++ R)) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hR7, hL7, hTR, hTL⟩ := letter_tools3 T hT hcan1 hodd hτ hn hX hd
  have K₀ := ctxR_std T (by omega) (by omega)
  have hXl : 0 < X.length := hX.1.length_pos
  have e7 : ((List.replicate 3 X).flatten).length = 3 * X.length := length_flatten_replicate _ _
  have hlen : ∀ L₀ : Wd m, (L₀ ++ M ++ u ++ R).length = L₀.length + (M ++ u ++ R).length := by
    intro L₀; simp only [List.length_append]; omega
  have hdrop : ∀ L₀ : Wd m, (L₀ ++ M ++ u ++ R).drop L₀.length = M ++ u ++ R := by
    intro L₀; simp [List.append_assoc]
  have ho : OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ R) (L ++ M).length u := ⟨L ++ M, R, hl, rfl⟩
  have hw : win (L ++ M ++ u ++ R) L.length ((L ++ M ++ u ++ R).length - L.length) =
      win (L' ++ M ++ u ++ R) L'.length ((L ++ M ++ u ++ R).length - L.length) := by
    rw [win_full, hdrop, show (L ++ M ++ u ++ R).length - L.length =
      (L' ++ M ++ u ++ R).length - L'.length by rw [hlen, hlen]; omega, win_full, hdrop]
  have hLE : LeftEndN 3 X (L ++ M ++ u ++ R) L.length (L ++ M).length u.length := by
    refine ⟨Suf, ?_⟩
    have e : L ++ M ++ u ++ R = L ++ (M ++ u) ++ R := by simp only [List.append_assoc]
    have h1 := win_of_eq e
    rw [show (L ++ M).length + u.length - L.length = (M ++ u).length by
      simp only [List.length_append]; omega, h1, ← hreg]
  have key := decide_eqBN (C := ctxR T) (θ := 5 * τ + 3) (lam := thr n τ) (m := mSeq) (lo := 0)
    (hi := 2 * (ctxR T).n + 1) (X := X) (tieW := tieCR T) hC K₀ (ctxR_can_winv T)
    (ctxR_tri_winv T) hR7 hL7 (L510.tieAgree_tieCR T (by omega) (by omega) 0 _) hTR hTL
    (W := L ++ M ++ u ++ R) (W' := L' ++ M ++ u ++ R) (s := L.length)
    (e := (L ++ M ++ u ++ R).length) (s' := L'.length) (a := (L ++ M).length) (u := u) H H' ho hw
    (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega) le_rfl
    (by rw [hlen, hlen]; omega)
    (Or.inl (by simp only [List.length_append]; omega))
    (Or.inr ⟨rfl, by rw [hlen, hlen]; omega⟩) (meas_all hC H ho) (Or.inr hLE)
    (Or.inl ⟨rfl, by rw [hlen, hlen]; omega⟩) (Or.inl ⟨rfl, by rw [hlen, hlen]; omega⟩)
    (Or.inr (Or.inr ⟨rfl, by rw [hlen, hlen]; omega⟩))
  have e : L'.length + ((L ++ M).length - L.length) = (L' ++ M).length := by
    simp only [List.length_append]; omega
  rw [e] at key
  exact key

end Letter

section OldGen

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem oldLetterGenL3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {A W L : Wd m}
    (hA : A ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hLW : L <+: W) (hLA : L <+: A)
    (hW : W ∈ S47.SCan (ctxR T) κ) {Y : Wd m} (hY : Rank2.LetterWord T Y) {d : Fin m × Bool} (hd : List.replicate τ d <:+: Y)
    {P u S Pre Suf : Wd m} (hTu : Turned T (tieCR T) W P u S)
    (hw : W = Pre ++ (List.replicate 3 Y).flatten ++ Suf)
    (h1 : P.length + u.length ≤ Pre.length) (h2 : Pre.length + 3 * Y.length ≤ L.length) :
    False := by
  obtain ⟨hl, hmem⟩ := hTu
  have HW := wordHyp_Z T hτ hκ hW
  obtain ⟨HA, hfix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec 1) hT hodd hτ hn hA
  set Q := Pre ++ (List.replicate 3 Y).flatten with hQ
  have e7 : ((List.replicate 3 Y).flatten).length = 3 * Y.length := length_flatten_replicate _ _
  have hQl : Q.length = Pre.length + 3 * Y.length := by rw [hQ, List.length_append, e7]
  have hQW : Q <+: W := ⟨Suf, hw.symm⟩
  have hQA : Q <+: A := (List.prefix_of_prefix_length_le hQW hLW (by omega)).trans hLA
  obtain ⟨Arest, hArest⟩ := hQA
  have hPuQ : P ++ u <+: Q := by
    have hPuW : P ++ u <+: W := ⟨S, hl.1.symm⟩
    exact List.prefix_of_prefix_length_le hPuW hQW
      (by simp only [List.length_append] at *; omega)
  obtain ⟨M', hM'⟩ := hPuQ
  have eW : W = P ++ u ++ (M' ++ Suf) := by rw [hw, ← hM']; simp only [List.append_assoc]
  have eA : A = P ++ u ++ (M' ++ Arest) := by rw [← hArest, ← hM']; simp only [List.append_assoc]
  have hSeq : S = M' ++ Suf := by
    have h := hl.1.symm.trans eW
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h
  rw [hSeq] at hl
  have key := decLetterL3 T hT hcan1 hodd hτ (by omega) hY hd (R := Suf) (R' := Arest)
    (by rw [← eW]; exact HW) (by rw [← eA]; exact HA) (by rw [← eW]; exact hl) hM'.symm h1
  rw [← eW, ← eA, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

include hT hcan1 in
theorem oldLetterGenR3 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {B W R : Wd m}
    (hB : B ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hRW : R <:+ W) (hRB : R <:+ B)
    (hW : W ∈ S47.SCan (ctxR T) κ) {Y : Wd m} (hY : Rank2.LetterWord T Y) {d : Fin m × Bool} (hd : List.replicate τ d <:+: Y)
    {P u S Pre Suf : Wd m} (hTu : Turned T (tieCR T) W P u S)
    (hw : W = Pre ++ (List.replicate 3 Y).flatten ++ Suf)
    (h1 : W.length ≤ Pre.length + R.length) (h2 : Pre.length < P.length)
    (h3 : Pre.length + 3 * Y.length ≤ P.length + u.length) : False := by
  obtain ⟨hl, hmem⟩ := hTu
  have HW := wordHyp_Z T hτ hκ hW
  obtain ⟨HB, hfix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec 1) hT hodd hτ hn hB
  have e7 : ((List.replicate 3 Y).flatten).length = 3 * Y.length := length_flatten_replicate _ _
  have hPW : P <+: W := ⟨u ++ S, by rw [hl.1]; simp only [List.append_assoc]⟩
  have hPreP : Pre <+: P :=
    List.prefix_of_prefix_length_le ⟨(List.replicate 3 Y).flatten ++ Suf,
      by rw [hw]; simp only [List.append_assoc]⟩ hPW h2.le
  obtain ⟨M, hPM'⟩ := hPreP
  have hPM : P = Pre ++ M := hPM'.symm
  have eW : W = Pre ++ M ++ u ++ S := by rw [← hPM]; exact hl.1
  have hQPu : Pre ++ (List.replicate 3 Y).flatten <+: Pre ++ M ++ u := by
    have hPuW : Pre ++ M ++ u <+: W := ⟨S, eW.symm⟩
    exact List.prefix_of_prefix_length_le ⟨Suf, hw.symm⟩ hPuW
      (by rw [← hPM]; simp only [List.length_append, e7]; omega)
  obtain ⟨Suf₀, hSuf₀⟩ := hQPu
  have hreg : (List.replicate 3 Y).flatten ++ Suf₀ = M ++ u := by
    have h : Pre ++ ((List.replicate 3 Y).flatten ++ Suf₀) = Pre ++ (M ++ u) := by
      rw [← List.append_assoc, hSuf₀]; simp only [List.append_assoc]
    exact List.append_cancel_left h

  obtain ⟨W₀, hW₀⟩ := hRW
  obtain ⟨B₀, hB₀⟩ := hRB
  have hW0P : W₀ <+: Pre := by
    have hW0W : W₀ <+: W := ⟨R, hW₀⟩
    have hPreW : Pre <+: W := ⟨M ++ u ++ S, by rw [eW]; simp only [List.append_assoc]⟩
    have := congrArg List.length hW₀
    simp only [List.length_append] at this
    exact List.prefix_of_prefix_length_le hW0W hPreW (by omega)
  obtain ⟨Pre', hPre'⟩ := hW0P
  have hR : R = Pre' ++ M ++ u ++ S := by
    have h : W₀ ++ R = W₀ ++ (Pre' ++ M ++ u ++ S) := by
      rw [hW₀, eW, ← hPre']; simp only [List.append_assoc]
    exact List.append_cancel_left h
  have eB : B = (B₀ ++ Pre') ++ M ++ u ++ S := by
    rw [← hB₀, hR]; simp only [List.append_assoc]
  have hlZ : (ctxR T).LongOcc (5 * τ + 3) (Pre ++ M ++ u ++ S) (Pre ++ M) u S := by
    rw [← eW, ← hPM]; exact hl
  have key := decLetterR3 T hT hcan1 hodd hτ (by omega) hY hd (L := Pre) (L' := B₀ ++ Pre')
    (by rw [← eW]; exact HW) (by rw [← eB]; exact HB) hlZ hreg
    (by have := congrArg List.length hPM; simp only [List.length_append] at this; omega)
  rw [← eW, ← hPM, ← eB, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end OldGen

section Count

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem letter_core_at10 (hodd : n % 2 = 1) (hτ : 10 ≤ τ) (hn : 36 * τ + 17 ≤ n) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {A B A'' B'' X L m₁ m₂ m₃ R C : Wd m}
    (hA : A ∈ (rankData T (tieCR T) (T.dec 1)).Can) (hB : B ∈ (rankData T (tieCR T) (T.dec 1)).Can)
    (hA'' : A'' <+: A) (hB'' : B'' <:+ B) (hX : X ∈ S47.SCan (ctxR T) κ)
    (hXd : X = L ++ m₁ ++ m₂ ++ m₃ ++ R) (hp₁ : P719a.Lr m₁) (hp₂ : Poor T m₂) (hp₃ : P719a.Lr m₃)
    (hLA : L <+: A'') (hRB : R <:+ B'') {q₀ t : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hAlt : AltL2 T X q₀ t Bk) (hCalt : C = CanAlt.altWord X q₀ Bk t)
    {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.dM C A'' B'') : False := by
  have hdM : P719.dM C A'' B'' ≠ [] := by
    intro h
    rw [h] at hmid
    have := hmid.length_le
    simp only [List.length_nil, length_flatten_replicate] at this
    have : 1 ≤ τ * V.length := Nat.mul_pos (by omega) hV.1.1.length_pos
    omega
  obtain ⟨Y, d, Cpre, J₁, Xa, Xs, Xb, J₂, Csuf, B₁, B₂, hYw, hdk, ⟨e, E, hed, hYe⟩, hCg, hXg, hXs,
    hgl, hgr, hlcB, hdqB⟩ := R557.Floor.N37.W.Letter6.stretch T (by omega) hn hAlt hCalt hV hmid 7 (by omega)
  have hYp : Primitive Y := hYw.1
  have hYτ : τ ≤ Y.length := by have := hdk.length_le; rwa [List.length_replicate] at this
  have hnlr : ¬ P719a.Lr Y := not_lr_of_block (by omega) hYp hdk
  have hpoor : ∀ w, Poor T w → ¬ Y <:+: w := by
    rintro w (hl | ⟨c, hc, hf⟩) hYw'
    · exact hnlr (P719a.lr_infix hl hYw')
    · exact Rank2.root_no_letter T (by omega) hc (S71.fracPower_infix hf hYw') d hdk
  have hpl : ∀ k, (GapMid.pw Y k).length = k * Y.length := fun k => length_flatten_replicate _ _
  set y := Y.length with hy
  have hy0 : 0 < y := by omega
  set lc := P719.lcp C A'' with hlc
  set dq := P719.dQ C A'' B'' with hdq
  have hXsl : Xs.length = B₁.length + 7 * y + B₂.length := by
    rw [hXs]; simp only [List.length_append, hpl]
  have pBase : GapMid.pw Y 7 = GapMid.pw Y 2 ++ (Y ++ (Y ++ (Y ++ GapMid.pw Y 2))) := by
    simp only [GapMid.pw, show 7 = 2 + (1 + (1 + (1 + 2))) from rfl, rep_add2,
      List.replicate_one, List.flatten_singleton]
  have p4l : GapMid.pw Y 3 = GapMid.pw Y 2 ++ Y := by
    simp only [GapMid.pw, show 3 = 2 + 1 from rfl, rep_add2, List.replicate_one, List.flatten_singleton]
  have p4r : GapMid.pw Y 3 = Y ++ GapMid.pw Y 2 := by
    simp only [GapMid.pw, show 3 = 1 + 2 from rfl, rep_add2, List.replicate_one, List.flatten_singleton]
  set z := Xa.length + B₁.length with hz
  set lam := L.length with hlam
  set mu := L.length + m₁.length + m₂.length + m₃.length with hmu
  have hXl : X.length = mu + R.length := by rw [hXd]; simp only [List.length_append]; omega
  have hXl' : X.length = Xa.length + Xs.length + Xb.length := by
    rw [hXg]; simp only [List.length_append]
  have hLX : L <+: X := ⟨m₁ ++ m₂ ++ m₃ ++ R, by rw [hXd]; simp only [List.append_assoc]⟩
  have hRX : R <:+ X := ⟨L ++ m₁ ++ m₂ ++ m₃, hXd.symm⟩
  have hLA' : L <+: A := hLA.trans hA''
  have hRB' : R <:+ B := hRB.trans hB''
  rcases Nat.lt_or_ge lam (z + 3 * y) with hcl | hcl
  · rcases Nat.lt_or_ge (z + 4 * y) mu with hcr | hcr
    ·
      have hp := fun (U W : Wd m) (hP : X = U ++ Y ++ W) (h1 : lam < U.length + y)
          (h2 : U.length < mu) =>
        period_hits hXd hP h1 h2 (hpoor _ (Or.inl hp₁)) (hpoor _ hp₂) (hpoor _ (Or.inl hp₃))
      have base : X = (Xa ++ B₁ ++ GapMid.pw Y 2) ++ (Y ++ (Y ++ (Y ++ GapMid.pw Y 2))) ++
          (B₂ ++ Xb) := by
        rw [hXg, hXs, pBase]; simp only [List.append_assoc]
      have h6 := hp (Xa ++ B₁ ++ GapMid.pw Y 2) (Y ++ Y ++ GapMid.pw Y 2 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have h7 := hp (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y) (Y ++ GapMid.pw Y 2 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      have h8 := hp (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ Y) (GapMid.pw Y 2 ++ B₂ ++ Xb)
        (by rw [base]; simp only [List.append_assoc])
        (by simp only [List.length_append, hpl]; omega) (by simp only [List.length_append, hpl]; omega)
      simp only [List.length_append, hpl] at h6 h7 h8

      have hDs : List.replicate τ d = List.replicate (τ - 1) d ++ [d] := by
        rw [← List.replicate_succ']; congr 1; omega
      have hYj : Y ++ Y = (e :: (E ++ List.replicate (τ - 1) d)) ++ [d, e] ++
          (E ++ List.replicate τ d) := by
        conv_lhs => rw [hYe]
        conv_lhs => arg 1; rw [hDs]
        simp
      have hYi : (e :: (E ++ List.replicate (τ - 1) d)).length + 1 = y := by
        rw [hy, hYe]; simp only [List.length_cons, List.length_append, List.length_replicate]; omega
      have j1 : X = (Xa ++ B₁ ++ GapMid.pw Y 2 ++ (e :: (E ++ List.replicate (τ - 1) d))) ++ [d, e] ++
          ((E ++ List.replicate τ d) ++ Y ++ GapMid.pw Y 2 ++ B₂ ++ Xb) := by
        rw [base]
        have : Y ++ (Y ++ (Y ++ GapMid.pw Y 2)) = (Y ++ Y) ++ (Y ++ GapMid.pw Y 2) := by
          simp only [List.append_assoc]
        rw [this, hYj]; simp only [List.append_assoc]
      have j2 : X = (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ (e :: (E ++ List.replicate (τ - 1) d))) ++ [d, e] ++
          ((E ++ List.replicate τ d) ++ GapMid.pw Y 2 ++ B₂ ++ Xb) := by
        rw [base]
        have : Y ++ (Y ++ (Y ++ GapMid.pw Y 2)) = Y ++ (Y ++ Y) ++ GapMid.pw Y 2 := by
          simp only [List.append_assoc]
        rw [this, hYj]; simp only [List.append_assoc]
      have hX1 : X = L ++ m₁ ++ (m₂ ++ m₃ ++ R) := by rw [hXd]; simp only [List.append_assoc]
      have hX3 : X = (L ++ m₁ ++ m₂) ++ m₃ ++ R := by rw [hXd]
      have k1 := junction hed hp₁ hX1 j1
      have k2 := junction hed hp₁ hX1 j2
      have k3 := junction hed hp₃ hX3 j1
      have k4 := junction hed hp₃ hX3 j2
      simp only [List.length_append, hpl] at k1 k2 k3 k4
      omega
    ·
      have hw7 : X = (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ Y) ++ GapMid.pw Y 3 ++ (B₂ ++ Xb) := by
        rw [hXg, hXs, pBase, p4r]; simp only [List.append_assoc]
      have hPrel : (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ Y).length = z + 4 * y := by
        simp only [List.length_append, hpl]; omega
      rcases hgr with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hPu⟩
      ·
        have p8 : GapMid.pw Y 7 = GapMid.pw Y 6 ++ Y := by
          simp only [GapMid.pw, show 7 = 6 + 1 from rfl, rep_add2, List.replicate_one,
            List.flatten_singleton]
        have hQX : Y ++ B₂ <:+ X := ⟨Xa ++ B₁ ++ GapMid.pw Y 6, by
          rw [hXg, hXs, p8]; simp only [List.append_assoc, List.append_nil]⟩
        have hQC : Y ++ B₂ <:+ C := ⟨Cpre ++ J₁ ++ B₁ ++ GapMid.pw Y 6, by
          rw [hCg, hXs, p8]; simp only [List.append_assoc, List.append_nil]⟩
        have hQR : Y ++ B₂ <:+ R := List.suffix_of_suffix_length_le hQX hRX
          (by simp only [List.length_append] at hXl' ⊢; omega)
        have := GapMid.suf_dQ hQC (hQR.trans hRB) hdM
        rw [← hdq] at this
        have hCl2 : C.length = Cpre.length + J₁.length + Xs.length := by
          rw [hCg]; simp only [List.length_append, List.length_nil]; omega
        simp only [List.length_append] at this
        omega
      · have h3 : (Xa ++ B₁ ++ GapMid.pw Y 2 ++ Y ++ Y).length + 3 * y ≤ P.length + u.length := by
          rw [hPrel]; simp only [List.length_append] at hPu; omega
        refine oldLetterGenR3 T hT hcan1 hodd (by omega) hn hκ hB hRX hRB' hX hYw hdk hTu hw7
          (by rw [hPrel]; omega) ?_ h3
        by_contra hPP
        push Not at hPP
        have hin : GapMid.pw Y 3 <:+: u := GapMid.infix_of_pos hTu.1.1 hw7 hPP (by rw [hpl]; exact h3)
        obtain ⟨c, hc, hfc, -⟩ := hTu.1.2.2
        exact Rank2.root_no_letter T (by omega) hc (S71.fracPower_infix hfc hin) d
          (hdk.trans (by rw [p4r]; exact List.infix_append_left))
  ·
    have hw7 : X = (Xa ++ B₁) ++ GapMid.pw Y 3 ++ (Y ++ Y ++ GapMid.pw Y 2 ++ B₂ ++ Xb) := by
      rw [hXg, hXs, pBase, p4l]; simp only [List.append_assoc]
    rcases hgl with ⟨rfl, rfl, rfl⟩ | ⟨P, u, S, hTu, hPu⟩
    ·
      simp only [List.length_nil, zero_add, List.nil_append] at hlcB hz hw7 hXg hCg
      have he : (X.take (z + y)).length = z + y := by rw [List.length_take]; omega
      have hPC : X.take (z + y) <+: C := by
        have h1 : X.take (z + y) = Xs.take (z + y) := by
          rw [hXg, List.take_append_of_le_length (by omega)]
        rw [h1, hCg]
        exact (List.take_prefix _ _).trans ⟨J₂ ++ Csuf, by simp only [List.append_assoc]⟩
      have hPA : X.take (z + y) <+: A'' :=
        (List.prefix_of_prefix_length_le (List.take_prefix _ _) hLX (by omega)).trans hLA
      have := GapMid.pre_off hPC hPA
      rw [he, ← hlc] at this
      omega
    · exact oldLetterGenL3 T hT hcan1 hodd (by omega) hn hκ hA hLX hLA' hX hYw hdk hTu hw7
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)

end Count

section Final

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem letter_of_data_at10 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 10 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    {A B A'' E B'' : Wd m} (hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'')
    (hdata : MidPoorData' T A'' E B'' ((n : ℚ) - (9 * (τ : ℚ) + 5))) {V : Wd m} (hV : LetterV T V)
    (hmid : (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') : False := by
  have hcan1 : ∀ X, T.can 1 X = Low.can1 n X := hI3.2 rfl
  obtain ⟨X, L, m₁, m₂, m₃, R, hX, hXd, hp₁, hp₂, hp₃, hLA, hRB, hcZ⟩ := hdata
  obtain ⟨q₀, t, Bk, hCalt, hAlt⟩ := HA X hX
  obtain ⟨A₁, hA₁⟩ := hI.1.2.2.1
  obtain ⟨B₀, hB₀⟩ := hI.1.2.2.2.1
  exact letter_core_at10 T hT hcan1 hodd hτ hn kappa0_ok hI.1.1 hI.1.2.1 ⟨A₁, hA₁⟩ ⟨B₀, hB₀⟩ hX hXd
    hp₁ hp₂ hp₃ hLA hRB hAlt (C := cZ T (tieCR T) (T.dec 1) A'' E B'') (hcZ.trans hCalt) hV hmid

include hT in
theorem midLetter2_full_at10 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 10 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) (HA : AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)))
    (HS : SeamPoor2' T ((n : ℚ) - (9 * (τ : ℚ) + 5))) : MidLetter2 T := by
  intro A B A'' E B'' hI V hV hd hno hmid
  have hcan1 : ∀ X, T.can 1 X = Low.can1 n X := hI3.2 rfl
  have hLV : LetterV T V := ⟨hV, hd, hno⟩
  by_cases hZ : A'' ++ E ++ B'' ∈ S47.SCan (ctxR T) ((n : ℚ) - (9 * (τ : ℚ) + 5))
  · rcases hI.2.1 with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | h2
    · exact letter_of_data_at10 T hT hI3 hodd hτ hn HA hI
        (R557.Floor.N37.W.N37.S.Letter6.midPoorData_prod' T hT hI3 hodd (by omega) hn ⟨hZ, A0, B0, hA0, hB0, e1, e2, e3⟩) hLV hmid
    · exact R557.Floor.N37.W.N37.S.Letter6.prefix_branch_letter' T hT hcan1 hodd (by omega) hn HA hI hZ h2 hLV hmid
  · exact letter_of_data_at10 T hT hI3 hodd hτ hn HA hI (HS A B A'' E B'' hI hZ) hLV hmid

include hT in
theorem midLetter2_closed_at10 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 10 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) : MidLetter2 T :=
  midLetter2_full_at10 T hT hI3 hodd hτ hn
    (R557.Floor.N37.W.GapMid2.altLetter2_holds T hT (hI3.2 rfl) hodd (by omega) hn)
    (R557.Floor.N37.W.N37.S.Letter6.seamPoor2_holds' T hT (hI3.2 rfl) (by omega) hn hodd)

include hT in
theorem gapMidAct_rank2_of_r78_at10 (hI3 : Final5.Inv3 T) (hodd : n % 2 = 1) (hτ : 10 ≤ τ)
    (hn : 36 * τ + 17 ≤ n)
    (H78 : ∀ (A B A'' E B'' V : Wd m), Inst T (tieCR T) (T.dec 1) A B A'' E B'' → NonRoot T V →
      R78 (ctxR T) V →
      ¬ (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B'') :
    P719a.GapMidAct T (Final.DF T) (CyclFree T (Final.DF T)) := by
  have HLet := midLetter2_closed_at10 T hT hI3 hodd hτ hn
  intro A B A'' E B'' hH hAct hne V hVp hVc hVrel hV
  have hI : Inst T (tieCR T) (T.dec 1) A B A'' E B'' := ⟨hH, hAct, hne⟩
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hlow : ∀ j, 1 ≤ j → j ≤ 1 → (List.replicate n V).flatten ∉ T.Rel j := by
    intro j h1 h2
    have := hVrel j h1 (by omega)
    rwa [setData_rel_of_le T _ h2] at this
  have htop : (List.replicate n V).flatten ∉ relDef T := by
    have := hVrel (1 + 1) (by omega) le_rfl
    rw [setData_rel_succ] at this
    exact this
  have hNR : NonRoot T V := ⟨hVp, hVc, hlow, htop⟩
  by_cases hroot : ∃ c ∈ (ctxR T).Root, CycContains V (List.replicate τ c).flatten
  · obtain ⟨c, hcR, hcc⟩ := hroot
    exact H78 A B A'' E B'' V hI hNR (Rank2.r78_of_cyc T hC hcR (by omega) hcc) hV
  · simp only [not_exists, not_and] at hroot
    rcases Low.r78_or_letter_two T hT hC (by omega) (by omega) hVc hVp hlow htop with h78 | ⟨d', hd'⟩
    · exfalso
      obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := h78
      apply hroot (a₀ ++ a₁) ha ⟨kr, ?_⟩
      rw [hrot]
      exact (S71.pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
    · exact HLet A B A'' E B'' hI V hNR ⟨d', hd'⟩ hroot hV

end Final

private theorem auditExclude {m n τ k : ℕ} (s : Final5.Stage3 m n τ (k+1))
    (hτ : 7 ≤ τ) (hn : τ ≤ n) (space : R557.Space718 m n τ) (shifts : R557.Shifts719 m n τ)
    {A B A'' E B'' V : Wd m} (hi : Inst s.val (tieCR s.val) (s.val.dec (k+1)) A B A'' E B'')
    (hNR : NonRoot s.val V) (h78 : R78 (ctxR s.val) V) :
    ¬ GapMid.pw V τ <:+: P719.mid (Final.DF s.val) A'' E B'' := by
  let T := s.val
  let dec := T.dec (k+1)
  rintro ⟨L₁,R₁,hw⟩
  have hw' := hw.symm
  obtain ⟨a₀,a₁,X₁,kr,mm,hR,hch⟩ :=
    r78_choice T (hyps T (by omega) (by omega) hn).1 h78
  by_cases hl : LongIn T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
      (q0 T dec A'' E B'' L₁ + τ * V.length)
  · obtain ⟨p,u,hf⟩ := family_of_long T (tieCR T) dec (by omega) (by omega) hn hNR hR
      (by omega : 3 ≤ τ) hw' hl
    have := shifts k s A B A'' E B'' V L₁ R₁ hi hNR h78 hw' p (τ-2) u hf
    omega
  · obtain ⟨s₀,s₁,s₂,s₃,J₀,J₁,wL,f,wR,hB,hJ,hJ1,hJ3,hin,h0,hF,h1⟩ :=
      space k s A B A'' E B'' V a₀ a₁ X₁ L₁ R₁ kr mm ⟨hi,hNR,hR,hw',hl⟩ hch
    have hrot := hR.2.2.2.1
    have hVl := hNR.1.length_pos
    have hw'' : P719.mid (RankR.rankData T (tieCR T) dec) A'' E B'' =
        L₁ ++ GapMid.pw V (τ - 1 + 1) ++ R₁ := by rw [Nat.sub_add_cancel (by omega)]; exact hw'
    obtain ⟨U, W, hC, hU⟩ := block_of_mid T (tieCR T) dec kr hVl hw''
    change ∀ j, J₀ ≤ j → j < J₁ → s₀ ≤ off T (tieCR T) dec A'' E B'' + L₁.length +
      kr % V.length + j * V.length ∧ off T (tieCR T) dec A'' E B'' + L₁.length +
      kr % V.length + j * V.length + (GapMid.pw (a₀ ++ a₁) mm ++ a₀).length ≤ s₃ at hin
    change ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) _ <:+: _ at h0 hF h1
    generalize hp : off T (tieCR T) dec A'' E B'' + L₁.length + kr % V.length = p at hU hin
    generalize hw₀ : GapMid.pw (a₀ ++ a₁) mm ++ a₀ = w₀ at hrot hin h0 hF h1
    generalize hYg : V.rotate kr = Y at hrot hC h0 hF h1
    have hYl : Y.length = V.length := by rw [← hYg]; exact List.length_rotate _ _
    have hYw : Y.length = w₀.length + X₁.length := by rw [hrot, List.length_append]
    have hℓ : w₀.length ≤ V.length := by omega
    have key : ∀ j w s s', j + w < J₁ → s ≤ p + j * V.length →
        p + (j + w) * V.length + w₀.length ≤ s' →
          Pat Y w₀ w <:+: seg (cZ T (tieCR T) dec A'' E B'') s s' := by
      intro j w s s' hjw hs hs'
      have e1 : (j + w) * V.length = j * V.length + w * V.length := Nat.add_mul _ _ _
      refine pat_in_seg (K := τ - 1) (j := j) (w := w) hC hrot (by omega) ?_ ?_
      · rw [hU, hYl]; exact hs
      · rw [hU, hYl]; omega
    have hcount := count_core (st := fun j => p + j * V.length) (c := V.length)
      (ℓ := w₀.length) (fun j => by simp only [Nat.add_mul, Nat.one_mul]; omega) hℓ
      (J₀ := J₀) (J₁ := J₁) (wL := wL) (f := f) (wR := wR) hin
      (fun j hj hs hs' => h0 (key j wL s₀ s₁ hj hs hs'))
      (fun j hj hs hs' => hF (key j f s₁ s₂ hj hs hs'))
      (fun j hj hs hs' => h1 (key j wR s₂ s₃ hj hs hs'))
    omega

theorem infinite_of_three {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 377 ≤ n)
    (space : R557.Space718 m n 10) (shifts : R557.Shifts719 m n 10)
    (splice : ∀ k (s : Final5.Stage3 m n 10 (k+1)), BurnsideOdd.Final.IH11C s.val) :
    Infinite (Burnside m n) := by
  apply R557.Floor.N37.W.N37.S.Final5.infinite_of_remaining_act3 hm (by decide : 5 ≤ 10) (by omega) odd
  intro k T hT hI
  have h11 := splice k ⟨T,hT,hI⟩
  have hm' : P719a.GapMidAct T (BurnsideOdd.Final.DF T) (CyclFree T (BurnsideOdd.Final.DF T)) := by
    have ex := @auditExclude m n 10 k ⟨T,hT,hI⟩ (by decide) (by omega) space shifts
    cases k with
    | zero =>
      exact gapMidAct_rank2_of_r78_at10 T hT hI odd (by omega) (by omega)
        (fun _ _ _ _ _ _ hi nr r => ex hi nr r)
    | succ k =>
      intro A B A'' E B'' hH hAct hne V hp hv hrel
      have low : ∀ j, 1 ≤ j → j ≤ k + 1 + 1 → (List.replicate n V).flatten ∉ T.Rel j := by
        intro j hj hk
        have h := hrel j hj (by omega)
        rwa [setData_rel_of_le T _ hk] at h
      have top := hrel _ (by omega) le_rfl
      rw [setData_rel_succ] at top
      exact ex ⟨hH,hAct,hne⟩ ⟨hp,hv,low,top⟩
        (r78_ctxR T (by omega) (hyps T (by omega) (by omega) (by omega)).1
          (by omega) (by omega) hv hp low top)

  have h719 := R557.Floor.N37.W.N37.S.P719a.prop719Act_of_gaps4 T (by decide) (by omega) odd hT
    (R557.Floor.N37.W.N37.S.P719a.gapSeamAtAct_of_prod T (by decide) (by omega) odd hT
      (R557.Floor.N37.W.N37.S.P719a.seamProd_holds38 T (by decide) (by omega) odd hT)) hm'
  refine ⟨h11, ?_, h719⟩
  cases k with
  | zero =>
    exact R557.Floor.N37.W.N37.S.Final.ih13Two_of_letter3 T (by decide) (by omega) odd hT hI.1 h11 h719
      (R557.Floor.N37.W.N37.S.Final7.cor714LetterAll_holds (by decide) (by omega) odd T hT (hI.2 rfl))
  | succ k =>
    exact R557.Floor.N37.W.N37.S.P719a.ih13_rankR_act3 T (by decide) (by omega) odd hT (by omega) h11 h719

end BurnsideOdd.TenLetter

namespace BurnsideOdd.TenLetter

theorem odd377_of_windows {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (floor : 377 ≤ n)
    (space : R557.Space718 m n 10) (count : R557.Shifts719 m n 10) : Infinite (Burnside m n) :=
  infinite_of_three hm odd floor space count (TenSplice.splice_of (by decide) odd (by omega))

end BurnsideOdd.TenLetter
