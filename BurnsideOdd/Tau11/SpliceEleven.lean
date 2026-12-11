import BurnsideOdd.Splice12B
import BurnsideOdd.Cnt4B

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd.Splice11

open RankCtx L510 S71 S71b S71c LemFR Splice12

section Context
variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

def NoReach3 (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (X : List α) : Prop :=
  ∀ (W Pre Post u : List α) (N p : ℕ) (kind : Bool) (seq σ : List ℕ),
    W = Pre ++ (List.replicate N X).flatten ++ Post → C.WordHyp θ W → OccAt C θ W p u →
    Pre.length < p → p + u.length + 4 * X.length ≤ Pre.length + N * X.length →
    (TState.ofWord C θ W).Cand C lam m kind seq σ → seq[0]? = some p →
    ∀ ut, seq.getLast? = some ut → ut < p + 3 * X.length

def Right3At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) : Prop :=
  ∀ (P u M R Pre₀ E : List α) (N : ℕ), C.WordHyp θ (P ++ u ++ (M ++ R)) →
    C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R) →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    P ++ u ++ (M ++ R) = Pre₀ ++ (List.replicate N X).flatten ++ E → Pre₀.length < P.length →
    P.length + u.length + 4 * X.length ≤ Pre₀.length + N * X.length →
    P.length + u.length + 3 * X.length < (P ++ u ++ M).length →
    C.RightContext θ lam m lo hi P u M R

def Left3At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) : Prop :=
  ∀ (L M u R E Suf : List α) (N : ℕ), C.WordHyp θ (L ++ M ++ u ++ R) →
    C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    L ++ M ++ u ++ R = E ++ (List.replicate N X).flatten ++ Suf → Suf.length < R.length →
    R.length + u.length + 4 * X.length ≤ Suf.length + N * X.length →
    R.length + u.length + 3 * X.length < (M ++ u ++ R).length →
    LeftContext C θ lam m lo hi L M u R

theorem right3_core (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X : List α}
    (hNoReach : NoReach3 C θ lam m X) {Xc R Pre₀ E u : List α} {N p : ℕ}
    (H : C.WordHyp θ (Xc ++ R))
    (hW : Xc ++ R = Pre₀ ++ (List.replicate N X).flatten ++ E) (ho : OccAt C θ (Xc ++ R) p u)
    (hpre : Pre₀.length < p) (hReserve : p + u.length + 4 * X.length ≤ Pre₀.length + N * X.length)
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
    (hpReserve : a + u.length + 4 * X.length ≤ Pre₀.length + N * X.length)
    (hpGuard : a + u.length + 3 * X.length < e)
    (hWb' : W' = E' ++ (List.replicate N' X).flatten ++ Suf')
    (hq1 : E'.length + 4 * X.length ≤ s' + (a - s))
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
    (hτ : 11 ≤ C.τ) (hS : C.τ ≤ S)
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
        have hj'5 : j' + 5 ≤ S := by omega
        have hj5 : 5 ≤ j := by omega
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
        have e6' : (j' + 5) * X.length = (j' + 1) * X.length + 4 * X.length := by ring
        have m6 : (j' + 5) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hj'5
        have ewd : (j - 4) * X.length + wd * X.length = (j' + 4) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have e8 : (j' + 1) * X.length ≤ (j - 4) * X.length + 6 * X.length := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have mwd : wd * X.length ≤ 9 * X.length := Nat.mul_le_mul_right _ (by omega)
        have mτ : 11 * X.length ≤ C.τ * X.length := Nat.mul_le_mul_right _ hτ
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
        have o2 := sh (j + 1) (by omega)
        have c0 := sh₁ 4 (by omega)
        have c1 := sh₁ 3 (by omega)
        have c2 := sh₁ 2 (by omega)
        rw [show L₁.length + j * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length by omega] at o1
        rw [show L₁.length + (j + 1) * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length + X.length by omega] at o2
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
        have r6 : a + u.length + 4 * X.length ≤ L₁.length + S * X.length := by
          clear * - hm e6' m6; omega
        have r7 : a + u.length + 3 * X.length < L₁.length + (j' + 4) * X.length := by
          clear * - hm e6; omega
        have r8 : L₁.length + 4 * X.length ≤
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
    (hτ : 11 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hp : Primitive A)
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
    (hτ : 11 ≤ τ) (hn : 36 * τ + 16 ≤ n) {A : Wd m} (hp : Primitive A) (hc : CycRed A)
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
    (hodd : n % 2 = 1) (hτ : 11 ≤ τ) (hn : 36 * τ + 17 ≤ n) :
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
    (hcan1 : ∀ X, T.can 1 X = Low.can1 n X) (hodd : n % 2 = 1) (hτ : 11 ≤ τ)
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

theorem splice_of {m n τ : ℕ} (hτ : 11 ≤ τ) (hodd : n % 2 = 1) (hn : 36 * τ + 17 ≤ n) :
    ∀ k (s : Final5.Stage3 m n τ (k + 1)), BurnsideOdd.Final.IH11C s.val := by
  intro k s
  obtain ⟨T, hT, hI⟩ := s
  cases k with
  | zero => exact ih11_rank2_11 T hT (hI.2 rfl) hodd hτ hn
  | succ k => exact ih11_ge3_11 T (by omega) hT hodd hτ hn

theorem splice11 {m n : ℕ} (odd : n % 2 = 1) (hn : 413 ≤ n) :
    ∀ k (s : Final5.Stage3 m n 11 (k + 1)), BurnsideOdd.Final.IH11C s.val :=
  splice_of (by decide) odd (by omega)

end Assembly
end BurnsideOdd.Splice11
