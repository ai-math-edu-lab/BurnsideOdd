import BurnsideOdd.BlockG
import BurnsideOdd.LemFRB
import BurnsideOdd.TieAgree
import BurnsideOdd.Rank2

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Splice12

open RankCtx L510 S71 S71b S71c LemFR

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

theorem c5_of_last (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R'))
    {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ)
    {ut y : ℕ} (hlast : seq.getLast? = some ut)
    (hy : succOf ut (TState.ofWord C θ (X ++ R)).labels = some y)
    (hyX : InX C θ (X ++ R) X y) :
    C5At C (TState.ofWord C θ (X ++ R')) lam m kind seq σ ut y := by
  set s := TState.ofWord C θ (X ++ R) with hsdef
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have hsort := TState.ofWord_sorted hC H
  have hcm := hc.common
  have hseqs : seq.Pairwise (· < ·) := hsort.sublist hcm.consecutive.sublist
  have hutq := ofWord_succOf_lt _ hsort hy
  have hyl : y ∈ s.labels := succOf_mem _ hy
  have hmemle : ∀ a ∈ seq, a ≤ ut := fun a ha => le_of_getLast hseqs hlast ha
  have hseql : ∀ a ∈ seq, a ∈ s.labels := fun a ha => hcm.consecutive.subset ha
  have hutS : ut ∈ seq := List.mem_of_getLast? hlast
  obtain ⟨z, B, hz, h5⟩ := hc.c5 ut y hlast (rightOf_of_succOf _ hy)
  have hyσ : y ∉ σ := fun hm => by have := hmemle y (hcm.sub y hm); omega
  have hρ : (y :: σ).Nodup := List.nodup_cons.mpr ⟨hyσ, hcm.nodup⟩
  have hρs : ∀ a ∈ y :: σ, a = y ∨ a ∈ seq := fun a ha => by
    rcases List.mem_cons.mp ha with e | e
    · exact Or.inl e
    · exact Or.inr (hcm.sub a e)
  have hD : ∀ a, (a = y ∨ a ∈ seq) → InX C θ (X ++ R) X a := by
    rintro a (rfl | ha)
    · exact hyX
    · exact inX_of_le hC H (hseql a ha) hyX (by have := hmemle a ha; omega)
  refine ⟨z, B, ?_, h5⟩
  refine Blk.side_transfer_last K hSτ (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
    (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H') (TState.ofWord_bounded hC H)
    (TState.ofWord_bounded hC H') (psim_ofWord hC H H' (R := R) (R' := R')) hρ
    (fun a ha => hD a (hρs a ha)) (a₀ := y) (List.mem_cons_self) ?_
    (hD ut (Or.inr hutS)) ((before_iff_lt _ hsort (hseql ut hutS) hyl).mpr hutq) hz
  intro b hb hne
  rcases hρs b hb with e | e
  · exact absurd e hne
  · exact (before_iff_lt _ hsort (hseql b e) hyl).mpr (by have := hmemle b e; omega)

theorem cand_transfer_last (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R'))
    {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ)
    {ut y : ℕ} (hlast : seq.getLast? = some ut)
    (hy : succOf ut (TState.ofWord C θ (X ++ R)).labels = some y)
    (hyX : InX C θ (X ++ R) X y) :
    (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ :=
  (cand_iff_c5 hC H H' hc hlast hy hyX).mpr (c5_of_last hC hSτ H H' hc hlast hy hyX)

def NoReach4 (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (X : List α) : Prop :=
  ∀ (W Pre Post u : List α) (N p : ℕ) (kind : Bool) (seq σ : List ℕ),
    W = Pre ++ (List.replicate N X).flatten ++ Post → C.WordHyp θ W → OccAt C θ W p u →
    Pre.length < p → p + u.length + 5 * X.length ≤ Pre.length + N * X.length →
    (TState.ofWord C θ W).Cand C lam m kind seq σ → seq[0]? = some p →
    ∀ ut, seq.getLast? = some ut → ut < p + 4 * X.length

def Right4At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) : Prop :=
  ∀ (P u M R Pre₀ E : List α) (N : ℕ), C.WordHyp θ (P ++ u ++ (M ++ R)) →
    C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R) →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    P ++ u ++ (M ++ R) = Pre₀ ++ (List.replicate N X).flatten ++ E → Pre₀.length < P.length →
    P.length + u.length + 5 * X.length ≤ Pre₀.length + N * X.length →
    P.length + u.length + 4 * X.length < (P ++ u ++ M).length →
    C.RightContext θ lam m lo hi P u M R

def Left4At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) : Prop :=
  ∀ (L M u R E Suf : List α) (N : ℕ), C.WordHyp θ (L ++ M ++ u ++ R) →
    C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    L ++ M ++ u ++ R = E ++ (List.replicate N X).flatten ++ Suf → Suf.length < R.length →
    R.length + u.length + 5 * X.length ≤ Suf.length + N * X.length →
    R.length + u.length + 4 * X.length < (M ++ u ++ R).length →
    LeftContext C θ lam m lo hi L M u R

theorem right4_core (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X : List α}
    (h4 : NoReach4 C θ lam m X) {Xc R Pre₀ E u : List α} {N p : ℕ}
    (H : C.WordHyp θ (Xc ++ R))
    (hW : Xc ++ R = Pre₀ ++ (List.replicate N X).flatten ++ E) (ho : OccAt C θ (Xc ++ R) p u)
    (hpre : Pre₀.length < p) (h5 : p + u.length + 5 * X.length ≤ Pre₀.length + N * X.length)
    (h4l : p + u.length + 4 * X.length < Xc.length) {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ (Xc ++ R)).Cand C lam m kind seq σ) (h0 : seq[0]? = some p) :
    (∀ i ∈ seq, ∃ v S', C.LongOcc θ (Xc ++ R) ((Xc ++ R).take i) v S' ∧
      i + v.length < Xc.length) ∧
    ∀ R' : List α, C.WordHyp θ (Xc ++ R') →
      (TState.ofWord C θ (Xc ++ R')).Cand C lam m kind seq σ := by
  have hXl : 0 < X.length := by
    rcases Nat.eq_zero_or_pos X.length with h | h
    · rw [h] at h5; omega
    · exact h
  have og : OccAt C θ (Xc ++ R) (p + 4 * X.length) u :=
    ho.shift hW hpre (by omega) (by omega) (by omega) (Nat.add_mul_mod_self_right _ _ _)
  have hsort := TState.ofWord_sorted hC H
  have hcm := hc.common
  have hseqs : seq.Pairwise (· < ·) := hsort.sublist hcm.consecutive.sublist
  have hne : seq ≠ [] := by intro e; subst e; simp at h0
  obtain ⟨ut, hlast⟩ : ∃ ut, seq.getLast? = some ut :=
    ⟨seq.getLast hne, List.getLast?_eq_some_getLast hne⟩
  have hut := h4 _ Pre₀ E u N p kind seq σ hW H ho hpre h5 hc h0 ut hlast
  have hmemle : ∀ a ∈ seq, a ≤ ut := fun a ha => le_of_getLast hseqs hlast ha
  have hseql : ∀ a ∈ seq, a ∈ (TState.ofWord C θ (Xc ++ R)).labels :=
    fun a ha => hcm.consecutive.subset ha
  have hgl : p + 4 * X.length ∈ (TState.ofWord C θ (Xc ++ R)).labels := og.mem_labels hC H
  have hend : ∀ i ∈ (TState.ofWord C θ (Xc ++ R)).labels, i ≤ p + 4 * X.length →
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

theorem right4_of_noReach (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {X : List α}
    (h4 : NoReach4 C θ lam m X) {lo hi : ℕ} : Right4At C θ lam m lo hi X := by
  intro P u M R Pre₀ E N H hlong hmeas hW hpre h5 h4l
  have e : ∀ Q : List α, P ++ u ++ (M ++ Q) = (P ++ u ++ M) ++ Q := fun Q => by
    simp [List.append_assoc]
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have ho : OccAt C θ (P ++ u ++ (M ++ R)) P.length u := ⟨P, M ++ R, hlong, rfl⟩
  rw [e] at H hW ho hc
  obtain ⟨h1, h2⟩ := right4_core hC hSτ h4 H hW ho hpre h5 h4l hc h0
  constructor
  · intro i hi
    obtain ⟨v, S', hv, hlt⟩ := h1 i hi
    exact ⟨v, S', by rw [e]; exact hv, hlt⟩
  · intro R' H'
    rw [e] at H' ⊢
    exact h2 R' H'

section Mirror

open RankR

theorem left4_of_right (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {lo hi : ℕ} {X : List α}
    (hR : Right4At C θ lam m lo hi (winv C.inv X)) :
    Left4At C θ lam m lo hi X := by
  have hC := K.ax
  have hww := winv_winv hC.inv_inv
  intro L M u R E Suf N H hlong hmeas hW hsuf h5 h4l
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
    (by rw [winv_length, winv_length, winv_length, winv_length]; exact h5)
    (by
      simp only [List.length_append, winv_length] at h4l ⊢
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

theorem tie_two [LinearOrder α] (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) {lo hi : ℕ}
    {L M u M' R L' R' : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L' ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M) u (M' ++ R'))
    (hRC : C.RightContext θ lam m lo hi (L ++ M) u M' R) (hbR : TwoAfter C θ L M u M' R)
    (hLC : S71c.LeftContext C θ lam m lo hi L' M u (M' ++ R'))
    (hbL : TwoBefore C θ L' M u (M' ++ R')) :
    C.tieC θ lam m (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M).length =
      C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)) (L ++ M).length := by
  have hC := K.ax
  obtain ⟨HB, hlB⟩ := wordHyp_mix hC H H' hl hl'
  have s1 : C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')) (L ++ M).length =
      C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)) (L ++ M).length := by
    obtain ⟨q, j, hq, hj, hjX⟩ := hbR
    have e : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q :=
      fun Q => by simp [List.append_assoc]
    have hl₁ : C.LongOcc θ ((L ++ M ++ u ++ M') ++ R) (L ++ M) u (M' ++ R) := by
      rw [← e]; exact hl
    have hl₂ : C.LongOcc θ ((L ++ M ++ u ++ M') ++ R') (L ++ M) u (M' ++ R') := by
      rw [← e]; exact hlB
    rw [e] at H HB hq hj hjX ⊢
    rw [e]
    refine tieC_prefix K H HB hq hj hjX hlam ?_ hl₁ hl₂ rfl
    intro kind seq σ c h0
    have c' : (TState.ofWord C θ ((L ++ M) ++ u ++ (M' ++ R))).Cand C lam m kind seq σ := by
      rw [e]; exact c
    have h := (hRC.2.2 kind seq σ c' h0).2 R' (by rw [e]; exact HB)
    rw [e] at h
    exact h
  have s2 : C.tieC θ lam m (L' ++ M ++ u ++ (M' ++ R')) (L' ++ M).length =
      C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')) (L ++ M).length := by
    obtain ⟨p, p₂, hp, hp₂, hp₂L⟩ := hbL
    have e : ∀ Q : List α, Q ++ M ++ u ++ (M' ++ R') = Q ++ (M ++ u ++ (M' ++ R')) :=
      fun Q => by simp [List.append_assoc]
    have ea : (L' ++ M).length + L.length - L'.length = (L ++ M).length := by
      simp only [List.length_append]; omega
    rw [e L'] at H' hp hp₂ ⊢
    rw [e L] at HB ⊢
    rw [← ea]
    refine (tieC_suffix K hcan htri h2n H' HB hp hp₂ hp₂L hlam ?_).symm
    intro kind seq σ c h0
    have c' : (TState.ofWord C θ (L' ++ M ++ u ++ (M' ++ R'))).CandLeft C lam m kind seq σ := by
      rw [e]; exact c
    obtain ⟨hin, htr⟩ := hLC.2.2 kind seq σ c' h0
    have h := htr L (by rw [e]; exact HB)
    rw [e] at h
    exact ⟨hin, h⟩
  rw [s2, s1]

theorem decide_eq4 [LinearOrder α] (K₀ : TC.Std C)
    (hcan : ∀ Y, C.can (winv C.inv Y) = winv C.inv (C.can Y))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1)) {lo hi : ℕ}
    {X : List α} (hR4 : Right4At C θ lam m lo hi X) (hL4 : Left4At C θ lam m lo hi X)
    {W W' Pre₀ E E' Suf' : List α} {N N' s e s' a : ℕ} {u : List α}
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hw : win W s (e - s) = win W' s' (e - s)) (hs : s < a) (hae : a + u.length < e)
    (he : e ≤ W.length) (he' : s' + (e - s) ≤ W'.length)
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hWb : W = Pre₀ ++ (List.replicate N X).flatten ++ E) (hp1 : Pre₀.length < a)
    (hp5 : a + u.length + 5 * X.length ≤ Pre₀.length + N * X.length)
    (hp4 : a + u.length + 4 * X.length < e)
    (hWb' : W' = E' ++ (List.replicate N' X).flatten ++ Suf')
    (hq1 : E'.length + 5 * X.length ≤ s' + (a - s))
    (hq2 : s' + (a - s) + u.length < E'.length + N' * X.length)
    (hq4 : s' + 4 * X.length < s' + (a - s))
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
    hR4 (L ++ M) u M' R Pre₀ E N HW hlW2 ⟨b0, hb0, hfb0, hlo0, hhi0⟩ (by rw [← hWd]; exact hWb)
      (by rw [hLM]; exact hp1) (by rw [hLM]; exact hp5) (by rw [hLM, hX]; exact hp4)
  have hLC : S71c.LeftContext C θ lam m lo hi L' M u (M' ++ R') :=
    hL4 L' M u (M' ++ R') E' Suf' N' HW' hlW2' ⟨b0, hb0, hfb0, hlo0, hhi0⟩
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
theorem cor_7_16_word12 (hC : C.Axioms) (hX0 : 0 < X.length) (hcom : Rank2.CommonLt2 C θ X)
    (NB : Blk.NamedBL C θ lam m 0 (2 * C.n + 1) X (C.tieC θ lam m))
    (h2n : 2 ≤ C.n) (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hR4 : Right4At C θ lam m 0 (2 * C.n + 1) X) (hL4 : Left4At C θ lam m 0 (2 * C.n + 1) X)
    {L₁ R₁ L₂ R₂ : List α} {S : ℕ}
    (hτ : 12 ≤ C.τ) (hS : C.τ ≤ S)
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
        have hj'6 : j' + 6 ≤ S := by omega
        have hj6 : 6 ≤ j := by omega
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
        obtain ⟨wd, hwd⟩ : ∃ wd, wd = j' + 10 - j := ⟨_, rfl⟩
        have ej1 : (j - 1) * X.length + X.length = j * X.length := by
          rw [← Nat.succ_mul, show (j - 1).succ = j by omega]
        have ej3 : (j - 1 + 3) * X.length = j * X.length + 2 * X.length := by
          rw [show j - 1 + 3 = j + 2 by omega]; ring
        have ej4 : (j + 1) * X.length = j * X.length + X.length := by ring
        have e5 : (j - 5) * X.length + 4 * X.length = (j - 1) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have e6 : (j' + 5) * X.length = (j' + 1) * X.length + 4 * X.length := by ring
        have e6' : (j' + 6) * X.length = (j' + 1) * X.length + 5 * X.length := by ring
        have m6 : (j' + 6) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hj'6
        have ewd : (j - 5) * X.length + wd * X.length = (j' + 5) * X.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have e8 : (j' + 1) * X.length ≤ (j - 5) * X.length + 7 * X.length := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have mwd : wd * X.length ≤ 11 * X.length := Nat.mul_le_mul_right _ (by omega)
        have mτ : 12 * X.length ≤ C.τ * X.length := Nat.mul_le_mul_right _ hτ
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
        have c0 := sh₁ 5 (by omega)
        have c1 := sh₁ 4 (by omega)
        have c2 := sh₁ 3 (by omega)
        rw [show L₁.length + j * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length by omega] at o1
        rw [show L₁.length + (j + 1) * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          a + X.length + X.length by omega] at o2
        rw [show L₁.length + 5 * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) by omega] at c0
        rw [show L₁.length + 4 * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) - X.length
          by omega] at c1
        rw [show L₁.length + 3 * X.length + (a - (L₁.length + (j - 1) * X.length)) =
          L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) - X.length
            - X.length by omega] at c2
        clear sh sh₁
        have hw : win (L₁ ++ (List.replicate S X).flatten ++ R₂)
            (L₁.length + (j - 5) * X.length)
            ((L₁.length + (j' + 5) * X.length) - (L₁.length + (j - 5) * X.length)) =
            win (L₁ ++ (List.replicate C.τ X).flatten ++ R₁) (L₁.length + 1 * X.length)
            ((L₁.length + (j' + 5) * X.length) - (L₁.length + (j - 5) * X.length)) := by
          rw [show (L₁.length + (j' + 5) * X.length) - (L₁.length + (j - 5) * X.length) =
            wd * X.length by omega, pow_win rfl (by omega), pow_win rfl (by omega)]
        have r1 : L₁.length + (j - 5) * X.length < a := by clear * - e5 hj1; omega
        have r2 : a + u.length < L₁.length + (j' + 5) * X.length := by clear * - hm e6; omega
        have r3 : L₁.length + (j' + 5) * X.length ≤
            (L₁ ++ (List.replicate S X).flatten ++ R₂).length := by
          clear * - e6 e6' m6 hYl; omega
        have r4 : L₁.length + 1 * X.length + ((L₁.length + (j' + 5) * X.length) -
            (L₁.length + (j - 5) * X.length)) ≤
            (L₁ ++ (List.replicate C.τ X).flatten ++ R₁).length := by
          clear * - ewd mwd mτ h1l e1v; omega
        have r5 : L₁.length < a := by clear * - hj1; omega
        have r6 : a + u.length + 5 * X.length ≤ L₁.length + S * X.length := by
          clear * - hm e6' m6; omega
        have r7 : a + u.length + 4 * X.length < L₁.length + (j' + 5) * X.length := by
          clear * - hm e6; omega
        have r8 : L₁.length + 5 * X.length ≤
            L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) := by
          clear * - e5 hj1 e1v; omega
        have rBase : L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) + u.length <
            L₁.length + C.τ * X.length := by
          clear * - e5 hj1 e1v hm e8 mτ; omega
        have rMid : L₁.length + 1 * X.length + 4 * X.length <
            L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) := by
          clear * - e5 hj1; omega
        have r11 : a + X.length + X.length + u.length < L₁.length + (j' + 5) * X.length := by
          clear * - hm e6; omega
        have r12 : L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) - X.length
            - X.length < L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length))
              - X.length := by clear * - e5 hj1 hXl; omega
        have rUpper : L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) - X.length
            < L₁.length + 1 * X.length + (a - (L₁.length + (j - 5) * X.length)) := by
          clear * - e5 hj1 hXl; omega
        have rTop : L₁.length + 1 * X.length < L₁.length + 1 * X.length +
            (a - (L₁.length + (j - 5) * X.length)) - X.length - X.length := by
          clear * - e5 hj1 hXl; omega
        have r15 : a < a + X.length := by clear * - hXl; omega
        have rLarge : a + X.length < a + X.length + X.length := by clear * - hXl; omega
        have key := decide_eq4 NB.std0 NB.can_inv NB.tri_inv h2n hlam hR4 hL4
          (Pre₀ := L₁) (E := R₂) (N := S) (E' := L₁) (Suf' := R₁) (N' := C.τ)
          HY H₁ ho hw r1 r2 r3 r4 hmeas rfl r5 r6 r7 rfl r8 rBase rMid
          (twoAfter_of hC HY (occAt_mem hC HY ho) o1 o2 r15 rLarge r11)
          (twoBefore_of hC H₁ (occAt_mem hC H₁ c0) c1 c2 rUpper r12 rTop)
        rw [h₁] at key
        exact List.not_mem_nil (key.mp ha)
  exact ⟨hnil, canR_of_nil hnil⟩

end Word

end Splice12

end BurnsideOdd
