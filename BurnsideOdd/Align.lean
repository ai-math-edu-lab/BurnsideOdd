import BurnsideOdd.InertC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Align

open RankCtx S71 S71b S71c L510 Loc4 Thin

variable {α : Type*}

section Words

variable {C : RankCtx α} {θ : ℕ} {Y w₀ X₁ a : List α}

theorem frac_tail (D : PatD C Y w₀ X₁ a) (δ : ℕ) :
    FracPower Y (Y.drop δ ++ GapMid.Pat Y w₀ 5) := by
  apply S71.fracPower_infix (D.frac 6)
  have e : GapMid.Pat Y w₀ 6 = Y ++ GapMid.Pat Y w₀ 5 := by
    simp only [GapMid.Pat, GapMid.pw_succ, List.append_assoc]
  rw [e]
  exact ⟨Y.take δ, [], by rw [List.append_nil, ← List.append_assoc, List.take_append_drop]⟩

theorem length_tail (Y w₀ : List α) (δ : ℕ) :
    (Y.drop δ ++ GapMid.Pat Y w₀ 5).length = Y.length - δ + (5 * Y.length + w₀.length) := by
  simp only [List.length_append, List.length_drop, GapMid.length_pat]

theorem frac_winT (D : PatD C Y w₀ X₁ a) {δ : ℕ} {W Pre₀ R : List α}
    (hW : W = Pre₀ ++ (Y.drop δ ++ GapMid.Pat Y w₀ 5) ++ R) {s L : ℕ} (h1 : Pre₀.length ≤ s)
    (h2 : s + L ≤ Pre₀.length + (Y.length - δ + (5 * Y.length + w₀.length))) :
    FracPower Y (win W s L) := by
  have hG := win_of_eq hW
  rw [length_tail] at hG
  apply S71.fracPower_infix (frac_tail D δ)
  rw [← hG]
  refine win_sub W h1 (by omega) ?_
  rw [hW]; simp only [List.length_append, List.length_drop, GapMid.length_pat]; omega

theorem occ_left_tail (hC : C.Axioms) (D : PatD C Y w₀ X₁ a) {δ : ℕ} (hδ : δ ≤ Y.length)
    {W Pre₀ R : List α} (hW : W = Pre₀ ++ (Y.drop δ ++ GapMid.Pat Y w₀ 5) ++ R) {b : ℕ}
    {v : List α} (ho : OccAt C θ W b v) (hb : b ≤ Pre₀.length) :
    b + v.length < Pre₀.length + Y.length + C.τ * a.length := by
  by_contra hcon
  have ht := D.t_le
  have hwy := D.w_le
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hpY := frac_winT D hW (s := Pre₀.length) (L := Y.length + C.τ * a.length) le_rfl
    (by omega)
  have hpc : FracPower c (win W Pre₀.length (Y.length + C.τ * a.length)) := by
    apply S71.fracPower_infix hfc
    rw [← ho.win]
    exact win_sub W hb (by omega) ho.end_le
  have hWl : Pre₀.length + (Y.length - δ + (5 * Y.length + w₀.length)) ≤ W.length := by
    rw [hW]; simp only [List.length_append, List.length_drop, GapMid.length_pat]; omega
  have hak : (List.replicate C.τ a).flatten <:+: Y.rotate 0 := by
    rw [List.rotate_zero]; exact D.powY
  have hlt := S71b.frac_window_lt hC D.prim D.notRoot D.root hak hc hpY hpc
  rw [win_length (by omega)] at hlt
  omega

theorem occ_right5 (hC : C.Axioms) (D : PatD C Y w₀ X₁ a) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ 5 ++ R) {b : ℕ} {v : List α} (ho : OccAt C θ W b v)
    (he : Pre.length + (5 * Y.length + w₀.length) ≤ b + v.length) :
    Pre.length + (5 * Y.length + w₀.length) < b + Y.length + C.τ * a.length := by
  by_contra hcon
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hpY := Loc4H.frac_winK D hW (s := max b Pre.length) (L := Y.length + C.τ * a.length)
    (le_max_right _ _) (by omega)
  have hpc : FracPower c (win W (max b Pre.length) (Y.length + C.τ * a.length)) := by
    apply S71.fracPower_infix hfc
    rw [← ho.win]
    exact win_sub W (le_max_left _ _) (by omega) ho.end_le
  have hWl : Pre.length + (5 * Y.length + w₀.length) ≤ W.length := by
    rw [hW]; simp only [List.length_append, GapMid.length_pat]; omega
  have hak : (List.replicate C.τ a).flatten <:+: Y.rotate 0 := by
    rw [List.rotate_zero]; exact D.powY
  have hlt := S71b.frac_window_lt hC D.prim D.notRoot D.root hak hc hpY hpc
  rw [win_length (by omega)] at hlt
  omega

theorem rightCtxN (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {lam m : ℕ → ℕ} {lo hi : ℕ}
    (D : PatD C Y w₀ X₁ a) {P u M R Pre : List α} {x : ℕ}
    (H : C.WordHyp θ (P ++ u ++ (M ++ R)))
    (hlong : C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R))
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = P ++ u ++ M) (hpre : P.length ≤ x) (hxP : x ≤ Pre.length)
    (hnear : ∀ (Q : List α) b v, OccAt C θ (P ++ u ++ M ++ Q) b v → b ≤ x →
      b + v.length ≤ Pre.length + Y.length)
    (hno : ∀ b v, OccAt C θ (P ++ u ++ (M ++ R)) b v → x < b →
      b + v.length < (P ++ u ++ M).length → False) :
    C.RightContext θ lam m lo hi P u M R := by
  have eA : ∀ R₀ : List α, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
    simp [List.append_assoc]
  have hW : P ++ u ++ (M ++ R) = Pre ++ GapMid.Pat Y w₀ 5 ++ R := by rw [eA, hreg]
  have hQl : (P ++ u ++ M).length = Pre.length + (5 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have hnearR : ∀ b v, OccAt C θ (P ++ u ++ (M ++ R)) b v → b ≤ x →
      b + v.length ≤ Pre.length + Y.length := by
    intro b v hov hb
    rw [eA] at hov
    exact hnear R b v hov hb
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hiso := Blk.noIso_holds hC H hSτ hc
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hstart : ∀ j, j < seq.length → pt seq j ≤ x := by
    intro j
    induction j with
    | zero => intro _; rw [hpt0]; exact hpre
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      by_contra hgt
      obtain ⟨v₀, ho₀⟩ := OccAt.of_label hC H
        (hc.common.consecutive.subset (pt_mem (show j < seq.length by omega)))
      obtain ⟨v₁, ho₁⟩ := OccAt.of_label hC H (hc.common.consecutive.subset (pt_mem hj))
      have e₀ := hnearR _ _ ho₀ hj'
      have hs₁ : Pre.length + (3 * Y.length + w₀.length) ≤ pt seq (j + 1) := by
        by_cases hin : pt seq (j + 1) + v₁.length < (P ++ u ++ M).length
        · exact (hno _ _ ho₁ (by omega) hin).elim
        · have := occ_right5 hC D hW ho₁ (by omega)
          omega
      apply hiso j (by omega) v₀ ho₀
      have hend₁ := ho₁.end_le
      exact Inert.strongIso_win D (K := 5) (i := 1) (by omega) hW (by omega) (by omega)
        (by omega)
  obtain ⟨et, het⟩ : ∃ et, et = Pre.length + Y.length := ⟨_, rfl⟩
  have hends : ∀ i ∈ seq, ∃ v, OccAt C θ (P ++ u ++ (M ++ R)) i v ∧ i + v.length ≤ et := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov⟩ := OccAt.of_label hC H (hc.common.consecutive.subset hi)
    refine ⟨v, hov, ?_⟩
    have := hnearR _ _ hov (by rw [← hpj]; exact hstart j hj)
    omega
  refine ⟨fun i hi => ?_, fun R' H' => ?_⟩
  · obtain ⟨v, hov, hend⟩ := hends i hi
    obtain ⟨P', S', hl', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl'.prefix_eq]
    exact hl'
  · have H₀ : C.WordHyp θ ((P ++ u ++ M) ++ R) := by rw [← eA]; exact H
    have H₀' : C.WordHyp θ ((P ++ u ++ M) ++ R') := by rw [← eA]; exact H'
    have hc₀ : (TState.ofWord C θ ((P ++ u ++ M) ++ R)).Cand C lam m kind seq σ := by
      rw [← eA]; exact hc
    have hlast : seq.getLast? = some (pt seq (seq.length - 1)) := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    have hul := hstart (seq.length - 1) (by omega)
    have hW₀ : (P ++ u ++ M) ++ R = Pre ++ GapMid.Pat Y w₀ 5 ++ R := by rw [← hreg]
    have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ GapMid.Pat Y w₀ 5 ++ R' := by rw [← hreg]
    have hlenR : ((P ++ u ++ M) ++ R).length ≥ (P ++ u ++ M).length := by
      simp only [List.length_append]; omega
    rw [eA]
    refine Blk.cand_transfer_sep hC hSτ H₀ H₀' hc₀ hlast (et := et)
      (by rw [← eA]; exact hends) (by omega) ?_ ?_
    · exact Inert.strongIso_win D (K := 5) (i := 1) (by omega) hW₀ (by omega) (by omega)
        (by omega)
    · intro q' hq' hqX v hv
      obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
      have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
        by_contra hcon
        exact hqX (Blk.inX_of_occAt hC H₀' how' (by omega))
      have hq'x : x < q' := by
        by_contra hle
        have := hnear R' q' w' how' (by omega)
        omega
      have h1 := occ_right5 hC D hW₀' how' (by omega)
      have h2 := hnear R' _ v hv hul
      have h3 := how'.end_le
      exact Inert.strongIso_win D (K := 5) (i := 1) (by omega) hW₀' (by omega) (by omega)
        (by omega)

theorem decTransferN_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (D : PatD C Y w₀ X₁ a) {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' Pre : List α} {x : ℕ}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 5 = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ x) (hxP : x ≤ Pre.length)
    (hnear : ∀ (Q : List α) b v, OccAt C θ (L ++ M ++ u ++ M' ++ Q) b v → b ≤ x →
      b + v.length ≤ Pre.length + Y.length)
    (hno : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → x < b →
      b + v.length < (L ++ M ++ u ++ M').length → False) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  have hC := K₀.ax
  have hmeas := meas_all hC H ⟨L ++ M, M' ++ R, hl, rfl⟩
  have hmeas' := meas_all hC H' ⟨L ++ M, M' ++ R', hl', rfl⟩
  have eA : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q := fun Q => by
    simp [List.append_assoc]
  have hno' : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R')) b v → x < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := by
    have hno0 : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → x < b →
        b + v.length < (L ++ M ++ u ++ M').length → False := by
      rw [← eA R]; exact hno
    rw [eA R']
    exact noInside_transfer hno0
  have r1 : C.RightContext θ lam m 0 (2 * C.n + 1) (L ++ M) u M' R :=
    rightCtxN hC hSτ D H hl hmeas hreg hpre hxP hnear hno
  have r2 : C.RightContext θ lam m 0 (2 * C.n + 1) (L ++ M) u M' R' :=
    rightCtxN hC hSτ D H' hl' hmeas' hreg hpre hxP hnear hno'
  have hQl : (L ++ M ++ u ++ M').length = Pre.length + (5 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  refine thinP_core K₀ hSτ hlam (x := x) (E := Pre.length + Y.length + 1)
    H H' hl hl' r1 r2 hpre (by omega) (by omega) ?_ ?_ hno
  · intro Q b v hov hb
    have := hnear Q b v hov hb
    omega
  · intro e₀ he₀
    exact block_after5 hSτ D hreg.symm (by omega)

end Words

end Align

end BurnsideOdd
