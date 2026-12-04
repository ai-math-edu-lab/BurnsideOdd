import BurnsideOdd.Loc4B
import BurnsideOdd.RunClsGB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Loc4H

open RankCtx S71 S71b S71c L510 Loc4

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {Y w₀ X₁ a : List α}

structure PatD1 (C : RankCtx α) (Y w₀ X₁ a : List α) : Prop where
  base : PatD C Y w₀ X₁ a
  pow1 : (List.replicate (C.τ + 1) a).flatten <:+: w₀

theorem PatD1.t1_le (D : PatD1 C Y w₀ X₁ a) : C.τ * a.length + a.length ≤ w₀.length := by
  have := D.pow1.length_le
  rw [length_flatten_replicate, Nat.succ_mul] at this
  exact this

theorem PatD1.a_le_w (D : PatD1 C Y w₀ X₁ a) : a.length ≤ w₀.length := by
  have := D.t1_le; omega

theorem PatD1.a_le (D : PatD1 C Y w₀ X₁ a) : a.length ≤ Y.length := by
  have := D.a_le_w; have := D.base.w_le; omega

theorem frac_winK (D : PatD C Y w₀ X₁ a) {K : ℕ} {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) {s L : ℕ} (h1 : Pre.length ≤ s)
    (h2 : s + L ≤ Pre.length + (K * Y.length + w₀.length)) : FracPower Y (win W s L) := by
  have hG := win_of_eq hW
  rw [GapMid.length_pat] at hG
  apply S71.fracPower_infix (D.frac K)
  rw [← hG]
  refine win_sub W h1 (by omega) ?_
  rw [hW]; simp only [List.length_append, GapMid.length_pat]; omega

theorem no_cross (hC : C.Axioms) (hτ : 2 ≤ C.τ) (D : PatD C Y w₀ X₁ a) {c p : List α}
    (hc : c ∈ C.Root) (hpY : FracPower Y p) (hpc : FracPower c p)
    (hpow : (List.replicate (C.τ + 1) a).flatten <:+: p) (hlen : Y.length + a.length ≤ p.length) :
    False := by
  obtain ⟨k, hk⟩ := LeftEntry.root_of_pow_succ hC hτ D.root hc hpc hpow
  have hal : a.length = c.length := by rw [hk, List.length_rotate]
  obtain ⟨j, hj⟩ := common_frac_power (hC.root_primitive c hc) D.prim hpc hpY (by omega)
  apply D.notRoot
  rw [hj]
  exact hC.root_rotate c hc j

theorem occ_left1 (hC : C.Axioms) (hτ : 2 ≤ C.τ) (D : PatD1 C Y w₀ X₁ a) {K : ℕ} (hK : 1 ≤ K)
    {W Pre R : List α} (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) {b : ℕ} {v : List α}
    (ho : OccAt C θ W b v) (hb : b ≤ Pre.length) :
    b + v.length < Pre.length + Y.length + a.length := by
  by_contra hcon
  have ha1 := D.a_le_w
  have hwy := D.base.w_le
  have hKY : Y.length ≤ K * Y.length := Nat.le_mul_of_pos_left _ hK
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hWl : Pre.length + (K * Y.length + w₀.length) ≤ W.length := by
    rw [hW]; simp only [List.length_append, GapMid.length_pat]; omega
  have hpY := frac_winK D.base hW (s := Pre.length) (L := Y.length + a.length) le_rfl (by omega)
  have hpc : FracPower c (win W Pre.length (Y.length + a.length)) := by
    apply S71.fracPower_infix hfc
    rw [← ho.win]
    exact win_sub W hb (by omega) ho.end_le
  have hpre : w₀ <+: GapMid.Pat Y w₀ K := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    unfold GapMid.Pat
    rw [GapMid.pw_succ, List.append_assoc]
    have : w₀ <+: Y := by rw [D.base.eq]; exact List.prefix_append _ _
    exact this.trans (List.prefix_append _ _)
  obtain ⟨T', hT'⟩ := hpre
  have eW : W = Pre ++ w₀ ++ (T' ++ R) := by
    rw [hW, ← hT']; simp only [List.append_assoc]
  have hw0 : win W Pre.length w₀.length = w₀ := win_of_eq eW
  have hsub : w₀ <:+: win W Pre.length (Y.length + a.length) := by
    rw [← hw0]
    exact win_sub W le_rfl (by omega) (by omega)
  exact no_cross hC hτ D.base hc hpY hpc (D.pow1.trans hsub)
    (le_of_eq (win_length (by omega)).symm)

theorem occ_right1 (hC : C.Axioms) (hτ : 2 ≤ C.τ) (D : PatD1 C Y w₀ X₁ a) {K : ℕ} (hK : 1 ≤ K)
    {W Pre R : List α} (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) {b : ℕ} {v : List α}
    (ho : OccAt C θ W b v) (he : Pre.length + (K * Y.length + w₀.length) ≤ b + v.length) :
    Pre.length + (K * Y.length + w₀.length) < b + Y.length + a.length := by
  by_contra hcon
  have ha1 := D.a_le_w
  have hwy := D.base.w_le
  have hKY : Y.length ≤ K * Y.length := Nat.le_mul_of_pos_left _ hK
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hWl : Pre.length + (K * Y.length + w₀.length) ≤ W.length := by
    rw [hW]; simp only [List.length_append, GapMid.length_pat]; omega
  obtain ⟨s, hs⟩ : ∃ s, s + (Y.length + a.length) = Pre.length + (K * Y.length + w₀.length) :=
    ⟨Pre.length + (K * Y.length + w₀.length) - (Y.length + a.length), by omega⟩
  have hpY := frac_winK D.base hW (s := s) (L := Y.length + a.length) (by omega) (by omega)
  have hpc : FracPower c (win W s (Y.length + a.length)) := by
    apply S71.fracPower_infix hfc
    rw [← ho.win]
    exact win_sub W (by omega) (by omega) ho.end_le
  have eW : W = (Pre ++ GapMid.pw Y K) ++ w₀ ++ R := by
    rw [hW]; simp only [GapMid.Pat, List.append_assoc]
  have hw0 : win W (Pre ++ GapMid.pw Y K).length w₀.length = w₀ := win_of_eq eW
  rw [List.length_append, GapMid.length_pw] at hw0
  have hsub : w₀ <:+: win W s (Y.length + a.length) := by
    rw [← hw0]
    exact win_sub W (by omega) (by omega) (by omega)
  exact no_cross hC hτ D.base hc hpY hpc (D.pow1.trans hsub)
    (le_of_eq (win_length (by omega)).symm)

theorem strongIso_gap4 (D : PatD1 C Y w₀ X₁ a) {K : ℕ} (hK : 3 ≤ K) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ K ++ R) {i j : ℕ}
    (hi : i ≤ Pre.length + Y.length + a.length)
    (hj : Pre.length + (3 * Y.length + w₀.length) ≤ j + a.length) (hjW : j ≤ W.length) :
    C.StrongIsoIn (win W i (j - i)) := by
  obtain ⟨s, t, hst⟩ := D.pow1
  obtain ⟨R₂, hR₂⟩ := GapMid.pat_split (i := 1) (j := 2) (K := K) D.base.eq (by omega)
  have hA1 : (List.replicate (C.τ + 1) a).flatten = a ++ (List.replicate C.τ a).flatten := by
    simp [List.replicate_succ]
  have hA1' : (List.replicate (C.τ + 1) a).flatten = (List.replicate C.τ a).flatten ++ a := by
    simp [List.replicate_succ']
  have hswap : ∀ L : List α, (List.replicate C.τ a).flatten ++ (a ++ L) =
      a ++ ((List.replicate C.τ a).flatten ++ L) := by
    intro L
    rw [← List.append_assoc, ← hA1', hA1, List.append_assoc]
  rw [hA1] at hst
  have hYe := D.base.eq
  have e2 : GapMid.Pat Y w₀ 2 = (s ++ a) ++ ((List.replicate C.τ a).flatten ++ (t ++ X₁ ++ s) ++
      (List.replicate C.τ a).flatten ++ (a ++ t ++ X₁ ++ s) ++ (List.replicate C.τ a).flatten) ++
      (a ++ t) := by
    simp only [GapMid.Pat, GapMid.pw, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    rw [hYe, ← hst]
    simp only [List.append_assoc, hswap]
  have hp1 : GapMid.pw Y 1 = Y := by simp [GapMid.pw]
  have eW : W = (Pre ++ Y ++ (s ++ a)) ++ ((List.replicate C.τ a).flatten ++ (t ++ X₁ ++ s) ++
      (List.replicate C.τ a).flatten ++ (a ++ t ++ X₁ ++ s) ++ (List.replicate C.τ a).flatten) ++
      (a ++ t ++ R₂ ++ R) := by
    rw [hW, hR₂, hp1, e2]; simp only [List.append_assoc]
  have hwin := win_of_eq eW
  have hl1 := congrArg List.length hst
  have hl2 := congrArg List.length hYe
  simp only [List.length_append, length_flatten_replicate] at hwin hl1 hl2
  have hiso : C.StrongIsoIn ((List.replicate C.τ a).flatten ++ (t ++ X₁ ++ s) ++
      (List.replicate C.τ a).flatten ++ (a ++ t ++ X₁ ++ s) ++ (List.replicate C.τ a).flatten) :=
    ⟨a, D.base.root, a, D.base.root, a, D.base.root, t ++ X₁ ++ s, a ++ t ++ X₁ ++ s,
      List.infix_refl _⟩
  apply strongIso_mono hiso
  rw [← hwin]
  have hWl : Pre.length + (K * Y.length + w₀.length) ≤ W.length := by
    rw [hW]; simp only [List.length_append, GapMid.length_pat]; omega
  have hK3 : 3 * Y.length ≤ K * Y.length := Nat.mul_le_mul_right _ hK
  exact win_sub W (by omega) (by omega) (by omega)

theorem block_after4 (hSτ : C.S ≤ C.τ) (D : PatD C Y w₀ X₁ a) {Q Pre : List α}
    (hQ : Q = Pre ++ GapMid.Pat Y w₀ 4) {e₀ : ℕ} (he : e₀ ≤ Pre.length + 2 * Y.length) :
    ∃ N M₀ d Z₀ : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ Q' : List α,
      (Q ++ Q').drop e₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ Q') := by
  obtain ⟨s, t, hst⟩ := D.pow
  have ha := D.root
  have hY := D.eq
  have hsep : C.Sep (List.replicate C.τ a).flatten :=
    ⟨(List.replicate C.τ a).flatten, a, ha, ⟨C.τ, List.infix_refl _⟩, List.infix_refl _, by
      rw [length_flatten_replicate]; exact Nat.mul_le_mul_right _ hSτ⟩
  subst hst
  subst hY
  have hA₀ : e₀ ≤ (Pre ++ ((s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++
      (s ++ (List.replicate C.τ a).flatten ++ t ++ X₁)) ++ s).length := by
    simp only [List.length_append] at he ⊢; omega
  refine ⟨(Pre ++ ((s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++
      (s ++ (List.replicate C.τ a).flatten ++ t ++ X₁)) ++ s).drop e₀ ++
      (List.replicate C.τ a).flatten, t ++ X₁ ++ s, a,
    t ++ X₁ ++ (s ++ (List.replicate C.τ a).flatten ++ t),
    ha, sep_mono hsep (List.suffix_append _ _).isInfix, fun Q' => ?_⟩
  have hQ' : Q ++ Q' = (Pre ++ ((s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++
      (s ++ (List.replicate C.τ a).flatten ++ t ++ X₁)) ++ s) ++
      ((List.replicate C.τ a).flatten ++ (t ++ X₁ ++ s) ++ (List.replicate C.τ a).flatten ++
        (t ++ X₁ ++ (s ++ (List.replicate C.τ a).flatten ++ t)) ++ Q') := by
    rw [hQ]
    simp only [GapMid.Pat, GapMid.pw, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hQ', List.drop_append_of_le_length hA₀]
  simp only [List.append_assoc]

theorem rightCtx_pat4 (hC : C.Axioms) (hSτ : C.S ≤ C.τ) (hτ : 2 ≤ C.τ) {lam m : ℕ → ℕ}
    {lo hi : ℕ} (D : PatD1 C Y w₀ X₁ a) {P u M R Pre : List α}
    (H : C.WordHyp θ (P ++ u ++ (M ++ R)))
    (hlong : C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R))
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hreg : Pre ++ GapMid.Pat Y w₀ 4 = P ++ u ++ M) (hpre : P.length ≤ Pre.length)
    (hno : ∀ b v, OccAt C θ (P ++ u ++ (M ++ R)) b v → Pre.length < b →
      b + v.length < (P ++ u ++ M).length → False) :
    C.RightContext θ lam m lo hi P u M R := by
  have eA : ∀ R₀ : List α, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
    simp [List.append_assoc]
  have hW : P ++ u ++ (M ++ R) = Pre ++ GapMid.Pat Y w₀ 4 ++ R := by rw [eA, hreg]
  have hQl : (P ++ u ++ M).length = Pre.length + (4 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ha1 := D.a_le
  have hwy := D.base.w_le
  have hy := D.base.ypos
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hiso := Blk.noIso_holds hC H hSτ hc
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hstart : ∀ j, j < seq.length → pt seq j ≤ Pre.length := by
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
      have e₀ := occ_left1 hC hτ D (by omega) hW ho₀ hj'
      have hs₁ : Pre.length + (4 * Y.length + w₀.length) <
          pt seq (j + 1) + Y.length + a.length := by
        by_cases hin : pt seq (j + 1) + v₁.length < (P ++ u ++ M).length
        · exact (hno _ _ ho₁ (by omega) hin).elim
        · exact occ_right1 hC hτ D (by omega) hW ho₁ (by omega)
      apply hiso j (by omega) v₀ ho₀
      have hend₁ := ho₁.end_le
      exact strongIso_gap4 D (by omega) hW (by omega) (by omega) (by omega)
  obtain ⟨et, het⟩ : ∃ et, et = Pre.length + Y.length + a.length := ⟨_, rfl⟩
  have hends : ∀ i ∈ seq, ∃ v, OccAt C θ (P ++ u ++ (M ++ R)) i v ∧ i + v.length ≤ et := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov⟩ := OccAt.of_label hC H (hc.common.consecutive.subset hi)
    refine ⟨v, hov, ?_⟩
    have := occ_left1 hC hτ D (by omega) hW hov (by rw [← hpj]; exact hstart j hj)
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
    have hW₀ : (P ++ u ++ M) ++ R = Pre ++ GapMid.Pat Y w₀ 4 ++ R := by rw [← hreg]
    have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ GapMid.Pat Y w₀ 4 ++ R' := by rw [← hreg]
    have hlenR : ((P ++ u ++ M) ++ R).length ≥ (P ++ u ++ M).length := by
      simp only [List.length_append]; omega
    rw [eA]
    refine Blk.cand_transfer_sep hC hSτ H₀ H₀' hc₀ hlast (et := et)
      (by rw [← eA]; exact hends) (by omega) ?_ ?_
    · exact strongIso_gap4 D (by omega) hW₀ (by omega) (by omega) (by omega)
    · intro q' hq' hqX v hv
      obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
      have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
        by_contra hcon
        exact hqX (Blk.inX_of_occAt hC H₀' how' (by omega))
      have h1 := occ_right1 hC hτ D (by omega) hW₀' how' (by omega)
      have h2 := occ_left1 hC hτ D (by omega) hW₀' hv hul
      have h3 := how'.end_le
      exact strongIso_gap4 D (by omega) hW₀' (by omega) (by omega) (by omega)

section Transfer

open RankR Thin

variable {lam m : ℕ → ℕ}

theorem decTransfer4_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ) (hτ : 2 ≤ C.τ)
    (D : PatD1 C Y w₀ X₁ a)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 4 = L ++ M ++ u ++ M')
    (hpre : (L ++ M).length ≤ Pre.length)
    (hno : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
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
  have hno' : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R')) b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := by
    rw [eA R'] at *
    rw [eA R] at hno
    exact noInside_transfer hno
  have r1 : C.RightContext θ lam m 0 (2 * C.n + 1) (L ++ M) u M' R :=
    rightCtx_pat4 hC hSτ hτ D H hl hmeas hreg hpre hno
  have r2 : C.RightContext θ lam m 0 (2 * C.n + 1) (L ++ M) u M' R' :=
    rightCtx_pat4 hC hSτ hτ D H' hl' hmeas' hreg hpre hno'
  have hQl : (L ++ M ++ u ++ M').length = Pre.length + (4 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ha1 := D.a_le
  have hwy := D.base.w_le
  have hy := D.base.ypos
  refine thinP_core K₀ hSτ hlam (x := Pre.length) (E := Pre.length + Y.length + a.length)
    H H' hl hl' r1 r2 hpre (by omega) (by omega) ?_ ?_ hno
  · intro Q b v hov hb
    exact occ_left1 hC hτ D (K := 4) (by omega) (by rw [← hreg]) hov hb
  · intro e₀ he₀
    exact block_after4 hSτ D.base hreg.symm (by omega)

theorem decTransfer4R_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ) (hτ : 2 ≤ C.τ)
    (Di : PatD1 C Y w₀ X₁ a)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    (h2n : 2 ≤ C.n) {L L' M u R Suf₀ : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ R)) (H' : C.WordHyp θ (L' ++ M ++ u ++ R))
    (hl : C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R)
    (hl' : C.LongOcc θ (L' ++ M ++ u ++ R) (L' ++ M) u R)
    (hreg : winv C.inv (GapMid.Pat Y w₀ 4) ++ Suf₀ = M ++ u ++ R)
    (hsuf : R.length ≤ Suf₀.length)
    (hno : ∀ b v, OccAt C θ (L ++ M ++ u ++ R) b v → L.length < b →
      b + v.length < L.length + (4 * Y.length + w₀.length) → False) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ R)) (L ++ M ++ u ++ R) ↔
      (L' ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L' ++ M ++ u ++ R))
        (L' ++ M ++ u ++ R)) := by
  have hC := K₀.ax
  have eA : ∀ L₀ : List α, winv C.inv (L₀ ++ M ++ u ++ R) =
      [] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀; simp [winv_append, List.append_assoc]
  have H₄ : ∀ L₀ : List α, C.WordHyp θ (L₀ ++ M ++ u ++ R) →
      C.WordHyp θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀)) := by
    intro L₀ HL; rw [← eA]; exact wordHyp_winv hC hcan HL
  have hl₄ : ∀ L₀ : List α, C.LongOcc θ (L₀ ++ M ++ u ++ R) (L₀ ++ M) u R →
      C.LongOcc θ ([] ++ winv C.inv R ++ winv C.inv u ++ (winv C.inv M ++ winv C.inv L₀))
        ([] ++ winv C.inv R) (winv C.inv u) (winv C.inv M ++ winv C.inv L₀) := by
    intro L₀ hL
    have := RankR.longOcc_winv hC hL
    rw [eA, winv_append] at this
    simpa using this
  have hGl : (winv C.inv (GapMid.Pat Y w₀ 4)).length = 4 * Y.length + w₀.length := by
    rw [winv_length, GapMid.length_pat]
  have hlreg := congrArg List.length hreg
  simp only [List.length_append, hGl] at hlreg
  have hregi : winv C.inv Suf₀ ++ GapMid.Pat Y w₀ 4 =
      [] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M := by
    have := congrArg (winv C.inv) hreg
    rw [winv_append, winv_winv hC.inv_inv] at this
    rw [this]
    simp [winv_append, List.append_assoc]
  have hnoi : ∀ b v, OccAt C θ ([] ++ winv C.inv R ++ winv C.inv u ++
      (winv C.inv M ++ winv C.inv L)) b v → (winv C.inv Suf₀).length < b →
      b + v.length < ([] ++ winv C.inv R ++ winv C.inv u ++ winv C.inv M).length → False := by
    intro b v hov hb hend
    rw [← eA] at hov
    have h1 := occAt_of_winv hC hov
    simp only [winv_length, List.length_append, List.nil_append] at hb hend h1
    have hAl : (L ++ M ++ u ++ R).length = L.length + M.length + u.length + R.length := by
      simp only [List.length_append]
    exact hno _ _ h1 (by omega) (by simp only [winv_length]; omega)
  have core := decTransfer4_word K₀ hSτ hτ Di hlam (H₄ L H) (H₄ L' H') (hl₄ L hl) (hl₄ L' hl')
    hregi (by simp only [List.nil_append, winv_length]; omega) hnoi
  have m₁ := Thin.canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H hl
  have m₂ := Thin.canCfgW_winv (lam := lam) (m := m) K₀ hcan htri h2n H' hl'
  rw [eA] at m₁ m₂
  have e : R.length = ([] ++ winv C.inv R).length := by simp [winv_length]
  rw [e] at m₁ m₂
  rw [m₁, m₂]
  exact core

end Transfer

end Loc4H

end BurnsideOdd
