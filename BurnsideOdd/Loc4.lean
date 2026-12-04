import BurnsideOdd.MidPiece
import BurnsideOdd.GapOld
import BurnsideOdd.GapSeam

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Loc4

open RankCtx S71 S71b S71c L510

variable {α : Type*}

section Words

variable {C : RankCtx α} {θ : ℕ}

structure PatD (C : RankCtx α) (Y w₀ X₁ a : List α) : Prop where
  eq : Y = w₀ ++ X₁
  prim : Primitive Y
  notRoot : Y ∉ C.Root
  root : a ∈ C.Root
  pow : (List.replicate C.τ a).flatten <:+: w₀

variable {Y w₀ X₁ a : List α}

theorem PatD.ypos (D : PatD C Y w₀ X₁ a) : 0 < Y.length := D.prim.length_pos

theorem PatD.w_le (D : PatD C Y w₀ X₁ a) : w₀.length ≤ Y.length := by
  rw [D.eq, List.length_append]; omega

theorem PatD.t_le (D : PatD C Y w₀ X₁ a) : C.τ * a.length ≤ w₀.length := by
  have := D.pow.length_le
  rwa [length_flatten_replicate] at this

theorem PatD.powY (D : PatD C Y w₀ X₁ a) : (List.replicate C.τ a).flatten <:+: Y := by
  rw [D.eq]; exact D.pow.trans (List.prefix_append w₀ X₁).isInfix

theorem PatD.frac (D : PatD C Y w₀ X₁ a) (K : ℕ) : FracPower Y (GapMid.Pat Y w₀ K) := by
  refine ⟨K + 1, [], X₁, ?_⟩
  have e : GapMid.pw Y K ++ Y = GapMid.pw Y K ++ (w₀ ++ X₁) := by rw [← D.eq]
  show [] ++ (GapMid.pw Y K ++ w₀) ++ X₁ = GapMid.pw Y (K + 1)
  rw [GapMid.pw_succ', e]
  simp

theorem length_pat6 (Y w₀ : List α) :
    (GapMid.Pat Y w₀ 6).length = 6 * Y.length + w₀.length := GapMid.length_pat Y w₀ 6

theorem frac_win (D : PatD C Y w₀ X₁ a) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ 6 ++ R) {s L : ℕ} (h1 : Pre.length ≤ s)
    (h2 : s + L ≤ Pre.length + (6 * Y.length + w₀.length)) : FracPower Y (win W s L) := by
  have hG := win_of_eq hW
  rw [length_pat6] at hG
  apply S71.fracPower_infix (D.frac 6)
  rw [← hG]
  refine win_sub W h1 (by omega) ?_
  rw [hW]; simp only [List.length_append, length_pat6]; omega

theorem occ_left (hC : C.Axioms) (D : PatD C Y w₀ X₁ a) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ 6 ++ R) {b : ℕ} {v : List α} (ho : OccAt C θ W b v)
    (hb : b ≤ Pre.length) : b + v.length < Pre.length + Y.length + C.τ * a.length := by
  by_contra hcon
  have ht := D.t_le
  have hwy := D.w_le
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hWl : Pre.length + (6 * Y.length + w₀.length) ≤ W.length := by
    rw [hW]; simp only [List.length_append, length_pat6]; omega
  have hpY := frac_win D hW (s := Pre.length) (L := Y.length + C.τ * a.length) le_rfl (by omega)
  have hpc : FracPower c (win W Pre.length (Y.length + C.τ * a.length)) := by
    apply S71.fracPower_infix hfc
    rw [← ho.win]
    exact win_sub W hb (by omega) ho.end_le
  have hak : (List.replicate C.τ a).flatten <:+: Y.rotate 0 := by
    rw [List.rotate_zero]; exact D.powY
  have hlt := S71b.frac_window_lt hC D.prim D.notRoot D.root hak hc hpY hpc
  rw [win_length (by omega)] at hlt
  omega

theorem occ_right (hC : C.Axioms) (D : PatD C Y w₀ X₁ a) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ 6 ++ R) {b : ℕ} {v : List α} (ho : OccAt C θ W b v)
    (he : Pre.length + (6 * Y.length + w₀.length) ≤ b + v.length) :
    Pre.length + (6 * Y.length + w₀.length) < b + Y.length + C.τ * a.length := by
  by_contra hcon
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  obtain ⟨c, hc, hfc, -⟩ := ho.root
  have hWl : Pre.length + (6 * Y.length + w₀.length) ≤ W.length := by
    rw [hW]; simp only [List.length_append, length_pat6]; omega
  have hpY := frac_win D hW (s := max b Pre.length) (L := Y.length + C.τ * a.length)
    (le_max_right _ _) (by omega)
  have hpc : FracPower c (win W (max b Pre.length) (Y.length + C.τ * a.length)) := by
    apply S71.fracPower_infix hfc
    rw [← ho.win]
    exact win_sub W (le_max_left _ _) (by omega) ho.end_le
  have hak : (List.replicate C.τ a).flatten <:+: Y.rotate 0 := by
    rw [List.rotate_zero]; exact D.powY
  have hlt := S71b.frac_window_lt hC D.prim D.notRoot D.root hak hc hpY hpc
  rw [win_length (by omega)] at hlt
  omega

theorem strongIso_pat2 (D : PatD C Y w₀ X₁ a) : C.StrongIsoIn (GapMid.Pat Y w₀ 2) := by
  obtain ⟨s, t, hst⟩ := D.pow
  refine ⟨a, D.root, a, D.root, a, D.root, t ++ X₁ ++ s, t ++ X₁ ++ s, s, t, ?_⟩
  have hY := D.eq
  rw [← hst] at hY
  unfold GapMid.Pat
  rw [← hst, hY]
  simp [GapMid.pw, List.replicate_succ, List.append_assoc]

theorem strongIso_gap (D : PatD C Y w₀ X₁ a) {W Pre R : List α}
    (hW : W = Pre ++ GapMid.Pat Y w₀ 6 ++ R) {i j : ℕ} (hi : i ≤ Pre.length + 2 * Y.length)
    (hj : Pre.length + (4 * Y.length + w₀.length) ≤ j) (hjW : j ≤ W.length) :
    C.StrongIsoIn (win W i (j - i)) := by
  obtain ⟨R₂, hR₂⟩ := GapMid.pat_split (i := 2) (j := 2) (K := 6) D.eq (by omega)
  have hW2 : W = (Pre ++ GapMid.pw Y 2) ++ GapMid.Pat Y w₀ 2 ++ (R₂ ++ R) := by
    rw [hW, hR₂]; simp only [List.append_assoc]
  have h2 := win_of_eq hW2
  simp only [List.length_append, GapMid.length_pw, GapMid.length_pat] at h2
  apply strongIso_mono (strongIso_pat2 D)
  rw [← h2]
  exact win_sub W hi (by omega) (by omega)

theorem block_after_pat (hSτ : C.S ≤ C.τ) (D : PatD C Y w₀ X₁ a) {Q Pre : List α}
    (hQ : Q = Pre ++ GapMid.Pat Y w₀ 6) {e₀ : ℕ} (he : e₀ ≤ Pre.length + 2 * Y.length) :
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
    t ++ X₁ ++ ((s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++
      ((s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++ (s ++ (List.replicate C.τ a).flatten ++ t))),
    ha, sep_mono hsep (List.suffix_append _ _).isInfix, fun Q' => ?_⟩
  have hQ' : Q ++ Q' = (Pre ++ ((s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++
      (s ++ (List.replicate C.τ a).flatten ++ t ++ X₁)) ++ s) ++
      ((List.replicate C.τ a).flatten ++ (t ++ X₁ ++ s) ++ (List.replicate C.τ a).flatten ++
        (t ++ X₁ ++ ((s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++
          ((s ++ (List.replicate C.τ a).flatten ++ t ++ X₁) ++
            (s ++ (List.replicate C.τ a).flatten ++ t)))) ++ Q') := by
    rw [hQ]
    simp only [GapMid.Pat, GapMid.pw, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hQ', List.drop_append_of_le_length hA₀]
  simp only [List.append_assoc]

theorem rightCtx_pat (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {lam m : ℕ → ℕ} {lo hi : ℕ}
    (D : PatD C Y w₀ X₁ a) {P u M R Pre : List α}
    (H : C.WordHyp θ (P ++ u ++ (M ++ R)))
    (hlong : C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R))
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hreg : Pre ++ GapMid.Pat Y w₀ 6 = P ++ u ++ M) (hpre : P.length ≤ Pre.length)
    (hno : ∀ b v, OccAt C θ (P ++ u ++ (M ++ R)) b v → Pre.length < b →
      b + v.length < (P ++ u ++ M).length → False) :
    C.RightContext θ lam m lo hi P u M R := by
  have eA : ∀ R₀ : List α, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
    simp [List.append_assoc]
  have hW : P ++ u ++ (M ++ R) = Pre ++ GapMid.Pat Y w₀ 6 ++ R := by rw [eA, hreg]
  have hQl : (P ++ u ++ M).length = Pre.length + (6 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, length_pat6]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hs : seq.Pairwise (· < ·) :=
    (TState.ofWord_sorted hC H).sublist hc.common.consecutive.sublist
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
      have e₀ := occ_left hC D hW ho₀ hj'
      have hs₁ : Pre.length + (4 * Y.length + w₀.length) ≤ pt seq (j + 1) := by
        by_cases hin : pt seq (j + 1) + v₁.length < (P ++ u ++ M).length
        · exact (hno _ _ ho₁ (by omega) hin).elim
        · have := occ_right hC D hW ho₁ (by omega)
          omega
      apply hiso j (by omega) v₀ ho₀
      have hend₁ := ho₁.end_le
      exact strongIso_gap D hW (by omega) hs₁ (by omega)
  obtain ⟨et, het⟩ : ∃ et, et = Pre.length + Y.length + C.τ * a.length := ⟨_, rfl⟩
  have hends : ∀ i ∈ seq, ∃ v, OccAt C θ (P ++ u ++ (M ++ R)) i v ∧ i + v.length ≤ et := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov⟩ := OccAt.of_label hC H (hc.common.consecutive.subset hi)
    refine ⟨v, hov, ?_⟩
    have := occ_left hC D hW hov (by rw [← hpj]; exact hstart j hj)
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
    have hW₀ : (P ++ u ++ M) ++ R = Pre ++ GapMid.Pat Y w₀ 6 ++ R := by rw [← hreg]
    have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ GapMid.Pat Y w₀ 6 ++ R' := by rw [← hreg]
    have hlenR : ((P ++ u ++ M) ++ R).length ≥ (P ++ u ++ M).length := by
      simp only [List.length_append]; omega
    rw [eA]
    refine Blk.cand_transfer_sep hC hSτ H₀ H₀' hc₀ hlast (et := et)
      (by rw [← eA]; exact hends) (by omega) ?_ ?_
    · exact strongIso_gap D hW₀ (by omega) (by omega) (by omega)
    · intro q' hq' hqX v hv
      obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
      have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
        by_contra hcon
        exact hqX (Blk.inX_of_occAt hC H₀' how' (by omega))
      have h1 := occ_right hC D hW₀' how' (by omega)
      have h2 := occ_left hC D hW₀' hv hul
      have h3 := how'.end_le
      exact strongIso_gap D hW₀' (by omega) (by omega) (by omega)

end Words

end Loc4

end BurnsideOdd
