import BurnsideOdd.BlockD
import BurnsideOdd.Section71l

namespace BurnsideOdd

namespace Blk

open RankCtx L510 S71 S71b S71c

variable {α : Type*}

section C712L

variable {C : RankCtx α} {θ : ℕ}

theorem cor_7_12_7L (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {lam m : ℕ → ℕ}
    (hm : ∀ p, m p = 1 ∨ m p = 2) (h21 : lam 2 ≤ lam 1)
    (hlam : C.n + (6 * C.S + 4 * C.τ + 6) ≤ lam 2 + 2)
    (hgap : lam 2 + 2 * (C.S + C.τ + 1) ≤ lam 1)
    (hbbb : ∀ i p, 0 < p → ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p))
    (hτ4 : 4 ≤ C.τ) (hθ4 : 4 * C.τ + 1 ≤ θ)
    {P u M R Pre X : List α} {N₀ lo hi : ℕ}
    (H : C.WordHyp θ (P ++ u ++ (M ++ R)))
    (hlong : C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R))
    (hmeas : ∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧
      2 * u.length < hi * a.length)
    (hreg : Pre ++ (List.replicate N₀ X).flatten = P ++ u ++ M) (hpre : P.length ≤ Pre.length)
    (hN₀ : 7 ≤ N₀) (hX : Primitive X) (hXR : X ∉ C.Root) (h78 : R78 C X)
    (hleft : ∃ Pre₀, Pre = Pre₀ ++ X)
    (hsh : ∀ Pre' N', SideShift C θ (P ++ u ++ (M ++ R)) Pre' X N')
    (hend : ∀ Pre', EndRun C θ lam m (P ++ u ++ (M ++ R)) Pre' X)
    (hiso : ∀ kind seq σ, (TState.ofWord C θ (P ++ u ++ (M ++ R))).Cand C lam m kind seq σ →
      NoIso C θ (P ++ u ++ (M ++ R)) seq) :
    C.RightContext θ lam m lo hi P u M R := by
  set W := P ++ u ++ (M ++ R) with hWdef
  have hXl := hX.length_pos
  have hθ := θ_ge H
  have hWl : (List.replicate N₀ X).flatten.length = N₀ * X.length := length_flatten_replicate _ _
  have hPuM : (P ++ u ++ M).length = Pre.length + N₀ * X.length := by
    rw [← hreg, List.length_append, hWl]
  have hW : W = Pre ++ (List.replicate N₀ X).flatten ++ R := by
    rw [hWdef, hreg]
    simp only [List.append_assoc]
  have hWlen : (P ++ u ++ M).length ≤ W.length := by
    rw [hWdef]
    simp only [List.length_append]
    omega
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hs : seq.Pairwise (· < ·) := (TState.ofWord_sorted hC H).sublist hc.common.consecutive.sublist
  obtain ⟨ut, hot⟩ := OccAt.of_label hC H
    (hc.common.consecutive.subset (pt_mem (show seq.length - 1 < seq.length by omega)))
  have mkReg : ∀ N', N' ≤ N₀ → Pre.length + N' * X.length ≤ pt seq (seq.length - 1) + ut.length →
      Reg C θ W seq Pre X N' := by
    intro N' hN' hlast
    refine ⟨⟨(List.replicate (N₀ - N') X).flatten ++ R, ?_⟩, hX, hXR, hc.common.consecutive, hpos,
      ⟨ut, hot, hlast⟩, fun h => absurd h (by omega)⟩
    rw [hW, show N₀ = N' + (N₀ - N') by omega, flatten_replicate_add, Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
  have h710 : ∀ N', N' ≤ N₀ → Pre.length + N' * X.length ≤ pt seq (seq.length - 1) + ut.length →
      N' ≤ 6 := fun N' hN' hlast =>
    lemma_7_10_after hC H hm h21 hlam hgap hbbb hc (mkReg N' hN' hlast) (hsh Pre N') hτ4 h78
      (hiso kind seq σ hc) (by omega)
  have het : pt seq (seq.length - 1) + ut.length < Pre.length + N₀ * X.length := by
    by_contra hcon
    have := h710 N₀ le_rfl (by omega)
    omega
  have hends : ∀ i ∈ seq, ∃ v, OccAt C θ W i v ∧ i + v.length ≤ pt seq (seq.length - 1) + ut.length := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov⟩ := OccAt.of_label hC H (hc.common.consecutive.subset hi)
    refine ⟨v, hov, ?_⟩
    rcases Nat.lt_or_ge j (seq.length - 1) with hlt | hge
    · have := hov.lt_end hC (by omega) hot (by rw [← hpj]; exact pt_lt hs hlt (by omega))
      omega
    · have e : j = seq.length - 1 := by omega
      rw [← hpj, e] at hov ⊢
      rw [hov.unique hot]
  refine ⟨fun i hi => ?_, fun R' H' => ?_⟩
  · obtain ⟨v, hov, hend⟩ := hends i hi
    obtain ⟨P', S', hl', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl'.prefix_eq]
    exact hl'
  · set et := pt seq (seq.length - 1) + ut.length with het_def
    set ul := pt seq (seq.length - 1) with hul
    set W' := P ++ u ++ (M ++ R') with hW'def
    have hW' : W' = Pre ++ (List.replicate N₀ X).flatten ++ R' := by
      rw [hW'def, hreg]
      simp only [List.append_assoc]
    have eA : ∀ R₀ : List α, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
      simp [List.append_assoc]
    have H₀ : C.WordHyp θ ((P ++ u ++ M) ++ R) := by rw [← eA]; exact H
    have H₀' : C.WordHyp θ ((P ++ u ++ M) ++ R') := by rw [← eA]; exact H'
    have hc₀ : (TState.ofWord C θ ((P ++ u ++ M) ++ R)).Cand C lam m kind seq σ := by
      rw [← eA]; exact hc
    have hlast : seq.getLast? = some ul := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    obtain ⟨a, ha, hfa, hθa⟩ := hot.root
    have hot₀ : OccAt C θ ((P ++ u ++ M) ++ R) ul ut := by rw [← eA]; exact hot
    have hcommon : ∀ v, OccAt C θ ((P ++ u ++ M) ++ R') ul v → v = ut := fun v hv =>
      occAt_common hot₀ (by omega) hv
    have key : C.StrongIsoIn (win W et ((P ++ u ++ M).length - et)) ∧
        ∀ q', succOf ul (TState.ofWord C θ ((P ++ u ++ M) ++ R')).labels = some q' →
          ¬ InX C θ ((P ++ u ++ M) ++ R') (P ++ u ++ M) q' →
          ∀ v, OccAt C θ ((P ++ u ++ M) ++ R') ul v →
          C.StrongIsoIn (win ((P ++ u ++ M) ++ R') (ul + v.length) (q' - (ul + v.length))) := by
      by_cases hin : Pre.length < ul
      · by_cases hsh2 : ul + X.length + ut.length < Pre.length + N₀ * X.length
        · have ho' : OccAt C θ W (ul + X.length) ut :=
            hot.shift hW hin (by omega) (by omega) hsh2 (Nat.add_mod_right _ _)
          refine ⟨?_, ?_⟩
          · have hov := hot.overlap hC ho' (by omega) ha hfa ha hfa
            rw [Nat.min_self] at hov
            obtain ⟨P', S', hl', hP'⟩ := ho'
            obtain ⟨X', w, Y', hWw, hX', hw, hfw⟩ := ofWord_frac_piece hl'.1 hfa
              (x := max et (ul + X.length))
              (y := ul + X.length + ut.length) (by omega) (by omega) (by omega)
            have h3 : 3 * (C.τ * a.length) + (C.τ + 1) * a.length ≤ θ * a.length := by
              have : (4 * C.τ + 1) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ hθ4
              have e : (4 * C.τ + 1) * a.length = 3 * (C.τ * a.length) + (C.τ + 1) * a.length := by
                ring
              omega
            apply strongIso_mono (strongIso_of_frac hC ha hfw (by omega))
            rw [← win_of_eq hWw, hX', hw]
            exact win_sub W (by omega) (by omega) (by omega)
          ·
            intro q' hq' hqX v hv
            exfalso
            have ho'₀ : OccAt C θ ((P ++ u ++ M) ++ R) (ul + X.length) ut := by
              rw [← eA]; exact ho'
            have hDsh : InX C θ ((P ++ u ++ M) ++ R) (P ++ u ++ M) (ul + X.length) :=
              inX_of_occAt hC H₀ ho'₀ (by omega)
            have hDsh' := inX_transfer hC H₀ H₀' hDsh
            have hsortt := TState.ofWord_sorted hC H₀'
            have hle := succOf_le _ hsortt hq' hDsh'.1 (by omega)
            exact hqX (inX_of_le hC H₀' (succOf_mem _ hq') hDsh' hle)
        ·
          exfalso
          have hl2 := hot.len_lt_two hC (by omega) hW hX hXR (by omega) (by omega)
          set Pre' := Pre ++ (List.replicate (N₀ - 7) X).flatten with hPre'
          have hPre'l : Pre'.length = Pre.length + (N₀ - 7) * X.length := by
            rw [hPre', List.length_append, length_flatten_replicate]
          have e7 : N₀ * X.length = (N₀ - 7) * X.length + 7 * X.length := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hN₀]
          have hW7 : W = Pre' ++ (List.replicate 7 X).flatten ++ R := by
            rw [hW, hPre', show N₀ = (N₀ - 7) + 7 by omega, flatten_replicate_add,
              Nat.add_sub_cancel]
            simp only [List.append_assoc]
          exact last_period hC hm h21 hlam hgap hbbb hW7 H hX hXR (hsh Pre' 6) (hend Pre') hc
            (by rw [hpt0, hPre'l]; omega) hot (by rw [hPre'l]; omega) (by rw [hPre'l]; omega)
            (by rw [hPre'l]; omega)
      ·
        have hXN : ∀ R₀ : List α, win (Pre ++ (List.replicate N₀ X).flatten ++ R₀) Pre.length
            (N₀ * X.length) = (List.replicate N₀ X).flatten := by
          intro R₀
          have := win_of_eq (W := Pre ++ (List.replicate N₀ X).flatten ++ R₀) rfl
          rwa [hWl] at this
        have h4 := R78.strongIso4 h78 hXl
        have h78' := h78
        obtain ⟨a₀, a₁, X₁, kr, mm, ha', -, hmm, hrot, -⟩ := h78'
        have hak : (List.replicate C.τ (a₀ ++ a₁)).flatten <:+: X.rotate kr := by
          rw [hrot]
          exact (pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix
        have het2 : et ≤ Pre.length + 2 * X.length := by
          by_contra hcon
          have hpX : FracPower X (win W Pre.length (et - Pre.length)) := by
            refine ⟨N₀, ?_⟩
            rw [← hXN R, ← hW]
            exact win_sub W le_rfl (by omega) (by omega)
          have hpc : FracPower a (win W Pre.length (et - Pre.length)) := by
            apply S71.fracPower_infix hfa
            rw [← hot.win]
            exact win_sub W (by omega) (by omega) hot.end_le
          have := frac_window_lt_two hC hX hXR ha' hak ha hpX hpc
          rw [win_length (by omega)] at this
          omega
        have hX4 : ∀ R₀ : List α, win (Pre ++ (List.replicate N₀ X).flatten ++ R₀)
            (Pre.length + 2 * X.length) (4 * X.length) = (List.replicate 4 X).flatten := by
          intro R₀
          have hsplit : Pre ++ (List.replicate N₀ X).flatten ++ R₀ =
              (Pre ++ (List.replicate 2 X).flatten) ++ (List.replicate 4 X).flatten ++
              ((List.replicate (N₀ - 6) X).flatten ++ R₀) := by
            rw [show N₀ = 2 + 4 + (N₀ - 6) by omega, flatten_replicate_add,
              flatten_replicate_add]
            simp only [List.append_assoc, Nat.add_sub_cancel_left]
          have h4w := win_of_eq hsplit
          simp only [List.length_append, length_flatten_replicate] at h4w
          rw [← h4w]
        have h7 : 7 * X.length ≤ N₀ * X.length := Nat.mul_le_mul_right _ hN₀
        have hX3 : ∀ R₀ : List α, win (Pre ++ (List.replicate N₀ X).flatten ++ R₀)
            (Pre.length + 2 * X.length) (3 * X.length) = (List.replicate 3 X).flatten := by
          intro R₀
          have hsplit : Pre ++ (List.replicate N₀ X).flatten ++ R₀ =
              (Pre ++ (List.replicate 2 X).flatten) ++ (List.replicate 3 X).flatten ++
              ((List.replicate (N₀ - 5) X).flatten ++ R₀) := by
            rw [show N₀ = 2 + 3 + (N₀ - 5) by omega, flatten_replicate_add,
              flatten_replicate_add]
            simp only [List.append_assoc, Nat.add_sub_cancel_left]
          have h3w := win_of_eq hsplit
          simp only [List.length_append, length_flatten_replicate] at h3w
          rw [← h3w]
        refine ⟨?_, ?_⟩
        · apply strongIso_mono h4
          rw [← hX4 R, ← hW]
          exact win_sub W (by omega) (by omega) (by omega)
        · intro q' hq' hqX v hv
          have hvut := hcommon v hv
          subst hvut
          have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ (List.replicate N₀ X).flatten ++ R' := by
            rw [← eA]
            exact hW'
          have hW₀'l : ((P ++ u ++ M) ++ R').length = Pre.length + N₀ * X.length + R'.length := by
            rw [hW₀']
            simp only [List.length_append, hWl]
          obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
          have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
            by_contra hcon
            exact hqX (inX_of_occAt hC H₀' how' (by omega))
          obtain ⟨c, hc', hfc, -⟩ := how'.root
          have hq'le : q' + w'.length ≤ ((P ++ u ++ M) ++ R').length := how'.end_le
          have hq6 : Pre.length + 5 * X.length ≤ q' := by
            by_cases hq'X : q' < (P ++ u ++ M).length
            · have hpX : FracPower X (win ((P ++ u ++ M) ++ R') (max q' Pre.length)
                  (Pre.length + N₀ * X.length - max q' Pre.length)) := by
                refine ⟨N₀, ?_⟩
                rw [← hXN R', ← hW₀']
                exact win_sub _ (by omega) (by omega) (by omega)
              have hpc : FracPower c (win ((P ++ u ++ M) ++ R') (max q' Pre.length)
                  (Pre.length + N₀ * X.length - max q' Pre.length)) := by
                apply S71.fracPower_infix hfc
                rw [← how'.win]
                exact win_sub _ (by omega) (by omega) hq'le
              have hlt2 := frac_window_lt_two hC hX hXR ha' hak hc' hpX hpc
              rw [win_length (by omega)] at hlt2
              omega
            · omega
          obtain ⟨Pre₀, hPre₀⟩ := hleft
          have hPre₀l : Pre.length = Pre₀.length + X.length := by
            rw [hPre₀, List.length_append]
          have hW8 : ∀ R₀ : List α, Pre ++ (List.replicate N₀ X).flatten ++ R₀ =
              Pre₀ ++ (List.replicate (N₀ + 1) X).flatten ++ R₀ := by
            intro R₀
            rw [hPre₀, List.replicate_succ, List.flatten_cons]
            simp only [List.append_assoc]
          have hl8 : (List.replicate (N₀ + 1) X).flatten.length = (N₀ + 1) * X.length :=
            length_flatten_replicate _ _
          have e81 : (N₀ + 1) * X.length = N₀ * X.length + X.length := by ring
          have hW8W : W = Pre₀ ++ (List.replicate (N₀ + 1) X).flatten ++ R := by rw [hW, hW8]
          have het3 : ul + v.length ≤ Pre.length + X.length := by
            by_contra hcon
            by_cases hin0 : Pre₀.length < ul
            ·
              have hl2 := hot.len_lt_two hC (by omega) hW8W hX hXR (by omega) (by omega)
              have ho' : OccAt C θ W (ul + X.length) v :=
                hot.shift hW8W hin0 (by omega) (by omega) (by omega) (Nat.add_mod_right _ _)
              have ho'₀ : OccAt C θ ((P ++ u ++ M) ++ R) (ul + X.length) v := by
                rw [← eA]; exact ho'
              have hDsh := inX_of_occAt hC H₀ ho'₀ (by omega)
              have hDsh' := inX_transfer hC H₀ H₀' hDsh
              have hsortt := TState.ofWord_sorted hC H₀'
              have hle := succOf_le _ hsortt hq' hDsh'.1 (by omega)
              exact hqX (inX_of_le hC H₀' (succOf_mem _ hq') hDsh' hle)
            ·
              have h8 := win_of_eq (W := Pre₀ ++ (List.replicate (N₀ + 1) X).flatten ++ R) rfl
              rw [hl8] at h8
              have hpX : FracPower X (win W Pre₀.length (ul + v.length - Pre₀.length)) := by
                refine ⟨N₀ + 1, ?_⟩
                rw [← h8, ← hW8W]
                exact win_sub W le_rfl (by omega) (by omega)
              have hpc : FracPower a (win W Pre₀.length (ul + v.length - Pre₀.length)) := by
                apply S71.fracPower_infix hfa
                have hle0 : ul ≤ Pre₀.length := Nat.le_of_not_lt hin0
                have hge0 : Pre₀.length ≤ ul + v.length := by omega
                have hsub := win_sub W hle0 (by rw [Nat.add_sub_cancel' hge0]) hot.end_le
                rw [hot.win] at hsub
                exact hsub
              have hlt3 := frac_window_lt_two hC hX hXR ha' hak ha hpX hpc
              rw [win_length (by omega)] at hlt3
              omega
          have hX4' : win (Pre ++ (List.replicate N₀ X).flatten ++ R')
              (Pre.length + X.length) (4 * X.length) = (List.replicate 4 X).flatten := by
            have hsplit : Pre ++ (List.replicate N₀ X).flatten ++ R' =
                (Pre ++ (List.replicate 1 X).flatten) ++ (List.replicate 4 X).flatten ++
                ((List.replicate (N₀ - 5) X).flatten ++ R') := by
              rw [show N₀ = 1 + 4 + (N₀ - 5) by omega, flatten_replicate_add,
                flatten_replicate_add]
              simp only [List.append_assoc, Nat.add_sub_cancel_left]
            have h4w := win_of_eq hsplit
            simp only [List.length_append, length_flatten_replicate, Nat.one_mul] at h4w
            exact h4w
          apply strongIso_mono h4
          rw [← hX4', ← hW₀']
          exact win_sub _ (by omega) (by omega) (by omega)
    rw [hW'def, eA]
    exact cand_transfer_sep hC hSτ H₀ H₀' hc₀ hlast (et := et) (by rw [← eA]; exact hends)
      (by omega) (by rw [← eA]; exact key.1) key.2

def Right712AtL (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) : Prop :=
  ∀ (P u M R Pre₀ : List α), C.WordHyp θ (P ++ u ++ (M ++ R)) →
    C.LongOcc θ (P ++ u ++ (M ++ R)) P u (M ++ R) →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    Pre₀ ++ (List.replicate 8 X).flatten = P ++ u ++ M → P.length ≤ Pre₀.length + X.length →
    C.RightContext θ lam m lo hi P u M R

def Left712AtL (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) : Prop :=
  ∀ (L M u R Suf : List α), C.WordHyp θ (L ++ M ++ u ++ R) →
    C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    (List.replicate 7 X).flatten ++ Suf = M ++ u →
    (List.replicate 8 X).flatten <+: M ++ u ++ R → LeftContext C θ lam m lo hi L M u R

theorem right712L_done (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {lam m : ℕ → ℕ} {X : List α}
    (K : Std C θ lam m X) {lo hi : ℕ} : Right712AtL C θ lam m lo hi X := by
  intro P u M R Pre₀ H hlong hmeas hreg hpre
  have hreg' : (Pre₀ ++ X) ++ (List.replicate 7 X).flatten = P ++ u ++ M := by
    have e8 : (List.replicate 8 X).flatten = X ++ (List.replicate 7 X).flatten := by
      rw [show (8 : ℕ) = 7 + 1 from rfl, List.replicate_succ, List.flatten_cons]
    rw [← hreg, e8, List.append_assoc]
  exact cor_7_12_7L hC hSτ K.hm K.h21 K.hlam K.hgap K.hbbb K.hτ4 K.hθ4 H hlong hmeas hreg'
    (by rw [List.length_append]; exact hpre) le_rfl K.prim K.notRoot K.r78 ⟨Pre₀, rfl⟩
    (fun _ _ => sideShift_holds hC H hSτ)
    (fun _ => endRun_of_shift2 hC K.hm K.h21 K.hlam K.hgap K.hbbb H (sideShift2_holds hC H hSτ))
    (fun _ _ _ hc => noIso_holds hC H hSτ hc)

theorem mirror_pre (inv : α → α) {X M u R Suf : List α}
    (hreg : (List.replicate 7 X).flatten ++ Suf = M ++ u)
    (hext : (List.replicate 8 X).flatten <+: M ++ u ++ R) :
    ∃ Pre', Pre' ++ (List.replicate 8 (winv inv X)).flatten =
      winv inv R ++ winv inv u ++ winv inv M ∧
      (winv inv R).length ≤ Pre'.length + (winv inv X).length := by
  obtain ⟨T, hT⟩ := hext
  have h7 := congrArg List.length hreg
  simp only [List.length_append, length_flatten_replicate] at h7
  rcases List.append_eq_append_iff.mp (show (M ++ u) ++ R =
      (List.replicate 8 X).flatten ++ T by rw [← hT]) with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · refine ⟨winv inv T, ?_, ?_⟩
    · rw [← winv_pow, h1, h2]
      simp [winv_append, List.append_assoc]
    · have h8 := congrArg List.length h1
      simp only [List.length_append, length_flatten_replicate] at h8
      rw [h2, winv_append, List.length_append, winv_length, winv_length, winv_length]
      omega
  · refine ⟨winv inv R ++ winv inv c', ?_, ?_⟩
    · rw [List.append_assoc, ← winv_pow, ← winv_append, ← h1]
      simp [winv_append, List.append_assoc]
    · rw [List.length_append]
      omega

end C712L

section Mirror

variable {C : RankCtx α}

open RankR

theorem left712AtL_of_right (K : TC.Std C)
    (hcan : ∀ X, C.can (winv C.inv X) = winv C.inv (C.can X))
    (htri : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.Tri (winv C.inv D₂) (winv C.inv D₁) (winv C.inv D₃))
    {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
    (hR : Right712AtL C θ lam m lo hi (winv C.inv X)) :
    Left712AtL C θ lam m lo hi X := by
  have hC := K.ax
  have hww := winv_winv hC.inv_inv
  intro L M u R Suf H hlong hmeas hreg hext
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
  obtain ⟨Pre', hregi, hprei⟩ := mirror_pre C.inv hreg hext
  have hRC := hR _ _ _ _ _ Hi hlongi hmeasi hregi hprei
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
    obtain ⟨Pi, ui, Si, h, hP⟩ := ofWord_label_occ hC H (hsl i hi)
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

end Blk

end BurnsideOdd
