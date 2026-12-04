import BurnsideOdd.Lay15V

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx L510 S71 S71b S71c Blk

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

set_option maxHeartbeats 3200000 in
theorem decTransferIso1_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' : List α} {x E R3 : ℕ}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hpu : (L ++ M ++ u).length ≤ x) (hxE : x < E) (hER : E ≤ R3)
    (hRX : R3 < (L ++ M ++ u ++ M').length)
    (hfar : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b)
    (hleft : ∀ (Q : List α) b v, OccAt C θ (L ++ M ++ u ++ M' ++ Q) b v → b ≤ x →
      b + v.length < E)
    (hright : ∀ (Q : List α) b v, OccAt C θ (L ++ M ++ u ++ M' ++ Q) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b + v.length → R3 < b)
    (hiso2 : ∀ (Q : List α) i k, i ≤ E → (L ++ M ++ u ++ M').length ≤ k →
      k ≤ (L ++ M ++ u ++ M' ++ Q).length → C.StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hiso0 : ∀ (Q : List α) i k, i ≤ x → R3 < k → k ≤ (L ++ M ++ u ++ M' ++ Q).length →
      C.StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hiso1 : ∀ (Q : List α) i k, i < E → R3 < k → k ≤ (L ++ M ++ u ++ M' ++ Q).length →
      C.StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hafter : ∀ e₀, e₀ < E → ∃ N M₀ d Z₀ : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ Q : List α,
      (L ++ M ++ u ++ M' ++ Q).drop e₀ = (N ++ M₀) ++ (List.replicate C.τ d).flatten ++ (Z₀ ++ Q)) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  have hC := K₀.ax
  have eA : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q := fun Q => by
    simp [List.append_assoc]
  have hpu' : (L ++ M).length + u.length ≤ x := by
    simp only [List.length_append] at hpu ⊢; omega
  have HX : C.WordHyp θ ((L ++ M ++ u ++ M') ++ R) := by rw [← eA]; exact H
  have HX' : C.WordHyp θ ((L ++ M ++ u ++ M') ++ R') := by rw [← eA]; exact H'
  have hu₀' : OccAt C θ ((L ++ M ++ u ++ M') ++ R') (L ++ M).length u := by
    rw [← eA]; exact ⟨L ++ M, M' ++ R', hl', rfl⟩
  have hfarX : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b := by
    rw [eA] at hfar; exact hfar
  have hnoX : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → x < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := by
    intro b v hov hb hend
    have := hfarX b v hov hb
    omega
  have hnoX' : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R') b v → x < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := Loc4.noInside_transfer hnoX
  have hfarX' : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R') b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b + v.length ∧ R3 < b := by
    intro b v hov hb
    have hend : (L ++ M ++ u ++ M').length ≤ b + v.length := by
      by_contra hcon
      exact hnoX' b v hov hb (by omega)
    exact ⟨hend, hright R' b v hov hb hend⟩
  have hstart : ∀ {kind : Bool} {seq σ : List ℕ},
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      ∀ j, j < seq.length → pt seq j ≤ x := by
    intro kind seq σ hc h0 j
    have hiso := Blk.noIso_holds hC HX hSτ hc
    have hpt0 : pt seq 0 = (L ++ M).length := pt_of_get h0
    induction j with
    | zero => intro _; rw [hpt0]; omega
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      by_contra hgt
      obtain ⟨v₀, ho₀⟩ := OccAt.of_label hC HX
        (hc.common.consecutive.subset (pt_mem (show j < seq.length by omega)))
      obtain ⟨v₁, ho₁⟩ := OccAt.of_label hC HX (hc.common.consecutive.subset (pt_mem hj))
      have e₀ := hleft R _ _ ho₀ hj'
      have hf := hfarX _ _ ho₁ (by omega)
      have hWl := ho₁.end_le
      apply hiso j (by omega) v₀ ho₀
      exact hiso2 R _ _ (by omega) hf (by omega)
  have hends : ∀ {kind : Bool} {seq σ : List ℕ},
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      ∀ i ∈ seq, ∃ v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) i v ∧ i ≤ x ∧
        i + v.length < E := by
    intro kind seq σ hc h0 i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov⟩ := OccAt.of_label hC HX (hc.common.consecutive.subset hi)
    have hs := hstart hc h0 j hj
    rw [hpj] at hs
    exact ⟨v, hov, hs, hleft R _ _ hov hs⟩
  have hcand : ∀ kind seq σ,
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R')).Cand C lam m kind seq σ := by
    intro kind seq σ hc h0
    have hE := hends hc h0
    have h2 := hc.common.two
    have hlast : seq.getLast? = some (pt seq (seq.length - 1)) := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    obtain ⟨-, -, hutP, -⟩ := hE _ (List.mem_of_getLast? hlast)
    have hRl : ((L ++ M ++ u ++ M') ++ R).length = (L ++ M ++ u ++ M').length + R.length :=
      List.length_append
    refine Inert.cand_transfer_inert hC hSτ HX HX' hc hlast (et := E)
      (fun i hi => by
        obtain ⟨v, hov, -, hlt⟩ := hE i hi
        exact ⟨v, hov, by omega⟩)
      (by omega)
      (hiso2 R _ _ le_rfl le_rfl (by omega)) ?_
    intro q' hq' hqX v hov
    have hql : q' ∈ (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R')).labels := succOf_mem _ hq'
    obtain ⟨vq, hovq⟩ := OccAt.of_label hC HX' hql
    have hut' := hleft R' _ _ hov hutP
    have hq'end : (L ++ M ++ u ++ M').length ≤ q' + vq.length := by
      by_contra hcon
      exact hqX (inX_of_occAt hC HX' hovq (by omega))
    have hq'P : x < q' := by
      by_contra hcon
      have := hleft R' _ _ hovq (by omega)
      omega
    have hfq := (hfarX' _ _ hovq hq'P).2
    have hqW := hovq.end_le
    by_cases hlow : pt seq (seq.length - 1) + v.length ≤ x
    · left
      exact hiso0 R' _ _ hlow hfq (by omega)
    · by_cases hqX' : (L ++ M ++ u ++ M').length ≤ q'
      · left
        exact hiso2 R' _ _ (by omega) hqX' (by omega)
      · left
        exact hiso1 R' _ _ hut' hfq (by omega)
  refine Dying.thinP_coreD K₀ hSτ hlam (x := x) (E := E) H H' hl hl' ?_ ?_ ?_
    (by simp only [List.length_append] at hpu ⊢; omega) (by omega) (by omega) ?_ ?_ ?_
  · intro kind seq σ hc h0
    rw [eA R] at hc
    rw [eA R']
    exact hcand kind seq σ hc h0
  · intro kind seq σ hc h0 i hi
    rw [eA R] at hc ⊢
    obtain ⟨v, hov, -, hlt⟩ := hends hc h0 i hi
    obtain ⟨P', S', hl'', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl''.prefix_eq]
    exact hl''
  · intro b v hov hb
    rw [eA R'] at hov ⊢
    have hfb := hfarX' b v hov hb
    have hvW := hov.end_le
    exact hiso0 R' _ _ (by simp only [List.length_append] at hpu ⊢; omega) hfb.2 (by omega)
  · intro Q b v hov hb
    exact hleft Q b v hov hb
  · intro e₀ he₀
    exact hafter e₀ he₀
  · intro b v hov hb hend
    rw [eA R] at hov
    exact hnoX b v hov hb hend

end Generic

section Ctx

open RankR

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem decTransferIso1 (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n)
    {L M u M' R R' : Wd m} {x E R3 : ℕ}
    (H : (ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hpu : (L ++ M ++ u).length ≤ x) (hxE : x < E) (hER : E ≤ R3)
    (hRX : R3 < (L ++ M ++ u ++ M').length)
    (hfar : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b)
    (hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ M' ++ Q) b v → b ≤ x →
      b + v.length < E)
    (hright : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (L ++ M ++ u ++ M' ++ Q) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b + v.length → R3 < b)
    (hiso2 : ∀ (Q : Wd m) i k, i ≤ E → (L ++ M ++ u ++ M').length ≤ k →
      k ≤ (L ++ M ++ u ++ M' ++ Q).length → (ctxR T).StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hiso0 : ∀ (Q : Wd m) i k, i ≤ x → R3 < k → k ≤ (L ++ M ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hiso1 : ∀ (Q : Wd m) i k, i < E → R3 < k → k ≤ (L ++ M ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
    (hafter : ∀ e₀, e₀ < E → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧ (ctxR T).Sep N ∧ ∀ Q : Wd m,
      (L ++ M ++ u ++ M' ++ Q).drop e₀ = (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q)) :
    ((L ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq
        (tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq
        (tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  let := fbOrd m
  obtain ⟨h1, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransferIso1_word (ctxR_std T (by omega) (by omega))
    (by rw [ctxR_S, ctxR_τ]) (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1) H H' hl hl' hpu hxE hER hRX
    hfar hleft hright hiso2 hiso0 hiso1 hafter

end Ctx

end BurnsideOdd.Lay15
