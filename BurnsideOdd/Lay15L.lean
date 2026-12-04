import BurnsideOdd.Lay15J
import BurnsideOdd.TwoPowB
import BurnsideOdd.SideSB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx L510 S71 S71b S71c Blk Loc4 Inert TwoPow TwoPowY Ind GapMid RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in
theorem pos_hat (hC : (RankR.ctxR T).Axioms) (hn : 32*τ+14 ≤ n)
    {X R R' : Wd m} {x E : ℕ}
    (HX : (RankR.ctxR T).WordHyp (5*τ+3) (X ++ R))
    (HA : (RankR.ctxR T).WordHyp (5*τ+3) (X ++ R'))
    (hEX : E < X.length)
    (hleft : ∀ (Q : Wd m) b v, OccAt (RankR.ctxR T) (5*τ+3) (X ++ Q) b v → b ≤ x →
      b + v.length < E)
    (hfarT : ∀ q v, OccAt (RankR.ctxR T) (5*τ+3) (X ++ R') q v → x < q → X.length ≤ q)
    (hseps : ∀ p q, p ≤ E → X.length ≤ q → q ≤ (X ++ R').length → ∃ j, p ≤ j ∧ j ≤ q ∧
      (RankR.ctxR T).Sep (win (X ++ R') p (j - p)) ∧ (RankR.ctxR T).Sep (win (X ++ R') j (q - j)))
    {a₀ f₁ : ℕ} :
    ResTH (RankR.ctxR T) (5*τ+3) (RankR.thr n τ) RankR.mSeq (X ++ R) (X ++ R') a₀ x x f₁ := by
  intro kind seq σ hc _ i u hlst hiσ hu hi _ hni q hq hlo _ _ _ _ _ _
  let C := RankR.ctxR T
  let A := X ++ R'
  have hiend := hleft R i u hu hi
  have hu' := occAt_back (R := R') hu (by omega)
  obtain ⟨v,hv⟩ := OccAt.of_label hC HA (succOf_mem _ hq)
  have qlo := hfarT q v hv hlo
  have qend := hv.end_le
  let p := i + u.length
  obtain ⟨j, pj, jq, hG, hH⟩ := hseps p q (by dsimp [p]; omega) qlo (by omega)
  let G := win A p (j-p)
  let H := win A j (q-j)
  have gh : win A p (q-p) = G ++ H := by
    rw [show q-p = (j-p)+(q-j) by omega, S71c.win_add]
    simp [G,H,show p+(j-p)=j by omega]
  obtain ⟨P,x',bk,y,S,b,eu,hoi,hb,hfu,hub⟩ := hu'.state hC HA
  obtain ⟨Qq,xq,kq,yq,Sq,bq,_,hoq,_,_,_⟩ := hv.state hC HA
  have eg := h71_gap_split hC HA hoi hoq (by rw [← eu]; omega)
  rw [← eu] at eg
  change S = win A p (q-p) ++ _ at eg
  rw [gh] at eg
  have large : (7*τ+4)*b.length < u.length := by
    by_contra! le
    apply hni
    apply Dying.inertAt_of_inertOcc
    apply Inert.inertOcc_ctxR T hn
    intro c hc' hf'
    rwa [hC.root_length_eq hb hc' hfu hf' hub]
  have hsort := (TState.ofWord_sorted hC HX).sublist hc.common.consecutive.sublist
  have qi := ofWord_succOf_lt _ (TState.ofWord_sorted hC HA) hq
  have qσ : q ∉ σ := fun h => (Nat.not_le_of_lt qi) (le_of_getLast hsort hlst (hc.common.sub q h))
  apply FarPre.hatSep_of_two_seps ⟨hC,HA.S_pos,HA.S_le,HA.τ_le⟩ (TState.ofWord_invG hC HA)
    (TState.ofWord_nodup hC HA) (TState.ofWord_bounded hC HA) hq hoi hoq hG hH eg
  · rw [← eu, RankR.ctxR_S, RankR.ctxR_τ, show 5*τ+2*τ+3 = 7*τ+3 by omega]
    exact (Nat.mul_le_mul_right _ (by omega : 7*τ+3 ≤ 7*τ+4)).trans large.le
  · exact hc.common.nodup.erase _
  · exact not_mem_erase_self hc.common.nodup _
  · exact fun h => qσ (List.mem_of_mem_erase h)

set_option maxHeartbeats 3200000 in
theorem decTransferTwo_word (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {L M u M' R R' : Wd m} {x E K7 : ℕ}
    (H : (RankR.ctxR T).WordHyp (5*τ+3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (RankR.ctxR T).WordHyp (5*τ+3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (RankR.ctxR T).LongOcc (5*τ+3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (RankR.ctxR T).LongOcc (5*τ+3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hpu : (L ++ M ++ u).length ≤ x) (hxE : x < E) (hEX : E < (L ++ M ++ u ++ M').length)
    (hXK : (L ++ M ++ u ++ M').length ≤ K7)
    (hfarS : ∀ b v, OccAt (RankR.ctxR T) (5*τ+3) ((L ++ M ++ u ++ M') ++ R) b v → x < b → K7 ≤ b)
    (hfarT : ∀ b v, OccAt (RankR.ctxR T) (5*τ+3) ((L ++ M ++ u ++ M') ++ R') b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b)
    (hleft : ∀ (Q : Wd m) b v, OccAt (RankR.ctxR T) (5*τ+3) ((L ++ M ++ u ++ M') ++ Q) b v →
      b ≤ x → b + v.length < E)
    (hisoS : ∀ i k, i ≤ E → K7 ≤ k → k ≤ ((L ++ M ++ u ++ M') ++ R).length →
      (RankR.ctxR T).StrongIsoIn (win ((L ++ M ++ u ++ M') ++ R) i (k - i)))
    (hiso0 : ∀ (Q : Wd m) i k, i ≤ x → (L ++ M ++ u ++ M').length ≤ k →
      k ≤ ((L ++ M ++ u ++ M') ++ Q).length →
      (RankR.ctxR T).StrongIsoIn (win ((L ++ M ++ u ++ M') ++ Q) i (k - i)))
    (hsb : ∀ (Q : Wd m), SideS.SepBlock (RankR.ctxR T)
      (win ((L ++ M ++ u ++ M') ++ Q) E ((L ++ M ++ u ++ M').length - E)))
    (hseps : ∀ (Q : Wd m) p q, p ≤ E → (L ++ M ++ u ++ M').length ≤ q →
      q ≤ ((L ++ M ++ u ++ M') ++ Q).length → ∃ j, p ≤ j ∧ j ≤ q ∧
      (RankR.ctxR T).Sep (win ((L ++ M ++ u ++ M') ++ Q) p (j - p)) ∧
      (RankR.ctxR T).Sep (win ((L ++ M ++ u ++ M') ++ Q) j (q - j)))
    (hafter : ∀ e₀, e₀ < E → ∃ N M₀ d Z₀ : Wd m, d ∈ (RankR.ctxR T).Root ∧
      (RankR.ctxR T).Sep N ∧ ∀ Q : Wd m,
      (L ++ M ++ u ++ M' ++ Q).drop e₀ = (N ++ M₀) ++ (List.replicate (RankR.ctxR T).τ d).flatten ++
        (Z₀ ++ Q)) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5*τ+3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (RankR.ctxR T).canCfgW (5*τ+3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  let := RankR.fbOrd m
  let C := RankR.ctxR T
  let θ := 5*τ+3
  have K₀ := RankR.ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K₀.ax
  have hSτ : C.S ≤ C.τ := by simp [C, RankR.ctxR_S, RankR.ctxR_τ]
  obtain ⟨hlam,_,_⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32*τ+14 ≤ n)
  have eA : ∀ Q : Wd m, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q := by
    intro Q; simp only [List.append_assoc]
  have HX : C.WordHyp θ ((L ++ M ++ u ++ M') ++ R) := by rw [← eA]; exact H
  have HX' : C.WordHyp θ ((L ++ M ++ u ++ M') ++ R') := by rw [← eA]; exact H'
  have hl0 : C.LongOcc θ ((L ++ M ++ u ++ M') ++ R) (L ++ M) u (M' ++ R) := by rw [← eA]; exact hl
  have hl0' : C.LongOcc θ ((L ++ M ++ u ++ M') ++ R') (L ++ M) u (M' ++ R') := by
    rw [← eA]; exact hl'
  have lpu : (L ++ M ++ u).length = (L ++ M).length + u.length := List.length_append ..
  have hXl : (L ++ M ++ u).length ≤ (L ++ M ++ u ++ M').length := by
    simp only [List.length_append]; omega
  have hstart : ∀ {kind : Bool} {seq σ : List ℕ},
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C (RankR.thr n τ) RankR.mSeq kind seq σ →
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
      have hf := hfarS _ _ ho₁ (by omega)
      have hWl := ho₁.end_le
      apply hiso j (by omega) v₀ ho₀
      exact hisoS _ _ (by omega) hf (by omega)
  have hends : ∀ {kind : Bool} {seq σ : List ℕ},
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C (RankR.thr n τ) RankR.mSeq kind seq σ →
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
  have hres := TwoPowY.resT_of_resTH hC HX HX' (pos_hat T hC (by omega) HX HX' hEX
    (fun Q b v hov hb => hleft Q b v hov hb) hfarT (hseps R') (a₀ := (L ++ M).length)
    (f₁ := ((L ++ M ++ u ++ M') ++ R').length + 1))
  have hcand : ∀ kind seq σ,
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C (RankR.thr n τ) RankR.mSeq kind seq σ →
      seq[0]? = some (L ++ M).length →
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R')).Cand C (RankR.thr n τ) RankR.mSeq
        kind seq σ := by
    intro kind seq σ hc h0
    have hE := hends hc h0
    have h2 := hc.common.two
    have hlast : seq.getLast? = some (pt seq (seq.length - 1)) := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    obtain ⟨vt, hot, hutP, -⟩ := hE _ (List.mem_of_getLast? hlast)
    have hsort' := TState.ofWord_sorted hC HX'
    have hsort := TState.ofWord_sorted hC HX
    have hseqs : seq.Pairwise (· < ·) := hsort.sublist hc.common.consecutive.sublist
    refine SideS.cand_transfer_twoS hC hSτ HX HX' hc hlast (et := E)
      (fun i hi => by
        obtain ⟨v, hov, -, hlt⟩ := hE i hi
        exact ⟨v, hov, by omega⟩)
      (by omega) (hsb R) ?_
    intro q' hq' hqX v hov
    have hql : q' ∈ (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R')).labels := succOf_mem _ hq'
    obtain ⟨vq, hovq⟩ := OccAt.of_label hC HX' hql
    have hut' := hleft R' _ _ hov hutP
    have hvv : v = vt := (Inert.occAt_back hov (by omega)).unique hot
    subst hvv
    have hq'end : (L ++ M ++ u ++ M').length ≤ q' + vq.length := by
      by_contra hcon
      exact hqX (Blk.inX_of_occAt hC HX' hovq (by omega))
    have hq'P : x < q' := by
      by_contra hcon
      have := hleft R' _ _ hovq (by omega)
      omega
    have hq'X := hfarT _ _ hovq hq'P
    have hqW := hovq.end_le
    by_cases hlow : pt seq (seq.length - 1) + v.length ≤ x
    · left
      exact SideS.strongIsoS_of_strongIso hSτ (hiso0 R' _ _ hlow hq'X (by omega))
    have hsep : C.Sep (win ((L ++ M ++ u ++ M') ++ R') (pt seq (seq.length - 1) + v.length)
        (q' - (pt seq (seq.length - 1) + v.length))) := by
      obtain ⟨j, pj, jq, hG, -⟩ := hseps R' (pt seq (seq.length - 1) + v.length) q' (by omega) hq'X
        (by omega)
      apply sep_mono hG
      have e : q' - (pt seq (seq.length - 1) + v.length) =
          (j - (pt seq (seq.length - 1) + v.length)) + (q' - j) := by omega
      rw [e, S71c.win_add]
      exact (List.prefix_append _ _).isInfix
    by_cases hI : Dying.InertAt C (RankR.thr n τ) RankR.mSeq (seq.length - 1) v
    · exact Or.inr (Or.inl ⟨hsep, fun _ => hI⟩)
    by_cases hσ : pt seq (seq.length - 1) ∈ σ
    · right; right
      intro z B hz hcmp
      have hlt : pt seq (seq.length - 1) < q' := ofWord_succOf_lt _ hsort' hq'
      have hqσ : q' ∉ σ := fun hm => by
        have := le_of_getLast hseqs hlast (hc.common.sub q' hm)
        omega
      by_cases hnear : TwoPow.NearT kind (2 * z.length)
          (RankR.thr n τ (RankR.mSeq (seq.length - 1)) * B) (8 * (C.S * B))
      · exact hres kind seq σ hc h0 _ v hlast hσ hot hutP (by omega) hI q' hq' hq'P
          (by omega) z B hz hcmp hnear
      · exact TwoPow.c5At_of_far hC HX' hq' hov hsep hc.common.nodup hσ hqσ hz hcmp hnear
    · exact Or.inr (Or.inl ⟨hsep, fun h => absurd h hσ⟩)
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
    have hfb := hfarT b v hov hb
    have hvW := hov.end_le
    exact hiso0 R' _ _ (by omega) hfb (by omega)
  · intro Q b v hov hb
    exact hleft Q b v hov hb
  · intro e₀ he₀
    exact hafter e₀ he₀
  · intro b v hov hb hend
    rw [eA R] at hov
    have := hfarS b v hov hb
    omega

end BurnsideOdd.Lay15
