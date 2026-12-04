import BurnsideOdd.Lay15P

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx L510 S71 S71b S71c Blk

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ}

set_option maxHeartbeats 3200000 in
theorem decTransferIso_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' : List α} {x E : ℕ}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hpu : (L ++ M ++ u).length ≤ x) (hxE : x < E) (hEX : E ≤ (L ++ M ++ u ++ M').length)
    (hfar : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b)
    (hfarT : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R')) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b)
    (hleft : ∀ (Q : List α) b v, OccAt C θ (L ++ M ++ u ++ M' ++ Q) b v → b ≤ x →
      b + v.length < E)
    (hiso : ∀ (Q : List α) i k, i ≤ E → (L ++ M ++ u ++ M').length ≤ k →
      k ≤ (L ++ M ++ u ++ M' ++ Q).length → C.StrongIsoIn (win (L ++ M ++ u ++ M' ++ Q) i (k - i)))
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
  have hfarX : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b := by
    rw [eA] at hfar; exact hfar
  have hfarX' : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R') b v → x < b →
      (L ++ M ++ u ++ M').length ≤ b := by
    rw [eA] at hfarT; exact hfarT
  have hnoX : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → x < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := by
    intro b v hov hb hend
    have := hfarX b v hov hb
    omega
  have hstart : ∀ {kind : Bool} {seq σ : List ℕ},
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      ∀ j, j < seq.length → pt seq j ≤ x := by
    intro kind seq σ hc h0 j
    have hiso' := Blk.noIso_holds hC HX hSτ hc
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
      apply hiso' j (by omega) v₀ ho₀
      exact hiso R _ _ (by omega) hf (by omega)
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
    refine Inert.cand_transfer_inert hC hSτ HX HX' hc hlast (et := E)
      (fun i hi => by
        obtain ⟨v, hov, -, hlt⟩ := hE i hi
        exact ⟨v, hov, by omega⟩)
      hEX
      (hiso R _ _ le_rfl le_rfl (by simp only [List.length_append]; omega)) ?_
    intro q' hq' hqX v hov
    have hql : q' ∈ (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R')).labels := succOf_mem _ hq'
    obtain ⟨vq, hovq⟩ := OccAt.of_label hC HX' hql
    have hut' := hleft R' _ _ hov hutP
    have hq'P : x < q' := by
      by_contra hcon
      have hq'end : (L ++ M ++ u ++ M').length ≤ q' + vq.length := by
        by_contra hcon'
        exact hqX (inX_of_occAt hC HX' hovq (by omega))
      have := hleft R' _ _ hovq (by omega)
      omega
    have hqX' := hfarX' _ _ hovq hq'P
    have hqW := hovq.end_le
    left
    exact hiso R' _ _ (by omega) hqX' (by omega)
  refine Dying.thinP_coreD K₀ hSτ hlam (x := x) (E := E) H H' hl hl' ?_ ?_ ?_
    (by simp only [List.length_append] at hpu ⊢; omega) (by omega) hEX ?_ ?_ ?_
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
    exact hiso R' _ _ (by omega) hfb (by omega)
  · intro Q b v hov hb
    exact hleft Q b v hov hb
  · intro e₀ he₀
    exact hafter e₀ he₀
  · intro b v hov hb hend
    rw [eA R] at hov
    exact hnoX b v hov hb hend

end Generic

section Ctx

open RankR GapMid

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 3200000 in
theorem left_iso_false (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {A Z L P u S : Wd m} {x E N : ℕ}
    (can : A ∈ (rankData T (tieCR T) dec).Can) (lz : L <+: Z) (la : L <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (turn : Turned T (tieCR T) Z P u S)
    (hpu : P.length + u.length ≤ x) (hxE : x < E) (hEN : E ≤ N) (hNL : N ≤ L.length)
    (hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5*τ+3) (Z.take N ++ Q) b v → b ≤ x →
      b + v.length < E)
    (hfarZ : ∀ b v, OccAt (ctxR T) (5*τ+3) Z b v → x < b → N ≤ b)
    (hfarA : ∀ b v, OccAt (ctxR T) (5*τ+3) A b v → x < b → N ≤ b)
    (hiso : ∀ (Q : Wd m) i k, i ≤ E → N ≤ k → k ≤ (Z.take N ++ Q).length →
      (ctxR T).StrongIsoIn (win (Z.take N ++ Q) i (k - i)))
    (hafter : ∀ e₀, e₀ < E → ∃ N₀ M₀ d₀ Z₀ : Wd m, d₀ ∈ (ctxR T).Root ∧ (ctxR T).Sep N₀ ∧
      ∀ Q : Wd m, (Z.take N ++ Q).drop e₀ =
        (N₀ ++ M₀) ++ (List.replicate (ctxR T).τ d₀).flatten ++ (Z₀ ++ Q)) : False := by
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  have hs : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  obtain ⟨hlam,_,_⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32*τ+14 ≤ n)
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HA, fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  have hLZ := lz.length_le
  have za : Z.take N = A.take N := by
    obtain ⟨Rz, eqz⟩ := lz
    obtain ⟨Ra, eqa⟩ := la
    rw [← eqz, ← eqa, List.take_append_of_le_length hNL, List.take_append_of_le_length hNL]
  have ez : Z.take N ++ Z.drop N = Z := List.take_append_drop _ _
  have ea : Z.take N ++ A.drop N = A := by rw [za, List.take_append_drop]
  have lN : (Z.take N).length = N := by rw [List.length_take]; omega
  have pref : P ++ u <+: Z.take N := List.prefix_of_prefix_length_le ⟨S, turn.1.1.symm⟩
    (List.take_prefix _ _) (by rw [lN, List.length_append]; omega)
  obtain ⟨F, eqF⟩ := pref
  have eX : [] ++ P ++ u ++ F = Z.take N := by rw [List.nil_append, eqF]
  have eW : ∀ Q : Wd m, [] ++ P ++ u ++ (F ++ Q) = Z.take N ++ Q := by
    intro Q; rw [← eX]; simp only [List.append_assoc]
  have es : F ++ Z.drop N = S := List.append_cancel_left (as := P ++ u)
    (by rw [← List.append_assoc, eqF, ez]; exact turn.1.1)
  have H1 : (ctxR T).WordHyp (5*τ+3) ([] ++ P ++ u ++ (F ++ Z.drop N)) := by rw [eW, ez]; exact HZ
  have H2 : (ctxR T).WordHyp (5*τ+3) ([] ++ P ++ u ++ (F ++ A.drop N)) := by rw [eW, ea]; exact HA
  have hl1 : (ctxR T).LongOcc (5*τ+3) ([] ++ P ++ u ++ (F ++ Z.drop N)) ([] ++ P) u
      (F ++ Z.drop N) := by
    rw [eW, ez, List.nil_append, es]; exact turn.1
  have hl2 : (ctxR T).LongOcc (5*τ+3) ([] ++ P ++ u ++ (F ++ A.drop N)) ([] ++ P) u
      (F ++ A.drop N) := by
    have hu0 : (ctxR T).LongOcc (5*τ+3) ((P ++ u ++ F) ++ Z.drop N) P u (F ++ Z.drop N) := by
      rw [eqF, ez, es]; exact turn.1
    obtain ⟨S', ho⟩ := L519.longOcc_common_prefix (R' := A.drop N) hu0
      (by rw [List.length_append, List.length_append]; have := congrArg List.length eqF
          simp only [List.length_append] at this; omega)
    have eq : S' = F ++ A.drop N := List.append_cancel_left (as := P ++ u)
      (by simpa only [List.append_assoc] using ho.1.symm)
    rw [eq] at ho
    simpa only [List.nil_append, List.append_assoc] using ho
  have lX : ([] ++ P ++ u ++ F).length = N := by rw [eX, lN]
  have key := decTransferIso_word K hs hlam (L := []) (M := P) (u := u) (M' := F)
    (R := Z.drop N) (R' := A.drop N) (x := x) (E := E) H1 H2 hl1 hl2
    (by simp only [List.nil_append, List.length_append]; omega) hxE (by rw [lX]; exact hEN)
    (by intro b v hov hb; rw [eW, ez] at hov; rw [lX]; exact hfarZ b v hov hb)
    (by intro b v hov hb; rw [eW, ea] at hov; rw [lX]; exact hfarA b v hov hb)
    (by intro Q b v hov hb; rw [eX] at hov; exact hleft Q b v hov hb)
    (by intro Q i k hi hk hkl; rw [eX] at hkl ⊢; rw [lX] at hk; exact hiso Q i k hi hk hkl)
    (by
      intro e₀ he₀
      obtain ⟨N₀, M₀, d₀, Z₀, hd₀, hN₀, ends⟩ := hafter e₀ he₀
      exact ⟨N₀, M₀, d₀, Z₀, hd₀, hN₀, fun Q => by rw [eX]; exact ends Q⟩)
  rw [eW, eW, ez, ea, List.nil_append] at key
  have h1 := key.mp turn.2
  change P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T A) A at h1
  rw [fix] at h1
  exact List.not_mem_nil h1

end Ctx

end BurnsideOdd.Lay15
