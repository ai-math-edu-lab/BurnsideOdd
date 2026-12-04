import BurnsideOdd.CoreWideC

namespace BurnsideOdd.PastWide

open RankCtx L510 S71 S71b S71c Blk

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {Y w₀ X₁ a : List α}

theorem decTransfer4_entry_word [LinearOrder α] (K₀ : TC.Std C) (hSτ : C.S ≤ C.τ)
    (D : Loc4.PatD C Y w₀ X₁ a)
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    {L M u M' R R' Pre : List α}
    (H : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R))) (H' : C.WordHyp θ (L ++ M ++ u ++ (M' ++ R')))
    (hl : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : C.LongOcc θ (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 4 = L ++ M ++ u ++ M')
    (hpu : (L ++ M ++ u).length ≤ Pre.length)
    (hfar : ∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → Pre.length < b →
      (L ++ M ++ u ++ M').length < b)
    (hent : (∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R)) b v → (L ++ M).length < b →
        b ≤ Pre.length → Pre.length < b + v.length → Inert.InertOcc C lam m v) ∨
      (∀ b v, OccAt C θ (L ++ M ++ u ++ (M' ++ R')) b v → Pre.length < b →
        b < (L ++ M ++ u ++ M').length → (L ++ M ++ u ++ M').length ≤ b + v.length → False)) :
    ((L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R)))
        (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ C.canCfgW θ lam m (C.tieC θ lam m (L ++ M ++ u ++ (M' ++ R')))
        (L ++ M ++ u ++ (M' ++ R'))) := by
  have hC := K₀.ax
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have eA : ∀ Q : List α, L ++ M ++ u ++ (M' ++ Q) = (L ++ M ++ u ++ M') ++ Q := fun Q => by
    simp [List.append_assoc]
  have hQl : (L ++ M ++ u ++ M').length = Pre.length + (4 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have hpu' : (L ++ M).length + u.length ≤ Pre.length := by
    simp only [List.length_append] at hpu ⊢; omega
  have HX : C.WordHyp θ ((L ++ M ++ u ++ M') ++ R) := by rw [← eA]; exact H
  have HX' : C.WordHyp θ ((L ++ M ++ u ++ M') ++ R') := by rw [← eA]; exact H'
  have hW : (L ++ M ++ u ++ M') ++ R = Pre ++ GapMid.Pat Y w₀ 4 ++ R := by rw [hreg]
  have hW' : (L ++ M ++ u ++ M') ++ R' = Pre ++ GapMid.Pat Y w₀ 4 ++ R' := by rw [hreg]
  have hu₀' : OccAt C θ ((L ++ M ++ u ++ M') ++ R') (L ++ M).length u := by
    rw [← eA]; exact ⟨L ++ M, M' ++ R', hl', rfl⟩
  have hfarX : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → Pre.length < b →
      (L ++ M ++ u ++ M').length < b := by
    rw [eA] at hfar; exact hfar
  have hnoX : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := by
    intro b v hov hb hend
    have := hfarX b v hov hb
    omega
  have hnoX' : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R') b v → Pre.length < b →
      b + v.length < (L ++ M ++ u ++ M').length → False := Loc4.noInside_transfer hnoX
  have hfarX' : ∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R') b v → Pre.length < b →
      (L ++ M ++ u ++ M').length ≤ b + v.length ∧
      Pre.length + (4 * Y.length + w₀.length) < b + Y.length + C.τ * a.length := by
    intro b v hov hb
    have hend : (L ++ M ++ u ++ M').length ≤ b + v.length := by
      by_contra hcon
      exact hnoX' b v hov hb (by omega)
    exact ⟨hend, Inert.occ_rightK hC D hW' hov (by omega) (by omega)⟩
  have hentX : (∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) b v → (L ++ M).length < b →
        b ≤ Pre.length → Pre.length < b + v.length → Inert.InertOcc C lam m v) ∨
      (∀ b v, OccAt C θ ((L ++ M ++ u ++ M') ++ R') b v → Pre.length < b →
        b < (L ++ M ++ u ++ M').length → (L ++ M ++ u ++ M').length ≤ b + v.length → False) := by
    rcases hent with h | h
    · left; rw [eA] at h; exact h
    · right; rw [eA] at h; exact h
  have hstart : ∀ {kind : Bool} {seq σ : List ℕ},
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      ∀ j, j < seq.length → pt seq j ≤ Pre.length := by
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
      have e₀ := Loc4.occ_leftK hC D (by omega : 1 ≤ 4) hW ho₀ hj'
      have hf := hfarX _ _ ho₁ (by omega)
      have hWl := ho₁.end_le
      apply hiso j (by omega) v₀ ho₀
      exact Inert.strongIso_win D (K := 4) (i := 2) (by omega) hW (by omega) (by omega) (by omega)
  have hends : ∀ {kind : Bool} {seq σ : List ℕ},
      (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some (L ++ M).length →
      ∀ i ∈ seq, ∃ v, OccAt C θ ((L ++ M ++ u ++ M') ++ R) i v ∧ i ≤ Pre.length ∧
        i + v.length < Pre.length + Y.length + C.τ * a.length := by
    intro kind seq σ hc h0 i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov⟩ := OccAt.of_label hC HX (hc.common.consecutive.subset hi)
    have hs := hstart hc h0 j hj
    rw [hpj] at hs
    exact ⟨v, hov, hs, Loc4.occ_leftK hC D (by omega) hW hov hs⟩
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
    refine Inert.cand_transfer_inert hC hSτ HX HX' hc hlast
      (et := Pre.length + Y.length + C.τ * a.length)
      (fun i hi => by
        obtain ⟨v, hov, -, hlt⟩ := hE i hi
        exact ⟨v, hov, by omega⟩)
      (by omega)
      (Inert.strongIso_win D (K := 4) (i := 2) (by omega) hW (by omega) (by omega) (by omega)) ?_
    intro q' hq' hqX v hov
    have hql : q' ∈ (TState.ofWord C θ ((L ++ M ++ u ++ M') ++ R')).labels := succOf_mem _ hq'
    obtain ⟨vq, hovq⟩ := OccAt.of_label hC HX' hql
    have hut' := Loc4.occ_leftK hC D (by omega : 1 ≤ 4) hW' hov hutP
    have hq'end : (L ++ M ++ u ++ M').length ≤ q' + vq.length := by
      by_contra hcon
      exact hqX (inX_of_occAt hC HX' hovq (by omega))
    have hq'P : Pre.length < q' := by
      by_contra hcon
      have := Loc4.occ_leftK hC D (by omega : 1 ≤ 4) hW' hovq (by omega)
      omega
    have hfq := (hfarX' _ _ hovq hq'P).2
    have hqW := hovq.end_le
    by_cases hlow : pt seq (seq.length - 1) + v.length ≤ Pre.length
    · left
      exact Inert.strongIso_win D (K := 4) (i := 0) (by omega) hW' (by omega) (by omega) (by omega)
    · by_cases hqX' : (L ++ M ++ u ++ M').length ≤ q'
      · left
        exact Inert.strongIso_win D (K := 4) (i := 2) (by omega) hW' (by omega) (by omega)
          (by omega)
      · right
        refine ⟨Inert.sep_win hSτ D (K := 4) (i := 2) (by omega) hW' (by omega) (by omega)
          (by omega), fun _ c hc' hfc => ?_⟩
        have hlt : (L ++ M).length < pt seq (seq.length - 1) := by
          rcases Nat.lt_or_ge (L ++ M).length (pt seq (seq.length - 1)) with h | h
          · exact h
          · exfalso
            have hsort := TState.ofWord_sorted hC HX
            have hseqs : seq.Pairwise (· < ·) := hsort.sublist hc.common.consecutive.sublist
            have ha₀ut : (L ++ M).length ≤ pt seq (seq.length - 1) :=
              le_of_getLast hseqs hlast (List.mem_of_getElem? h0)
            have e : pt seq (seq.length - 1) = (L ++ M).length := by omega
            have hpu2 := hpu'
            rw [e] at hov hlow
            rw [hu₀'.unique hov] at hpu2
            omega
        rcases hentX with hin | hnoB
        · exact hin _ _ (Inert.occAt_back hov (by omega)) hlt hutP (by omega) c hc' hfc _
        · exact (hnoB q' vq hovq hq'P (by omega) hq'end).elim
  refine Dying.thinP_coreD K₀ hSτ hlam (x := Pre.length)
    (E := Pre.length + Y.length + C.τ * a.length) H H' hl hl' ?_ ?_ ?_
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
    exact Inert.strongIso_win D (K := 4) (i := 0) (by omega) hW' (by omega) (by omega) (by omega)
  · intro Q b v hov hb
    exact Loc4.occ_leftK hC D (K := 4) (by omega) (by rw [← hreg]) hov hb
  · intro e₀ he₀
    exact Loc4H.block_after4 hSτ D hreg.symm (by omega)
  · intro b v hov hb hend
    rw [eA R] at hov
    exact hnoX b v hov hb hend

end Generic

section Ctx

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem decTransfer4_entry (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {Y w₀ X₁ a : Wd m}
    (D : Loc4.PatD (RankR.ctxR T) Y w₀ X₁ a) {L M u M' R R' Pre : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)))
    (H' : (RankR.ctxR T).WordHyp (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')))
    (hl : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) (L ++ M) u (M' ++ R))
    (hl' : (RankR.ctxR T).LongOcc (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) (L ++ M) u (M' ++ R'))
    (hreg : Pre ++ GapMid.Pat Y w₀ 4 = L ++ M ++ u ++ M')
    (hpu : (L ++ M ++ u).length ≤ Pre.length)
    (hfar : ∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v →
      Pre.length < b → (L ++ M ++ u ++ M').length < b)
    (hent : (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R)) b v →
        (L ++ M).length < b → b ≤ Pre.length → Pre.length < b + v.length →
        ∀ c ∈ (RankR.ctxR T).Root, FracPower c v → v.length ≤ (7 * τ + 4) * c.length) ∨
      (∀ b v, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ M ++ u ++ (M' ++ R')) b v →
        Pre.length < b → b < (L ++ M ++ u ++ M').length →
        (L ++ M ++ u ++ M').length ≤ b + v.length → False)) :
    ((L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R))) (L ++ M ++ u ++ (M' ++ R)) ↔
      (L ++ M).length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
        (RankR.tieCR T (L ++ M ++ u ++ (M' ++ R'))) (L ++ M ++ u ++ (M' ++ R'))) := by
  let := RankR.fbOrd m
  obtain ⟨h1, -, -⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  exact decTransfer4_entry_word (RankR.ctxR_std T (by omega) (by omega))
    (by rw [RankR.ctxR_S, RankR.ctxR_τ]) D
    (by rw [RankR.ctxR_n, RankR.ctxR_S, RankR.ctxR_τ]; exact h1) H H' hl hl' hreg hpu hfar
    (hent.imp (fun h b v ho h1 h2 h3 => Inert.inertOcc_ctxR T (by omega) (h b v ho h1 h2 h3)) id)

end Ctx

section Right

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in

theorem exclude_right_entry (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {B Z V a₀ a₁ G P u S : Wd m} {kr x : ℕ}
    (can : B ∈ (rankData T (tieCR T) dec).Can)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 6)
    (xe : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ P.length)
    {r : ℕ} (sufR : Z.drop r <:+ B) (hrx : r ≤ x + 2*(V.rotate kr).length)
    (res : ¬ ((∃ i v, OccAt (ctxR T) (5*τ+3) Z i v ∧
        i < x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ∧
        x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ i+v.length ∧
        i+v.length < P.length+u.length ∧
        ∃ c ∈ (ctxR T).Root, FracPower c v ∧ (7*τ+4)*c.length < v.length) ∧
      (∃ j f, OccAt (ctxR T) (5*τ+3) B j f ∧ j + (Z.length - r) ≤ B.length ∧
        B.length < j + f.length + (Z.length - (x + 2*(V.rotate kr).length))))) : False := by
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  have D : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T ax nr data
  have Di := Loc4.patD_inv T ax D
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  have ypos := D.ypos
  have wle := D.w_le
  have tle := D.t_le
  have l6 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 6
  have l4 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 4
  have hlen6 : x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length ≤ Z.length := by omega
  have full6 := eq_of_seg spell hlen6
  have suf : Z.drop (x + 2*(V.rotate kr).length) <:+ B := by
    have e : Z.drop (x + 2*(V.rotate kr).length) =
        (Z.drop r).drop (x + 2*(V.rotate kr).length - r) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e]; exact (List.drop_suffix _ _).trans sufR
  obtain ⟨B', hB'⟩ := sufR
  have hBl : B'.length + (Z.length - r) = B.length := by
    have := congrArg List.length hB'; simpa only [List.length_append, List.length_drop] using this
  have Zfar : ∀ i v, OccAt (ctxR T) (5*τ+3) Z i v →
      i + v.length < x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 6).length →
      i + v.length < x + 2*(V.rotate kr).length := by
    intro i v hv hend
    by_cases hix : x ≤ i
    · exact (RunCls.run_noOcc T ax nr data ht full6 hlen6 hv (Or.inl ⟨hix, by omega⟩)).elim
    · have h := Loc4.occ_leftK ax D (K := 6) (by norm_num) full6 hv
        (by rw [List.length_take]; omega)
      rw [List.length_take, Nat.min_eq_left (by omega)] at h
      omega
  have p4 := pat_at D.eq (K := 6) (i := 2) (j := 4) (by norm_num) full6
  rw [List.length_take, Nat.min_eq_left (by omega)] at p4
  clear spell full6
  generalize hYd : V.rotate kr = Y at D Di p4 Zfar xe suf res l4 l6 ypos wle hlen6 hrx
  generalize hwd : w0 a₀ a₁ τ = w at D Di p4 Zfar xe res l4 l6 wle tle hlen6
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = x + 2*Y.length := ⟨_, rfl⟩
  rw [← hx₀] at p4 suf res Zfar hrx
  have full := eq_of_seg p4 (by omega)
  obtain ⟨X₀, hX₀d⟩ : ∃ X₀, X₀ = Z.take x₀ := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = S71d.seg Z (x₀ + (Pat Y w 4).length) P.length := ⟨_, rfl⟩
  have hX₀ : X₀.length = x₀ := by rw [hX₀d, List.length_take]; omega
  have lF : F₀.length = P.length - (x₀ + (Pat Y w 4).length) := by
    rw [hF₀]; exact S71d.length_seg Z (by omega)
  have dropP : Z.drop P.length = u ++ S := by
    rw [turn.1.1, List.append_assoc, List.drop_left]
  have e1 : Z.drop (x₀ + (Pat Y w 4).length) = F₀ ++ Z.drop P.length := by
    rw [hF₀]
    conv_lhs => rw [← List.take_append_drop P.length Z]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rfl
  have split : Z = X₀ ++ Pat Y w 4 ++ F₀ ++ (u ++ S) := by
    calc Z = Z.take x₀ ++ Pat Y w 4 ++ Z.drop (x₀ + (Pat Y w 4).length) := full
    _ = _ := by rw [e1, dropP, ← hX₀d]; simp only [List.append_assoc]
  have hP : P = X₀ ++ Pat Y w 4 ++ F₀ := by
    apply List.append_cancel_right (bs := u ++ S)
    calc P ++ (u ++ S) = P ++ u ++ S := (List.append_assoc ..).symm
    _ = Z := turn.1.1.symm
    _ = _ := split
  have hQ : Z.drop x₀ = Pat Y w 4 ++ F₀ ++ (u ++ S) := by
    conv_lhs => rw [split]
    rw [List.append_assoc, List.append_assoc, List.drop_left' hX₀, ← List.append_assoc]
  obtain ⟨B₀, hB₀⟩ := suf
  obtain ⟨Pt', hPd⟩ : ∃ Pt', Pt' = Pat (winv (ctxR T).inv (G ++ w)) (winv (ctxR T).inv w) 4 :=
    ⟨_, rfl⟩
  have hPt' : winv (ctxR T).inv (Pat Y w 4) = Pt' := by
    have h1 := Loc4.winv_pat (ctxR T).inv ax.inv_inv w G 4
    rw [hPd, D.eq, ← h1, winv_winv ax.inv_inv]
  have lPt' : Pt'.length = (Pat Y w 4).length := by rw [← hPt', winv_length]
  have winvZ : winv (ctxR T).inv Z =
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ (winv (ctxR T).inv F₀ ++ Pt')) ++
        winv (ctxR T).inv X₀ := by
    conv_lhs => rw [split]
    simp only [winv_append, hPt', List.append_assoc]
  have winvB : winv (ctxR T).inv B =
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ (winv (ctxR T).inv F₀ ++ Pt')) ++
        winv (ctxR T).inv B₀ := by
    rw [← hB₀, hQ]
    simp only [winv_append, hPt', List.append_assoc]
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HB,fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have HZi := L510.wordHyp_winv ax (ctxR_can_winv T) HZ
  have HBi := L510.wordHyp_winv ax (ctxR_can_winv T) HB
  have eZ1 : winv (ctxR T).inv Z = [] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀) := by
    rw [winvZ]; simp only [List.nil_append, List.append_assoc]
  have eB1 : winv (ctxR T).inv B = [] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv B₀) := by
    rw [winvB]; simp only [List.nil_append, List.append_assoc]
  have H1 := HZi
  rw [eZ1] at H1
  have H2 := HBi
  rw [eB1] at H2
  have hl1 : (ctxR T).LongOcc (5*τ+3) ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀)) ([] ++ winv (ctxR T).inv S)
      (winv (ctxR T).inv u) ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀) := by
    have h := RankR.longOcc_winv ax turn.1
    have ep : winv (ctxR T).inv P = (winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀ := by
      rw [hP, winv_append, winv_append, hPt', List.append_assoc]
    rw [eZ1, ep] at h
    simpa only [List.nil_append] using h
  have hl2 : (ctxR T).LongOcc (5*τ+3) ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv B₀)) ([] ++ winv (ctxR T).inv S)
      (winv (ctxR T).inv u) ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv B₀) := by
    have hQ1 : (ctxR T).LongOcc (5*τ+3)
        ((winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ (winv (ctxR T).inv F₀ ++ Pt')) ++
          winv (ctxR T).inv X₀) (winv (ctxR T).inv S) (winv (ctxR T).inv u)
        ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀) := by
      simpa only [List.nil_append, List.append_assoc] using hl1
    obtain ⟨S', ho⟩ := L519.longOcc_common_prefix (R' := winv (ctxR T).inv B₀) hQ1
      (by simp only [List.length_append, winv_length]; omega)
    have eq : S' = (winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv B₀ :=
      List.append_cancel_left (as := winv (ctxR T).inv S ++ winv (ctxR T).inv u)
        (by simpa only [List.append_assoc] using ho.1.symm)
    rw [eq] at ho
    simpa only [List.nil_append, List.append_assoc] using ho
  have hreg : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F₀) ++
      GapMid.Pat (winv (ctxR T).inv (G ++ w)) (winv (ctxR T).inv w) 4 =
      [] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ (winv (ctxR T).inv F₀ ++ Pt') := by
    rw [← hPd]; simp only [List.nil_append, List.append_assoc]
  have hpu : ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u).length ≤
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F₀).length := by
    simp only [List.nil_append, List.length_append, winv_length]; omega
  have hfar : ∀ b v, OccAt (ctxR T) (5*τ+3) ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀)) b v →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F₀).length < b →
      ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        (winv (ctxR T).inv F₀ ++ Pt')).length < b := by
    intro b v hov hb
    rw [← eZ1] at hov
    have hve := hov.end_le
    have h0 := occAt_of_winv ax hov
    rw [winv_length] at hve
    simp only [List.length_append, winv_length] at hb
    have h1 := Zfar _ _ h0 (by rw [winv_length]; omega)
    rw [winv_length] at h1
    simp only [List.nil_append, List.length_append, winv_length]
    omega
  have hent : (∀ b v, OccAt (ctxR T) (5*τ+3) ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv X₀)) b v →
        ([] ++ winv (ctxR T).inv S).length < b →
        b ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F₀).length →
        (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F₀).length <
          b + v.length →
        ∀ c ∈ (ctxR T).Root, FracPower c v → v.length ≤ (7 * τ + 4) * c.length) ∨
      (∀ b v, OccAt (ctxR T) (5*τ+3) ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        ((winv (ctxR T).inv F₀ ++ Pt') ++ winv (ctxR T).inv B₀)) b v →
        (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F₀).length < b →
        b < ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
          (winv (ctxR T).inv F₀ ++ Pt')).length →
        ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
          (winv (ctxR T).inv F₀ ++ Pt')).length ≤ b + v.length → False) := by
    by_cases hB : ∃ j f, OccAt (ctxR T) (5*τ+3) B j f ∧ j + (Z.length - r) ≤ B.length ∧
        B.length < j + f.length + (Z.length - x₀)
    · left
      intro b v hov h1 h2 h3 c hc hfc
      by_contra hbig
      replace hbig := Nat.lt_of_not_le hbig
      rw [← eZ1] at hov
      have hve := hov.end_le
      have h0 := occAt_of_winv ax hov
      rw [winv_length] at hve
      simp only [List.nil_append, List.length_append, winv_length] at h1 h2 h3
      apply res
      refine ⟨⟨Z.length - b - v.length, winv (ctxR T).inv v, h0, ?_, ?_, ?_,
        winv (ctxR T).inv c, ax.root_inv c hc, fracPower_winv _ hfc, ?_⟩, hB⟩
      · omega
      · rw [winv_length]; omega
      · rw [winv_length]; omega
      · rw [winv_length, winv_length]; exact hbig
    · right
      intro b v hov h1 h2 h3
      apply hB
      rw [← eB1] at hov
      have hve := hov.end_le
      have h0 := occAt_of_winv ax hov
      rw [winv_length] at hve
      simp only [List.nil_append, List.length_append, winv_length] at h1 h2 h3
      refine ⟨B.length - b - v.length, winv (ctxR T).inv v, h0, ?_, ?_⟩
      ·
        by_contra hlt
        obtain ⟨Pf, Sf, hlf, hPf⟩ := h0
        rw [← hB'] at hlf
        obtain ⟨P', hl', hP'⟩ := L510.longOcc_common_suffix (L' := Z.take r) ax hlf (by omega)
        rw [List.take_append_drop] at hl'
        have hZo : OccAt (ctxR T) (5*τ+3) Z P'.length (winv (ctxR T).inv v) := ⟨_, _, hl', rfl⟩
        have hrZ : (Z.take r).length = r := by rw [List.length_take]; omega
        have hz := Zfar _ _ hZo (by rw [winv_length]; omega)
        rw [winv_length] at hz
        omega
      · rw [winv_length]; omega
  have key := decTransfer4_entry T hτ (by omega) Di (L := []) H1 H2 hl1 hl2 hreg hpu hfar hent
  rw [← eZ1, ← eB1, List.nil_append] at key
  have h2n : 2 ≤ (ctxR T).n := by rw [ctxR_n]; omega
  have m₁ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HZ turn.1
  have hlZ : (ctxR T).LongOcc (5*τ+3) (Z.take x₀ ++ Z.drop x₀) P u S := by
    rw [List.take_append_drop]; exact turn.1
  obtain ⟨PB,hPB,_⟩ := L510.longOcc_common_suffix (L' := B₀) ax hlZ
    (by rw [List.length_take]; omega)
  rw [hB₀] at hPB
  have m₂ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HB hPB
  have h1 := m₁.mp turn.2
  rw [← winv_length (ctxR T).inv S] at h1
  have h2 := key.mp h1
  rw [winv_length] at h2
  have h3 := m₂.mpr h2
  change PB.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T B) B at h3
  rw [fix] at h3
  exact List.not_mem_nil h3

end Right

end BurnsideOdd.PastWide
