import BurnsideOdd.Lay15M

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 6400000 in
theorem right_term_long (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {B Z R V a₀ a₁ G P u S : Wd m} {kr x₇ xs qq : ℕ}
    (can : B ∈ (rankData T (tieCR T) dec).Can) (rz : R <:+ Z) (rb : R <:+ B)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S) (qP : qq ≤ P.length)
    (spell : S71d.seg Z x₇ (x₇+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 4)
    (xe : x₇+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length ≤ qq)
    (period : FracPower (V.rotate kr)
      (S71d.seg Z xs (x₇+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length)))
    (farL : xs + 2*V.length ≤ x₇)
    (cutL : xs ≤ Z.length - R.length) (cutX : Z.length - R.length + V.length ≤ x₇) : False := by
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  have D : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T ax nr data
  have Di := Loc4.patD_inv T ax D
  have hs : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  have ypos := D.ypos
  have wle := D.w_le
  have tle := D.t_le
  rw [ctxR_τ] at tle
  have l4 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 4
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have hlen4 : x₇ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length ≤ Z.length := by omega
  have full4 := eq_of_seg spell hlen4
  have notRootV : V ∉ (ctxR T).Root := fun h => nr.2.2.2 ((mem_root T).1 h)
  have noPer : ∀ {W : Wd m} {i : ℕ} {v : Wd m}, OccAt (ctxR T) (5*τ+3) W i v →
      FracPower (V.rotate kr) v → False := by
    intro W i v hv fY
    obtain ⟨c, hc, fc, big⟩ := hv.root
    exact not_tight_of_frac T ax nr.1 notRootV kr hc fY fc
      (le_trans (Nat.mul_le_mul_right _ (by omega)) big) ht
  have occSeg : ∀ {W : Wd m} {i : ℕ} {v : Wd m}, OccAt (ctxR T) (5*τ+3) W i v →
      S71d.seg W i (i + v.length) = v ∧ i + v.length ≤ W.length := by
    intro W i v hv
    obtain ⟨Pv, Sv, ofr, ef⟩ := hv
    refine ⟨S71d.seg_eq ofr.1 ef.symm (by rw [ef]), ?_⟩
    have := congrArg List.length ofr.1; simp only [List.length_append] at this; omega
  have twoLaps : ∀ {W : Wd m} {i : ℕ} {v : Wd m} {lo : ℕ}, OccAt (ctxR T) (5*τ+3) W i v →
      i ≤ lo → lo + 2*V.length ≤ i + v.length →
      FracPower (V.rotate kr) (S71d.seg W lo (lo + 2*V.length)) → False := by
    intro W i v lo hv h1 h2 hper
    obtain ⟨c, hc, fc, -⟩ := hv.root
    obtain ⟨vseg, hve⟩ := occSeg hv
    have sub : S71d.seg W lo (lo + 2*V.length) <:+: v := by
      rw [← vseg]; exact S71d.seg_sub W h1 h2
    have lt := S71b.frac_window_lt_two ax D.prim D.notRoot D.root (k := 0)
      (by rw [List.rotate_zero]; exact D.powY) hc hper (S71.fracPower_infix fc sub)
    rw [S71d.length_seg W (by omega), yl] at lt
    omega
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = S71d.seg Z (x₇ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length)
      P.length := ⟨_, rfl⟩
  have lF : F₀.length = P.length - (x₇ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length) := by
    rw [hF₀]; exact S71d.length_seg Z (by omega)
  have dropP : Z.drop P.length = u ++ S := by
    rw [turn.1.1, List.append_assoc, List.drop_left]
  have e1 : Z.drop (x₇ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length) = F₀ ++ Z.drop P.length := by
    rw [hF₀]
    conv_lhs => rw [← List.take_append_drop P.length Z]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rfl
  have p43 : Pat (V.rotate kr) (w0 a₀ a₁ τ) 4 =
      V.rotate kr ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 := by
    simp only [Pat, GapMid.pw, List.replicate_succ, List.flatten_cons, List.append_assoc]
  have split4 : Z = Z.take x₇ ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 4 ++ F₀ ++ (u ++ S) := by
    calc Z = Z.take x₇ ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 4 ++
          Z.drop (x₇ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length) := full4
    _ = _ := by rw [e1, dropP]; simp only [List.append_assoc]
  obtain ⟨A₈, hA₈⟩ : ∃ A₈, A₈ = Z.take x₇ ++ V.rotate kr := ⟨_, rfl⟩
  have lA₈ : A₈.length = x₇ + V.length := by
    rw [hA₈, List.length_append, List.length_take, yl]; omega
  have split3 : Z = A₈ ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 ++ F₀ ++ (u ++ S) := by
    conv_lhs => rw [split4]
    rw [p43, hA₈]; simp only [List.append_assoc]
  have hP : P = A₈ ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 ++ F₀ := by
    apply List.append_cancel_right (bs := u ++ S)
    calc P ++ (u ++ S) = P ++ u ++ S := (List.append_assoc ..).symm
    _ = Z := turn.1.1.symm
    _ = _ := by rw [← split3]
  obtain ⟨Lz, hLz⟩ := rz
  have lLz : Lz.length = Z.length - R.length := by
    have := congrArg List.length hLz; simp only [List.length_append] at this; omega
  have lRZ : R.length ≤ Z.length := by
    have := congrArg List.length hLz; simp only [List.length_append] at this; omega
  obtain ⟨Xr, hXr⟩ : Lz <+: A₈ := by
    apply List.prefix_of_prefix_length_le ⟨R, hLz⟩
      ⟨Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 ++ F₀ ++ (u ++ S), by
        rw [split3]; simp only [List.append_assoc]⟩
    omega
  have hR : R = Xr ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 ++ F₀ ++ (u ++ S) := by
    apply List.append_cancel_left (as := Lz)
    rw [hLz, split3, ← hXr]; simp only [List.append_assoc]
  obtain ⟨B₁, hB₁⟩ := rb
  have lB₁ : B₁.length + R.length = B.length := by
    have := congrArg List.length hB₁; simp only [List.length_append] at this; omega
  have hPt3 : winv (ctxR T).inv (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3) =
      Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ τ)) (winv (ctxR T).inv (w0 a₀ a₁ τ)) 3 := by
    have h1 := Loc4.winv_pat (ctxR T).inv ax.inv_inv (w0 a₀ a₁ τ) G 3
    rw [D.eq, ← h1, winv_winv ax.inv_inv]
  have hPt4 : winv (ctxR T).inv (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4) =
      Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ τ)) (winv (ctxR T).inv (w0 a₀ a₁ τ)) 4 := by
    have h1 := Loc4.winv_pat (ctxR T).inv ax.inv_inv (w0 a₀ a₁ τ) G 4
    rw [D.eq, ← h1, winv_winv ax.inv_inv]
  generalize hY' : winv (ctxR T).inv (G ++ w0 a₀ a₁ τ) = Y' at hPt3 hPt4 Di
  generalize hw' : winv (ctxR T).inv (w0 a₀ a₁ τ) = w' at hPt3 hPt4 Di
  have lY' : Y'.length = V.length := by
    have e := congrArg List.length D.eq
    rw [List.length_append, yl] at e
    rw [← hY', winv_length, List.length_append]; omega
  have lw' : w'.length = (w0 a₀ a₁ τ).length := by rw [← hw', winv_length]
  have lP3' := length_pat Y' w' 3
  have lP1' := length_pat Y' w' 1
  have p31 : Pat Y' w' 3 = GapMid.pw Y' 2 ++ Pat Y' w' 1 := by
    simp only [Pat, GapMid.pw, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc]
  have lpw2 : (GapMid.pw Y' 2).length = 2 * V.length := by rw [GapMid.length_pw, lY']
  let ι := winv (ctxR T).inv
  let Pre := ι S ++ ι u ++ ι F₀
  let Xw := [] ++ ι S ++ ι u ++ (ι F₀ ++ Pat Y' w' 3)
  have lPre : Pre.length = S.length + u.length + F₀.length := by
    simp only [Pre, ι, List.length_append, winv_length]
  have hXw : ∀ Q : Wd m, Xw ++ Q = Pre ++ Pat Y' w' 3 ++ Q := by
    intro Q; simp only [Xw, Pre, List.nil_append, List.append_assoc]
  have lXw : Xw.length = Pre.length + (3*V.length + (w0 a₀ a₁ τ).length) := by
    rw [← List.append_nil Xw, hXw]; simp only [List.length_append, lP3', lY', lw', List.length_nil]
    omega
  have winvZ : winv (ctxR T).inv Z = Xw ++ ι A₈ := by
    conv_lhs => rw [split3]
    simp only [Xw, ι, winv_append, hPt3, List.nil_append, List.append_assoc]
  have winvB : winv (ctxR T).inv B = Xw ++ ι (B₁ ++ Xr) := by
    rw [← hB₁, hR]
    simp only [Xw, ι, winv_append, hPt3, List.nil_append, List.append_assoc]
  have winvZ4 : winv (ctxR T).inv Z = Pre ++ Pat Y' w' 4 ++ ι (Z.take x₇) := by
    conv_lhs => rw [split4]
    simp only [Pre, ι, winv_append, hPt4, List.append_assoc]
  have lZ : Z.length = x₇ + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length + F₀.length + u.length +
      S.length := by omega
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HB,fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have HZi := L510.wordHyp_winv ax (ctxR_can_winv T) HZ
  have HBi := L510.wordHyp_winv ax (ctxR_can_winv T) HB
  have eA : ∀ Q : Wd m, [] ++ ι S ++ ι u ++ ((ι F₀ ++ Pat Y' w' 3) ++ Q) = Xw ++ Q := by
    intro Q; simp only [Xw, List.append_assoc]
  have H1 : (ctxR T).WordHyp (5*τ+3) ([] ++ ι S ++ ι u ++ ((ι F₀ ++ Pat Y' w' 3) ++ ι A₈)) := by
    rw [eA, ← winvZ]; exact HZi
  have H2 : (ctxR T).WordHyp (5*τ+3)
      ([] ++ ι S ++ ι u ++ ((ι F₀ ++ Pat Y' w' 3) ++ ι (B₁ ++ Xr))) := by
    rw [eA, ← winvB]; exact HBi
  have hl1 : (ctxR T).LongOcc (5*τ+3) ([] ++ ι S ++ ι u ++ ((ι F₀ ++ Pat Y' w' 3) ++ ι A₈))
      ([] ++ ι S) (ι u) ((ι F₀ ++ Pat Y' w' 3) ++ ι A₈) := by
    have h := RankR.longOcc_winv ax turn.1
    have ep : winv (ctxR T).inv P = (ι F₀ ++ Pat Y' w' 3) ++ ι A₈ := by
      rw [hP]; simp only [ι, winv_append, hPt3, List.append_assoc]
    rw [ep] at h
    rw [eA, ← winvZ]
    simpa only [List.nil_append] using h
  have hl2 : (ctxR T).LongOcc (5*τ+3) ([] ++ ι S ++ ι u ++ ((ι F₀ ++ Pat Y' w' 3) ++ ι (B₁ ++ Xr)))
      ([] ++ ι S) (ι u) ((ι F₀ ++ Pat Y' w' 3) ++ ι (B₁ ++ Xr)) := by
    have hQ1 : (ctxR T).LongOcc (5*τ+3) ((ι S ++ ι u ++ (ι F₀ ++ Pat Y' w' 3)) ++ ι A₈)
        (ι S) (ι u) ((ι F₀ ++ Pat Y' w' 3) ++ ι A₈) := by
      simpa only [List.nil_append, List.append_assoc] using hl1
    obtain ⟨S', ho⟩ := L519.longOcc_common_prefix (R' := ι (B₁ ++ Xr)) hQ1
      (by simp only [List.length_append, winv_length]; omega)
    have eq : S' = (ι F₀ ++ Pat Y' w' 3) ++ ι (B₁ ++ Xr) :=
      List.append_cancel_left (as := ι S ++ ι u)
        (by simpa only [List.append_assoc] using ho.1.symm)
    rw [eq] at ho
    simpa only [List.nil_append, List.append_assoc] using ho
  have lxw : ([] ++ ι S ++ ι u ++ (ι F₀ ++ Pat Y' w' 3)).length =
      Pre.length + (3*V.length + (w0 a₀ a₁ τ).length) := lXw
  have lZi : (Xw ++ ι A₈).length = Z.length := by rw [← winvZ, winv_length]
  have lBi : (Xw ++ ι (B₁ ++ Xr)).length = B.length := by rw [← winvB, winv_length]
  have key := decTransferTwo_word T hτ hn (L := []) (M := ι S) (u := ι u)
    (M' := ι F₀ ++ Pat Y' w' 3) (R := ι A₈) (R' := ι (B₁ ++ Xr))
    (x := Pre.length) (E := Pre.length + V.length + (w0 a₀ a₁ τ).length)
    (K7 := Pre.length + (4*V.length + (w0 a₀ a₁ τ).length))
    H1 H2 hl1 hl2
    (by simp only [List.nil_append, List.length_append, Pre, winv_length]; omega)
    (by omega) (by rw [lxw]; omega) (by rw [lxw]; omega)
    (by
      intro b v hov hb
      rw [← winvZ] at hov
      by_contra hK
      push_neg at hK
      have h0 := occAt_of_winv ax hov
      obtain ⟨vseg, hve⟩ := occSeg hov
      rw [winv_length] at hve
      by_cases hxs : xs ≤ Z.length - b - v.length
      · apply noPer h0
        have sub : S71d.seg Z (Z.length - b - v.length) (Z.length - b - v.length + v.length) <:+:
            S71d.seg Z xs (x₇+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length) :=
          S71d.seg_sub Z hxs (by omega)
        obtain ⟨vseg0, -⟩ := occSeg h0
        rw [winv_length] at vseg0
        rw [vseg0] at sub
        exact S71.fracPower_infix period sub
      · exact twoLaps h0 (lo := xs) (by omega) (by rw [winv_length]; omega)
          (S71.fracPower_infix period (S71d.seg_sub Z le_rfl (by omega))))
    (by
      intro b v hov hb
      rw [lxw]
      by_contra hX
      push_neg at hX
      rw [← winvB] at hov
      have h0 := occAt_of_winv ax hov
      obtain ⟨-, hve⟩ := occSeg hov
      rw [winv_length] at hve
      by_cases jB : B.length - R.length < B.length - b - v.length
      · obtain ⟨Pf, Sf, hl, hpf⟩ := h0
        rw [← hB₁] at hl
        obtain ⟨P', hl', hP'⟩ := L510.longOcc_common_suffix (L' := Lz) ax hl (by omega)
        rw [hLz] at hl'
        have hz : OccAt (ctxR T) (5*τ+3) Z P'.length (winv (ctxR T).inv v) := ⟨_, _, hl', rfl⟩
        obtain ⟨zseg, -⟩ := occSeg hz
        rw [winv_length] at zseg
        apply noPer hz
        have sub : S71d.seg Z P'.length (P'.length + v.length) <:+:
            S71d.seg Z xs (x₇+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length) :=
          S71d.seg_sub Z (by omega) (by omega)
        rw [zseg] at sub
        exact S71.fracPower_infix period sub
      · have sB := LayLarge.suf_seg ⟨B₁, hB₁⟩ (k := 2*V.length) (by omega)
        have sZ := LayLarge.suf_seg ⟨Lz, hLz⟩ (k := 2*V.length) (by omega)
        have e : S71d.seg B (B.length - R.length) (B.length - R.length + 2*V.length) =
            S71d.seg Z (Z.length - R.length) (Z.length - R.length + 2*V.length) := by
          rw [sB, sZ]
        exact twoLaps h0 (lo := B.length - R.length) (by omega) (by rw [winv_length]; omega)
          (by rw [e]; exact S71.fracPower_infix period (S71d.seg_sub Z cutL (by omega))))

    (by
      intro Q b v hov hb
      by_contra hE
      push_neg at hE
      rw [hXw] at hov
      obtain ⟨c, hc, fc, -⟩ := hov.root
      obtain ⟨vseg, hve⟩ := occSeg hov
      have sp1 := pat_at Di.eq (i := 0) (j := 1) (by norm_num) (show Pre ++ Pat Y' w' 3 ++ Q =
        Pre ++ Pat Y' w' 3 ++ Q from rfl)
      simp only [Nat.zero_mul, Nat.add_zero] at sp1
      have sub : S71d.seg (Pre ++ Pat Y' w' 3 ++ Q) Pre.length
          (Pre.length + (Pat Y' w' 1).length) <:+: v := by
        rw [← vseg]; exact S71d.seg_sub _ hb (by rw [lP1', lY', lw']; omega)
      rw [sp1] at sub
      have lt := S71b.frac_window_lt ax Di.prim Di.notRoot Di.root (k := 0)
        (by rw [List.rotate_zero]; exact Di.powY) hc (Di.frac 1) (S71.fracPower_infix fc sub)
      have tle' := Di.t_le
      rw [ctxR_τ] at tle' lt
      rw [lP1'] at lt
      have la : (winv (ctxR T).inv (a₀ ++ a₁)).length = (a₀ ++ a₁).length := winv_length _ _
      rw [la] at lt tle'
      omega)
    (by
      intro i k hi hk hkl
      rw [← winvZ] at hkl ⊢
      have hW4 : winv (ctxR T).inv Z = Pre ++ Pat Y' w' 4 ++ ι (Z.take x₇) := winvZ4
      exact Inert.strongIso_win Di (K := 4) (i := 2) (by norm_num) hW4 (by rw [lY'] <;> omega)
        (by rw [lY', lw'] <;> omega) hkl)
    (by
      intro Q i k hi hk hkl
      skip
      rw [hXw] at hkl ⊢
      rw [lxw] at hk
      exact Inert.strongIso_win Di (K := 3) (i := 0) (by norm_num) rfl (by omega)
        (by rw [lY', lw'] <;> omega) hkl)
    (by
      intro Q
      rw [hXw, lxw]
      obtain ⟨R₂, hR₂⟩ := pat_window Di.eq (K := 3) (i := 2) (j := 1) (by norm_num)
        (show Pre ++ Pat Y' w' 3 ++ Q = Pre ++ Pat Y' w' 3 ++ Q from rfl)
      have wPat := win_of_eq hR₂
      obtain ⟨s₁, t₁, hst⟩ := Di.pow
      have blk : SideS.SepBlock (ctxR T) (Pat Y' w' 1) := by
        apply SideS.sepBlock_of_two hs Di.root Di.root (M := t₁ ++ winv (ctxR T).inv G ++ s₁)
        have e : Pat Y' w' 1 = s₁ ++ ((List.replicate (ctxR T).τ (winv (ctxR T).inv (a₀ ++ a₁))).flatten ++
            (t₁ ++ winv (ctxR T).inv G ++ s₁) ++
            (List.replicate (ctxR T).τ (winv (ctxR T).inv (a₀ ++ a₁))).flatten) ++ t₁ := by
          rw [show Pat Y' w' 1 = Y' ++ w' by simp [Pat, GapMid.pw], Di.eq, ← hst]
          simp only [List.append_assoc]
        rw [e]; exact ⟨s₁, t₁, rfl⟩
      rw [← wPat] at blk
      apply SideS.sepBlock_mono blk
      have hA : (Pre ++ GapMid.pw Y' 2).length = Pre.length + 2*V.length := by
        rw [List.length_append, lpw2]
      have hB : (Pat Y' w' 1).length = V.length + (w0 a₀ a₁ τ).length := by
        rw [lP1', lY', lw']; omega
      have hC : (Pre ++ Pat Y' w' 3 ++ Q).length =
          Pre.length + (3*V.length + (w0 a₀ a₁ τ).length) + Q.length := by
        rw [List.length_append, List.length_append, lP3', lY', lw']
      refine S71c.win_sub _ ?_ ?_ ?_
      · rw [hA]; omega
      · rw [hA, hB]; omega
      · rw [hC]; omega)
    (by
      intro Q p q hp hq hql
      rw [hXw] at hql ⊢
      rw [lxw] at hq
      refine ⟨Pre.length + 3*V.length, by omega, by omega, ?_, ?_⟩
      · exact Inert.sep_win hs Di (K := 3) (i := 2) (by norm_num) rfl (by rw [lY'] <;> omega)
          (by rw [lY', lw'] <;> omega) (by omega)
      · exact Inert.sep_win hs Di (K := 3) (i := 3) (by norm_num) rfl (by rw [lY'] <;> omega)
          (by rw [lY', lw'] <;> omega) hql)
    (by
      intro e₀ he₀
      obtain ⟨N, M₀, dd, Z₀, hdd, hN, ends⟩ :=
        prefix_blockP hs Di (Pre := Pre ++ GapMid.pw Y' 2) (e := e₀) (by
          simp only [List.length_append, lpw2, winv_length]; simp only [lPre] at he₀; omega)
      refine ⟨N, M₀, dd, Z₀, hdd, hN, fun Q => ?_⟩
      have e : [] ++ ι S ++ ι u ++ (ι F₀ ++ Pat Y' w' 3) ++ Q =
          ((Pre ++ GapMid.pw Y' 2) ++ Pat Y' w' 1) ++ Q := by
        rw [p31]; simp only [Pre, List.nil_append, List.append_assoc]
      rw [e]; exact ends Q)
  rw [eA, eA, ← winvZ, ← winvB] at key
  have h2n : 2 ≤ (ctxR T).n := by rw [ctxR_n]; omega
  have m₁ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HZ turn.1
  have hlZ : (ctxR T).LongOcc (5*τ+3) (Lz ++ R) P u S := by rw [hLz]; exact turn.1
  obtain ⟨PB,hPB,_⟩ := L510.longOcc_common_suffix (L' := B₁) ax hlZ (by omega)
  rw [hB₁] at hPB
  have m₂ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HB hPB
  have h1 := m₁.mp turn.2
  rw [← winv_length (ctxR T).inv S] at h1
  have h2 := key.mp (by rw [List.nil_append]; exact h1)
  rw [List.nil_append, winv_length] at h2
  have h3 := m₂.mpr h2
  change PB.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T B) B at h3
  rw [fix] at h3
  exact List.not_mem_nil h3

end BurnsideOdd.Lay15
