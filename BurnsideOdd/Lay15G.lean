import BurnsideOdd.Lay15F
import BurnsideOdd.RightXP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

theorem prefix_blockP {α : Type*} {C : RankCtx α} {Y w G a Pre : List α}
    (hs : C.S ≤ C.τ) (D : PatD C Y w G a) {e : ℕ} (he : e ≤ Pre.length) :
    ∃ N M d Z : List α, d ∈ C.Root ∧ C.Sep N ∧ ∀ R : List α,
      ((Pre ++ Pat Y w 1) ++ R).drop e =
        (N ++ M) ++ (List.replicate C.τ d).flatten ++ (Z ++ R) := by
  obtain ⟨s,t,h⟩ := D.pow
  let pow := (List.replicate C.τ a).flatten
  have sep : C.Sep pow := ⟨pow,a,D.root,⟨C.τ,List.infix_refl _⟩,List.infix_refl _,
    by simpa [pow,length_flatten_replicate] using Nat.mul_le_mul_right a.length hs⟩
  refine ⟨(Pre.drop e ++ s) ++ pow, t ++ G ++ s, a, t,
    D.root,sep_mono sep (List.suffix_append _ _).isInfix,?_⟩
  intro R
  rw [List.append_assoc,List.drop_append_of_le_length he]
  simp only [Pat,GapMid.pw,List.replicate_succ,List.replicate_zero,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.append_assoc]
  simp only [D.eq,← h,List.append_assoc,pow]

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in
theorem compare_two (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {Y w G a Pre P u F X R R' : Wd m} (D : PatD (ctxR T) Y w G a)
    (frame : P ++ u ++ F = Pre ++ Pat Y w 1 ++ X) (before : P.length+u.length ≤ Pre.length)
    (H : (ctxR T).WordHyp (5*τ+3) ((P++u++F)++R))
    (H' : (ctxR T).WordHyp (5*τ+3) ((P++u++F)++R'))
    (hu : (ctxR T).LongOcc (5*τ+3) ((P++u++F)++R) P u (F++R))
    (no : ∀ i v, OccAt (ctxR T) (5*τ+3) ((P++u++F)++R) i v →
      P.length < i → i+v.length < (P++u++F).length → False)
    (far : ∀ (J : Wd m), J = R ∨ J = R' → ∀ f,
      succOf P.length (TState.ofWord (ctxR T) (5*τ+3) ((P++u++F)++J)).labels = some f →
      (P++u++F).length ≤ f) :
    P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T ((P++u++F)++R)) ((P++u++F)++R) ↔
    P.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T ((P++u++F)++R')) ((P++u++F)++R') := by
  let := fbOrd m
  let C := ctxR T
  let θ := 5*τ+3
  let Q := P++u++F
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hs : C.S ≤ C.τ := by rw [ctxR_S,ctxR_τ]
  have wle := D.w_le
  have pos := D.ypos
  have len : Q.length = Pre.length + (1*Y.length+w.length) + X.length := by
    change (P++u++F).length = _; rw [frame,List.length_append,List.length_append,length_pat]
  have occ (J : Wd m) : C.LongOcc θ (Q++J) P u (F++J) := by
    obtain ⟨S',ho⟩ := L519.longOcc_common_prefix (R' := J) hu (by change _ < Q.length; omega)
    have eq : S' = F++J := List.append_cancel_left (as := P++u)
      (by simpa only [List.append_assoc,Q] using ho.1.symm)
    exact eq ▸ ho
  have iso (J : Wd m) (which : J=R ∨ J=R') (HJ : C.WordHyp θ (Q++J)) {f : ℕ}
      (sf : succOf P.length (TState.ofWord C θ (Q++J)).labels = some f) :
      ¬ (TState.ofWord C θ (Q++J)).EssNonIso C P.length f := by
    obtain ⟨z,hz⟩ := OccAt.of_label K.ax HJ (succOf_mem _ sf)
    have fQ := far J which f sf
    have lQ : Q.length = (P++u++F).length := rfl
    have lQJ : (Q++J).length = Q.length + J.length := List.length_append ..
    have fro : Q++J = Pre ++ Pat Y w 1 ++ (X++J) := by
      change (P++u++F)++J = _; rw [frame,List.append_assoc]
    let mid := Pre.length+Y.length
    let p := P.length+u.length
    have fend := hz.end_le
    have s1 := sep_win hs D (i := 0) (by decide : 0 ≤ 1) fro
      (by simpa [p] using before : p ≤ _) (by dsimp [mid]; omega : _ ≤ mid) (by dsimp [mid]; omega)
    have s2 := sep_win hs D (i := 1) (by decide : 1 ≤ 1) fro
      (by dsimp [mid]; omega : mid ≤ _) (by omega : _ ≤ f) (by omega)
    obtain ⟨Pf,Sf,ofr,rfl⟩ := hz
    obtain ⟨_,x,k,y,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax HJ (occ J)
    obtain ⟨_,x',k',y',b',ez,oz⟩ := TState.ofWord_occ_of_long K.ax HJ ofr
    have gap := h71_gap_split K.ax HJ ou oz (by rw [← eu]; omega)
    rw [← eu,← ez] at gap
    have eq : win (Q++J) p (Pf.length-p) = win (Q++J) p (mid-p) ++ win (Q++J) mid (Pf.length-mid) := by
      rw [show Pf.length-p = (mid-p)+(Pf.length-mid) by dsimp [mid,p]; omega,win_add,
        show p+(mid-p)=mid by dsimp [mid,p]; omega]
    apply RightX.isolated_pair K (by rw [ctxR_S,ctxR_τ]; omega) (ctxR_can_winv T)
      (ctxR_tri_winv T) HJ (occ J) ofr sf s1 s2
    change F++J = win (Q++J) p (Pf.length-p) ++ (z++Sf) at gap
    rw [eq] at gap
    exact gap
  have impossible {kind seq σ} (hc : (TState.ofWord C θ (Q++R)).Cand C (thr n τ) mSeq kind seq σ)
      (start : seq[0]? = some P.length) : False := by
    have two := hc.common.two
    have h1 := get_pt (l := seq) (by omega : 1 < seq.length)
    exact iso R (Or.inl rfl) H (succOf_of_infix hc.common.consecutive (TState.ofWord_nodup K.ax H) start h1)
      (hc.common.c1 _ _ start h1)
  obtain ⟨top,_,_⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32*τ+14 ≤ n)
  have eqJ (J : Wd m) : P++u++(F++J) = Q++J := (List.append_assoc ..).symm
  change P.length ∈ C.canCfgW θ _ _ (C.tieC θ _ _ (Q++R)) (Q++R) ↔
    P.length ∈ C.canCfgW θ _ _ (C.tieC θ _ _ (Q++R')) (Q++R')
  have len' : (P++u++F).length = Pre.length + (1*Y.length+w.length) + X.length := len
  rw [← eqJ R,← eqJ R']
  apply RightX.decision_of_isolated_successorP (L := []) (M := P) K hs
    (x := P.length) (E := P.length+u.length+1)
    (by rw [ctxR_n,ctxR_S,ctxR_τ]; exact top)
    (by simpa only [List.nil_append,eqJ] using H) (by simpa only [List.nil_append,eqJ] using H')
    (by simpa only [List.nil_append,eqJ] using hu) (by simpa only [List.nil_append,eqJ] using occ R')
  all_goals simp only [List.nil_append,eqJ]
  · intro _ _ _ hc h0; exact (impossible hc h0).elim
  · intro _ _ _ hc h0; exact (impossible hc h0).elim
  · intro f sf _; exact iso R' (Or.inr rfl) H' sf
  · omega
  · omega
  · omega
  · intro J b v hv le
    obtain ⟨U,S,hv,hb⟩ := hv
    have := end_mono hv (occ J) (by omega)
    omega
  · intro e he
    obtain ⟨N,M,d,Z,hd,hN,ends⟩ := prefix_blockP hs D (Pre := Pre) (by omega : e ≤ Pre.length)
    refine ⟨N,M,d,Z++X,hd,hN,fun J => ?_⟩
    change ((P++u++F)++J).drop e = _
    simpa only [frame,List.append_assoc] using ends (X++J)
  · exact no

set_option maxHeartbeats 3200000 in
theorem right_isolated_false (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {B Z V a₀ a₁ G P u S : Wd m} {kr x r : ℕ}
    (can : B ∈ (rankData T (tieCR T) dec).Can)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 1)
    (xe : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length ≤ P.length)
    (sufR : Z.drop r <:+ B) (hrx : r ≤ x)
    (noZ : ∀ i v, OccAt (ctxR T) (5*τ+3) Z i v → r < i + v.length →
      i + v.length < P.length + u.length → False)
    (noB : ∀ j f, OccAt (ctxR T) (5*τ+3) B j f → B.length < j + f.length + (Z.length - r) →
      j + f.length + S.length < B.length → False) : False := by
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  have D : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T ax nr data
  have Di := Loc4.patD_inv T ax D
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  have ypos := D.ypos
  have l2 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have hlen2 : x + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length ≤ Z.length := by omega
  have full2 := eq_of_seg spell hlen2
  clear spell
  generalize hYd : V.rotate kr = Y at D Di full2 l2 xe hlen2 ypos
  generalize hwd : w0 a₀ a₁ τ = w at D Di full2 l2 xe hlen2
  obtain ⟨Xr, hXr⟩ : ∃ Xr, Xr = (Z.drop r).take (x - r) := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, F₀ = S71d.seg Z (x + (Pat Y w 1).length) P.length := ⟨_, rfl⟩
  have lF : F₀.length = P.length - (x + (Pat Y w 1).length) := by
    rw [hF₀]; exact S71d.length_seg Z (by omega)
  have lXr : Xr.length = x - r := by
    rw [hXr, List.length_take, List.length_drop]; omega
  have dropP : Z.drop P.length = u ++ S := by
    rw [turn.1.1, List.append_assoc, List.drop_left]
  have e1 : Z.drop (x + (Pat Y w 1).length) = F₀ ++ Z.drop P.length := by
    rw [hF₀]
    conv_lhs => rw [← List.take_append_drop P.length Z]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rfl
  have ex : Z.take x = Z.take r ++ Xr := by
    rw [hXr, ← List.take_add, Nat.add_sub_cancel' hrx]
  have split : Z = Z.take r ++ Xr ++ Pat Y w 1 ++ F₀ ++ (u ++ S) := by
    calc Z = Z.take x ++ Pat Y w 1 ++ Z.drop (x + (Pat Y w 1).length) := full2
    _ = _ := by rw [e1, dropP, ex]; simp only [List.append_assoc]
  have hP : P = Z.take r ++ Xr ++ Pat Y w 1 ++ F₀ := by
    apply List.append_cancel_right (bs := u ++ S)
    calc P ++ (u ++ S) = P ++ u ++ S := (List.append_assoc ..).symm
    _ = Z := turn.1.1.symm
    _ = _ := split
  have hr : (Z.take r).length = r := by rw [List.length_take]; omega
  have hQ : Z.drop r = Xr ++ Pat Y w 1 ++ F₀ ++ (u ++ S) := by
    conv_lhs => rw [split]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' hr]
    simp only [List.append_assoc]
  obtain ⟨B₁, hB₁⟩ := sufR
  have lB : B.length = B₁.length + (Z.length - r) := by
    rw [← hB₁, List.length_append, List.length_drop]
  let ι := winv (ctxR T).inv
  obtain ⟨Pt', hPd⟩ : ∃ Pt', Pt' = Pat (winv (ctxR T).inv (G ++ w)) (winv (ctxR T).inv w) 1 :=
    ⟨_, rfl⟩
  have hPt' : winv (ctxR T).inv (Pat Y w 1) = Pt' := by
    have h1 := Loc4.winv_pat (ctxR T).inv ax.inv_inv w G 1
    rw [hPd, D.eq, ← h1, winv_winv ax.inv_inv]
  have lPt' : Pt'.length = (Pat Y w 1).length := by rw [← hPt', winv_length]
  have winvZ : winv (ctxR T).inv Z =
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        (winv (ctxR T).inv F₀ ++ Pt' ++ winv (ctxR T).inv Xr)) ++ winv (ctxR T).inv (Z.take r) := by
    conv_lhs => rw [split]
    simp only [winv_append, hPt', List.append_assoc]
  have winvB : winv (ctxR T).inv B =
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        (winv (ctxR T).inv F₀ ++ Pt' ++ winv (ctxR T).inv Xr)) ++ winv (ctxR T).inv B₁ := by
    rw [← hB₁, hQ]
    simp only [winv_append, hPt', List.append_assoc]
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HB,fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have HZi := L510.wordHyp_winv ax (ctxR_can_winv T) HZ
  have HBi := L510.wordHyp_winv ax (ctxR_can_winv T) HB
  rw [winvZ] at HZi
  rw [winvB] at HBi
  have hu : (ctxR T).LongOcc (5*τ+3)
      ((winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        (winv (ctxR T).inv F₀ ++ Pt' ++ winv (ctxR T).inv Xr)) ++ winv (ctxR T).inv (Z.take r))
      (winv (ctxR T).inv S) (winv (ctxR T).inv u)
      ((winv (ctxR T).inv F₀ ++ Pt' ++ winv (ctxR T).inv Xr) ++ winv (ctxR T).inv (Z.take r)) := by
    have h := RankR.longOcc_winv ax turn.1
    have ep : winv (ctxR T).inv P =
        (winv (ctxR T).inv F₀ ++ Pt' ++ winv (ctxR T).inv Xr) ++ winv (ctxR T).inv (Z.take r) := by
      rw [hP]; simp only [winv_append, hPt', List.append_assoc]
    rw [winvZ, ep] at h
    exact h
  have lQ : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      (winv (ctxR T).inv F₀ ++ Pt' ++ winv (ctxR T).inv Xr)).length = Z.length - r := by
    simp only [List.length_append, winv_length, lPt']
    have := congrArg List.length hQ
    simp only [List.length_append, List.length_drop] at this
    omega
  have key := compare_two T hτ hn Di (Pre := winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F₀) (X := winv (ctxR T).inv Xr)
    (R := winv (ctxR T).inv (Z.take r)) (R' := winv (ctxR T).inv B₁)
    (by rw [hPd]; simp only [List.append_assoc])
    (by simp only [List.length_append, winv_length]; omega)
    HZi HBi hu
    (by
      intro i v hov h1 h2
      rw [← winvZ] at hov
      have hve := hov.end_le
      have h0 := occAt_of_winv ax hov
      rw [winv_length] at hve
      rw [lQ] at h2
      simp only [winv_length] at h1
      exact noZ _ _ h0 (by rw [winv_length]; omega) (by rw [winv_length]; omega))
    (by
      intro J hJ f sf
      rw [lQ]
      by_contra hf
      push_neg at hf
      rcases hJ with rfl | rfl
      · have sf' := sf
        rw [← winvZ] at sf'
        have HJ := L510.wordHyp_winv ax (ctxR_can_winv T) HZ
        obtain ⟨z, hz⟩ := OccAt.of_label ax HJ (succOf_mem _ sf')
        have lt := ofWord_succOf_lt _ (TState.ofWord_sorted ax HJ) sf'
        have hve := hz.end_le
        have h0 := occAt_of_winv ax hz
        rw [winv_length] at hve lt
        exact noZ _ _ h0 (by rw [winv_length]; omega) (by rw [winv_length]; omega)
      · have sf' := sf
        rw [← winvB] at sf'
        have HJ := L510.wordHyp_winv ax (ctxR_can_winv T) HB
        obtain ⟨z, hz⟩ := OccAt.of_label ax HJ (succOf_mem _ sf')
        have lt := ofWord_succOf_lt _ (TState.ofWord_sorted ax HJ) sf'
        have hve := hz.end_le
        have h0 := occAt_of_winv ax hz
        rw [winv_length] at hve lt
        exact noB _ _ h0 (by rw [winv_length]; omega) (by rw [winv_length]; omega))
  rw [← winvZ, ← winvB] at key
  have h2n : 2 ≤ (ctxR T).n := by rw [ctxR_n]; omega
  have m₁ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HZ turn.1
  have hlZ : (ctxR T).LongOcc (5*τ+3) (Z.take r ++ Z.drop r) P u S := by
    rw [List.take_append_drop]; exact turn.1
  obtain ⟨PB,hPB,_⟩ := L510.longOcc_common_suffix (L' := B₁) ax hlZ (by rw [hr]; omega)
  rw [hB₁] at hPB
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

set_option maxHeartbeats 3200000 in
theorem right_two_false (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {B Z R V a₀ a₁ G P u S E B₀ us ys Ss ps Ps ws xs' Qs as : Wd m} {kr x xs qq : ℕ}
    (can : B ∈ (rankData T (tieCR T) dec).Can) (rz : R <:+ Z) (rb : R <:+ B)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S) (side : SideBit T E)
    (old : S71d.seg Z qq P.length = E) (qP : qq ≤ P.length)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 1)
    (xe : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length ≤ qq)
    (period : FracPower (V.rotate kr) (S71d.seg Z xs qq))
    (cutX : Z.length - R.length ≤ x)
    (farL : xs + 2*V.length ≤ Z.length - R.length)
    (farR : Z.length - R.length + 2*V.length ≤ qq)
    (hB : B = B₀ ++ us ++ ys ++ Ss) (hS : Ss = ps ++ R) (sp : S47.Short (ctxR T) τ ps)
    (hmax : (ctxR T).MaxOcc Ps ws Ss) (hw : ws = xs' ++ Qs ++ ys) (ha : as ∈ (ctxR T).Root)
    (hfw : FracPower as ws) (hy : (τ+1) * as.length ≤ ys.length) : False := by
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  have Dp : Loc4.PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ τ) G (a₀ ++ a₁) :=
    Loc4.patD_rotV T ax nr data
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  obtain ⟨Lz, hLz⟩ := rz
  have lLz : Lz.length = Z.length - R.length := by
    have := congrArg List.length hLz; simp only [List.length_append] at this; omega
  have dropR : Z.drop (Z.length - R.length) = R := by rw [← lLz, ← hLz, List.drop_left]
  obtain ⟨B₁, hB₁⟩ := rb
  have lB₁ : B₁.length = B.length - R.length := by
    have := congrArg List.length hB₁; simp only [List.length_append] at this; omega
  have lBR : R.length ≤ B.length := by
    have := congrArg List.length hB₁; simp only [List.length_append] at this; omega
  have twoLaps : ∀ {W : Wd m} {i : ℕ} {v : Wd m} {lo : ℕ}, OccAt (ctxR T) (5*τ+3) W i v →
      i ≤ lo → lo + 2*V.length ≤ i + v.length →
      FracPower (V.rotate kr) (S71d.seg W lo (lo + 2*V.length)) → False := by
    intro W i v lo hv h1 h2 hper
    obtain ⟨c, hc, fc, -⟩ := hv.root
    obtain ⟨Pv, Sv, ofr, ef⟩ := hv
    have vseg : S71d.seg W i (i+v.length) = v := S71d.seg_eq ofr.1 ef.symm (by rw [ef])
    have sub : S71d.seg W lo (lo + 2*V.length) <:+: v := by
      rw [← vseg]; exact S71d.seg_sub W h1 h2
    have hve : i + v.length ≤ W.length := by
      have := congrArg List.length ofr.1; simp only [List.length_append] at this; omega
    have lt := S71b.frac_window_lt_two ax Dp.prim Dp.notRoot Dp.root (k := 0)
      (by rw [List.rotate_zero]; exact Dp.powY) hc hper (S71.fracPower_infix fc sub)
    rw [S71d.length_seg W (by omega), yl] at lt
    omega
  have perZ : ∀ lo, xs ≤ lo → lo + 2*V.length ≤ qq →
      FracPower (V.rotate kr) (S71d.seg Z lo (lo + 2*V.length)) := fun lo h1 h2 =>
    S71.fracPower_infix period (S71d.seg_sub Z h1 h2)
  have noZ : ∀ i v, OccAt (ctxR T) (5*τ+3) Z i v → Z.length - R.length < i + v.length →
      i + v.length < P.length + u.length → False := by
    intro i v hv h1 h2
    by_cases xi : xs ≤ i
    · exact CoreBroad.no_earlier T ax nr ht turn.1 side old period hv xi h2
    · exact twoLaps hv (lo := xs) (by omega) (by omega) (perZ xs le_rfl (by omega))
  apply right_isolated_false T dec hT hodd hτ hn hd (r := Z.length - R.length) can scan nr data
    turn spell (by omega) (by rw [dropR]; exact ⟨B₁, hB₁⟩) cutX noZ
  intro j f hf h1 h2
  have hZl : Z.length = Lz.length + R.length := by rw [← hLz, List.length_append]
  have hBl : B.length = B₁.length + R.length := by rw [← hB₁, List.length_append]
  have eZR : Z.length - (Z.length - R.length) = R.length := by omega
  rw [eZR] at h1
  by_cases jB : B.length - R.length < j
  ·
    obtain ⟨Pf, Sf, hl, hpf⟩ := hf
    rw [← hB₁] at hl
    obtain ⟨P', hl', hP'⟩ := L510.longOcc_common_suffix (L' := Lz) ax hl (by omega)
    rw [hLz] at hl'
    exact noZ P'.length f ⟨_, _, hl', rfl⟩ (by omega) (by omega)
  ·
    have occ' := GapMid.occAt_winv T ax hf
    have hfe : j + f.length ≤ B.length := by
      obtain ⟨Pf, Sf, hl, hpf⟩ := hf
      have := congrArg List.length hl.1; simp only [List.length_append] at this; omega
    by_cases hi : Z.length ≤ qq + (B.length - j - f.length)
    · exact LayLarge.right_exit_false T ax hτ nr ht hB hS ⟨Lz, hLz⟩ sp hmax hw ha hfw hy occ'
        (by omega) (by rw [winv_length]; omega) period (by omega) hi
    ·
      have sB := LayLarge.suf_seg ⟨B₁, hB₁⟩ (k := 2*V.length) (by omega)
      have sZ := LayLarge.suf_seg ⟨Lz, hLz⟩ (k := 2*V.length) (by omega)
      have e : S71d.seg B (B.length - R.length) (B.length - R.length + 2*V.length) =
          S71d.seg Z (Z.length - R.length) (Z.length - R.length + 2*V.length) := by
        rw [sB, sZ]
      exact twoLaps hf (lo := B.length - R.length) (by omega) (by omega)
        (by rw [e]; exact perZ _ (by omega) farR)

end BurnsideOdd.Lay15
