import BurnsideOdd.Sp12UShared

namespace BurnsideOdd.Sp12U
open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid RunCls Loc4 Inert Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem successor_far {Z Pre Y w G a P u S R : Wd m} {j f : ℕ} {v : Wd m}
    (ax : (ctxR T).Axioms) (D : PatD (ctxR T) Y w G a)
    (frame : Z=Pre++Pat Y w (j+1)++R) (guard : (ctxR T).LongOcc 63 Z P u S)
    (afterG : P.length+u.length≤Pre.length)
    (sh : S47.Short (ctxR T) 26 (seg Z (P.length+u.length) (Pre++Pat Y w (j+1)).length))
    (occ : OccAt (ctxR T) 63 Z f v) (lt : P.length<f) : Pre.length+j*Y.length<f := by
  have sz : (Pre++Pat Y w (j+1)).length=Pre.length+j*Y.length+Y.length+w.length := by
    rw [List.length_append,length_pat,Nat.succ_mul];omega
  have wl := D.t_le
  have wle := D.w_le
  obtain ⟨c,hc,fc,big⟩ := occ.root
  by_cases ends : f+v.length≤(Pre++Pat Y w (j+1)).length
  · rw [L718.seg_eq_win] at sh
    have g : OccAt (ctxR T) 63 Z P.length u := ⟨P,S,guard,rfl⟩
    have := guard_entry_bound T ax g occ lt hc fc sh ends (by rw [frame];exact (List.prefix_append _ _).length_le)
    omega
  have start : Pre.length≤f := by
    by_contra! e
    have := Loc4.occ_leftK ax D (by omega : 1≤j+1) frame occ e.le
    omega
  have h := occ_rightK ax D frame occ start (by rw [Nat.succ_mul];omega)
  rw [Nat.succ_mul] at h
  omega

open private pair_across from BurnsideOdd.Sp12XTwoSep in
theorem three_guard {Z A Pre Y w G a P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (D : PatD (ctxR T) Y w G a) (pz : Pre++Pat Y w 3 <+: Z) (pa : Pre++Pat Y w 2 <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤Pre.length)
    (sh : S47.Short (ctxR T) 26 (seg Z (P.length+u.length) (Pre++Pat Y w 3).length)) : False := by
  classical
  let := fbOrd m
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-137+88≤n;linarith) scan
  obtain ⟨HA,fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  obtain ⟨r,hz⟩ := pz
  obtain ⟨t,ha⟩ := pa
  obtain ⟨rest,shortZ⟩ := Inert.pat_window (Pre:=Pre) (i:=0) (j:=2) D.eq (by decide : 0+2≤3) hz.symm
  simp only [GapMid.pw,List.replicate_zero,List.flatten_nil,List.append_nil] at shortZ
  have cz : Pre++Pat Y w 2 <+: Z := ⟨rest,shortZ.symm⟩
  have share := common_seg cz (show Pre++Pat Y w 2 <+: A from ⟨_,ha⟩)
    (b:=P.length+u.length) (le_refl (Pre++Pat Y w 2).length)
  have y := D.ypos
  have wle := D.w_le
  have two : (Pre++Pat Y w 2).length≤(Pre++Pat Y w 3).length := by simp only [List.length_append,length_pat];omega
  have sa := share ▸ sh.infix (seg_sub Z (le_refl (P.length+u.length)) two)
  obtain ⟨l,s,pow⟩ := D.pow
  let F := Y++l
  let X := Pre++F++GapMid.pw a 12
  have sep : C.Sep F := by
    apply sep_mono (Blk.sep_of_pow (C:=ctxR T) (show C.S≤C.τ from le_rfl) D.root (G₀:=l) (G₁:=s))
    change l++_++s <:+: Y++l
    rw [pow,D.eq];exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have xpre : X <+: Pre++Pat Y w 2 := by
    refine ⟨s++G++w,?_⟩
    have pat : Pat Y w 2=Y++Y++w := by simp [Pat,GapMid.pw,List.append_assoc]
    rw [pat]
    change (Pre++(Y++l)++(List.replicate 12 a).flatten)++(s++G++w)=_
    conv_rhs => rw [show Y++Y++w=Y++(w++G)++w by nth_rw 2 [D.eq]]
    rw [←pow];simp only [List.append_assoc,ctxR_τ]
  obtain ⟨R,ez⟩ := xpre.trans cz
  obtain ⟨R',ea⟩ := xpre.trans (show Pre++Pat Y w 2 <+: A from ⟨_,ha⟩)
  have pos := (K.ax.root_primitive a D.root).length_pos
  have Xlen : X.length=Pre.length+Y.length+l.length+12*a.length := by simp only [X,F,List.length_append,length_pw];omega
  have plen := congrArg List.length pow
  simp only [List.length_append,length_flatten_replicate,ctxR_τ] at plen
  have hguard := turn.1
  rw [←ez] at hguard
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hguard (by omega)
  rw [ea] at og
  have hs := shared_guard_end T hn (R:=R) (R':=R') (X:=X) rfl sep D.root (ez.symm ▸ H) (ea.symm ▸ HA) hguard bf
  rw [ez,ea] at hs
  obtain ⟨W,U,V,shared⟩ := hs
  apply one_sided_decision K.ax H HA (thr_ok (by decide : 4≤12) (by omega : 32*12+14≤n)).1
    turn.1 og shared _ _ fixed turn.2
  · intro q succ
    obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
    have far := successor_far T (j:=2) K.ax D hz.symm turn.1 bf sh ov lt
    have sp : C.Sep (GapMid.pw a 12) :=
      ⟨_,a,D.root,⟨12,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw];exact le_rfl⟩
    exact pair_across K (by change 4*12+12+2≤63;decide) (ctxR_can_winv T) (ctxR_tri_winv T)
      ez.symm (X:=X) rfl sep sp H ⟨P,S,turn.1,rfl⟩ ov bf (by omega) succ
  · intro q succ
    obtain ⟨v,ov⟩ := OccAt.of_label K.ax HA (succOf_mem _ succ)
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
    have far := successor_far T (j:=1) K.ax D ha.symm og bf sa ov lt
    have qe := ov.end_le
    have sep' := sep_win (show C.S≤C.τ from le_rfl) D (i:=0) (by decide : 0≤2) ha.symm
      (lo:=P.length+u.length) (by omega) (hi':=q) (by omega) (by omega)
    obtain ⟨Q,Sq,oq,rfl⟩ := ov
    obtain ⟨_,x,k₀,y₀,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax HA og
    obtain ⟨_,x',k',y',b',ev,ov⟩ := TState.ofWord_occ_of_long K.ax HA oq
    rw [eu] at sep'
    exact (TState.sep_inert_kept K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax HA)
      (TState.ofWord_nodup K.ax HA) succ ou ov sep' (h71_gap_split K.ax HA ou ov (by rw [←eu];omega))).1

end BurnsideOdd.Sp12U
