import BurnsideOdd.Sp12UFinish

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace BurnsideOdd.WindowPrefix

open RankCtx RankR Ind S71 S71b S71c S71d L510 Thin GapMid Sp12X Sp12U

section Entry

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem guard_entry_bound10 {W u v f : Wd m} {p b K t : ℕ} (ax : (ctxR T).Axioms)
    (guard : OccAt (ctxR T) 53 W p u) (occ : OccAt (ctxR T) 53 W b v)
    (hb : p<b) (hf : f ∈ (ctxR T).Root) (frac : FracPower f v)
    (short : S47.Short (ctxR T) t (win W (p+u.length) (K-(p+u.length))))
    (hend : b+v.length ≤ K) (hK : K ≤ W.length) : v.length < (11+t)*f.length := by
  obtain ⟨g,hg,fg,_⟩ := guard.root
  have overlap := guard.overlap ax occ hb hg fg hf frac
  rw [ctxR_τ] at overlap
  have minle := Nat.mul_le_mul_left 11 (Nat.min_le_right g.length f.length)
  have after := guard.lt_end ax (by change 11≤53;decide) occ hb
  let j := max b (p+u.length)
  let e := b+v.length
  have sub := win_sub W (i:=p+u.length) (l:=K-(p+u.length)) (j:=j) (m:=e-j)
    (by dsimp [j];omega) (by dsimp [j,e];omega) (by omega)
  have sv := win_sub W (i:=b) (l:=v.length) (j:=j) (m:=e-j)
    (by dsimp [j];omega) (by dsimp [j,e];omega) occ.end_le
  rw [occ.win] at sv
  have lt := short f hf _ sub (S47.frac_sub frac sv)
  rw [win_length (by dsimp [j,e];omega)] at lt
  rw [Nat.add_mul]
  dsimp [j,e] at lt
  omega

end Entry

theorem shared_guard_end10 {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 10)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (H : (ctxR T).WordHyp 53 (X++R)) (H' : (ctxR T).WordHyp 53 (X++R'))
    (hl : (ctxR T).LongOcc 53 (X++R) P u S) (hu : P.length+u.length ≤ U.length) :
    ∃ W J J', SharedEnd ((TState.ofWord (ctxR T) 53 (X++R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 53 (X++R')).sys (ctxR T)) W J J' P.length := by
  classical
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have fl : U.length<X.length := by
    have pos := (K.ax.root_primitive d hd).length_pos
    rw [eq]; simp only [List.length_append,length_pw]; omega
  let z := P.length
  have hguard : OccAt C 53 (X++R) z u := ⟨P,S,hl,rfl⟩
  have zm := hguard.mem_labels K.ax H
  have ez : EndIn C 53 (X++R) X z := by
    refine ⟨u,S,?_,lt_of_le_of_lt hu fl⟩
    have e : (X++R).take z=P := by rw [hl.1,List.append_assoc,List.take_left]
    rwa [e]
  obtain ⟨V,A,B,l₁,l₂,inV⟩ := longStarts_split (R':=R') ez
  let W := V++[z]
  have e₁ : (TState.ofWord C 53 (X++R)).labels=W++A := by
    rw [TState.ofWord_labels K.ax H,l₁]; simp [W]
  have e₂ : (TState.ofWord C 53 (X++R')).labels=W++B := by
    rw [TState.ofWord_labels K.ax H',l₂]; simp [W]
  have zW : z ∈ W := by simp [W]
  have bounds (i) (hi : i ∈ W) : i ≤ z ∧ EndIn C 53 (X++R) X i ∧ EndIn C 53 (X++R') X i := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨lt,a,b⟩ := inV _ hi; exact ⟨lt.le,a,b⟩
    · obtain rfl := List.mem_singleton.mp hi; exact ⟨le_rfl,ez,ez.transfer⟩
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have side : SideEqOn ((TState.ofWord C 53 (X++R)).sys C) ((TState.ofWord C 53 (X++R')).sys C) (· ∈ W) := by
    have sim := psim_ofWord K.ax H H'
    have sim' := psim_ofWord K.ax H' H
    have D₁ (i) (hi : i ∈ W) := inX_of_endIn K.ax H (bounds _ hi).2.1
    have D₂ (i) (hi : i ∈ W) := inX_of_endIn K.ax H' (bounds _ hi).2.2
    obtain ⟨P₀,x,k₀,y,S₀,b₀,o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
    obtain ⟨_,x',k',y',S₁,b',o',eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
    obtain ⟨pz,long⟩ := TState.ofWord_occ K.ax H o
    obtain ⟨_,long'⟩ := TState.ofWord_occ K.ax H' o'
    have ov : OccAt C 53 (X++R) z (x++k₀++y) := ⟨P₀,S₀,long,pz⟩
    have hle : z+(x++k₀++y).length ≤ U.length := by rw [ov.unique hguard];exact hu
    let endz := z+(x++k₀++y).length
    let N := U.drop endz ++ F
    have sf : C.Sep N := sep_mono sep (List.suffix_append _ _).isInfix
    have rest (J : Wd m) : (X++J).drop endz=(N++[])++GapMid.pw d 10++J := by
      rw [eq]; simp only [List.append_assoc,List.append_nil,N]
      rw [List.drop_append_of_le_length (show endz ≤ U.length from hle)]
    have ss {J S₂ t : Wd m} (hw : X++J=P₀++t++S₂) (et : t=x++k₀++y) :
        S₂=(N++[])++GapMid.pw d 10++J := by
      have e : (P₀++t).length=endz := by simp [endz,et,pz]
      have := rest J; rwa [hw,← e,List.drop_left] at this
    have sb₁ := ss long.1 rfl
    have sb₂ := ss long'.1 eu.symm
    have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord C 53 (X++J)).labels.Pairwise (· < ·))
        (l : (TState.ofWord C 53 (X++J)).labels=W++tail) (i) (hi : i∈W) (ne : i≠z) :
        Before i z (TState.ofWord C 53 (X++J)).labels :=
      (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
        (lt_of_le_of_ne (bounds _ hi).1 ne)
    intro ρ nd sub i hi v₀ b
    constructor
    · exact side_dir K le_rfl (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
        (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
        (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) o o' hd sf sb₁ sb₂ nd sub hi
    · exact side_dir K le_rfl (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
        (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
        (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) o' o hd sf sb₂ sb₁ nd sub hi
  refine ⟨W,A,B,H.sysAx K.ax,H'.sysAx K.ax,e₁,e₂,side,zW,?_⟩
  cases hs : succOf z W with
  | none => rfl
  | some q =>
    rw [e₁] at ord₁
    have lt := ofWord_succOf_lt _ (List.pairwise_append.mp ord₁).1 hs
    have le := (bounds q (succOf_mem _ hs)).1
    omega

section Three

open RunCls Loc4 Inert

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem successor_far10 {Z Pre Y w G a P u S R : Wd m} {j f : ℕ} {v : Wd m}
    (ax : (ctxR T).Axioms) (D : PatD (ctxR T) Y w G a)
    (frame : Z=Pre++Pat Y w (j+1)++R) (guard : (ctxR T).LongOcc 53 Z P u S)
    (afterG : P.length+u.length≤Pre.length)
    (sh : S47.Short (ctxR T) 22 (seg Z (P.length+u.length) (Pre++Pat Y w (j+1)).length))
    (occ : OccAt (ctxR T) 53 Z f v) (lt : P.length<f) : Pre.length+j*Y.length<f := by
  have sz : (Pre++Pat Y w (j+1)).length=Pre.length+j*Y.length+Y.length+w.length := by
    rw [List.length_append,length_pat,Nat.succ_mul];omega
  have wl := D.t_le
  have wle := D.w_le
  obtain ⟨c,hc,fc,big⟩ := occ.root
  by_cases ends : f+v.length≤(Pre++Pat Y w (j+1)).length
  · rw [L718.seg_eq_win] at sh
    have g : OccAt (ctxR T) 53 Z P.length u := ⟨P,S,guard,rfl⟩
    have := guard_entry_bound10 T ax g occ lt hc fc sh ends (by rw [frame];exact (List.prefix_append _ _).length_le)
    omega
  have start : Pre.length≤f := by
    by_contra! e
    have := Loc4.occ_leftK ax D (by omega : 1≤j+1) frame occ e.le
    omega
  have h := occ_rightK ax D frame occ start (by rw [Nat.succ_mul];omega)
  rw [Nat.succ_mul] at h
  omega

open private pair_across from BurnsideOdd.Sp12XTwoSep in
theorem three_guard10 {Z A Pre Y w G a P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (D : PatD (ctxR T) Y w G a) (pz : Pre++Pat Y w 3 <+: Z) (pa : Pre++Pat Y w 2 <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤Pre.length)
    (sh : S47.Short (ctxR T) 22 (seg Z (P.length+u.length) (Pre++Pat Y w 3).length)) : False := by
  classical
  let := fbOrd m
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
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
  let X := Pre++F++GapMid.pw a 10
  have sep : C.Sep F := by
    apply sep_mono (Blk.sep_of_pow (C:=ctxR T) (show C.S≤C.τ from le_rfl) D.root (G₀:=l) (G₁:=s))
    change l++_++s <:+: Y++l
    rw [pow,D.eq];exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have xpre : X <+: Pre++Pat Y w 2 := by
    refine ⟨s++G++w,?_⟩
    have pat : Pat Y w 2=Y++Y++w := by simp [Pat,GapMid.pw,List.append_assoc]
    rw [pat]
    change (Pre++(Y++l)++(List.replicate 10 a).flatten)++(s++G++w)=_
    conv_rhs => rw [show Y++Y++w=Y++(w++G)++w by nth_rw 2 [D.eq]]
    rw [←pow];simp only [List.append_assoc,ctxR_τ]
  obtain ⟨R,ez⟩ := xpre.trans cz
  obtain ⟨R',ea⟩ := xpre.trans (show Pre++Pat Y w 2 <+: A from ⟨_,ha⟩)
  have pos := (K.ax.root_primitive a D.root).length_pos
  have Xlen : X.length=Pre.length+Y.length+l.length+10*a.length := by simp only [X,F,List.length_append,length_pw];omega
  have plen := congrArg List.length pow
  simp only [List.length_append,length_flatten_replicate,ctxR_τ] at plen
  have hguard := turn.1
  rw [←ez] at hguard
  obtain ⟨S',og⟩ := L519.longOcc_common_prefix (R':=R') hguard (by omega)
  rw [ea] at og
  have hs := shared_guard_end10 T hn (R:=R) (R':=R') (X:=X) rfl sep D.root (ez.symm ▸ H) (ea.symm ▸ HA) hguard bf
  rw [ez,ea] at hs
  obtain ⟨W,U,V,shared⟩ := hs
  apply one_sided_decision K.ax H HA (thr_ok (by decide : 4≤10) (by omega : 32*10+14≤n)).1
    turn.1 og shared _ _ fixed turn.2
  · intro q succ
    obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
    have far := successor_far10 T (j:=2) K.ax D hz.symm turn.1 bf sh ov lt
    have sp : C.Sep (GapMid.pw a 10) :=
      ⟨_,a,D.root,⟨10,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw];exact le_rfl⟩
    exact pair_across K (by change 4*10+10+2≤53;decide) (ctxR_can_winv T) (ctxR_tri_winv T)
      ez.symm (X:=X) rfl sep sp H ⟨P,S,turn.1,rfl⟩ ov bf (by omega) succ
  · intro q succ
    obtain ⟨v,ov⟩ := OccAt.of_label K.ax HA (succOf_mem _ succ)
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
    have far := successor_far10 T (j:=1) K.ax D ha.symm og bf sa ov lt
    have qe := ov.end_le
    have sep' := sep_win (show C.S≤C.τ from le_rfl) D (i:=0) (by decide : 0≤2) ha.symm
      (lo:=P.length+u.length) (by omega) (hi':=q) (by omega) (by omega)
    obtain ⟨Q,Sq,oq,rfl⟩ := ov
    obtain ⟨_,x,k₀,y₀,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax HA og
    obtain ⟨_,x',k',y',b',ev,ov⟩ := TState.ofWord_occ_of_long K.ax HA oq
    rw [eu] at sep'
    exact (TState.sep_inert_kept K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax HA)
      (TState.ofWord_nodup K.ax HA) succ ou ov sep' (h71_gap_split K.ax HA ou ov (by rw [←eu];omega))).1

end Three

section Orient

open RunCls Loc4 Sp12C Sp12D

theorem oriented_three10 {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    {Z A L Y w G a P u S : Wd m} {raw p far : ℕ}
    (D : PatD (ctxR T) Y w G a) (sp : seg Z p (p+(Pat Y w 3).length)=Pat Y w 3)
    (lz : L <+: Z) (la : L <+: A) (three : p+(Pat Y w 2).length≤L.length)
    (rp : raw≤p) (four : p+(Pat Y w 3).length≤far) (bound : far≤Z.length)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤raw)
    (side : S47.Short (ctxR T) 10 (seg Z (P.length+u.length) raw))
    (band : S47.Short (ctxR T) 12 (seg Z raw far)) : False := by
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  have eq := L718.eq_of_seg sp (four.trans bound)
  have pre : Z.take p++Pat Y w 3 <+: Z := ⟨_,eq.symm⟩
  obtain ⟨R,split⟩ := Inert.pat_window (i:=0) (j:=2) D.eq (by decide : 0+2≤3) eq
  simp only [GapMid.pw,List.replicate_zero,List.flatten_nil,List.append_nil] at split
  have pre' : Z.take p++Pat Y w 2 <+: Z := ⟨_,split.symm⟩
  have pa := (List.prefix_of_prefix_length_le pre' lz (by rw [List.length_append,ts];exact three)).trans la
  apply three_guard10 T spec odd hn D pre pa scan can turn (by rw [ts];omega)
  rw [List.length_append,ts,←seg_append Z bf (by omega) (by omega)]
  exact side.append (band.infix (seg_sub Z le_rfl four))

end Orient

end BurnsideOdd.WindowPrefix
