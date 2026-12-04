import BurnsideOdd.Sp12PLocal

namespace BurnsideOdd.Sp12P
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Loc4 Sp12X Sp12E Sp12U
open L510 Thin Inert
variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
open private pair_across from BurnsideOdd.Sp12XTwoSep in
theorem two_mark_successor {Z A Pre Y w G a P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (D : PatD (ctxR T) Y w G a) (pz : Pre++Pat Y w 3 <+: Z) (pa : Pre++Pat Y w 1 <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤Pre.length)
    (sh : S47.Short (ctxR T) 26 (seg Z (P.length+u.length) (Pre++Pat Y w 3).length)) : ∃ b v, OccAt (ctxR T) 63 A b v ∧ P.length<b ∧ b<Pre.length+w.length := by
  classical
  let := fbOrd m
  let C := ctxR T
  have K := ctxR_std T (by decide) (by omega)
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-137+88≤n;linarith) scan
  obtain ⟨HA,fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  obtain ⟨r,hz⟩ := pz
  obtain ⟨t,ha⟩ := pa
  obtain ⟨rest,shortZ⟩ := Inert.pat_window (Pre:=Pre) (i:=0) (j:=1) D.eq (by decide : 0+1≤3) hz.symm
  simp only [GapMid.pw,List.replicate_zero,List.flatten_nil,List.append_nil] at shortZ
  have cz : Pre++Pat Y w 1 <+: Z := ⟨rest,shortZ.symm⟩
  obtain ⟨l,s,pow⟩ := D.pow
  let F := Y++l
  let X := Pre++F++GapMid.pw a 12
  have sep : C.Sep F := by
    apply sep_mono (Blk.sep_of_pow (C:=ctxR T) (show C.S≤C.τ from le_rfl) D.root (G₀:=l) (G₁:=s))
    change l++_++s <:+: Y++l
    rw [pow,D.eq];exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have xpre : X <+: Pre++Pat Y w 1 := by
    refine ⟨s,?_⟩
    change (Pre++(Y++l)++(List.replicate 12 a).flatten)++s=Pre++Pat Y w 1
    simp only [Pat,GapMid.pw,List.replicate_one,List.flatten_cons,List.flatten_nil,List.append_nil,←pow,List.append_assoc,ctxR_τ]
  obtain ⟨R,ez⟩ := xpre.trans cz
  obtain ⟨R',ea⟩ := xpre.trans (show Pre++Pat Y w 1 <+: A from ⟨_,ha⟩)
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
  by_contra! none
  apply one_sided_decision K.ax H HA (thr_ok (by decide : 4≤12) (by omega : 32*12+14≤n)).1
    turn.1 og shared _ _ fixed turn.2
  · intro q succ
    obtain ⟨v,ov⟩ := OccAt.of_label K.ax H (succOf_mem _ succ)
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) succ
    have far := successor_far T (j:=2) K.ax D hz.symm turn.1 bf sh ov lt
    have sp : C.Sep (GapMid.pw a 12) :=
      ⟨_,a,D.root,⟨12,List.infix_refl _⟩,List.infix_refl _,by rw [length_pw];exact le_rfl⟩
    exact pair_across K (by change 4*12+12+2≤63;decide) (ctxR_can_winv T) (ctxR_tri_winv T)
      ez.symm (X:=X) rfl sep sp H ⟨P,S,turn.1,rfl⟩ ov bf (by have := D.w_le;omega) succ
  · intro q succ
    obtain ⟨v,ov⟩ := OccAt.of_label K.ax HA (succOf_mem _ succ)
    have lt := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax HA) succ
    have far := none q v ov lt
    have qe := ov.end_le
    have sep' := sep_win (show C.S≤C.τ from le_rfl) D (i:=0) (by decide : 0≤1) ha.symm
      (lo:=P.length+u.length) (by omega) (hi':=q) (by omega) (by omega)
    obtain ⟨Q,Sq,oq,rfl⟩ := ov
    obtain ⟨_,x,k₀,y₀,b,eu,ou⟩ := TState.ofWord_occ_of_long K.ax HA og
    obtain ⟨_,x',k',y',b',ev,ov⟩ := TState.ofWord_occ_of_long K.ax HA oq
    rw [eu] at sep'
    exact (TState.sep_inert_kept K.ax K.S1 K.Sle K.τS (TState.ofWord_invG K.ax HA)
      (TState.ofWord_nodup K.ax HA) succ ou ov sep' (h71_gap_split K.ax HA ou ov (by rw [←eu];omega))).1

theorem anchored_high {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    {Z A L Y w G a P u S : Wd m} {p raw far : ℕ}
    (D : PatD (ctxR T) Y w G a) (four : seg Z p (p+(Pat Y w 3).length)=Pat Y w 3)
    (pz : p+(Pat Y w 3).length≤far) (fz : far≤Z.length)
    (lz : L <+: Z) (la : L <+: A) (pair : p+(Pat Y w 1).length≤L.length)
    (visible : L.length≤far) (rp : raw≤p)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length+u.length≤raw)
    (side : S47.Short (ctxR T) 12 (seg Z (P.length+u.length) raw))
    (band : S47.Short (ctxR T) 14 (seg Z raw far)) :
    ∃ b v, OccAt (ctxR T) 63 A b v ∧ raw≤b ∧ b<L.length ∧ L.length<b+v.length ∧ w <:+: v := by
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  have ez := L718.eq_of_seg four (pz.trans fz)
  have pre : Z.take p++Pat Y w 3 <+: Z := ⟨_,ez.symm⟩
  obtain ⟨rest,sp⟩ := Inert.pat_window (i:=0) (j:=1) D.eq (by decide : 0+1≤3) ez
  simp only [GapMid.pw,List.replicate_zero,List.flatten_nil,List.append_nil] at sp
  have pr : Z.take p++Pat Y w 1 <+: Z := ⟨rest,sp.symm⟩
  have pa := (List.prefix_of_prefix_length_le pr lz (by rwa [List.length_append,ts])).trans la
  have full : S47.Short (ctxR T) 26 (seg Z (P.length+u.length) far) := by
    rw [←seg_append Z bf (by omega) fz];exact side.append band
  obtain ⟨b,v,oc,after,early⟩ := two_mark_successor T spec odd hn D pre pa scan can turn
    (by rw [ts];omega) (full.infix (seg_sub _ le_rfl (by rwa [List.length_append,ts])))
  rw [ts] at early
  have len := length_pat Y w 1
  simp only [Nat.one_mul] at len
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have og : ∃ S', (ctxR T).LongOcc 63 A P u S' := by
    obtain ⟨t,zt⟩ := lz
    obtain ⟨t',at'⟩ := la
    have orig := turn.1
    rw [←zt] at orig
    rw [←at'];exact L519.longOcc_common_prefix orig (by have := D.ypos;omega)
  obtain ⟨S',og⟩ := og
  have ends : L.length<b+v.length := by
    by_contra! bad
    have sh := full.infix (seg_sub Z (le_refl (P.length+u.length)) visible)
    rw [common_seg lz la le_rfl,L718.seg_eq_win] at sh
    have := guard_entry_bound T ax ⟨P,S',og,rfl⟩ oc after hc fc sh bad la.length_le
    omega
  have sub {i e : ℕ} (l : b ≤ i) (h : e≤b+v.length) (ie : i ≤ e) : seg A i e <:+: v := by
    rw [L718.seg_eq_win,←oc.win];exact win_sub A l (by omega) oc.end_le
  obtain ⟨tail,word⟩ := pa
  have pat := GapMid.seg_eq word.symm
  rw [ts] at pat
  have pb : p<b := by
    by_contra! bad
    apply not_fraction ax D (by decide : 1≤1) hc
    rw [←pat];exact S47.frac_sub fc (sub bad (by omega) (by omega))
  have word' : A=(Z.take p++Y)++w++tail := by simpa [Pat,GapMid.pw,List.append_assoc] using word.symm
  have second := GapMid.seg_eq word'
  rw [List.length_append,ts] at second
  refine ⟨b,v,oc,by omega,by have := D.w_le;omega,ends,?_⟩
  rw [←second];exact sub (by have := D.w_le;omega) (by omega) (by omega)

theorem clipped_high {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    {Z A L Y w G a P u S : Wd m} {p near far K j : ℕ}
    (pat : PatD (ctxR T) Y w G a) (span : seg Z p (p+(Pat Y w K).length)=Pat Y w K)
    (lz : L <+: Z) (la : L <+: A) (room : p+(Pat Y w K).length≤L.length)
    (np : near≤p) (lf : L.length≤far) (fz : far≤Z.length)
    (band : S47.Short (ctxR T) 14 (seg Z near far))
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (bf : P.length≤p)
    (index : j+2=K) (outer : 2≤j ∨ (1≤j ∧ ∀ c∈(ctxR T).Root, ¬FracPower c (seg Z near (p+w.length))))
    (block : ∀ c∈(ctxR T).Root, ¬FracPower c (seg Z L.length far)) :
    ∃ b v, OccAt (ctxR T) 63 A b v ∧ near≤b ∧ b<L.length ∧ L.length<b+v.length ∧ w <:+: v := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨pz,pa⟩ := shared_span lz la room span
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  obtain ⟨W,word,b,v,oc,bl,eh⟩ := pair_hit T spec odd hn pat (by omega : j+1≤K) pz pa scan can turn (by rw [ts];omega)
  rw [ts,Nat.succ_mul] at bl
  rw [ts] at eh
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have same : L <+: W ∧ Z.take p++Pat Y w K <+: W := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at word
    rcases word with rfl|rfl
    · exact ⟨lz,pz⟩
    · exact ⟨la,pa⟩
  obtain ⟨rest,eq⟩ := same.2
  have len := length_pat Y w K
  have wy := pat.w_le
  have wl := pat.t_le
  have yp := pat.ypos
  have idx : K*Y.length=j*Y.length+2*Y.length := by rw [←index,Nat.add_mul]
  have back : near≤b := by
    by_contra! early
    have stop := Loc4.occ_leftK ax pat (by omega : 1≤K) eq.symm oc (by rw [ts];omega)
    rw [ts] at stop
    rcases outer with two|⟨one,no⟩
    · have := Nat.mul_le_mul_right Y.length two;omega
    · have := Nat.mul_le_mul_right Y.length one
      apply no c hc
      rw [common_seg lz same.1 (by omega : p+w.length≤L.length)]
      exact occ_segment oc fc (by omega) (by omega) (by omega)
  have start : b<L.length := by omega
  have not_short {D : ℕ} (s : S47.Short (ctxR T) 14 (seg W near D)) (e : b+v.length≤D) : False := by
    have sh := s.infix (seg_sub W back e)
    rw [L718.seg_eq_win,Nat.add_sub_cancel_left,oc.win] at sh
    have := sh c hc v (List.infix_refl _) fc;omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at word
  rcases word with rfl|rfl
  · exfalso
    by_cases e : b+v.length≤far
    · exact not_short band e
    · exact block c hc (occ_segment oc fc start.le (by omega) lf)
  · have enters : L.length<b+v.length := by
      by_contra! bad
      apply not_short _ bad
      rw [←common_seg lz la le_rfl];exact band.infix (seg_sub Z le_rfl lf)
    obtain ⟨r,atmark⟩ := Inert.pat_window (Pre:=Z.take p) (i:=K) (j:=0) pat.eq (by omega : K+0≤K) eq.symm
    rw [pat_zero] at atmark
    have last := GapMid.seg_eq atmark
    rw [List.length_append,ts,length_pw] at last
    refine ⟨b,v,oc,back,start,enters,?_⟩
    rw [←last,L718.seg_eq_win,←oc.win]
    apply win_sub _ (i:=b) (l:=v.length) _ _ oc.end_le <;> omega

end BurnsideOdd.Sp12P
