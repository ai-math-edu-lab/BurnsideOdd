import BurnsideOdd.Tau10.UnpreparedAndEmpty_overlap

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RowConstruction WindowBranches L510

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def AnchoredRead (a : Layout w) (r : Bool) : Prop :=
  let C := ctxR s.val
  let A := beforeTail a (!r)
  let W := a.operand (!r)
  ∃ Q u R d c b U, C.LongOcc 53 W Q u R ∧ d∈C.Root ∧ FracPower d u ∧
    Q.length<a.armOrigin (!r) ∧ c∈C.Root ∧ W=A++b++U ∧ C.MaxOcc A b U ∧ FracPower c b ∧ FracPower c (if r then FreeGroup.invRev w.mark else w.mark) ∧
    let j := Q.length+u.length-A.length
    u.length<31*d.length+(a.arm (!r)).size+j ∧
      seg W (a.armOrigin (!r)) (armPrefix a (!r)).length <:+: u ∧
      10*d.length<j ∧ j<11*d.length ∧ 9*d.length<c.length ∧ c.length<10*d.length ∧
      FracPower d (b.take j) ∧ FracPower c (b.take j) ∧ j<b.length

theorem anchored_read (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    {r : Bool} (site : UDonor row.a r) (anch : ¬row.a.clipped (!r)) (gv : VisibleGuard row.a r) :
    AnchoredRead row.a r := by
  let o := !r
  let W := row.a.operand o
  let A := beforeTail row.a o
  let C := ctxR s.val
  let D := donorSide row.a o
  let L := armPrefix row.a o
  have K := ctxR_std s.val (by decide) (by omega)
  obtain ⟨G,g,S,T,q,u,on,guard,bf,side,su,⟨Q,R,oc,idx⟩,early⟩ := visible_entrant odd floor row site anch gv
  obtain ⟨c,hc,mm,d,U,v,Y,pd,mx,many,tw,proper,turn,vlen,_,mY,bare,_⟩ := unprepared_ray_line odd floor row r site
  let b := GapMid.pw c mm++d
  obtain ⟨t,ht,f,big⟩ := oc.2.2
  have fc : FracPower c b := fracPower_block mm pd
  have sp := (unprepared_data row).2
  obtain ⟨slots,_,aw,bw,tri,_⟩ := sp
  have part : A=L++D := by cases r <;> simp [A,L,D,o,beforeTail,armPrefix,donorSide,slots,FreeGroup.invRev_append]
  let tail := (s.val.dec (k+1) row.a.ops.A row.a.ops.B).X
  have word : W=A++tail := by
    cases r
    · change FreeGroup.invRev row.a.ops.B=_
      rw [bw];simp only [A,o,Bool.not_false,beforeTail,ite_true,FreeGroup.invRev_append,FreeGroup.invRev_invRev,tail,List.append_assoc]
    · exact aw
  have form : W=A++b++U := by rw [word,show tail=b++U from tw];simp only [List.append_assoc]
  have sd : S47.Short C 10 D := by
    cases r
    · simpa only [C,D,donorSide,o,Bool.not_false,ite_true,ctxR_S,ctxR_winv] using
        LayLarge.short_winv s.val K.ax (S47.side_short K.ax ⟨_,_,_,tri,Or.inr (Or.inl rfl)⟩)
    · exact S47.side_short K.ax ⟨_,_,_,tri,Or.inl rfl⟩
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have live := live_pair row.a (ar.symm.trans (unprepared_tally row).2.1)
  have edge := arm_edge row.a live o
  have cut := (frame_cut row.a o anch (live _)).2
  let cut₀ := outsideCut row.a o
  have cp : cut₀≤L.length := by change outsideCut row.a o≤(armPrefix row.a o).length;omega
  have band := band_twelve row.a floor row.hypotheses.1 o true (live _)
  change S47.Short C 12 (seg W (row.a.armOrigin o) _) at band
  rw [←edge,cut] at band
  have sa : seg W L.length A.length=D := by
    have eW : W=L++D++tail := by rw [word,part]
    simpa only [part,List.length_append] using GapMid.seg_eq eW
  have la : L.length≤A.length := by rw [part,List.length_append];omega
  have fits : A.length≤W.length := word ▸ (List.prefix_append A tail).length_le
  have endZ : G.length+g.length≤cut₀ := bf
  have both := arm_prefixes row.a o
  have sh : S47.Short C 10 (seg W (G.length+g.length) cut₀) :=
    (Sp12U.common_seg (b:=G.length+g.length) both.1 both.2 cp) ▸ side
  have seg32 := sh.append (band.append sd)
  rw [←sa] at seg32
  change S47.Short C 32 (seg W (G.length+g.length) cut₀++(seg W cut₀ L.length++seg W L.length A.length)) at seg32
  rw [seg_append W cp la fits,seg_append W endZ (cp.trans la) fits] at seg32
  have can : W∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact inverse_fixed row.a odd floor
    · exact row.a.ops.fixedA
  obtain ⟨H,_⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data s.val _ s.property.1 odd (by decide) floor can
  have ord := ofWord_succOf_lt _ (TState.ofWord_sorted K.ax H) su
  change q<row.a.armOrigin o at early
  have qA : Q.length<A.length := idx.trans_lt (early.trans_le (cut ▸ cp.trans la))
  have cv := turn.compl.resolve_right (fun hi => by
    have len := hi.length
    have pos := (K.ax.root_primitive _ hc).length_pos
    have fl := Nat.mul_le_mul_right c.length floor
    change (GapMid.pw c 80++d).length=n*c.length+_ at len
    simp only [List.length_append,GapMid.length_pw] at len
    omega)
  have vp : v <+: GapMid.pw (winv (ctxR s.val).inv c) n := ⟨_,cv.append_winv⟩
  rw [ctxR_winv] at vp
  have invY : FracPower (FreeGroup.invRev c) (FreeGroup.invRev Y) :=
    ⟨n,bare.isInfix.trans vp.isInfix⟩
  have onMark := S47.frac_sub (show FracPower c Y by simpa using fracPower_invRev invY) mY
  let j := Q.length+u.length-A.length
  have costs := entrant_periods K.ax guard oc (by omega) qA (endZ.trans (cp.trans la)) seg32 ht f big form mx hc fc
    (by simp only [b,List.length_append,GapMid.length_pw];exact (Nat.mul_le_mul_right _ many).trans (Nat.le_add_right ..))
  obtain ⟨groot,hg,fg,_⟩ := guard.2.2
  have over := K.ax.occ_overlap (guard.1.symm.trans oc.1) guard.2.1 hg fg oc.2.1 ht f (by omega)
  change G.length+g.length<Q.length+11*min groot.length t.length at over
  have ov := Nat.min_le_right groot.length t.length
  have deep : 10*t.length<j := costs.1
  have readU : FracPower t (seg W Q.length (Q.length+u.length)) := by rw [GapMid.seg_eq oc.1];exact f
  let x := max Q.length (G.length+g.length)
  have xs : S47.Short C 10 (seg W x cut₀) := sh.infix (seg_sub W (Nat.le_max_right ..) le_rfl)
  have xcost := piece K.ax ht readU rfl xs (Nat.le_max_left ..) (cp.trans (la.trans fits))
  have dcost := piece K.ax ht readU sa sd (by
    change Q.length≤L.length
    rw [idx];exact early.le.trans (cut ▸ cp)) fits
  have rightEnd : A.length≤Q.length+u.length := by dsimp [j] at deep;omega
  have segment : seg W (row.a.armOrigin o) L.length <:+: u := by
    rw [←GapMid.seg_eq oc.1]
    apply seg_sub W (idx ▸ early.le) (la.trans rightEnd)
  refine ⟨Q,u,R,t,c,b,U,oc,ht,f,idx ▸ early,hc,form,mx,fc,onMark,?_,segment,costs⟩
  change u.length<31*t.length+(row.a.arm o).size+j
  change L.length=row.a.armOrigin o+_ at edge
  change row.a.armOrigin o=cut₀ at cut
  dsimp only [j,x] at *
  omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
