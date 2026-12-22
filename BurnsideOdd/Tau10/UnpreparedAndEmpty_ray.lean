import BurnsideOdd.Tau10.UnpreparedAndEmpty_receiver
import BurnsideOdd.Tau10.RowConstruction_mixedcaps

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem inverse_prefix {α : Type*} {C : RankCtx α} (ax : C.Axioms)
    {b c Y u v : List α} (hb : b ∈ C.Root) (same : c.length=b.length)
    (ray : FracPower b (Y++c)) (hv : C.IsCompl c u v) (room : Y.length≤v.length) :
    winv C.inv Y <+: v := by
  obtain ⟨tail,word,rfl⟩ := hv
  have power : FracPower c (tail++c) := ⟨C.n+1,u,[],by
    rw [List.append_nil,←List.append_assoc,word,List.replicate_succ',List.flatten_append]
    simp⟩
  rw [winv_length] at room
  obtain ⟨Z,e⟩ := TurnProp.period_suffix ray power same.symm (ax.root_primitive _ hb).length_pos
    same.ge room
  exact ⟨winv C.inv Z,by rw [←e,winv_append]⟩

private theorem oriented_mark {p : Bool} (row : RealizedRow w p) {r i}
    (mi : i ∈ (row.a.arm r).marks w) :
    seg (row.a.operand r) (readerMark row.a r i).lo (readerMark row.a r i).hi =
    (if r then FreeGroup.invRev w.mark else w.mark) := by
  have ⟨gi,lo,hi⟩ := Finset.mem_filter.mp mi
  have pos := mark_pos w
  have h := arm_read row.a r true lo (by omega) hi
  simp only [ite_true,row.reads i gi] at h
  have co := mark_coords row.a r mi
  rw [co.2.1,co.1]
  change _ = _
  convert h.symm using 2 <;> cases r <;> simp only [offset,Bool.false_eq_true,ite_false,ite_true] <;> omega

def donorSide (a : Layout w) (r : Bool) : Wd m :=
  let d := s.val.dec (k+1) a.ops.A a.ops.B
  if r then FreeGroup.invRev d.D₂ else d.D₁

theorem unprepared_ray_incident (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false) (r : Bool)
    (site : UDonor row.a r) :
    let C := ctxR s.val
    let P := beforeTail row.a (!r)
    let T := (s.val.dec (k+1) row.a.ops.A row.a.ops.B).X
    ∃ c ∈ C.Root, ∃ m d U v Y,
      d <+: c ∧ C.MaxOcc P (GapMid.pw c m++d) U ∧ 31 ≤ m ∧ T=(GapMid.pw c m++d)++U ∧ d.length<c.length ∧
      TurnG C (P++(GapMid.pw c 80++d)++U) (C.can (P++v++U)) P (GapMid.pw c 80++d) U c v ∧
      (n-81)*c.length<v.length ∧ Y.length<22*c.length ∧
      (if r then FreeGroup.invRev w.mark else w.mark) <:+: Y ∧ FreeGroup.invRev Y <+: v ∧ Y <:+ beforeTail row.a r ∧
      ∃ F Y₀ j, j ∈ (row.a.arm r).marks w ∧ armPrefix row.a r=F++Y₀ ∧
        Y=Y₀++donorSide row.a r ∧ F.length ≤ (readerMark row.a r j).lo ∧
        (readerMark row.a r j).hi ≤ (armPrefix row.a r).length ∧
        (∃ i ∈ (row.a.arm r).marks w, (if r then i=j+1 else j=i+1) ∧ F.length<(readerMark row.a r i).hi) ∧
        ∃ A₀ A₁, Y₀=A₀++(if r then FreeGroup.invRev w.mark else w.mark)++A₁ ∧
          F.length+A₀.length=(readerMark row.a r j).lo := by
  let C := ctxR s.val
  let a := row.a
  let T := (s.val.dec (k+1) a.ops.A a.ops.B).X
  let H := beforeTail a r
  let B := a.operand r
  let L := armPrefix a r
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have sp := (unprepared_data row).2
  have reads := donor_reads a sp r site
  have denied : ¬Reads31 C (beforeTail a (!r)) T := by
    have clash := fixed_suffix a floor sp
    cases r
    · exact fun h => clash ⟨reads,h⟩
    · exact fun h => clash ⟨h,reads⟩
  obtain ⟨i,j,mj,mi,adj,_,F,u,S,b,jj,oc,hb,fr,_,before,pen,far,_,room,long,endp⟩ := site
  have cap := (unprepared_tally row).2.1
  have ar := congrArg (fun h : Tuple => h.2.2.1) row.counts
  have two : arms a=2 := ar.symm.trans cap
  have edge := arm_edge a (live_pair a two) r
  have ci := mark_coords a r mi
  have cj := mark_coords a r mj
  have ⟨ps,_,ae,be,tri,_⟩ := sp
  let dec := s.val.dec (k+1) a.ops.A a.ops.B
  have typ (z : Bool) : a.operand z=beforeTail a z++T := by
    cases z
    · exact ae
    · change FreeGroup.invRev a.ops.B=_
      rw [be]; simp only [beforeTail,T,a,FreeGroup.invRev_append,FreeGroup.invRev_invRev,ite_true,List.append_assoc]
  let D := donorSide a r
  obtain ⟨hd,sd⟩ : H=L++D ∧ S47.Short C 10 D := by
    cases r
    · exact ⟨by change _=a.p.near++_;rw [ps];rfl,S47.side_short ax ⟨_,_,_,tri,Or.inl rfl⟩⟩
    · refine ⟨?_,?_⟩
      · change FreeGroup.invRev (dec.D₂++w.right)=FreeGroup.invRev a.p.far++_
        rw [ps,FreeGroup.invRev_append];rfl
      · change S47.Short (ctxR s.val) 10 (FreeGroup.invRev dec.D₂)
        simpa only [ctxR_winv,ctxR_S] using LayLarge.short_winv s.val ax (S47.side_short ax ⟨_,_,_,tri,Or.inr (Or.inl rfl)⟩)
  have ord : B=H++T := typ r
  have size := congrArg List.length ord
  have hl := congrArg List.length hd
  simp only [List.length_append] at size hl
  change F.length+u.length=B.length-T.length+jj at endp
  change jj≤T.length at room
  change L.length=_ at edge
  change (readerMark a r i).lo < F.length at before
  change F.length < (readerMark a r i).hi at pen
  change F.length ≤ (readerMark a r j).lo at far
  have starts : F.length ≤ H.length := by omega
  have Fp : F <+: H := List.prefix_of_prefix_length_le
    ((List.prefix_append _ _).trans (List.prefix_append (F++u) S) |>.trans (oc.1 ▸ List.prefix_refl B))
    (ord ▸ List.prefix_append _ _) starts
  obtain ⟨Y,fy⟩ := Fp
  have yl := congrArg List.length fy
  rw [List.length_append] at yl
  have decomp : B=F++(Y++T.take jj)++T.drop jj := by
    rw [ord,←fy];simp only [List.append_assoc,List.take_append_drop]
  have lenT : (T.take jj).length=jj := by simpa [List.length_take] using Nat.min_eq_left room
  have ray : FracPower b (Y++T.take jj) := by
    apply S47.frac_sub fr
    rw [←GapMid.seg_eq oc.1,←GapMid.seg_eq decomp]
    apply seg_sub _ le_rfl
    rw [List.length_append,lenT]; omega
  have read := S47.frac_sub ray (List.suffix_append _ _).isInfix
  obtain ⟨c,hc,mm,d,U,sz,many,pre,proper,_,word,maxW⟩ :=
    receiver_line ax rfl denied hb room long read
  have W : a.operand (!r)=beforeTail a (!r)++(GapMid.pw c mm++d)++U := by
    rw [typ,word]; simp only [List.append_assoc]
  obtain ⟨v,turn,vl⟩ := receiver_turn ax rfl floor hc many pre proper
    (W ▸ operand_old a odd floor (!r)) maxW
  have cp : c <+: T.take jj := by
    have power : c <+: GapMid.pw c mm := by
      cases mm with
      | zero => omega
      | succ q => exact ⟨GapMid.pw c q,by simp [GapMid.pw,List.replicate_succ]⟩
    apply List.prefix_of_prefix_length_le (power.trans ((List.prefix_append _ _).trans ((word ▸ List.prefix_append _ _)))) (List.take_prefix ..)
    rw [lenT,sz];omega
  have sc := band_twelve a floor row.hypotheses.1 r true (live_pair a two r)
  have f : FracPower b (seg B F.length (F.length+u.length)) := by rw [GapMid.seg_eq oc.1];exact fr
  have cost := piece ax hb f (W:=seg B F.length L.length) rfl
    (S47.Short.infix sc (seg_sub _ (by omega) edge.le)) le_rfl (by omega)
  have total := piece ax hb f (GapMid.seg_eq (show B=L++D++T by rw [ord,hd])) sd (by omega) (by omega)
  have bound : Y.length<22*c.length := by rw [sz]; omega
  have sub : seg B (readerMark a r j).lo (readerMark a r j).hi <:+: Y := by
    have yw : B=F++Y++T := by rwa [fy]
    rw [←GapMid.seg_eq yw]; apply seg_sub _ far;omega
  have comp := turn.compl.resolve_right (fun hi => by
    have len := hi.length
    simp only [List.length_append,GapMid.length_pw] at len
    have := Nat.mul_le_mul_right c.length floor
    change _=n*c.length+_ at len;omega)
  obtain ⟨after,eq⟩ := cp
  have bare := inverse_prefix ax hb sz (S47.frac_sub ray (show Y++c <:+: Y++T.take jj by
    rw [←eq]; exact (show Y++c <+: Y++(c++after) from ⟨_,List.append_assoc ..⟩).isInfix)) comp (by
      have := Nat.mul_le_mul_right c.length floor
      change (n-81)*c.length<v.length at vl
      rw [Nat.sub_mul] at vl;omega)
  obtain ⟨Y₀,eqL⟩ := List.prefix_of_prefix_length_le (show F <+: H from ⟨Y,fy⟩) (hd ▸ List.prefix_append _ _) (by omega : F.length ≤ L.length)
  have yd : Y=Y₀++D := List.append_cancel_left (as:=F) (by rw [fy,hd,←eqL,List.append_assoc])
  let I := readerMark a r j
  have bw : B=F++Y₀++(D++T) := by rw [ord,hd,←eqL,List.append_assoc]
  have el := congrArg List.length eqL
  simp only [List.length_append] at el
  have hi : I.hi≤F.length+Y₀.length := by dsimp only [I];omega
  have lo : F.length≤I.lo := far
  have ordI : I.lo≤I.hi := by dsimp only [I];omega
  have mid := LayLarge.seg_mid' (P:=F) (X:=Y₀) (S:=D++T) (i:=I.lo-F.length) (j:=I.hi-F.length)
    (by omega) (by omega)
  rw [←bw,show F.length+(I.lo-F.length)=I.lo by omega,show F.length+(I.hi-F.length)=I.hi by omega] at mid
  have slice := mid.symm.trans (oriented_mark row mj)
  have pieces := GapMid.split3 Y₀ (i:=I.lo-F.length) (j:=I.hi-F.length) (by omega) (by omega)
  rw [slice] at pieces
  exact ⟨c,hc,mm,d,U,v,Y,pre,maxW,many,word,proper,turn,vl,bound,oriented_mark row mj ▸ sub,
    by simpa only [ctxR_winv] using bare,⟨F,fy⟩,F,Y₀,j,mj,eqL.symm,yd,far,by change (readerMark a r j).hi≤L.length;omega,⟨i,mi,adj,pen⟩,_,_,pieces,by rw [List.length_take];change _=I.lo;omega⟩

theorem unprepared_ray_line (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false) (r : Bool)
    (site : UDonor row.a r) :
    let C := ctxR s.val
    let P := beforeTail row.a (!r)
    let T := (s.val.dec (k+1) row.a.ops.A row.a.ops.B).X
    ∃ c ∈ C.Root, ∃ m d U v Y,
      d <+: c ∧ C.MaxOcc P (GapMid.pw c m++d) U ∧ 31 ≤ m ∧ T=(GapMid.pw c m++d)++U ∧ d.length<c.length ∧
      TurnG C (P++(GapMid.pw c 80++d)++U) (C.can (P++v++U)) P (GapMid.pw c 80++d) U c v ∧
      (n-81)*c.length<v.length ∧ Y.length<22*c.length ∧
      (if r then FreeGroup.invRev w.mark else w.mark) <:+: Y ∧ FreeGroup.invRev Y <+: v ∧ Y <:+ beforeTail row.a r ∧
      ∃ F Y₀ j, j ∈ (row.a.arm r).marks w ∧ armPrefix row.a r=F++Y₀ ∧
        Y=Y₀++donorSide row.a r ∧ F.length ≤ (readerMark row.a r j).lo ∧
        (readerMark row.a r j).hi ≤ (armPrefix row.a r).length ∧
        ∃ A₀ A₁, Y₀=A₀++(if r then FreeGroup.invRev w.mark else w.mark)++A₁ ∧
          F.length+A₀.length=(readerMark row.a r j).lo := by
  obtain ⟨c,hc,m,d,U,v,Y,pd,mx,many,tw,proper,turn,vl,yl,mY,bare,suf,F,Y₀,j,mj,arm,yd,beg,reach,_,rest⟩ := unprepared_ray_incident odd floor row r site
  exact ⟨c,hc,m,d,U,v,Y,pd,mx,many,tw,proper,turn,vl,yl,mY,bare,suf,F,Y₀,j,mj,arm,yd,beg,reach,rest⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
