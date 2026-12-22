import BurnsideOdd.Tau10.UnpreparedAndEmpty_counted

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind GapMid S71 S71c S71d S47h WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def prepSide (e₁ e₂ : Wd m) (r : Bool) := if r then FreeGroup.invRev e₂ else e₁

open private inverse_prefix oriented_mark from BurnsideOdd.Tau10.UnpreparedAndEmpty_ray in
theorem counted_ray_incident (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) :
    let C := ctxR s.val
    ∃ r e₁ e₂, C.Tri e₁ e₂ row.a.cuts.middle ∧
      row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩ ∧
      let P := prepFront row.a.cuts e₁ e₂ (!r)
      ∃ c ∈ C.Root, ∃ m d U v Y, d <+: c ∧ C.MaxOcc P (GapMid.pw c m++d) U ∧ 31≤m ∧
        row.a.operand (!r)=P++(GapMid.pw c m++d)++U ∧ d.length<c.length ∧
        TurnG C (P++(GapMid.pw c 80++d)++U) (C.can (P++v++U)) P (GapMid.pw c 80++d) U c v ∧
        Y.length<22*c.length ∧ FreeGroup.invRev Y <+: v ∧
        ∃ F Y₀ j, j∈(row.a.arm r).marks w ∧ armPrefix row.a r=F++Y₀ ∧ Y=Y₀++prepSide e₁ e₂ r ∧
          9*(w.a₀++w.a₁).length+w.a₀.length<c.length ∧
          (∃ i ∈ (row.a.arm r).marks w, (if r then i=j+1 else j=i+1) ∧ F.length<(readerMark row.a r i).hi) ∧
          ∃ head tail, Y₀=head++(if r then FreeGroup.invRev w.mark else w.mark)++tail ∧
            F.length+head.length=(readerMark row.a r j).lo := by
  obtain ⟨h,ep,d₁,d₂,d₃,e₁,e₂,td,te,loss,K,r,b,j,epK,slots,both,inc,low,up,room,big,read,c,hc,mm,d,U,v,sz,many,pd,proper,keep,word,mx,tr⟩ :=
    counted_host odd floor row e key
  let C := ctxR s.val
  let a := row.a
  let B := a.operand r
  let L := armPrefix a r
  let D := prepSide e₁ e₂ r
  let M := if r then FreeGroup.invRev w.mark else w.mark
  let P := prepFront a.cuts e₁ e₂ (!r)
  obtain ⟨last,mj,F,u,S,oc,hb,fr,far,reach,⟨i,mi,adj,lo,pen,inner⟩,idx,price⟩ := read
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have pos := (ax.root_primitive _ hc).length_pos
  change j=min (L.length+D.length+K.length) (F.length+u.length)-(L.length+D.length) at idx
  change L.length+D.length-F.length<22*b.length at price
  have arms := congrArg (fun t : Tuple => t.2.2.1) row.counts
  rw [(Prod.mk.inj key).2] at arms
  have edge := arm_edge a (live_pair a (show RowConstruction.arms a=2 from arms.symm)) r
  change L.length=_ at edge
  have ci := mark_coords a r mi
  have cj := mark_coords a r mj
  change F.length≤(readerMark a r last).lo at far
  have sl : F.length≤L.length := by omega
  have src : L++D++K <+: B := by
    have v := both r
    cases r <;> simpa [L,D,B,a,armPrefix,prepSide,prepFront,slots,FreeGroup.invRev_append] using v
  have psrc : L <+: B := (List.prefix_append L D).trans ((List.prefix_append _ K).trans src)
  obtain ⟨endD,srcEq⟩ := src
  have pf : F <+: B := by change F <+: a.operand r;rw [oc.1];exact (List.prefix_append F u).trans (List.prefix_append _ S)
  obtain ⟨Y₀,eqL⟩ := List.prefix_of_prefix_length_le pf psrc sl
  let Y := Y₀++D
  have cost : Y.length<22*c.length := by
    have len := congrArg List.length eqL
    simp only [List.length_append] at len
    rw [sz];simp only [Y,List.length_append];omega
  have bw : B=F++Y₀++(D++K++endD) := by rw [←srcEq,←eqL];simp only [List.append_assoc]
  have bseg : B=F++(Y++K.take j)++(K.drop j++endD) := by
    rw [bw];simp only [Y,List.append_assoc,←List.append_assoc (K.take j) (K.drop j),List.take_append_drop]
  have ray : FracPower b (Y++K.take j) := by
    apply S47.frac_sub fr
    rw [←GapMid.seg_eq oc.1,←GapMid.seg_eq bseg]
    have len := congrArg List.length eqL
    simp only [List.length_append] at len
    exact seg_sub B le_rfl (by simp only [Y,List.length_append,List.length_take];omega)
  have pow : c <+: GapMid.pw c mm := by
    cases mm with
    | zero => omega
    | succ mm => exact ⟨GapMid.pw c mm,by simp [GapMid.pw,List.replicate_succ]⟩
  obtain ⟨endK,rcv⟩ := both (!r)
  have matchK : K++endK=(GapMid.pw c mm++d)++U := List.append_cancel_left (as:=P)
    (by simpa only [P,List.append_assoc] using rcv.trans word)
  have cp := pow.trans ((List.prefix_append _ d).trans (List.prefix_append _ U))
  have cK : c <+: K.take j := by
    apply List.prefix_of_prefix_length_le (matchK ▸ cp) ((List.take_prefix j K).trans (List.prefix_append _ endK))
    rw [List.length_take,sz];omega
  obtain ⟨after,eq⟩ := cK
  have f := S47.frac_sub ray (show Y++c <:+: Y++K.take j by rw [←eq];exact (show Y++c <+: Y++(c++after) from ⟨_,List.append_assoc ..⟩).isInfix)
  have cpV := tr.compl.resolve_right (fun bad => by
    have len := bad.length
    change (GapMid.pw c 80++d).length=n*c.length+_ at len
    have := Nat.mul_le_mul_right c.length floor
    simp only [List.length_append,GapMid.length_pw] at len;omega)
  have mass := cpV.length
  change (GapMid.pw c 80++d).length+v.length=n*c.length at mass
  simp only [List.length_append,GapMid.length_pw] at mass
  have iv := inverse_prefix ax hb sz f cpV (by have := Nat.mul_le_mul_right c.length floor;omega)
  let I := readerMark a r last
  have len := congrArg List.length eqL
  rw [List.length_append] at len
  have sY := LayLarge.seg_mid' (P:=F) (X:=Y₀) (S:=D++K++endD) (i:=I.lo-F.length) (j:=I.hi-F.length)
    (by change (readerMark a r last).lo-F.length≤_;dsimp only [I];omega) (by dsimp only [I];omega)
  rw [←bw,show F.length+(I.lo-F.length)=I.lo by dsimp only [I];omega,
    show F.length+(I.hi-F.length)=I.hi by dsimp only [I];omega] at sY
  have pieces := GapMid.split3 Y₀ (i:=I.lo-F.length) (j:=I.hi-F.length) (by dsimp only [I];omega) (by dsimp only [I];omega)
  rw [sY.symm.trans (oriented_mark row.toRealizedRow mj)] at pieces
  exact ⟨r,e₁,e₂,te,slots,c,hc,mm,d,U,v,Y,pd,mx,many,word,proper,tr,cost,by simpa only [ctxR_winv] using iv,
    F,Y₀,last,mj,eqL.symm,rfl,sz ▸ low,⟨i,mi,adj,pen⟩,_,_,pieces,by rw [List.length_take];change _=I.lo;dsimp only [I];omega⟩

theorem counted_ray (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e)) :
    let C := ctxR s.val
    ∃ r e₁ e₂, C.Tri e₁ e₂ row.a.cuts.middle ∧
      row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩ ∧
      let P := prepFront row.a.cuts e₁ e₂ (!r)
      ∃ c ∈ C.Root, ∃ m d U v Y, d <+: c ∧ C.MaxOcc P (GapMid.pw c m++d) U ∧ 31≤m ∧
        row.a.operand (!r)=P++(GapMid.pw c m++d)++U ∧ d.length<c.length ∧
        TurnG C (P++(GapMid.pw c 80++d)++U) (C.can (P++v++U)) P (GapMid.pw c 80++d) U c v ∧
        Y.length<22*c.length ∧ FreeGroup.invRev Y <+: v ∧
        ∃ F Y₀ j, j∈(row.a.arm r).marks w ∧ armPrefix row.a r=F++Y₀ ∧ Y=Y₀++prepSide e₁ e₂ r ∧
          ∃ head tail, Y₀=head++(if r then FreeGroup.invRev w.mark else w.mark)++tail ∧
            F.length+head.length=(readerMark row.a r j).lo := by
  obtain ⟨r,e₁,e₂,te,slots,c,hc,m,d,U,v,Y,pd,mx,many,word,proper,tr,cost,bare,F,Y₀,j,mj,arm,yd,_,_,rest⟩ := counted_ray_incident odd floor row e key
  exact ⟨r,e₁,e₂,te,slots,c,hc,m,d,U,v,Y,pd,mx,many,word,proper,tr,cost,bare,F,Y₀,j,mj,arm,yd,rest⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
