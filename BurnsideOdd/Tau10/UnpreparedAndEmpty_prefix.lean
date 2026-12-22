import BurnsideOdd.Tau10.UnpreparedAndEmpty_onset

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches S47h

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem facing_tenth {p : Bool} (row : RealizedRow w p) (floor : 377≤n) (r : Bool) :
    ∃ a ∈ (ctxR s.val).Root, ∃ Q, FreeGroup.invRev (if r then FreeGroup.invRev w.mark else w.mark)
      = Q++GapMid.pw a 10 := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have mark : w.mark=GapMid.pw (w.a₀++w.a₁) 10++w.a₀ := by change GapMid.pw _ w.mm++_= _;rw [row.ten]
  have root := w.pre.2.2.1.1
  cases r
  · refine ⟨_,ax.root_inv _ root,FreeGroup.invRev w.a₀,?_⟩
    simp only [ite_false,Bool.false_eq_true,mark,FreeGroup.invRev_append]
    rw [←ctxR_winv s.val (GapMid.pw _ 10),GapMid.winv_pw]
  · refine ⟨w.a₁++w.a₀,?_,w.a₀,?_⟩
    · simpa only [List.rotate_append_length_eq] using ax.root_rotate _ root w.a₀.length
    · simp only [ite_true,FreeGroup.invRev_invRev,mark,Sp12C.pw_comm_shift]

theorem unprepared_prefix_for (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (r : Bool) (site : UDonor row.a r) (actual : Bool)
    (label : actual=true → Displayed row.a (!r)) :
    let C := ctxR s.val
    let W := row.a.operand (!r)
    let Z := row.a.rawWord (!r)
    let P := beforeTail row.a (!r)
    ∃ j ∈ (row.a.arm r).marks w, ∃ c ∈ C.Root, ∃ m d U v pre h post b back,
      let H := P++(GapMid.pw c (if actual then m else 80)++d)++U
      let hit := C.can (P++v++U)
      31≤m ∧ W=P++(GapMid.pw c m++d)++U ∧
      TurnG C H hit P (GapMid.pw c (if actual then m else 80)++d) U c v ∧
      Z.take (Z.length-(readerMark row.a r j).lo) <+: hit ∧
      Z.length-(readerMark row.a r j).lo ≤ pre.length+h.length ∧
      TurnG C hit H pre h post b back ∧ C.HatOcc P (GapMid.pw c (if actual then m else 80)++d) U pre h post ∧ b.length=c.length ∧
      (if actual then 54 else n-101)*c.length<h.length ∧ h.length<(n-(if actual then 33 else 60))*c.length := by
  let C := ctxR s.val
  let W := row.a.operand (!r)
  let Z := row.a.rawWord (!r)
  let T := (s.val.dec (k+1) row.a.ops.A row.a.ops.B).X
  let P := beforeTail row.a (!r)
  let A := armPrefix row.a (!r)
  let D := donorSide row.a r
  let F := donorSide row.a (!r)
  let E := if r then w.side else FreeGroup.invRev w.side
  let inv := FreeGroup.invRev (α:=Fin m)
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have ⟨slots,_,ae,be,tri,_⟩ := (unprepared_data row).2
  have raw := row.a.spell
  rw [slots] at raw
  change row.a.cuts.X = _ at raw
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil] at raw
  have zword : Z=A++E++inv (armPrefix row.a r) := by
    cases r <;> simp [Z,E,A,inv,Layout.rawWord,armPrefix,slots,raw,FreeGroup.invRev_append,List.append_assoc]
  have Pword : P=A++F := by cases r <;> simp [P,A,F,donorSide,beforeTail,armPrefix,slots]
  have base : W=P++T := by
    cases r
    · change FreeGroup.invRev row.a.ops.B=_
      rw [be];simp only [P,T,beforeTail,Bool.not_false,ite_true,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
    · exact ae
  have vertex : C.cls E=C.cls F*C.cls (inv D) := by
    have eq := ax.tri_cls _ _ _ tri
    have ic (x : Wd m) : C.cls (inv x)=(C.cls x)⁻¹ := by simpa only [ctxR_winv] using ax.cls_winv x
    cases r
    · change C.cls (inv w.side)=C.cls (inv _) * C.cls (inv _)
      rw [ic,ic,ic,←eq,mul_inv_rev];rfl
    · change C.cls w.side = _*C.cls (FreeGroup.invRev (FreeGroup.invRev _))
      rw [FreeGroup.invRev_invRev];exact eq.symm
  have canInv {X : Wd m} (mem : X ∈ C.Can) : inv X ∈ C.Can := by
    change X ∈ (ctxR s.val).Can at mem
    change FreeGroup.invRev X ∈ (ctxR s.val).Can
    rw [ctxR_Can] at mem ⊢
    exact s.val.toTower.invRev_mem_can s.val.h7 le_rfl mem
  have canW : winv C.inv W ∈ C.Can := by
    change winv (ctxR s.val).inv W ∈ _
    rw [ctxR_winv];exact canInv (operand_old row.a odd floor _)
  have canX : row.a.cuts.X ∈ C.Can := row.a.cuts.win.1.2.2.2.1.1.2.2.2.2.1.1
  have canZ : Z ∈ C.Can := by cases r;exact canInv canX;exact canX
  obtain ⟨c,hc,m,d,U,v₀,Y,pd,mx,many,word,proper,host,vl,bound,_,bare₀,_,G,Y₀,j,mj,lword,yd,_,_,head,tail,ys,pos⟩ :=
    unprepared_ray_line odd floor row r site
  change T=(GapMid.pw c m++d)++U at word
  have Wword : W=P++(GapMid.pw c m++d)++U := by rw [base,word];simp only [List.append_assoc]
  let l := if actual then m else 80
  let u := GapMid.pw c l++d
  let source := P++u++U
  have floorP := Nat.mul_le_mul_right c.length floor
  have pos := (ax.root_primitive _ hc).length_pos
  have hostComp := host.compl.resolve_right (fun high => by
    have len := high.length
    change (GapMid.pw c 80++d).length=n*c.length+_ at len
    simp only [List.length_append,GapMid.length_pw] at len;omega)
  obtain ⟨v,comp,turn,reserve,bare,high,room⟩ :
      ∃ v, C.IsCompl c u v ∧ TurnG C source (C.can (P++v++U)) P u U c v ∧
        74*c.length≤v.length ∧ inv Y <+: v ∧ 53*c.length≤u.length ∧
        u.length+74*c.length≤n*c.length := by
    cases actual
    · have mass := hostComp.length
      simp only [List.length_append,GapMid.length_pw] at mass
      refine ⟨v₀,hostComp,host,by change _+_=n*c.length at mass;omega,bare₀,?_,?_⟩
      all_goals simp only [u,l,Bool.false_eq_true,ite_false,List.length_append,GapMid.length_pw];omega
    · obtain ⟨hi,rm,v,cp,tr,res⟩ := actual_onset odd floor row.a (!r) (label rfl) hc pd many Wword mx
      have pre₀ : v₀ <+: GapMid.pw (winv C.inv c) n := ⟨_,hostComp.append_winv⟩
      have pre : v <+: GapMid.pw (winv C.inv c) n := ⟨_,cp.append_winv⟩
      have length : (inv Y).length≤v.length := by rw [FreeGroup.invRev_length];omega
      change TurnG C W _ _ _ _ _ _ at tr
      rw [Wword] at tr
      exact ⟨v,cp,tr,res,List.prefix_of_prefix_length_le (bare₀.trans pre₀) pre length,hi,rm⟩
  let M := if r then FreeGroup.invRev w.mark else w.mark
  obtain ⟨a,ha,Q,block⟩ := facing_tenth row floor r
  let K := GapMid.pw a 10
  let X := inv tail++Q
  change Y₀=head++M++tail at ys
  change inv M=Q++K at block
  have flip (x y : Wd _) : inv (x++y)=inv y++inv x := FreeGroup.invRev_append ..
  have revY : inv Y₀ = X++K++inv head := by
    rw [ys,flip,flip,block];simp only [X,List.append_assoc]
  have iy : inv Y = inv D++X++K++inv head := by
    rw [yd,flip,revY];simp only [D,List.append_assoc]
  have rawFrm : Z=(A++E++X)++K++(inv head++inv G) := by
    rw [zword,lword,flip,revY];simp only [List.append_assoc]
  have aligned : (inv D++X)++K <+: v := by
    apply List.IsPrefix.trans _ bare
    change _ <+: inv Y
    rw [iy];exact List.prefix_append _ _
  let x := (inv D++X).length
  have ks : L519.seg v x K.length=K := by
    obtain ⟨t,h⟩ := aligned
    exact L519.seg_eq h.symm
  have ends : x+K.length<22*c.length := by
    have len := congrArg List.length iy
    simp only [inv,FreeGroup.invRev_length,List.length_append] at len
    dsimp only [x];rw [List.length_append];change (FreeGroup.invRev D).length+_+_<_;rw [FreeGroup.invRev_length];omega
  have kp : K <:+: v := (List.suffix_append _ _).isInfix.trans aligned.isInfix
  have klen : K.length=10*a.length := GapMid.length_pw ..
  have kl : K.length ≤ 10*c.length := by
    by_contra! bad
    let b := winv C.inv c
    have bl : b.length=c.length := winv_length ..
    have fr : FracPower b K := ⟨n,kp.trans (show v <+: GapMid.pw b n from ⟨_,comp.append_winv⟩).isInfix⟩
    obtain ⟨i,rot⟩ := common_frac_power (ax.root_primitive _ ha) (ax.root_primitive _ (ax.root_inv _ hc))
      (show FracPower a K from ⟨10,List.infix_refl _⟩) fr (by change a.length+b.length- _≤_; omega)
    change b=a.rotate i at rot
    have len := congrArg List.length rot
    rw [List.length_rotate] at len;omega
  obtain ⟨L,d₁,d₂,d₃,rem,e₁,e₂,e₃,R,pre,extra,extra',post,b,back,ty,leftEq,rightEq,_,ret,rootlen,lb,ub⟩ :
      ∃ L d₁ d₂ d₃ rem e₁ e₂ e₃ R pre x y post b back,
        C.Type2 P U v L d₁ d₂ d₃ rem e₁ e₂ e₃ R ∧ L++d₃=pre++x ∧ e₃++R=y++post ∧
        C.can (P++v++U)=pre++(x++rem++y)++post ∧ TurnG C (C.can (P++v++U)) source pre (x++rem++y) post b back ∧
        b.length=c.length ∧ (if actual then 54 else n-101)*c.length<(x++rem++y).length ∧
        (x++rem++y).length<(n-(if actual then 33 else 60))*c.length := by
    cases actual
    · exact receiver_inverse ax rfl rfl floor proper turn
    · obtain ⟨L,D₁,D₂,D₃,M,E₁,E₂,E₃,R,B,x,y,Q,b,back,ty,le,re,eq,tr,bl,lo,hi⟩ :=
        actual_inverse ax rfl rfl turn high room
      refine ⟨L,D₁,D₂,D₃,M,E₁,E₂,E₃,R,B,x,y,Q,b,back,ty,le,re,eq,tr,bl,lo,?_⟩
      change (x++M++y).length<(n-33)*c.length
      change _+33*c.length<n*c.length at hi
      rw [Nat.sub_mul];omega
  obtain ⟨I,J,hostL,hostR,before,after,ip,hw,remEq,ray,_,_⟩ :=
    displaced_copies_reserve ax rfl floor hc reserve many Wword comp ty ks ends kl
  have ident : I=inv D++X := ip.symm.trans (S71d.pre_take ((List.prefix_append _ _).trans aligned))
  have ty' : C.Type2 (A++F) U v L d₁ d₂ d₃ rem e₁ e₂ e₃ R := by simpa only [←Pword] using ty
  have recovered := recovered_onset_prefix ax ha vertex ty'
    (show (A++E++X)++K++(inv head++inv G) ∈ C.Can from rawFrm ▸ canZ)
    (show hostL++K++(J++K++hostR) ∈ C.Can from hw ▸ canW) remEq
    (show (A++E++X)++K++J=A++E++(X++K++J) by simp only [List.append_assoc])
    (by simpa only [ident,List.append_assoc] using ray)
  change (A++E++X)++K++J=L++d₃++before at recovered
  have pref : (A++E++X)++K <+: C.can (P++v++U) := by
    rw [ty.hres,remEq]
    have h₁ := List.prefix_append ((A++E++X)++K) J
    rw [recovered] at h₁
    exact h₁.trans ⟨K++after++e₃++R,by simp only [List.append_assoc]⟩
  have loc : Z.length-(readerMark row.a r j).lo=((A++E++X)++K).length := by
    have lens := congrArg List.length rawFrm
    simp only [inv,FreeGroup.invRev_length,List.length_append] at lens ⊢
    omega
  have through : Z.length-(readerMark row.a r j).lo≤pre.length+(extra++rem++extra').length := by
    rw [loc]
    have e := congrArg List.length recovered
    have l := congrArg List.length leftEq
    have m := congrArg List.length remEq
    simp only [List.length_append] at e l m ⊢
    omega
  refine ⟨j,mj,c,hc,m,d,U,v,pre,extra++rem++extra',post,b,back,many,Wword,turn,?_,through,ret,
    ⟨c,v,L,d₁,d₂,d₃,rem,e₁,e₂,e₃,R,extra,extra',hc,comp,ty,leftEq,rightEq,rfl,ret.max⟩,rootlen,lb,ub⟩
  change Z.take _ <+: _
  rw [loc,S71d.pre_take (rawFrm ▸ List.prefix_append _ _)]
  exact pref

end BurnsideOdd.TenRows.UnpreparedAndEmpty
