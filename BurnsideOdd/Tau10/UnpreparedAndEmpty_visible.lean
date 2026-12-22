import BurnsideOdd.Tau10.EqualityRows_next_edit

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty.Anchor

open Classical EqualityRows RankR RankCtx Ind S71 S71b S71c S71d GapMid RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem visible_next_label {p : Bool} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b)
    (left : ¬r.a.clipped false) (right : ¬r.a.clipped true) :
    r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0 := by
  let g := r.a.cuts
  let σ := labels g
  let i := r.a.edits.gap
  let C := ctxR s.val
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (scanX g)
  have sorted : σ.Pairwise (· < ·) := canCfgW_sorted ax H _ _ _
  have prev : 0 < i := ((live_edits r full).1 left).2
  have ix : i<σ.length := ((live_edits r full).2 right).2
  have pr : i-1<σ.length := by omega
  obtain ⟨P,x,_,_,c,y,S,_,_,_,v,L,d₁,d₂,e₁,e₂,R,oc,_,_,_,ty,_,hp,_⟩ :=
    r.a.edits.facingTurn (i-1) pr (Or.inl (by change i-1+1=i;omega))
  have ss := hp (by change i-1+1=i;omega)
  obtain ⟨ltu,lbl⟩ := GapMid.turned_of_occ s.val (tieCR s.val) ax H (CertP.getD_mem pr) oc
  let u := x++c++y
  let z := P.length+u.length
  have sp : g.X=(P++u)++e₂++g.X.drop g.pp := by
    simpa only [u,ss,List.append_assoc] using ltu.1.1
  have geo := raw_coordinates g
  have len := congrArg List.length sp
  simp only [List.length_append,List.length_drop] at len
  have ec : z+e₂.length=g.pp := by dsimp only [z];omega
  have zle : z≤g.pp := by omega
  have lp : S47.Short C 10 (seg g.X z g.pp) := by
    have same := GapMid.seg_eq sp
    simp only [List.length_append] at same
    change seg g.X z (z+e₂.length)=e₂ at same
    rw [←ec,same];exact S47.side_short ax (Blk.side_E₂ ty)
  have vis (d : Bool) (nc : ¬r.a.clipped d) : (facing r.a d).lo<(facing r.a d).hi := by
    have e := (facing_equality r full).1 d
    by_contra no;simp [Span.live,bit,nc,no] at e
  have vl := vis false left
  have vr := vis true right
  change visible w g.s₀<visible w g.raw at vl
  change visible w g.rawEnd<visible w g.s₃ at vr
  have re : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  have cq := clipped_stream r floor (b:=g.raw) (e:=g.rawEnd) le_rfl (by omega) le_rfl
    (by unfold visible at vl;omega) (by unfold visible at vr;omega)
  have lpos : rawPos r.a g.raw=g.pp := by change g.pp+(g.raw-g.raw)=_;omega
  have rpos : rawPos r.a g.rawEnd=g.qq := by change g.pp+(g.rawEnd-g.raw)=_;omega
  rw [lpos,rpos] at cq
  obtain ⟨Pr,ur,Sr,tr,far,sd⟩ := right_guard r floor full right
  change g.qq≤Pr.length at far
  have qW := congrArg List.length tr.1.1
  change g.X.length=(Pr++ur++Sr).length at qW
  simp only [List.length_append] at qW
  have ppqq : g.pp<g.qq := by
    by_contra! no
    have h := RowConstruction.copy_not_frac r.a floor
    have a := w.pre.2.2.1.1
    have nil : seg g.X g.pp g.qq=[] := by simp [seg,List.drop_take,Nat.sub_eq_zero_of_le no]
    exact h ⟨_,a,by rw [nil];exact ⟨0,List.nil_infix⟩⟩
  have short : S47.Short C 32 (seg g.X z Pr.length) := by
    rw [←seg_append g.X (zle.trans ppqq.le) far (by omega),
      ←seg_append g.X zle ppqq.le geo.2.1]
    exact (lp.append cq).append (FinWide.sideBit_short ax (by decide : 1≤10) le_rfl sd)
  obtain ⟨Pn,xn,_,_,cn,yn,Sn,_,_,_,_,_,_,_,_,_,_,on,_⟩ := SlackRows.next_facing_data r.a ix
  obtain ⟨next,nlab⟩ := GapMid.turned_of_occ s.val (tieCR s.val) ax H (CertP.getD_mem ix) on
  obtain ⟨j,jx,jv⟩ := List.mem_iff_getElem.mp (show Pr.length∈σ from tr.2)
  have jr : σ.getD j 0=Pr.length := by rw [CanAlt.getD_lt _ jx];exact jv
  change P.length=σ.getD (i-1) 0 at lbl
  change Pn.length=σ.getD i 0 at nlab
  have ij : i≤j := by
    by_contra! lt
    rcases lt_or_eq_of_le (show j ≤ i-1 by omega) with lt|eq
    · have ord := CertP.getD_lt_getD sorted lt pr
      dsimp only [z] at zle;omega
    · rw [eq] at jr;dsimp only [z] at zle;omega
  rcases lt_or_eq_of_le ij with before|eq
  · have g₀ : OccAt C 53 g.X P.length u := ⟨P,S,ltu.1,rfl⟩
    have g₁ : OccAt C 53 g.X Pn.length (xn++cn++yn) := ⟨Pn,Sn,next.1,rfl⟩
    have g₂ : OccAt C 53 g.X Pr.length ur := ⟨Pr,Sr,tr.1,rfl⟩
    obtain ⟨a,ha,f,big⟩ := g₁.root
    have ln := CertP.getD_lt_getD sorted (show i-1 < i by omega) ix
    have nr := CertP.getD_lt_getD sorted before jx
    have gap : S47.Short C 32 (win g.X z (Pr.length-z)) := by
      simpa only [seg,List.drop_take,win] using short
    have over := SlackRows.intervening_high ax g₀ g₁ g₂ (by omega) (by omega) (zle.trans (ppqq.le.trans far)) gap ha f big
    have read := GapMid.seg_eq next.1.1
    change seg g.X Pn.length (Pn.length+(xn++cn++yn).length)=_ at read
    apply False.elim
    apply RowConstruction.copy_not_frac r.a floor
    refine ⟨a,ha,S47.frac_sub f ?_⟩
    rw [←read]
    change Pn.length < z ∧ _ at over
    exact seg_sub _ (over.1.le.trans zle) (far.trans over.2.1.le)
  · change g.qq≤σ.getD i 0
    rwa [eq,jr]

end BurnsideOdd.TenRows.UnpreparedAndEmpty.Anchor
