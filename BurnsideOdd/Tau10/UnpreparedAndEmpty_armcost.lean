import BurnsideOdd.Tau10.UnpreparedAndEmpty_inversepieces

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private strict_order from BurnsideOdd.Tau10.UnpreparedAndEmpty_protection in
private theorem arm_crossings (row : RealizedRow w false) (o : Bool) (anch : ¬row.a.clipped o) :
    let I := row.a.arm o
    ∃ i∈grid w, ∃ j∈grid w, i<j ∧ start w i<I.lo ∧ I.lo<start w i+w.mark.length ∧
      start w j<I.hi ∧ I.hi<start w j+w.mark.length := by
  have ar := congrArg (fun t : Tuple => t.2.2.1) row.counts
  have live := live_pair row.a (ar.symm.trans (unprepared_tally row).2.1) o
  let lo := if o then row.a.bd 5 else row.a.cuts.raw
  let hi := if o then row.a.cuts.rawEnd else row.a.bd 1
  have pl : lo∈chargeable row.a := by cases o <;> simp_all [lo,chargeable]
  have ph : hi∈chargeable row.a := by cases o <;> simp_all [hi,chargeable]
  obtain ⟨i,ig,_,il,ih⟩ := cut_has_mark row pl
  obtain ⟨j,jg,_,jl,jh⟩ := cut_has_mark row ph
  have ib : w.q≤start w i := by unfold start;omega
  have jb : w.q≤start w j := by unfold start;omega
  have ie := (Finset.mem_filter.mp ig).2
  have je := (Finset.mem_filter.mp jg).2
  obtain ⟨left,right⟩ := bd_ends row.a
  have vlo : visible w lo=lo := by unfold visible;omega
  have vhi : visible w hi=hi := by unfold visible;omega
  have lft : (row.a.arm o).lo=lo := by
    cases o
    · change visible w (row.a.bd 0)=row.a.cuts.raw
      rw [left];exact vlo
    · exact vlo
  have rgt : (row.a.arm o).hi=hi := by
    cases o
    · exact vhi
    · change visible w (row.a.bd 6)=row.a.cuts.rawEnd
      rw [right];exact vhi
  rw [lft,rgt] at live
  exact ⟨i,ig,j,jg,strict_order row live pl ph ⟨il,ih⟩ ⟨jl,jh⟩,lft ▸ il,lft ▸ ih,rgt ▸ jl,rgt ▸ jh⟩

private theorem vacant_receiver (floor : 377≤n) (row : RealizedRow w false) (r : Bool)
    (site : UDonor row.a r) (anch : ¬row.a.clipped (!r)) : ((row.a.arm (!r)).marks w)=∅ := by
  obtain ⟨q,other,choice⟩ := donor_receiver row
  have same : q=r := by
    have sp := (unprepared_data row).2
    have a := donor_reads row.a sp r site
    have b := donor_reads row.a sp q other
    have ex := fixed_suffix row.a floor sp
    cases r <;> cases q <;> first | rfl | exact False.elim (ex ⟨a,b⟩) | exact False.elim (ex ⟨b,a⟩)
  subst q
  exact (choice.resolve_right (fun h => anch h.1)).2

theorem visible_arm_price_line (floor : 377≤n) (row : RealizedRow w false) (r : Bool) (site : UDonor row.a r)
    (anch : ¬row.a.clipped (!r)) (read : AnchoredRead row.a r) :
    let a := forwardMark w r
    let W := row.a.operand (!r)
    let P := beforeTail row.a (!r)
    ∃ (Q u R d c b U : Wd m), (ctxR s.val).LongOcc 53 W Q u R ∧ d∈(ctxR s.val).Root ∧ FracPower d u ∧
      Q.length<row.a.armOrigin (!r) ∧ W=P++b++U ∧
      let j := Q.length+u.length-P.length
      10*d.length<j ∧ j<11*d.length ∧ 9*d.length<c.length ∧ c.length<10*d.length ∧
      OnsetRead row.a r d c b U j ∧
      ((c.length=a.length ∧ 53*d.length<35*d.length+w.G.length+j) ∨
       (9*a.length+w.a₀.length<c.length ∧ d.length=a.length ∧ 53*d.length<33*d.length+w.G.length+j)) := by
  let o := !r
  let I := row.a.arm o
  let W := row.a.operand o
  let a := forwardMark w r
  obtain ⟨Q,u,R,d,c,b,U,oc,hd,fu,early,form,price,inside,lo,up,dl,du,on,which⟩ := anchored_piece_line floor row r read
  let j := Q.length+u.length-(beforeTail row.a o).length
  have vac := vacant_receiver floor row r site anch
  obtain ⟨x,xg,y,yg,xy,lx,hx,ly,hy⟩ := arm_crossings row o anch
  have next : x+1=y := by
    by_contra ne
    have lt : x+1<y := by omega
    have first := mark_spacing w (Nat.lt_succ_self x)
    have last := mark_spacing w lt
    have mem : x+1∈grid w := by rw [grid_eq] at yg ⊢;simp only [Finset.mem_range] at yg ⊢;omega
    have bad : x+1∈(row.a.arm o).marks w := Finset.mem_filter.mpr ⟨mem,hx.le.trans first,last.trans ly.le⟩
    rw [show ((row.a.arm o).marks w)=∅ from vac] at bad
    exact Finset.notMem_empty _ bad
  let spread := (armPrefix row.a o).length
  have ar := congrArg (fun t : Tuple => t.2.2.1) row.counts
  have edge := arm_edge row.a (live_pair row.a (ar.symm.trans (unprepared_tally row).2.1)) o
  have hit : seg W (row.a.armOrigin o) spread <:+: u := inside
  have readMark (i) (ig : i∈grid w) (h l : ℕ) (bound : I.lo≤h ∧ h<l ∧ l≤I.hi)
      (atMark : start w i≤h ∧ l≤start w i+w.mark.length) :
      ∃ X : Wd m, X.length=l-h ∧ X <:+: u ∧ FracPower (FreeGroup.invRev a) X := by
    let part := seg (output w) h l
    let X := if o then FreeGroup.invRev part else part
    have endp := (Finset.mem_filter.mp ig).2.trans (window_segment (w:=w)).2
    have len : X.length=l-h := by
      cases ho : o <;> simp only [X,ho,Bool.false_eq_true,ite_true,ite_false,part,FreeGroup.invRev_length,S71d.length_seg _ (atMark.2.trans endp)]
    have raw := arm_read row.a o true bound.1 bound.2.1 bound.2.2
    have copy : X <:+: u := by
      rw [show X=seg W _ _ from raw]
      apply List.IsInfix.trans _ hit
      apply seg_sub W (Nat.le_add_right ..)
      change row.a.armOrigin o + (if o then I.hi-h else l-I.lo)≤spread
      change spread=row.a.armOrigin o+(I.hi-I.lo) at edge
      split <;> omega
    have inf : part <:+: w.mark := (row.reads i ig) ▸ seg_sub (output w) atMark.1 atMark.2
    let root := w.a₀++w.a₁
    have fa : FracPower root w.mark := by
      refine ⟨11,[],w.a₁,?_⟩
      change []++(GapMid.pw root w.mm++w.a₀)++w.a₁=GapMid.pw root 11
      rw [row.ten,List.nil_append,List.append_assoc];exact (S71d.pow_succ_eq' root 10).symm
    have f := S47.frac_sub fa inf
    refine ⟨X,len,copy,?_⟩
    cases r
    · exact fracPower_invRev f
    · simpa only [X,o,Bool.not_true,Bool.false_eq_true,ite_false,a,forwardMark,ite_true,FreeGroup.invRev_invRev] using f
  have step := start_step w x
  rw [next] at step
  have lap := lap_length w
  obtain ⟨Y,yl,yu,yf⟩ := readMark x xg I.lo (start w x+w.mark.length) ⟨le_rfl,hx,by dsimp only [I];omega⟩ ⟨lx.le,le_rfl⟩
  obtain ⟨Z,zl,zu,zf⟩ := readMark y yg (start w y) I.hi ⟨by dsimp only [I];omega,ly,le_rfl⟩ ⟨le_rfl,hy.le⟩
  have size : (row.a.arm o).size=Y.length+w.G.length+Z.length := by change I.hi-I.lo=_;dsimp only [I] at *;omega
  obtain ⟨root,hr,fr,big⟩ := oc.2.2
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have same := ax.root_length_eq hr hd fr fu (by change 11*root.length≤u.length;omega)
  change u.length<31*d.length+(row.a.arm o).size+j at price
  refine ⟨Q,u,R,d,c,b,U,oc,hd,fu,early,form,lo,up,dl,du,on,?_⟩
  change (c.length=a.length ∧ 53*d.length<35*d.length+w.G.length+j) ∨ (9*a.length+w.a₀.length<c.length ∧ d.length=a.length ∧ 53*d.length<33*d.length+w.G.length+j)
  rcases which with ⟨eq,pay⟩|⟨large,eq,pay⟩
  · have p₁ := pay Y yu yf;have p₂ := pay Z zu zf
    exact Or.inl ⟨eq,by omega⟩
  · have p₁ := pay Y yu yf;have p₂ := pay Z zu zf
    exact Or.inr ⟨large,eq,by omega⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
