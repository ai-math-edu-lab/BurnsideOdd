import BurnsideOdd.Tau10.UnpreparedAndEmpty_phase

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12Y WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem inverse_bound {a X : Wd m} (floor : 377≤n) (ha : a∈(ctxR s.val).Root)
    (f : FracPower a X) (g : FracPower (FreeGroup.invRev a) X) : X.length<a.length := by
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hi := ax.root_inv _ ha
  rw [ctxR_winv] at hi
  have len : (FreeGroup.invRev a).length=a.length := FreeGroup.invRev_length
  by_contra! big
  obtain ⟨i,rot⟩ := common_frac_power (ax.root_primitive _ ha) (ax.root_primitive _ hi) f g
    (by rw [len,Nat.gcd_self];omega)
  have bad := rootNotInv_ctxR s.val (by omega) ax a ha 0 i
  rw [List.rotate_zero,ctxR_winv] at bad
  exact bad rot

private theorem cycle_cut (floor : 377≤n) {a d J Y : Wd m}
    (ha : a∈(ctxR s.val).Root) (hd : d∈(ctxR s.val).Root)
    (ja : FracPower a J) (jd : FracPower d J) (ya : FracPower a Y)
    (yi : FracPower (FreeGroup.invRev d) Y)
    (one : a.length≤J.length) (small : 2*d.length≤a.length) : Y.length<2*d.length := by
  by_contra! big
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have ap := (ax.root_primitive _ ha).length_pos
  obtain ⟨j,jp⟩ := ja.letters
  obtain ⟨y,yp⟩ := ya.letters
  let p := a.length
  let shift := (y%p+p-j%p)%p
  have jy := Nat.mod_lt j ap
  have yy := Nat.mod_lt y ap
  have sh : shift<p := Nat.mod_lt _ ap
  have aligned (i) : BurnsideOdd.pw a (j+(shift+i))=BurnsideOdd.pw a (y+i) := by
    unfold BurnsideOdd.pw
    congr 1
    change (j+(shift+i))%p=(y+i)%p
    have h : (j+shift)%p=y%p := calc
      (j+shift)%p=(j%p+shift)%p := (Nat.mod_add_mod ..).symm
      _=(j%p+(y%p+p-j%p))%p := Nat.add_mod_mod ..
      _=(y%p+p)%p := by congr 1;dsimp only [p];omega
      _=y%p := by simp
    rw [←Nat.add_assoc]
    exact Nat.ModEq.add_right i h
  let off := if shift+d.length≤p then 0 else p-shift
  let atJ := if shift+d.length≤p then shift else 0
  have place : off+d.length≤Y.length ∧ atJ+d.length≤J.length := by
    dsimp only [off,atJ,p] at *;split <;> omega
  let X := seg Y off (off+d.length)
  have xl : X.length=d.length := by rw [show X=seg Y off (off+d.length) from rfl,S71d.length_seg _ place.1];omega
  have letter (i) (hi : i<d.length) : X[i]?=J[atJ+i]? := by
    have x : X[i]?=Y[off+i]? := by
      dsimp only [X,seg];rw [List.getElem?_drop,List.getElem?_take_of_lt (by omega)]
    rw [x,yp _ (by omega),jp _ (by omega),←aligned (off+i)]
    by_cases fit : shift+d.length≤p
    · simp [off,atJ,fit]
    · simp only [off,atJ,if_neg fit,Nat.zero_add]
      rw [show j+(shift+(p-shift+i))=(j+i)+a.length by dsimp [p] at *;omega,pw_add_length]
  have sub : X <:+: J := by
    apply infix_of_getElem (o:=atJ) (by rw [xl];exact place.2)
    intro i h
    exact letter i (xl ▸ h)
  have inv := inverse_bound floor hd (S47.frac_sub jd sub) (S47.frac_sub yi (seg_infix .. : X <:+: Y))
  omega

theorem anchored_piece_line (floor : 377≤n) (row : RealizedRow w false) (r : Bool)
    (read : AnchoredRead row.a r) :
    let a := forwardMark w r
    let W := row.a.operand (!r)
    let P := beforeTail row.a (!r)
    ∃ (Q u R d c b U : Wd m), (ctxR s.val).LongOcc 53 W Q u R ∧ d∈(ctxR s.val).Root ∧ FracPower d u ∧
      Q.length<row.a.armOrigin (!r) ∧ W=P++b++U ∧
      let j := Q.length+u.length-P.length
      u.length<31*d.length+(row.a.arm (!r)).size+j ∧
      seg W (row.a.armOrigin (!r)) (armPrefix row.a (!r)).length <:+: u ∧
      10*d.length<j ∧ j<11*d.length ∧ 9*d.length<c.length ∧ c.length<10*d.length ∧
      OnsetRead row.a r d c b U j ∧
      ((c.length=a.length ∧ ∀ X, X <:+: u → FracPower (FreeGroup.invRev a) X → X.length<2*d.length) ∨
       (9*a.length+w.a₀.length<c.length ∧ d.length=a.length ∧
         ∀ X, X <:+: u → FracPower (FreeGroup.invRev a) X → X.length<d.length)) := by
  obtain ⟨Q,u,R,d,c,b,U,oc,hd,fu,ext,word,_,price,arm,lo,hi,dl,dh,inside,fd,fc,on,eq|ne⟩ := anchored_phase_line floor row r read
  all_goals
    let a := forwardMark w r
    let ax := (hyps s.val (by omega) (by decide) (by omega)).1
    have ha : a∈(ctxR s.val).Root := by
      cases r
      · exact w.pre.2.2.1.1
      · simpa only [a,forwardMark,ite_true,ctxR_winv] using ax.root_inv _ w.pre.2.2.1.1
    refine ⟨Q,u,R,d,c,b,U,oc,hd,fu,ext,word,price,arm,lo,hi,dl,dh,on,?_⟩
  · obtain ⟨sz,t,rot⟩ := eq
    change c.length=a.length at sz
    refine Or.inl ⟨sz,fun X xu fx => ?_⟩
    rw [rot] at fc
    have bound := cycle_cut floor ha hd (GapMid.frac_rotate t fc) fd
      (show FracPower a (FreeGroup.invRev X) by simpa using fracPower_invRev fx)
      (fracPower_invRev (S47.frac_sub fu xu))
      (by rw [List.length_take,Nat.min_eq_left inside.le];omega)
      (by change c.length=a.length at sz;omega)
    simpa using bound
  · obtain ⟨big,t,rot⟩ := ne
    have sz := congrArg List.length rot
    rw [List.length_rotate] at sz
    refine Or.inr ⟨big,sz,fun X xu fx => ?_⟩
    rw [sz]
    exact inverse_bound floor ha (GapMid.frac_rotate t (rot ▸ S47.frac_sub fu xu)) fx

end BurnsideOdd.TenRows.UnpreparedAndEmpty
