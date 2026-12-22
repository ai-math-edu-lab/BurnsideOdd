import BurnsideOdd.Tau10.UnpreparedAndEmpty_anchored_read
import BurnsideOdd.Tau10.UnpreparedLayout_right

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind GapMid S71 S71b S71c S71d WindowBranches

theorem housed_phase {α : Type*} {a d c M J : List α}
    (ha : Primitive a) (hd : Primitive d) (cp : 0<c.length)
    (ma : FracPower a M) (mc : FracPower c M) (jd : FracPower d J) (jc : FracPower c J)
    (ml : c.length≤M.length) (jl : c.length≤J.length) (room : 2*(a.length+d.length)≤c.length) :
    ∃ t, d=a.rotate t := by
  obtain ⟨i₀,fm⟩ := ma.letters
  obtain ⟨j₀,gm⟩ := mc.letters
  obtain ⟨i₁,fj⟩ := jd.letters
  obtain ⟨j₁,gj⟩ := jc.letters
  let off := j₀%c.length
  let k := j₁+c.length-off
  have bound : off<c.length := Nat.mod_lt _ cp
  have periodic (x : List α) (z i : ℕ) : BurnsideOdd.pw x (z+(i+x.length))=BurnsideOdd.pw x (z+i) := by
    rw [←Nat.add_assoc,pw_add_length]
  obtain ⟨s,t,ag⟩ := UnpreparedRight.same_short_ray (p:=c.length) (a:=a.length) (b:=d.length) (k:=k)
    (c:=fun i => BurnsideOdd.pw c (off+i)) (A:=fun i => BurnsideOdd.pw a (i₀+i)) (B:=fun i => BurnsideOdd.pw d (i₁+i))
    cp ha.length_pos hd.length_pos room (periodic c off) (periodic a i₀) (periodic d i₁)
    (fun i hi => by rw [←fm i (hi.trans_le ml),gm i (hi.trans_le ml)]
                    simp only [off,BurnsideOdd.pw,Nat.mod_add_mod])
    (fun i hi => by rw [←fj i (hi.trans_le jl),gj i (hi.trans_le jl)]
                    rw [show off+(k+i)=(j₁+i)+c.length by dsimp [k];omega,pw_add_length])
  let x := i₀+s
  let y := i₁+t
  have allLetters (i) : BurnsideOdd.pw a (x+i)=BurnsideOdd.pw d (y+i) := by
    simpa only [x,y,Nat.add_assoc] using ag i
  have size := (lemma_4_9_primitive (N:=a.length+d.length) ha.length_pos hd.length_pos
    (periodic a x) (periodic d y) (ha.minimal_period_shift x) (hd.minimal_period_shift y)
    (fun i _ => allLetters i) (Nat.sub_le ..)).1
  let h := y*(d.length-1)
  have dp := hd.length_pos
  have cyc : y*d.length=h+y := by
    dsimp [h]
    conv_lhs => rw [show d.length=(d.length-1)+1 by omega]
    rw [Nat.mul_add,Nat.mul_one]
  refine ⟨x+h,?_⟩
  apply List.ext_getElem?
  intro i
  by_cases fit : i<d.length
  · have ai : i<a.length := by omega
    have eq := allLetters (i+h)
    rw [show y+(i+h)=i+y*d.length by omega,periodic_add_mul (pw_add_length d)] at eq
    rw [List.getElem?_rotate ai,←pw_of_lt fit,←eq]
    unfold BurnsideOdd.pw
    rw [show x+(i+h)=i+(x+h) by omega]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by rw [List.length_rotate];omega)]

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def forwardMark (w : WindowBranches.Window s) (r : Bool) : Wd m :=
  if r then FreeGroup.invRev (w.a₀++w.a₁) else w.a₀++w.a₁

def OnsetRead (a : Layout w) (r : Bool) (d c b U : Wd m) (j : ℕ) : Prop :=
  c∈(ctxR s.val).Root ∧ (ctxR s.val).MaxOcc (beforeTail a (!r)) b U ∧ FracPower c b ∧
    FracPower d (b.take j) ∧ j<b.length

theorem anchored_phase_line (floor : 377≤n) (row : RealizedRow w false) (r : Bool)
    (read : AnchoredRead row.a r) :
    let a := forwardMark w r
    let W := row.a.operand (!r)
    let P := beforeTail row.a (!r)
    ∃ Q u R d c b U, (ctxR s.val).LongOcc 53 W Q u R ∧ d∈(ctxR s.val).Root ∧ FracPower d u ∧
      Q.length<row.a.armOrigin (!r) ∧ W=P++b++U ∧ FracPower c b ∧
      let j := Q.length+u.length-P.length
      u.length<31*d.length+(row.a.arm (!r)).size+j ∧
      seg W (row.a.armOrigin (!r)) (armPrefix row.a (!r)).length <:+: u ∧
      10*d.length<j ∧ j<11*d.length ∧ 9*d.length<c.length ∧ c.length<10*d.length ∧
      j<b.length ∧ FracPower d (b.take j) ∧ FracPower c (b.take j) ∧
      OnsetRead row.a r d c b U j ∧
      ((c.length=a.length ∧ ∃ k, c=a.rotate k) ∨
        (9*a.length+w.a₀.length<c.length ∧ ∃ k, d=a.rotate k)) := by
  obtain ⟨Q,u,R,d,c,b,U,oc,hd,fu,ext,hc,word,mx,fb,mark,price,arm,low,up,dl,dh,fd,fc,inside⟩ := read
  let j := Q.length+u.length-(beforeTail row.a (!r)).length
  let a := forwardMark w r
  let M := if r then FreeGroup.invRev w.mark else w.mark
  let a₀ := w.a₀++w.a₁
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have ha₀ : a₀∈(ctxR s.val).Root := w.pre.2.2.1.1
  have ha : a∈(ctxR s.val).Root := by
    cases r
    · exact ha₀
    · change FreeGroup.invRev a₀∈_
      simpa only [ctxR_winv] using ax.root_inv _ ha₀
  have spell : w.mark=GapMid.pw a₀ 10++w.a₀ := by change GapMid.pw _ w.mm++_=_;rw [row.ten]
  have fa₀ : FracPower a₀ w.mark := by
    refine ⟨11,[],w.a₁,?_⟩
    rw [List.nil_append,spell,List.append_assoc]
    exact (S71d.pow_succ_eq' a₀ 10).symm
  have fa : FracPower a M := by cases r;exact fa₀;exact fracPower_invRev fa₀
  have al : a.length=a₀.length := by cases r <;> simp [a,forwardMark,a₀] <;> omega
  have ml : M.length=10*a.length+w.a₀.length := by
    rw [al];cases r <;> simp only [M,ite_true,ite_false,Bool.false_eq_true,FreeGroup.invRev_length,spell,List.length_append,GapMid.length_pw]
  have csmall : c.length<10*a.length := by
    have bound (root : Wd m) (hr : root∈(ctxR s.val).Root) (f : FracPower root w.mark) : root.length<10*a₀.length :=
      length_lt_of_cor_4_6 (fun i => ax.cor_4_6 _ ha₀ _ (ax.root_rotate root hr i))
        (S47.frac_sub f (spell ▸ (List.prefix_append _ _).isInfix))
    rw [al]
    cases r
    · exact bound c hc mark
    · simpa using bound (FreeGroup.invRev c) (by simpa only [ctxR_winv] using ax.root_inv _ hc) (by simpa using fracPower_invRev mark)
  have jl : (b.take j).length=j := List.length_take.trans (Nat.min_eq_left inside.le)
  refine ⟨Q,u,R,d,c,b,U,oc,hd,fu,ext,word,fb,price,arm,low,up,dl,dh,inside,fd,fc,⟨hc,mx,fb,fd,inside⟩,?_⟩
  by_cases rot : ∃ t, c=a.rotate t
  · obtain ⟨t,h⟩ := rot
    exact Or.inl ⟨by rw [h,List.length_rotate],t,h⟩
  have two := remark_7_2_length (ax.root_primitive _ ha) (ax.root_primitive _ hc)
    (fun t h => rot ⟨t,h⟩) fa.choose_spec mark
  have large : 9*a.length+w.a₀.length<c.length := by omega
  change FracPower c M at mark
  change FracPower d (b.take j) at fd
  change FracPower c (b.take j) at fc
  exact Or.inr ⟨large,housed_phase (a:=a) (c:=c) (M:=M) (J:=b.take j) (d:=d) (ax.root_primitive _ ha) (ax.root_primitive _ hd)
    (ax.root_primitive _ hc).length_pos fa mark fd fc (by omega) (by change 10*d.length<j at low;omega) (by omega)⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
