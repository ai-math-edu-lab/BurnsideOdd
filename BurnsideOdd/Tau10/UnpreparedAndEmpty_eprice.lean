import BurnsideOdd.Tau10.UnpreparedAndEmpty_gridpiece

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem e_price_contradiction (floor : 377≤n) (row : RealizedRowX w true) (r : Bool) {P : Wd m}
    (alive : arms row.a=2) (law : GapLaw row.a r P)
    {Q u R d c b U : Wd m} {j : ℕ}
    (oc : (ctxR s.val).LongOcc 53 (row.a.operand (!r)) Q u R)
    (hd : d∈(ctxR s.val).Root) (fu : FracPower d u)
    (hc : c∈(ctxR s.val).Root) (form : row.a.operand (!r)=P++b++U) (mx : (ctxR s.val).MaxOcc P b U)
    (fb : FracPower c b) (price : u.length<31*d.length+(row.a.arm (!r)).size+j)
    (arm : seg (row.a.operand (!r)) (row.a.armOrigin (!r)) (armPrefix row.a (!r)).length <:+: u)
    (lo : 10*d.length<j) (hi : j<11*d.length) (dl : 9*d.length<c.length) (dh : c.length<10*d.length)
    (fd : FracPower d (b.take j)) (inside : j<b.length)
    (large : 9*(w.a₀++w.a₁).length+w.a₀.length<c.length) : False := by
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  let a := w.a₀++w.a₁
  let t := forwardMark w r
  let M := facing r w.mark
  obtain ⟨up,_,crop,fM,block⟩ := law hc form mx fb
  have ha : a∈(ctxR s.val).Root := w.pre.2.2.1.1
  have ht : t∈(ctxR s.val).Root := by cases r;exact ha;simpa only [t,forwardMark,ite_true,ctxR_winv] using ax.root_inv _ ha
  have mark : w.mark=GapMid.pw a 10++w.a₀ := by change GapMid.pw a w.mm++_=_;rw [row.ten]
  have fm : FracPower a w.mark := by
    refine ⟨11,[],w.a₁,?_⟩
    rw [List.nil_append,mark,List.append_assoc];exact (S71d.pow_succ_eq' a 10).symm
  have fa : FracPower t M := by cases r;exact fm;exact fracPower_invRev fm
  have al : t.length=a.length := by cases r <;> simp [t,forwardMark,a,Nat.add_comm]
  have ml : w.mark.length=10*a.length+w.a₀.length := by rw [mark,List.length_append,GapMid.length_pw]
  have ml' : M.length=w.mark.length := by cases r <;> simp only [M,facing,ite_true,ite_false,Bool.false_eq_true,FreeGroup.invRev_length]
  have jl : (b.take j).length=j := by rw [List.length_take,Nat.min_eq_left inside.le]
  have fc := S47.frac_sub fb (List.take_prefix j b).isInfix
  change c.length<10*a.length at up
  change 9*a.length+w.a₀.length<c.length at large
  obtain ⟨z,rot⟩ := housed_phase (a:=t) (d:=d) (c:=c) (M:=M) (ax.root_primitive _ ht) (ax.root_primitive _ hd)
    (ax.root_primitive _ hc).length_pos fa fM fd fc (by omega) (by omega) (by omega)
  have width := congrArg List.length rot
  rw [List.length_rotate] at width
  have cap := inverse_arm_cost floor r alive arm (GapMid.frac_rotate z (rot ▸ fu)) fm (by change a.length≤_;omega)
  obtain ⟨p,hp,fp,big⟩ := oc.2.2
  have same := ax.root_length_eq hp hd fp fu (by change 11*p.length≤_;omega)
  change (row.a.arm (!r)).size<w.G.length+2*a.length at cap
  have pay : 20*d.length<w.G.length+j := by omega
  have gap : w.G≠[] := by rintro nil;rw [nil,List.length_nil] at pay;omega
  have bound := block gap (width.trans al) fc fd
  rw [jl] at bound
  omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
