import BurnsideOdd.Tau10.UnpreparedAndEmpty_gaplaw

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem mark_piece {α : Type*} {M G Y : List α} {d : ℕ} (dp : 0<d)
    (size : d≤M.length) (read : FracPower (M++G) Y) (big : G.length+2*d≤Y.length) :
    ∃ X, X.length=d ∧ X <:+: M ∧ X <:+: Y := by
  let V := M++G
  have vp : 0<V.length := by simp only [V,List.length_append];omega
  obtain ⟨k,letters⟩ := read.letters
  let z := k%V.length
  have zp : z<V.length := Nat.mod_lt _ vp
  let y := if z+d≤M.length then 0 else V.length-z
  let t := if z+d≤M.length then z else 0
  have vl : V.length=M.length+G.length := List.length_append
  have bound : y+d≤Y.length ∧ t+d≤M.length := by dsimp only [y,t];split <;> omega
  let X := seg Y y (y+d)
  have xl : X.length=d := by dsimp only [X];rw [S71d.length_seg _ bound.1];omega
  refine ⟨X,xl,infix_of_getElem (o:=t) (xl ▸ bound.2) ?_,seg_infix ..⟩
  intro i hi
  rw [xl] at hi
  have a : X[i]?=Y[y+i]? := by dsimp [X,seg];rw [List.getElem?_drop,List.getElem?_take_of_lt (by omega)]
  rw [a,letters _ (by omega)]
  change V[(k+(y+i))%V.length]?=M[t+i]?
  rw [←Nat.mod_add_mod]
  change V[(z+(y+i))%V.length]?=_
  have shift : (z+(y+i))%V.length=t+i := by
    dsimp only [y,t]
    split
    · rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
    · rw [show z+(V.length-z+i)=i+V.length by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega),Nat.zero_add]
  rw [shift];exact List.getElem?_append_left (by omega)

open private inverse_bound from BurnsideOdd.Tau10.UnpreparedAndEmpty_inversepieces in
theorem inverse_arm_cost (floor : 377≤n) {a : Layout w} (r : Bool) (alive : arms a=2)
    {u : Wd m} (cover : seg (a.operand (!r)) (a.armOrigin (!r)) (armPrefix a (!r)).length <:+: u)
    (fu : FracPower (forwardMark w r) u) (fm : FracPower (w.a₀++w.a₁) w.mark)
    (fits : (w.a₀++w.a₁).length≤w.mark.length) :
    (a.arm (!r)).size<w.G.length+2*(w.a₀++w.a₁).length := by
  let o := !r
  let I := a.arm o
  let Y := seg (output w) I.lo I.hi
  let root := w.a₀++w.a₁
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hr : root∈(ctxR s.val).Root := w.pre.2.2.1.1
  have bd := (partition a).bounds I (by cases r <;> simp [I,o,Layout.arm,Layout.pieces,List.range_succ])
  have fv : FracPower w.V Y := ⟨10,by change Y <:+: GapMid.pw w.V 10;rw [←(window_segment w).1];exact seg_sub _ bd.1 bd.2.2⟩
  have gr := fracPower_rotate w.pre.2.1.1.length_pos fv w.kr
  rw [show w.V.rotate w.kr=w.mark++w.G from w.pre.2.2.1.2.2.2.1] at gr
  have edge := arm_edge a (live_pair a alive) o
  have rd := arm_read a o true le_rfl (live_pair a alive o) le_rfl
  have spell : facing o Y=seg (a.operand o) (a.armOrigin o) (armPrefix a o).length := by
    rw [edge];cases h : o <;> simpa only [facing,Y,I,h,ite_true,ite_false,Bool.false_eq_true,Nat.sub_self,Nat.add_zero,Span.size] using rd
  have ff := S47.frac_sub fu (spell ▸ cover)
  have inv : FracPower (FreeGroup.invRev root) Y := by
    cases r
    · simpa only [facing,o,forwardMark,root,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,FreeGroup.invRev_invRev] using fracPower_invRev ff
    · exact ff
  by_contra! large
  have yl : Y.length=I.size := S71d.length_seg _ (bd.2.2.trans (window_segment w).2)
  obtain ⟨X,xl,xm,xy⟩ := mark_piece (ax.root_primitive _ hr).length_pos fits gr (yl ▸ large)
  exact (inverse_bound floor hr (S47.frac_sub fm xm) (S47.frac_sub inv xy)).ne xl

end BurnsideOdd.TenRows.UnpreparedAndEmpty
