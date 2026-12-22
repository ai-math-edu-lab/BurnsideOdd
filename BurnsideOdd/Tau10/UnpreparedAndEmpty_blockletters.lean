import BurnsideOdd.Tau10.UnpreparedAndEmpty_donorlap

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RowConstruction RankCtx RankR S71 S71d GapMid Sp12C Sp12D WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem mismatch_bound {α : Type*} {c D J d : List α} {z N : ℕ}
    (cp : 0<c.length) (circle : FracPower c D) (jc : FracPower c J) (jd : FracPower d J)
    (fit : z+N+d.length<D.length) (wide : c.length≤2*N)
    (left : D[z]?≠D[z+d.length]?) (right : D[z+N]?≠D[z+N+d.length]?) :
    J.length<N+d.length := by
  by_contra! long
  obtain ⟨h,readD⟩ := circle.letters
  obtain ⟨j,readJ⟩ := jc.letters
  obtain ⟨v,readρ⟩ := jd.letters
  let p := c.length
  let a := (h+z)%p
  let b := j%p
  let shift := (a+p-b)%p
  have aa : a<p := Nat.mod_lt _ cp
  have bb : b<p := Nat.mod_lt _ cp
  have ss : shift<p := Nat.mod_lt _ cp
  have phase : (j+shift)%p=(h+z)%p := calc
    _=(b+shift)%p := (Nat.mod_add_mod ..).symm
    _=(b+(a+p-b))%p := Nat.add_mod_mod ..
    _=(a+p)%p := by congr 1;omega
    _=a := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt aa]
  have align (i) : BurnsideOdd.pw c (j+(shift+i))=BurnsideOdd.pw c (h+(z+i)) := by
    unfold BurnsideOdd.pw
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact congrArg (fun t => c[t]?) (Nat.ModEq.add_right i phase)
  have eqAt (offset t : ℕ) (endJ : t+d.length<J.length) (endD : z+offset+d.length<D.length)
      (same : ∀ i, BurnsideOdd.pw c (j+(t+i))=BurnsideOdd.pw c (h+(z+(offset+i)))) :
      D[z+offset]?=D[z+offset+d.length]? := by
    have transfer (i) (hi : i≤d.length) : J[t+i]?=D[z+offset+i]? := by
      rw [readJ _ (by omega),readD _ (by omega),same,Nat.add_assoc z]
    have between : J[t]?=J[t+d.length]? := by
      rw [readρ t (by omega),readρ _ endJ,←Nat.add_assoc,pw_add_length]
    exact (by simpa only [Nat.add_zero] using (transfer 0 (Nat.zero_le _)).symm.trans (between.trans (transfer d.length le_rfl)))
  by_cases near : shift+d.length<J.length
  · apply left
    simpa only [Nat.add_zero] using eqAt 0 shift near (by omega) (by simpa only [Nat.zero_add] using align)
  · let t := shift+N-p
    have wrap : t+p=shift+N := by change c.length≤2*N at wide;dsimp [t,p] at *;omega
    apply right
    apply eqAt N t (by dsimp [t];omega) fit
    intro i
    rw [←align,show j+(shift+(N+i))=(j+(t+i))+c.length by dsimp only [p] at wrap;omega,pw_add_length]

theorem blocked_receiver_bound {prep} (row : RealizedRow w prep) (r : Bool) {c d J : Wd m}
    (gap : w.G≠[]) (dp : d.length=(w.a₀++w.a₁).length)
    (cp : 0<c.length) (small : c.length<10*d.length)
    (on : FracPower c (facing r (w.G++w.mark++w.G))) (jc : FracPower c J) (jd : FracPower d J) :
    J.length≤10*d.length+w.a₀.length := by
  let a := w.a₀++w.a₁
  let t := facing r c
  let D := w.G++w.mark++w.G
  let E := facing r J
  let e := facing r d
  have ft : FracPower t D := by cases r;exact on;simpa [t,D,facing] using fracPower_invRev on
  have fj : FracPower t E := by cases r;exact jc;exact fracPower_invRev jc
  have fe : FracPower e E := by cases r;exact jd;exact fracPower_invRev jd
  have tp : t.length=c.length := by cases r <;> simp [t,facing]
  have ep : e.length=a.length := by cases r <;> simpa [e,facing,a] using dp
  have je : E.length=J.length := by cases r <;> simp [E,facing]
  let g := w.G.length
  let h := w.mark.length
  let N := h+1-a.length
  let z := g-1
  have mp : h=10*a.length+w.a₀.length := by change (GapMid.pw a w.mm++w.a₀).length=_;rw [row.ten,List.length_append,GapMid.length_pw]
  have ap : 0<a.length := by have := List.length_pos_iff.mpr w.pre.2.2.1.2.1;dsimp [a];rw [List.length_append];omega
  have eta : w.a₀.length<a.length := by have := List.length_pos_iff.mpr w.pre.2.2.1.2.1;dsimp [a];rw [List.length_append];omega
  have gp : 0<g := List.length_pos_iff.mpr gap
  have len : D.length=g+h+g := by simp only [D,g,h,List.length_append]
  have markAt (i) (hi : i<h) : D[g+i]?=BurnsideOdd.pw a i := by
    rw [show D=w.G++(w.mark++w.G) by simp [D,List.append_assoc],List.getElem?_append_right (by change g≤g+i;omega),
      show g+i-w.G.length=i by dsimp [g];omega,List.getElem?_append_left hi]
    apply getElem?_power_prefix w.mm (List.prefix_append w.a₀ w.a₁)
    simpa only [h,Sp12D.w0_length] using hi
  have before : D[z]?=w.G.getLast? := by
    rw [show D=w.G++(w.mark++w.G) by simp [D,List.append_assoc],List.getElem?_append_left (by dsimp [z,g] at *;omega),
      List.getLast?_eq_getElem?]
  have after : D[g+h]?=w.G.head? := by
    rw [show g+h=(w.G++w.mark).length by rw [List.length_append]]
    change ((w.G++w.mark)++w.G)[(w.G++w.mark).length]?=w.G.head?
    rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.head?_eq_getElem?]
  have left : D[z]?≠D[z+e.length]? := by
    rw [before,show z+e.length=g+(a.length-1) by dsimp [z];omega,markAt _ (by omega),pw_of_lt (by omega),←List.getLast?_eq_getElem?]
    exact blocked_last s.val w.pre.2.2.1 gap
  have right : D[z+N]?≠D[z+N+e.length]? := by
    rw [show z+N+e.length=g+h by dsimp [z,N];omega,after,
      show z+N=g+(9*a.length+w.a₀.length) by dsimp [z,N];omega,markAt _ (by omega),
      Nat.add_comm (9*a.length),pw_add_mul,pw_of_lt eta]
    exact (blocked_first s.val w.pre.2.2.1 gap).symm
  have lim := mismatch_bound (z:=z) (N:=N) (by omega : 0<t.length) ft fj fe
    (by dsimp [z,N];omega) (by change d.length=a.length at dp;dsimp [N];omega) left right
  change d.length=a.length at dp
  dsimp only [N] at lim
  omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
