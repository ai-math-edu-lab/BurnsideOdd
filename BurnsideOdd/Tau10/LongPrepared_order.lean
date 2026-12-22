import BurnsideOdd.Tau10.LongPrepared_row
import BurnsideOdd.Tau10.WindowLayout_raw

namespace BurnsideOdd.LongPrepared

open RankCtx RankR GapMid

open Sp12Y (arc arc_length arc_add arc_frac arc_power)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {V a : Wd m}

def Edge (T : TowerFull m n 10 0 (k : ℕ∞)) (V : Wd m) (vp) (K : Kind) (x y : ℕ) :=
  x≤y ∧ Fits T K (arc V vp x (y-x))

def Trace (T : TowerFull m n 10 0 (k : ℕ∞)) (V : Wd m) (vp : 0<V.length) :
    List Kind → ℕ → ℕ → Prop
  | [], x, y => x=y
  | K::Ks, x, y => ∃ z, Edge T V vp K x z ∧ Trace T V vp Ks z y

theorem row_trace {Ks W} (row : Row T Ks W) (vp : 0<V.length) (x : ℕ)
    (eq : W=arc V vp x W.length) : Trace T V vp Ks x (x+W.length) := by
  induction row generalizing x with
  | nil => rfl
  | @cons K Ks U W f _ ih =>
    rw [List.length_append,arc_add] at eq
    obtain ⟨first,rest⟩ := List.append_inj eq (by simp)
    refine ⟨x+U.length,⟨by omega,by simpa only [Nat.add_sub_cancel_left,←first] using f⟩,?_⟩
    simpa only [List.length_append,Nat.add_assoc] using ih (x+U.length) rest

private theorem flank_block {vp : 0<V.length} {x y l t : ℕ} (flank : Flank T (arc V vp x (y-x)))
    (unread : Unreadable (ctxR T) (arc V vp l t)) (pos : 0<t) (lo : x≤l) (hi : l+t≤y) : False := by
  have sub := arc_inside V vp (s:=x) (e:=y-x) lo (by omega : l+t≤x+(y-x))
  rcases flank with emp | ⟨c,hc,f⟩
  · have len := sub.length_le
    rw [emp,arc_length] at len
    simp only [List.length_nil] at len;omega
  · exact unread c hc (S47.frac_sub f sub)

private theorem side_block {vp : 0<V.length} {x y : ℕ} (side : Side T (arc V vp x (y-x)))
    (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (h : Agreement V a)
    (j : ℕ) (fits : j+10*a.length≤h.B) (lo : x≤h.r+j) (hi : h.r+j+10*a.length≤y) : False := by
  have sub := arc_inside V vp (s:=x) (e:=y-x) lo (by omega : h.r+j+10*a.length≤x+(y-x))
  rw [agreement_power h vp (ax.root_primitive a ha).length_pos _ _ fits] at sub
  exact side _ (ax.root_rotate _ ha _) sub

private theorem first_bound {vp x y} (edge : Edge T V vp .flank x y)
    (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (h : Agreement V a) (lo : x<h.r) :
    y≤h.r+11*a.length := by
  by_contra! far
  exact flank_block edge.2 (left_block ax ha vp h) (by omega) (by omega) (by omega)

private theorem side_bound {vp x y} (edge : Edge T V vp .side x y)
    (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (h : Agreement V a) (lo : x≤h.r+11*a.length) :
    y≤h.r+21*a.length := by
  have big := h.length_lo
  by_contra! far
  exact side_block edge.2 ax ha h (11*a.length) (by omega) lo (by omega)

private theorem seam_bound {vp x y} (edge : Edge T V vp .seam x y)
    (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (h : Agreement V a) (lo : x≤h.r+h.B-11*a.length) :
    y≤h.r+h.B := by
  have big := h.length_lo
  by_contra! far
  rcases edge.2 with p | s
  · exact flank_block p (right_block ax ha vp h) (by omega) lo (by omega)
  · exact side_block s ax ha h (h.B-11*a.length) (by omega) (by omega) (by omega)

private theorem arm_bound {vp x y} (edge : Edge T V vp .arm x y)
    (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (h : Agreement V a)
    (sh : ∀ W, FracPower V W → S47.Short (ctxR T) 53 W) (lo : x≤h.r+h.B-11*a.length) :
    y≤h.r+2*V.length+11*a.length := by
  have big := h.length_lo
  have small := h.length_hi
  by_contra! far
  apply edge.2 _ (protected_arc T vp h ax ha sh)
  exact arc_inside V vp lo (by omega)

theorem row_impossible (row : Row T layout (GapMid.pw V 10)) (vp : 0<V.length)
    (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (h : Agreement V a)
    (sh : ∀ W, FracPower V W → S47.Short (ctxR T) 53 W) : False := by
  let v := V.length
  let d := a.length
  let A := (h.r-1)%v+1
  let B := h.B
  have pos : 0<d := (ax.root_primitive a ha).length_pos
  have long : 32*d≤B := h.length_lo
  have fw : B<v+d := h.length_hi
  have an : A≤v := by have := Nat.mod_lt (h.r-1) vp;dsimp [A,v];omega
  have ap : 0<A := Nat.zero_lt_succ _
  let g := h.atLap vp
  have phase (j) : (g j).r = A+j*v := by change (h.r-1)%v+j*v+1=A+j*v;dsimp [A];omega
  have size (j) : (g j).B=B := rfl
  have letters : GapMid.pw V 10 = arc V vp 0 (GapMid.pw V 10).length := by
    rw [length_pw,arc_power,List.rotate_zero]
  have tr := row_trace row vp 0 letters
  rw [length_pw,Nat.zero_add] at tr
  obtain ⟨x₁,f₀,x₂,s₀,x₃,o₀,x₄,m₁,x₅,m₂,x₆,m₃,x₇,o₁,x₈,s₁,x₉,f₁,stop⟩ := tr
  change x₉=10*v at stop
  have f : x₁≤A+11*d := by
    have z := first_bound f₀ ax ha (g 0) (by rw [phase];omega)
    rw [phase] at z;omega
  have side {x y} (j : ℕ) (e : Edge T V vp .side x y) (lo : x≤A+j*v+11*d) : y≤A+j*v+21*d := by
    simpa only [phase] using side_bound e ax ha (g j) (by rwa [phase])
  have arm {x y} (j : ℕ) (e : Edge T V vp .arm x y) (lo : x≤A+j*v+B-11*d) :
      y≤A+j*v+2*v+11*d := by
    simpa only [phase] using arm_bound e ax ha (g j) sh (by rwa [phase,size])
  have mid {x y} (j : ℕ) (e : Edge T V vp .seam x y) (lo : x≤A+j*v+B-11*d) : y≤A+j*v+B := by
    simpa only [phase,size] using seam_bound e ax ha (g j) (by rwa [phase,size])
  have last : Edge T V vp .seam x₈ x₉ := ⟨f₁.1,Or.inl f₁.2⟩
  have end_lt := WindowLayout.long_passing_order (q:=0) (a:=(A:ℤ)) (v:=(v:ℤ)) (B:=(B:ℤ)) (d:=(d:ℤ))
      (x₁:=(x₁:ℤ)) (x₂:=(x₂:ℤ)) (x₃:=(x₃:ℤ)) (x₄:=(x₄:ℤ)) (x₅:=(x₅:ℤ))
      (x₆:=(x₆:ℤ)) (x₇:=(x₇:ℤ)) (x₈:=(x₈:ℤ)) (stop:=(x₉:ℤ))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun b => by have z := side 0 s₀ (by omega);omega)
      (fun b => by have z := arm 0 o₀ (by omega);omega)
      (fun b => by have z := mid 2 m₁ (by omega);omega)
      (fun b => by have z := mid 3 m₂ (by omega);omega)
      (fun b => by have z := mid 4 m₃ (by omega);omega)
      (fun b => by have z := arm 5 o₁ (by omega);omega)
      (fun b => by have z := side 7 s₁ (by omega);omega)
      (fun b => by have z := mid 7 last (by omega);omega)
  omega

end BurnsideOdd.LongPrepared
