import BurnsideOdd.Tau10.PreparedLayout_long_statement
import BurnsideOdd.Sp12YPhase
import BurnsideOdd.Tau10.WindowLayout_guard
import BurnsideOdd.Tau10.WindowLayout_stream

namespace BurnsideOdd.LongPrepared

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

open Sp12X (seg_concat CellCap)

open Sp12Y (arc arc_length arc_letter arc_add arc_power arc_frac arc_sub Agrees)

variable {α : Type*}

structure Agreement (V a : List α) where
  r : ℕ
  t : ℕ
  B : ℕ
  rpos : 0 < r
  tpos : 0 < t
  length_lo : 32*a.length ≤ B
  length_hi : B < V.length+a.length
  same : Agrees V a r t B
  left : BurnsideOdd.pw V (r-1) ≠ BurnsideOdd.pw a (t-1)
  right : BurnsideOdd.pw V (r+B) ≠ BurnsideOdd.pw a (t+B)

theorem maximal_agreement {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {V : Wd m} (nr : NonRoot T V) (failure : ¬ PreparedLayout.Short32 (ctxR T) V) :
    ∃ a ∈ (ctxR T).Root, Nonempty (Agreement V a) := by
  classical
  unfold PreparedLayout.Short32 S47.Short at failure
  push Not at failure
  obtain ⟨W,fW,a,ha,z,hz,fz,big⟩ := failure
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have vp := nr.1.length_pos
  have ap := (ax.root_primitive a ha).length_pos
  let P := fun B => ∃ r t, Agrees V a r t B
  have bound {B} (h : P B) : B < V.length+a.length := by
    obtain ⟨r,t,same⟩ := h
    let u := arc V vp r B
    have fu : FracPower a u := fracPower_of_letters ap fun j hj => by
      change j < (arc V vp r B).length at hj
      simp only [arc_length] at hj
      exact (arc_letter vp (r:=r) hj).trans (same j hj)
    by_contra! ge
    obtain ⟨i,eq⟩ := common_frac_power nr.1 (ax.root_primitive a ha) (arc_frac V vp r B) fu (by simp only [arc_length]; omega)
    exact nr.2.2.2 ((mem_root T).1 ((S71b.rotate_back vp eq) ▸ ax.root_rotate a ha _))
  have start : P z.length := by
    obtain ⟨r,rs⟩ := (S47.frac_sub fW hz).letters
    obtain ⟨t,ts⟩ := fz.letters
    exact ⟨r,t,fun j hj => (rs j hj).symm.trans (ts j hj)⟩
  let B := Nat.findGreatest P (V.length+a.length)
  obtain ⟨r,t,hs⟩ : P B := Nat.findGreatest_spec (bound start).le start
  have lo : z.length ≤ B := Nat.le_findGreatest (bound start).le start
  have hi := bound (show P B from ⟨r,t,hs⟩)
  have maximal : ¬ P (B+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self B) hi
  let R := r+V.length
  let S := t+a.length
  have same : Agrees V a R S B := by
    intro j hj
    simpa only [R,S,Nat.add_right_comm r V.length j,Nat.add_right_comm t a.length j,
      pw_add_length] using (hs j hj)
  refine ⟨a,ha,⟨⟨R,S,B,by dsimp [R];omega,by dsimp [S];omega,by omega,hi,same,?_,?_⟩⟩⟩
  · intro eq
    apply maximal
    refine ⟨R-1,S-1,?_⟩
    intro j hj
    cases j with
    | zero => simpa using eq
    | succ j =>
      have hr : R-1+(j+1) = R+j := by dsimp [R];omega
      have ht : S-1+(j+1) = S+j := by dsimp [S];omega
      rw [hr,ht]
      exact same j (by omega)
  · intro eq
    apply maximal
    exact ⟨R,S,fun j hj => by
      by_cases h : j=B
      · simpa [h] using eq
      · exact same j (by omega)⟩

private theorem arc_eq {V a : List α} (vp ap) {r t l : ℕ}
    (eq : Agrees V a r t l) : arc V vp r l = arc a ap t l := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j<l
  · rw [arc_letter vp hj,arc_letter ap hj]; exact eq j hj
  · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by simp;omega)]

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {V a : Wd m}

private theorem arc_nonperiod (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (vp)
    {r l i j : ℕ} (room : i+11*a.length ≤ l)
    (shared : FracPower a (arc V vp (r+i) (11*a.length)))
    (index : j+a.length < l)
    (bad : BurnsideOdd.pw V (r+j) ≠ BurnsideOdd.pw V (r+(j+a.length))) :
    ∀ c∈(ctxR T).Root, ¬FracPower c (arc V vp r l) := by
  intro c hc fc
  have sub := arc_sub V vp (r:=r) room
  have eq := ax.root_length_eq ha hc shared (S47.frac_sub fc sub) (by rw [arc_length];exact le_rfl)
  have p := fc.period j (by rw [arc_length,eq];exact index)
  rw [eq,arc_letter vp (by omega : j<l),arc_letter vp index] at p
  exact bad p

def Agreement.atLap (h : Agreement V a) (vp : 0 < V.length) (j : ℕ) : Agreement V a := by
  let e := (h.r-1)%V.length + j*V.length
  have modEq : e % V.length = (h.r-1)%V.length := by simp [e]
  have shift (i : ℕ) : BurnsideOdd.pw V (e+i) = BurnsideOdd.pw V ((h.r-1)+i) := by
    apply S71.pw_congr
    rw [Nat.add_mod,modEq,← Nat.add_mod]
  have rp := h.rpos
  refine ⟨e+1,h.t,h.B,by omega,h.tpos,h.length_lo,h.length_hi,?_,?_,?_⟩
  · intro i hi
    rw [Nat.add_assoc,shift,show h.r-1+(1+i)=h.r+i by omega]
    exact h.same i hi
  · simpa only [Nat.add_sub_cancel,Nat.add_zero] using
      (show BurnsideOdd.pw V (e+0) ≠ _ from (shift 0) ▸ (by simpa using h.left))
  · rw [Nat.add_assoc,shift,show h.r-1+(1+h.B)=h.r+h.B by omega]
    exact h.right

theorem arc_inside {α : Type*} (V : List α) (vp) {l s e t : ℕ}
    (lo : s≤l) (hi : l+t≤s+e) : arc V vp l t <:+: arc V vp s e := by
  convert arc_sub V vp (r:=s) (i:=l-s) (t:=t) (l:=e) (by omega) using 2
  omega

theorem agreement_power (h : Agreement V a) (vp : 0<V.length) (ap : 0<a.length)
    (j times : ℕ) (fits : j+times*a.length≤h.B) :
    arc V vp (h.r+j) (times*a.length) = GapMid.pw (a.rotate (h.t+j)) times := by
  rw [← arc_power a ap]
  apply arc_eq
  intro i hi
  simpa only [Nat.add_assoc] using h.same (j+i) (by omega)

def Unreadable (C : RankCtx α) (w : List α) := ∀ c∈C.Root, ¬FracPower c w

theorem left_block (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (vp)
    (h : Agreement V a) : Unreadable (ctxR T) (arc V vp (h.r-1) (1+11*a.length)) := by
  have ap := (ax.root_primitive a ha).length_pos
  have rp := h.rpos
  have tp := h.tpos
  have lo := h.length_lo
  apply arc_nonperiod ax ha vp (i:=1) (j:=0) (by omega)
  · rw [Nat.sub_add_cancel rp]
    apply fracPower_of_letters ap (ρ:=h.t)
    intro j hj
    rw [arc_length] at hj
    rw [arc_letter vp hj]
    exact h.same j (by omega)
  · omega
  · rw [Nat.add_zero,Nat.zero_add,show h.r-1+a.length=h.r+(a.length-1) by omega,
        h.same _ (by omega : a.length-1<h.B),
        show h.t+(a.length-1)=h.t-1+a.length by omega,pw_add_length]
    exact h.left

theorem right_block (ax : (ctxR T).Axioms) (ha : a∈(ctxR T).Root) (vp)
    (h : Agreement V a) : Unreadable (ctxR T) (arc V vp (h.r+h.B-11*a.length) (11*a.length+1)) := by
  have ap := (ax.root_primitive a ha).length_pos
  have lo := h.length_lo
  apply arc_nonperiod ax ha vp (i:=0) (j:=10*a.length) (by omega)
  · rw [Nat.add_zero,show h.r+h.B-11*a.length=h.r+(h.B-11*a.length) by omega]
    apply fracPower_of_letters ap (ρ:=h.t+(h.B-11*a.length))
    intro j hj
    rw [arc_length] at hj
    rw [arc_letter vp hj,Nat.add_assoc,Nat.add_assoc]
    exact h.same _ (by omega)
  · omega
  · rw [show h.r+h.B-11*a.length+10*a.length=h.r+(h.B-a.length) by omega,
        show h.r+h.B-11*a.length+(10*a.length+a.length)=h.r+h.B by omega,
        h.same _ (by omega : h.B-a.length<h.B)]
    intro eq
    apply h.right
    rw [← eq,show h.t+h.B=(h.t+(h.B-a.length))+a.length by omega,pw_add_length]

end BurnsideOdd.LongPrepared
