import BurnsideOdd.Sp12XStream

namespace BurnsideOdd.Sp12Y

open RankCtx RankR S71 S71b GapMid Sp12X

variable {α : Type*}

def arc (w : List α) (hw : 0 < w.length) (r l : ℕ) : List α :=
  List.ofFn fun j : Fin l => w[(r+j.val)%w.length]'(Nat.mod_lt _ hw)

@[simp] theorem arc_length (w : List α) (hw) (r l) : (arc w hw r l).length = l := by
  simp [arc]

theorem arc_letter {w : List α} (hw) {r l j : ℕ} (hj : j < l) :
    (arc w hw r l)[j]? = BurnsideOdd.pw w (r+j) := by
  rw [List.getElem?_eq_getElem (by simpa using hj)]
  simp [arc, BurnsideOdd.pw, List.getElem?_eq_getElem (Nat.mod_lt _ hw)]

theorem arc_frac (w : List α) (hw) (r l) : FracPower w (arc w hw r l) :=
  fracPower_of_letters hw fun j hj => arc_letter hw (by simpa using hj)

theorem arc_sub (w : List α) (hw) {r l i t : ℕ} (le : i+t ≤ l) :
    arc w hw (r+i) t <:+: arc w hw r l := by
  apply infix_of_getElem (o:=i) (by simpa using le)
  intro j hj
  simp only [arc_length] at hj
  rw [arc_letter hw (by omega : i+j<l),arc_letter hw hj,Nat.add_assoc]

theorem arc_power (w : List α) (hw) (r l) :
    arc w hw r (l*w.length) = GapMid.pw (w.rotate r) l := by
  apply List.ext_getElem?
  intro j
  by_cases small : j < l*w.length
  · rw [arc_letter hw small,S71.getElem?_pow (by simpa using small),BurnsideOdd.pw_rotate hw]
  · rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by rw [length_pw,List.length_rotate];omega)]

def Agrees (V a : List α) (r t B : ℕ) : Prop :=
  ∀ j < B, BurnsideOdd.pw V (r+j) = BurnsideOdd.pw a (t+j)

structure Agreement (V a : List α) where
  r : ℕ
  t : ℕ
  B : ℕ
  rpos : 0 < r
  tpos : 0 < t
  length_lo : 26*a.length ≤ B
  length_hi : B < V.length+a.length
  same : Agrees V a r t B
  left : BurnsideOdd.pw V (r-1) ≠ BurnsideOdd.pw a (t-1)
  right : BurnsideOdd.pw V (r+B) ≠ BurnsideOdd.pw a (t+B)

theorem maximal_agreement {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞)) (hn : 449 ≤ n)
    {V : Wd m} (nr : NonRoot T V) (failure : ¬ Short26 (ctxR T) V) :
    ∃ a ∈ (ctxR T).Root, Nonempty (Agreement V a) := by
  classical
  unfold Short26 S47.Short at failure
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

end BurnsideOdd.Sp12Y
