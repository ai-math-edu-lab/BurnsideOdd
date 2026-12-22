import BurnsideOdd.Tau10.UnpreparedAndEmpty_empty
import BurnsideOdd.Tau10.RowConstruction_protected

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem window_lap {x : ℕ} (lo : w.q ≤ x) (hi : x+w.V.length ≤ stop w) :
    seg (output w) x (x+w.V.length) = w.V.rotate ((x-w.q)%w.V.length) := by
  obtain ⟨win,room⟩ := RowConstruction.window_segment w
  have diff : stop w - w.q = 10*w.V.length := by unfold stop; omega
  have aligned := L718.seg_aligned (g:=0) room (by unfold stop; omega)
    (by rw [diff,GapMid.length_pw]; omega : 0+(stop w-w.q) ≤ (GapMid.pw w.V 10).length)
    (by
      refine win.trans ?_
      rw [diff,Nat.zero_add,S71d.seg,List.drop_zero,List.take_of_length_le (by rw [GapMid.length_pw])]) lo hi
  simp only [Nat.zero_add] at aligned
  rw [aligned,GapMid.seg_pw_rot w.V w.pre.2.1.1.length_pos (by unfold stop at hi; omega),
    List.rotate_mod]

theorem located_donor_lap (floor : 377 ≤ n) (a : Layout w) (r : Bool)
    {i : ℕ} (mark : i ∈ (a.arm r).marks w) (gap : w.G = [])
    {P u S b : Wd m} (oc : (ctxR s.val).LongOcc 53 (a.operand r) P u S)
    (root : b ∈ (ctxR s.val).Root) (fr : FracPower b u)
    (beg : P.length ≤ (readerMark a r i).lo)
    (reach : a.armOrigin r+(a.arm r).size ≤ P.length+u.length) :
    let I := a.arm r
    let c := if r then I.lo else I.hi
    let x := if r then I.lo else I.hi-w.V.length
    let t := if r then FreeGroup.invRev b else b
    I.lo ≤ x ∧ x+w.V.length ≤ I.hi ∧
      seg (output w) x (x+w.V.length) = w.V.rotate ((c-w.q)%w.V.length) ∧
      t ∈ (ctxR s.val).Root ∧ FracPower t (w.V.rotate ((c-w.q)%w.V.length)) := by
  have ml := RowConstruction.lap_length w
  rw [gap,List.length_nil,Nat.add_zero] at ml
  obtain ⟨pos,_,off⟩ := RowConstruction.mark_coords a r mark
  have bounds := (RowConstruction.partition a).bounds _ (show a.arm r ∈ a.pieces by
    cases r <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  have vp := w.pre.2.1.1.length_pos
  let I := a.arm r
  let x := if r then I.lo else I.hi-w.V.length
  let c := if r then I.lo else I.hi
  have fit : I.lo ≤ x ∧ x+w.V.length ≤ I.hi := by
    change _+w.mark.length ≤ I.hi-I.lo at off
    cases r <;> simp only [x,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have qx := bounds.1.trans fit.1
  have lap := window_lap qx (fit.2.trans bounds.2.2)
  have phase : (x-w.q)%w.V.length = (c-w.q)%w.V.length := by
    cases r
    · have e : c-w.q = (x-w.q)+w.V.length := by
        simp only [x,c,Bool.false_eq_true,ite_false] at *; omega
      rw [e,Nat.add_mod_right]
    · rfl
  rw [phase] at lap
  have ar := RowConstruction.arm_read a r true fit.1 (by omega : x<x+w.V.length) fit.2
  simp only [ite_true] at ar
  let O := a.armOrigin r
  have word : seg (a.operand r) P.length (P.length+u.length) = u := GapMid.seg_eq oc.1
  have cut : FracPower b (if r then FreeGroup.invRev (seg (output w) x (x+w.V.length))
                            else seg (output w) x (x+w.V.length)) := by
    rw [ar]
    apply S47.frac_sub fr
    rw [←word]
    apply seg_sub
    · rw [pos] at beg
      change _+w.mark.length ≤ I.hi-I.lo at off
      change P.length ≤ O+(if r then I.hi-(x+w.V.length) else x-I.lo)
      cases r <;> simp only [x,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
    · change O+(if r then I.hi-x else x+w.V.length-I.lo) ≤ _
      change O+(I.hi-I.lo) ≤ _ at reach
      split <;> omega
  rw [lap] at cut
  change I.lo ≤ x ∧ x+w.V.length ≤ I.hi ∧ _ = w.V.rotate ((c-w.q)%w.V.length) ∧
    (if r then FreeGroup.invRev b else b) ∈ (ctxR s.val).Root ∧
    FracPower (if r then FreeGroup.invRev b else b) (w.V.rotate ((c-w.q)%w.V.length))
  refine ⟨fit.1,fit.2,lap,?_⟩
  by_cases hr : r = true
  · simp only [hr,ite_true] at cut ⊢
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    exact ⟨by simpa only [ctxR_winv] using ax.root_inv _ root,
      by simpa only [FreeGroup.invRev_invRev] using fracPower_invRev cut⟩
  · simp only [hr] at cut ⊢
    exact ⟨root,cut⟩

theorem donor_rotation (floor : 377 ≤ n) {p : Bool} (row : RealizedRow w p)
    (r : Bool) {i : ℕ} (mark : i ∈ (row.a.arm r).marks w) (gap : w.G = [])
    {P u S b : Wd m} (oc : (ctxR s.val).LongOcc 53 (row.a.operand r) P u S)
    (root : b ∈ (ctxR s.val).Root) (fr : FracPower b u)
    (beg : P.length ≤ (readerMark row.a r i).lo)
    (reach : row.a.armOrigin r+(row.a.arm r).size ≤ P.length+u.length)
    (eq : b.length = (w.a₀++w.a₁).length) :
    let c := if r then (row.a.arm r).lo else (row.a.arm r).hi
    ∃ a₀ a₁, R78Data s.val w.V a₀ a₁ [] ((c-w.q)%w.V.length) 10 ∧
      a₀.length = w.a₀.length ∧ (a₀++a₁).length = b.length := by
  dsimp only
  let c := if r then (row.a.arm r).lo else (row.a.arm r).hi
  let V := w.V.rotate ((c-w.q)%w.V.length)
  let t := if r then FreeGroup.invRev b else b
  obtain ⟨_,_,_,ht,f⟩ := located_donor_lap floor row.a r mark gap oc root fr beg reach
  change FracPower t V at f
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨j,read⟩ := f.letters
  let a := t.rotate j
  have pos := (ax.root_primitive _ ht).length_pos
  have al : a.length=b.length := by cases r <;> simp [a,t]
  have lit := S71.block_of_reads (a:=a) (by rw [List.length_rotate]; exact pos)
    (fun z hz => (read z hz).trans (BurnsideOdd.pw_rotate pos j z).symm)
  have remLt : w.a₀.length < a.length := by
    have ne := List.length_pos_iff.mpr w.pre.2.2.1.2.1
    rw [al,eq,List.length_append]; omega
  have vl : V.length = 10*a.length + w.a₀.length := by
    have lap := RowConstruction.lap_length w
    change (w0 _ _ _).length + _ = _ at lap
    rw [Sp12D.w0_length,row.ten,gap,List.length_nil,Nat.add_zero] at lap
    rw [List.length_rotate,al,eq]; exact lap.symm
  have div : V.length / a.length = 10 := by
    rw [vl,Nat.mul_comm 10,Nat.mul_add_div (by omega),Nat.div_eq_of_lt remLt,Nat.add_zero]
  have modEq : V.length % a.length = w.a₀.length := by
    rw [vl,Nat.mul_comm 10,Nat.mul_add_mod,Nat.mod_eq_of_lt remLt]
  rw [div,modEq] at lit
  refine ⟨a.take w.a₀.length,a.drop w.a₀.length,?_,?_,?_⟩
  · rw [R78Data,List.take_append_drop]
    exact ⟨ax.root_rotate _ ht _,by
      intro nil
      have h := congrArg List.length nil
      rw [List.length_drop,List.length_nil] at h; omega,le_rfl,
      by simpa only [List.append_nil] using lit,Or.inl rfl⟩
  · simp [Nat.min_eq_left remLt.le]
  · rwa [List.take_append_drop]

end BurnsideOdd.TenRows.UnpreparedAndEmpty
