import BurnsideOdd.Tau10.RowConstruction_farblock

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
theorem entry_reader (floor : 377 ≤ n) (tight : Tight s.val w.V) (r : Bool)
    (many : 1 < ((a.arm r).marks w).card) (edge : (armPrefix a r).length=a.armOrigin r+(a.arm r).size)
    (blocked : ∀ P u S, (ctxR s.val).LongOcc 53 (a.rawWord r) P u S → a.armOrigin r≤P.length →
      P.length<(armPrefix a r).length → False) {d : ℕ} (ent : a.entry r true d) :
    Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
  obtain ⟨f,P,u,S,occ,reach,_,_⟩ := ent
  let O := a.armOrigin r
  let E := O+(a.arm r).size
  change P.length<E ∧ E≤P.length+u.length at reach
  have bounds (i : Bool) := (partition a).bounds _ (show a.arm i ∈ a.pieces by cases i <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  have pos : (a.arm r).lo<(a.arm r).hi := by
    obtain ⟨j,jm⟩ := Finset.card_pos.mp (show 0<((a.arm r).marks w).card by omega)
    have := (Finset.mem_filter.mp jm).2; have := mark_pos w;omega
  obtain ⟨b,hb,fu,big⟩ := occ.2.2
  have ru := GapMid.seg_eq occ.1
  have sub {x y : ℕ} (lx : P.length ≤ x) (ye : y ≤ P.length+u.length) :
      (ctxR s.val).IsFrac (seg (if f then a.operand r else a.rawWord r) x y) :=
    ⟨b,hb,S47.frac_sub fu (ru ▸ seg_sub _ lx ye)⟩
  have after : O < P.length := by
    by_contra! before
    have frac := sub before reach.2
    have read := arm_read a r f le_rfl pos le_rfl
    have rd : seg (if f then a.operand r else a.rawWord r) O E =
        (if r then FreeGroup.invRev (seg (output w) (a.arm r).lo (a.arm r).hi)
         else seg (output w) (a.arm r).lo (a.arm r).hi) := by
      cases r <;> simpa only [O,E,Span.size,Bool.false_eq_true,ite_false,ite_true,Nat.sub_self,Nat.add_zero] using read.symm
    exact many.not_ge (read_housing floor (bounds r).1 (bounds r).2.2 r rd frac)
  have ed : (armPrefix a r).length=E := edge
  cases f
  · exact False.elim (blocked P u S occ after.le (by omega))
  · have len := congrArg List.length occ.1
    simp only [ite_true,List.length_append] at len
    have sh := band_twelve a floor tight r true pos
    simp only [ite_true] at ru
    refine ⟨b,hb,P.length,P.length+u.length,by omega,by omega,by rw [ru]; exact fu,by omega,?_⟩
    intro c hc v hv fv
    apply sh c hc v _ fv
    exact hv.trans (seg_sub _ after.le ed.le)

end BurnsideOdd.TenRows.RowConstruction
