import BurnsideOdd.Tau10.RowConstruction_twocuts

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

private theorem read_housing (floor : 377 ≤ n) {I : Span} (l : w.q ≤ I.lo) (e : I.hi ≤ stop w)
    (r : Bool) {V : Wd m} (rd : V = if r then FreeGroup.invRev (seg (output w) I.lo I.hi)
      else seg (output w) I.lo I.hi) (frac : (ctxR s.val).IsFrac V) : (I.marks w).card ≤ 1 := by
  apply fraction_housing floor l e
  rw [rd] at frac
  cases r
  · exact frac
  · have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    change (ctxR s.val).IsFrac _
    simpa only [ite_true,ctxR_winv,FreeGroup.invRev_invRev] using ax.isFrac_winv frac

theorem two_clip_reader (floor : 377 ≤ n) (tight : Tight s.val w.V) (both : ∀ i, a.clipped i)
    (many : ∀ i, 1 < ((a.arm i).marks w).card) (r : Bool) {d : ℕ} (ent : a.entry r true d) :
    Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
  obtain ⟨f,P,u,S,occ,reach,_,_⟩ := ent
  let O := a.armOrigin r
  let E := O+(a.arm r).size
  change P.length<E ∧ E≤P.length+u.length at reach
  have bounds (i : Bool) := (partition a).bounds _ (show a.arm i ∈ a.pieces by cases i <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  have pos (i : Bool) : (a.arm i).lo < (a.arm i).hi := by
    obtain ⟨j,jm⟩ := Finset.card_pos.mp (show 0 < ((a.arm i).marks w).card by have := many i; omega)
    have := (Finset.mem_filter.mp jm).2
    have := mark_pos w; omega
  obtain ⟨b,hb,fu,big⟩ := occ.2.2
  have ru := GapMid.seg_eq occ.1
  have sub {x y : ℕ} (lx : P.length ≤ x) (ye : y ≤ P.length+u.length) :
      (ctxR s.val).IsFrac (seg (if f then a.operand r else a.rawWord r) x y) :=
    ⟨b,hb,S47.frac_sub fu (ru ▸ seg_sub _ lx ye)⟩
  have after : O < P.length := by
    by_contra! before
    have frac := sub before reach.2
    have read := arm_read a r f le_rfl (pos r) le_rfl
    have rd : seg (if f then a.operand r else a.rawWord r) O E =
        (if r then FreeGroup.invRev (seg (output w) (a.arm r).lo (a.arm r).hi)
         else seg (output w) (a.arm r).lo (a.arm r).hi) := by
      cases r <;> simpa only [O,E,Span.size,Bool.false_eq_true,ite_false,ite_true,Nat.sub_self,Nat.add_zero] using read.symm
    exact (many r).not_ge (read_housing floor (bounds r).1 (bounds r).2.2 r rd frac)
  have cuts := two_cuts a both r
  have ed : (armPrefix a r).length=E := cuts.edge
  cases f
  · let J : Span := ⟨w.q,stop w⟩
    have rd := inward_read a r J cuts.raw.1 (by change w.q ≤ stop w; unfold stop; omega) cuts.raw.2
    have sh : S47.Short (ctxR s.val) 12 (seg (a.rawWord r) (inSpan a r J).lo (inSpan a r J).hi) := by
      rw [rd]; have v := visible_short (w:=w) floor tight (x:=w.q) (y:=stop w) le_rfl le_rfl
      cases r
      · exact v
      · simpa only [J,ite_true,ctxR_winv] using LayLarge.short_winv s.val (hyps s.val (by omega) (by decide) (by omega)).1 v
    have escape : (inSpan a r J).hi < P.length+u.length := by
      by_contra! stop
      have inf : u <:+: seg (a.rawWord r) (inSpan a r J).lo (inSpan a r J).hi := by
        rw [←ru]; exact seg_sub _ (cuts.near.trans_le after.le) stop
      have := sh b hb _ inf fu; omega
    have caps := cuts.order
    rw [ed] at caps
    have fop := sub (reach.1.le.trans caps) (cuts.far.trans escape.le)
    have rd' := inward_read a r (a.arm (!r)) (cuts.raw.1.trans (bounds _).1) (arm_order a _)
      ((bounds _).2.2.trans cuts.raw.2)
    exact False.elim ((many (!r)).not_ge (read_housing floor (bounds _).1 (bounds _).2.2 r rd' fop))
  · have len := congrArg List.length occ.1
    simp only [ite_true,List.length_append] at len
    have sh := band_twelve a floor tight r true (pos r)
    simp only [ite_true] at ru
    refine ⟨b,hb,P.length,P.length+u.length,by omega,by omega,by rw [ru]; exact fu,by omega,?_⟩
    intro c hc v hv fv
    apply sh c hc v _ fv
    exact hv.trans (seg_sub _ after.le ed.le)

end BurnsideOdd.TenRows.RowConstruction
