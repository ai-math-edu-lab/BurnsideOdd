import BurnsideOdd.Tau10.RowConstruction_transfer

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem arm_order (r : Bool) : (a.arm r).lo ≤ (a.arm r).hi := by
  unfold Layout.arm Layout.slot Layout.span
  dsimp only
  have le := bd_mono a (Nat.le_succ (if r then 5 else 0))
  exact max_le_max_left _ (min_le_min_right _ le)

theorem clip_end (r : Bool) (h : a.clipped r) :
    if r then (a.arm r).hi = stop w else (a.arm r).lo = w.q := by
  obtain ⟨b0,b6⟩ := bd_ends a
  cases r
  · change a.cuts.raw < w.q ∧ _ at h
    change visible w (a.bd 0) = w.q
    rw [b0]; unfold visible; omega
  · change _ ∧ stop w < a.cuts.rawEnd at h
    change visible w (a.bd 6) = stop w
    rw [b6]; unfold visible stop at *; omega

private theorem outer_frac (floor : 377 ≤ n) (r : Bool) {d : ℕ} (entr : a.entry r false d) :
    (ctxR s.val).IsFrac (seg (output w) (a.outerSpan r d).lo (a.outerSpan r d).hi) := by
  obtain ⟨fixed,P,u,S,occ,enter,eq,pos⟩ := entr
  change P.length ≤ a.armOrigin r ∧ a.armOrigin r < P.length+u.length at enter
  change d = min (a.armOrigin r + (a.arm r).size) (P.length+u.length) -
    max (a.armOrigin r) P.length at eq
  have endp : a.armOrigin r + d ≤ P.length+u.length := by omega
  have lim : d ≤ (a.arm r).size := by omega
  obtain ⟨b,hb,fu,_⟩ := occ.2.2
  have eqU := GapMid.seg_eq occ.1
  have frac : (ctxR s.val).IsFrac
      (seg (if fixed then a.operand r else a.rawWord r) (a.armOrigin r) (a.armOrigin r+d)) :=
    ⟨b,hb,S47.frac_sub fu (eqU ▸ seg_sub _ enter.1 endp)⟩
  let I := a.arm r
  have ord := arm_order a r
  cases r
  · change (ctxR s.val).IsFrac (seg (output w) (a.arm false).lo ((a.arm false).lo+d))
    unfold Span.size at lim
    have read := arm_read a false fixed (x:=(a.arm false).lo) (y:=(a.arm false).lo+d)
      le_rfl (by omega) (by omega)
    simp only [Bool.false_eq_true,ite_false,Nat.sub_self,Nat.add_zero,Nat.add_sub_cancel_left] at read
    rwa [read]
  · change (ctxR s.val).IsFrac (seg (output w) ((a.arm true).hi-d) (a.arm true).hi)
    unfold Span.size at lim
    have read := arm_read a true fixed (x:=(a.arm true).hi-d) (y:=(a.arm true).hi)
      (by omega) (by omega) le_rfl
    simp only [ite_true,Nat.sub_self,Nat.add_zero,show (a.arm true).hi-((a.arm true).hi-d)=d by omega] at read
    rw [← read] at frac
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    simpa only [ctxR_winv,FreeGroup.invRev_invRev] using ax.isFrac_winv frac

theorem terminal_read (floor : 377 ≤ n) (t : Trims a) (r : Bool) (i : ℕ)
    (h : i ∈ terminal t r) : ∃ root ∈ (ctxR s.val).Root,
    FracPower root (if r then seg (output w) (start w i) (stop w)
      else seg (output w) w.q (start w i + w.mark.length)) := by
  have shrink {x y l e} (f : (ctxR s.val).IsFrac (seg (output w) l e)) (lx : l ≤ x) (ye : y ≤ e) :
      (ctxR s.val).IsFrac (seg (output w) x y) :=
    let ⟨b,hb,fr⟩ := f; ⟨b,hb,S47.frac_sub fr (seg_sub _ lx ye)⟩
  have len := mark_pos w
  have gridLo : w.q ≤ start w i := by unfold start; omega
  rcases Finset.mem_union.mp h with debit | flank
  · unfold TenRows.debit at debit
    split at debit
    next clip =>
      obtain ⟨_,l,e⟩ := Finset.mem_filter.mp debit
      have maxO := (t.maxOuter r clip).1
      rcases maxO with zero | ent
      · cases r <;> simp only [Layout.outerSpan,zero,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Nat.sub_zero] at l e <;> omega
      have frac := outer_frac a floor r ent
      have stopEq := clip_end a r clip
      cases r
      · change (a.arm false).lo = w.q at stopEq
        exact shrink frac (by change (a.arm false).lo ≤ w.q; omega) e
      · change (a.arm true).hi = stop w at stopEq
        exact shrink frac l (by change stop w ≤ (a.arm true).hi; omega)
    next => simp at debit
  · obtain ⟨gi,l,e⟩ := Finset.mem_filter.mp flank
    have fit := (Finset.mem_filter.mp gi).2
    obtain ⟨_,_,_,_,_,rf,lf,_⟩ := a.cuts.win.1.2.2.2.1
    cases r
    · change start w i + w.mark.length ≤ visible w a.cuts.s₀ at e
      unfold visible at e
      exact shrink (lf (by change w.q < a.cuts.s₀; omega)) le_rfl (by omega)
    · change visible w a.cuts.s₃ ≤ start w i at l
      unfold visible at l
      exact shrink (rf (by change a.cuts.s₃ ≤ stop w; omega)) (by omega) le_rfl

end BurnsideOdd.TenRows.RowConstruction
