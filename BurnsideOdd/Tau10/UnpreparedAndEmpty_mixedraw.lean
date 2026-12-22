import BurnsideOdd.Tau10.UnpreparedAndEmpty_eprotection

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71c S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
open private housed_pair from BurnsideOdd.Tau10.UnpreparedAndEmpty_clearance in
theorem mixed_raw_central (floor : 377≤n) (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩)
    (o : Bool) (clip : row.a.clipped o) (opp : ¬row.a.clipped (!o))
    {i} (mi : i∈(row.a.arm o).marks w) {Q u R : Wd m}
    (oc : (ctxR s.val).LongOcc 53 (row.a.rawWord o) Q u R)
    (near : row.a.armOrigin o≤Q.length) (early : Q.length<(readerMark row.a o i).hi) : False := by
  obtain ⟨l,lg,t,tg,lt,⟨ll,lh⟩,⟨tl,th⟩,rawL,rawR,_⟩ := empty_central row e key slots
  let I : Span := ⟨start w l,start w t+w.mark.length⟩
  have sep := mark_spacing w lt
  have ⟨ig,il,ih⟩ := Finset.mem_filter.mp mi
  have iq : w.q≤start w i := by unfold start;omega
  have lq : w.q≤start w l := by unfold start;omega
  have tq : w.q≤start w t := by unfold start;omega
  have le := (Finset.mem_filter.mp lg).2
  have te := (Finset.mem_filter.mp tg).2
  have raw := inward_read row.a o I rawL (by dsimp [I];omega) rawR
  have no : ¬(ctxR s.val).IsFrac (seg (row.a.rawWord o) (inSpan row.a o I).lo (inSpan row.a o I).hi) := by
    intro f
    have lim := read_housing floor (I:=I) lq te o raw f
    exact (housed_pair lt.ne (Finset.mem_filter.mpr ⟨lg,le_rfl,by dsimp [I];omega⟩ : l∈I.marks w)
      (Finset.mem_filter.mpr ⟨tg,by dsimp [I];omega,le_rfl⟩)).not_ge lim
  have alive := live_pair row.a ((congrArg (fun q : Tuple => q.2.2.1) row.counts).symm.trans
    (congrArg (fun q : Key => q.2.2.2.1) key))
  have sh := (mixed_stream row.a floor row.hypotheses.1 o clip opp alive).1
  have ⟨d,hd,fu,big⟩ := oc.2.2
  have eq := GapMid.seg_eq oc.1
  have escapes : farCut row.a o<Q.length+u.length := by
    by_contra! stop
    have cap := sh d hd _ (eq ▸ seg_sub _ near stop) fu
    omega
  have pq := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := row.a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have rawEnd : row.a.cuts.rawEnd=row.a.cuts.raw+(row.a.cuts.qq-row.a.cuts.pp) := rfl
  apply no
  refine ⟨d,hd,S47.frac_sub fu (eq ▸ seg_sub _ ?_ ?_)⟩
  · cases o
    · change row.a.cuts.raw<w.q ∧ _ at clip
      change start w i+w.mark.length≤visible w (row.a.bd 1) at ih
      unfold visible at ih
      have ord : i<l := by by_contra! bad;have := start_mono w bad;omega
      have dis := mark_spacing w ord
      simp only [I,inSpan,rawPos,readerMark,Bool.false_eq_true,ite_false] at early ⊢
      omega
    · change visible w (row.a.bd 5)≤start w i at il
      unfold visible at il
      have ord : t < i := by by_contra! bad;have := start_mono w bad;omega
      have dis := mark_spacing w ord
      simp only [I,inSpan,rawPos,readerMark,ite_true] at early ⊢
      omega
  · cases o <;> simp only [I,inSpan,rawPos,farCut,ite_true,ite_false,Bool.false_eq_true] at escapes ⊢ <;> omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
