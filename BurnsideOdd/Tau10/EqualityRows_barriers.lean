import BurnsideOdd.Tau10.EqualityRows_view

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem portion {W c v : Wd m} {i b e t K}
    (h : OccAt (ctxR s.val) 53 W i v) (root : c ∈ (ctxR s.val).Root) (frac : FracPower c v)
    (short : S47.Short (ctxR s.val) K (seg W b e)) (it : i ≤ t) (bt : b ≤ t)
    (te : t ≤ e) (inHigh : t ≤ i+v.length) :
    min e (i+v.length) < t+K*c.length := by
  let u := min e (i+v.length)
  have h1 := Sp12U.occ_segment h frac it (show u ≤ i+v.length from min_le_right ..)
    (show t ≤ u from le_min te inHigh)
  have h2 := short c root _ (seg_sub W bt (show u ≤ e from min_le_left ..)) h1
  rw [S71d.length_seg W ((min_le_right ..).trans h.end_le)] at h2
  omega

private theorem entrant_false {W c v : Wd m} {i lo e g}
    (h : OccAt (ctxR s.val) 53 W i v) (root : c ∈ (ctxR s.val).Root) (fc : FracPower c v)
    (big : 53*c.length  ≤  v.length) (inside : lo ≤ i) (pre : i < e) (ord : e ≤ g)
    (tight : S47.Short (ctxR s.val) 12 (seg W lo e))
    (loss : S47.Short (ctxR s.val) 20 (seg W e g)) (stop' : i+v.length < g+11*c.length) : False := by
  have l := portion h root fc tight le_rfl inside pre.le (Nat.le_add_right ..)
  by_cases entered : e ≤ i+v.length
  · have r := portion h root fc loss pre.le le_rfl ord entered
    omega
  · omega

theorem far_guard_ten {p} (r : RealizedRow w p) (floor : 377 ≤ n) (full : Full r.b)
    {d : Bool} (outside : ¬r.a.clipped (!d)) :
    ∃ j u, OccAt (ctxR s.val) 53 (r.a.rawWord d) j u ∧ farEdge r.a d  ≤  j ∧
      S47.Short (ctxR s.val) 10 (seg (r.a.rawWord d) (farEdge r.a d) j) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  cases d
  · obtain ⟨P,u,S,turned,after,old⟩ := right_guard r floor full outside
    refine ⟨_,_,⟨P,S,turned.1,rfl⟩,after,?_⟩
    rcases old with nil|⟨D,side,sub⟩
    · change S47.Short _ 10 (seg r.a.cuts.X r.a.cuts.qq P.length)
      rw [nil];exact S47.short_nil ax (by decide)
    · exact (S47.side_short ax side).infix sub
  · obtain ⟨P,u,S,e,turned,side,edge,spell⟩ := left_guard r full outside
    have turn := longOcc_winv ax turned.1
    have word := turned.1.1
    have length := congrArg List.length word
    simp only [List.length_append] at length
    have segE := GapMid.seg_eq (show r.a.cuts.X=(P++u)++e++r.a.cuts.X.drop r.a.cuts.pp by
      calc
        _ = P++u++S := word
        _ = _ := by rw [spell]; simp only [List.append_assoc])
    simp only [List.length_append,edge] at segE
    have small := LayLarge.short_winv s.val ax (S47.side_short ax side)
    rw [←segE] at small
    have pq := r.a.cuts.win.1.2.2.2.1.2.1.1
    have pp : r.a.cuts.pp ≤ r.a.cuts.X.length := pq.2.2.1.trans pq.2.2.2.1
    have mirror := LayLarge.seg_winv (ctxR s.val).inv r.a.cuts.X
      (i:=r.a.cuts.X.length-r.a.cuts.pp) (j:=S.length) (by omega) (by omega)
    rw [show r.a.cuts.X.length-S.length=P.length+u.length by omega,
      show r.a.cuts.X.length-(r.a.cuts.X.length-r.a.cuts.pp)=r.a.cuts.pp by omega] at mirror
    rw [←mirror,ctxR_winv] at small
    simp only [ctxR_winv] at turn
    refine ⟨S.length,_,⟨_,_,turn,by simp⟩,?_,small⟩
    change r.a.cuts.X.length-r.a.cuts.pp ≤ S.length;omega

theorem far_guard_high {p} (r : RealizedRow w p) (floor : 377 ≤ n) (full : Full r.b)
    {d : Bool} (outside : ¬r.a.clipped (!d)) :
    ∃ j u, OccAt (ctxR s.val) 53 (r.a.rawWord d) j u ∧ farEdge r.a d  ≤  j ∧
      S47.Short (ctxR s.val) 20 (seg (r.a.rawWord d) (farEdge r.a d) j) := by
  obtain ⟨j,u,h,b,short⟩ := far_guard_ten r floor full outside
  exact ⟨j,u,h,b,short.mono (by decide)⟩

theorem raw_entrant_false {p} (r : RealizedRow w p) (floor : 377 ≤ n) (full : Full r.b)
    {d : Bool} (outside : ¬r.a.clipped (!d)) (view : ArmView r.a d)
    {P u S : Wd m} (h : (ctxR s.val).LongOcc 53 (r.a.rawWord d) P u S)
    (touch : P.length < (survivor r.a d).length ∧ (survivor r.a d).length  ≤  P.length+u.length) : False := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  let W := r.a.rawWord d
  have occ : OccAt (ctxR s.val) 53 W P.length u := ⟨P,S,h,rfl⟩
  obtain ⟨c,root,fc,big⟩ := occ.root
  have start : r.a.armOrigin d ≤ P.length := by
    by_contra! before
    exact view.covered ⟨c,root,Sp12U.occ_segment occ fc before.le touch.2 (by have := view.endAt;omega)⟩
  obtain ⟨j,z,far,le,small⟩ := far_guard_high r floor full outside
  obtain ⟨zroot,hz,fz,_⟩ := far.root
  have ord := view.before
  have end' := OccAt.overlap ax occ far (lt_of_lt_of_le touch.1 (ord.trans le)) root fc hz fz
  change _ < j+11*min c.length zroot.length at end'
  have mm := min_le_left c.length zroot.length
  exact entrant_false occ root fc big start (touch.1.trans_le ord) le view.stream small (by omega)

end

end BurnsideOdd.TenRows.EqualityRows
