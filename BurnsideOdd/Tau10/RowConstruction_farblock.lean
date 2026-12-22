import BurnsideOdd.Tau10.RowConstruction_anchorprice
import BurnsideOdd.Tau10.RowConstruction_hidden

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

def farCut (r : Bool) := if r then a.cuts.X.length-a.cuts.pp else a.cuts.qq

theorem far_guard (floor : 377≤n) (old : Original a) (r : Bool) (live : (a.arm (!r)).lo<(a.arm (!r)).hi) :
    ∃ P u S, (ctxR s.val).LongOcc 53 (a.rawWord r) P u S ∧ farCut a r≤P.length ∧
      S47.Short (ctxR s.val) 10 (seg (a.rawWord r) (farCut a r) P.length) := by
  have gd := guards a floor old (!r) live
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  cases r
  · obtain ⟨P,u,S,tr,bf,sh⟩ := gd; exact ⟨P,u,S,tr.1,bf,sh⟩
  · obtain ⟨P,u,S,tr,bf,sh⟩ := gd
    have sz := congrArg List.length tr.1.1
    simp only [List.length_append] at sz
    have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
    have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    refine ⟨FreeGroup.invRev S,FreeGroup.invRev u,FreeGroup.invRev P,by change (ctxR s.val).LongOcc (5*10+3) (FreeGroup.invRev a.cuts.X) _ _ _; simpa only [ctxR_winv] using longOcc_winv ax tr.1,?_,?_⟩
    · change a.cuts.X.length-a.cuts.pp≤_; rw [FreeGroup.invRev_length];omega
    · rw [FreeGroup.invRev_length,show S.length=a.cuts.X.length-(P.length+u.length) by omega]
      change S47.Short _ _ (seg (FreeGroup.invRev _) (a.cuts.X.length-a.cuts.pp) _)
      rw [flipped_seg (s:=s) _ bf (by omega)]
      simpa only [ctxR_winv] using LayLarge.short_winv s.val ax sh

theorem mixed_stream (floor : 377≤n) (tight : Tight s.val w.V) (r : Bool) (cl : a.clipped r)
    (other : ¬a.clipped (!r)) (alive : ∀ i,(a.arm i).lo<(a.arm i).hi) :
    S47.Short (ctxR s.val) 12 (seg (a.rawWord r) (a.armOrigin r) (farCut a r)) ∧
      (armPrefix a r).length ≤ farCut a r := by
  let J := windowRaw a
  have gx := raw_four w floor a.cuts
  obtain ⟨j,_,lo,hi⟩ := gx
  have le := (start_mono w (show j≤j+3 by omega)).trans (Nat.le_add_right (start w (j+3)) w.mark.length)
  have q : w.q≤start w j := by unfold start;omega
  have gl : j+3∈grid w := by rw [grid_eq,Finset.mem_range];omega
  have fit := (Finset.mem_filter.mp gl).2
  have rd := inward_read a r J (Nat.le_max_right ..) (by change max _ _≤min _ _;omega) (Nat.min_le_right ..)
  have short := visible_short (w:=w) floor tight (x:=J.lo) (y:=J.hi) (Nat.le_max_left ..) (Nat.min_le_left ..)
  have cut := (frame_cut a (!r) other (alive _)).1
  have edge := arm_edge a alive r
  have c := clip_end a r cl
  obtain ⟨b0,b6⟩ := bd_ends a
  have ord := bd_mono a (show 1≤5 by decide)
  have l := alive false
  have h := alive true
  change visible w (a.bd 0)<visible w (a.bd 1) at l
  change visible w (a.bd 5)<visible w (a.bd 6) at h
  rw [b0] at l;rw [b6] at h
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have raw : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  cases r
  · change a.cuts.raw<w.q ∧ w.q<a.bd 1 at cl
    change ¬(a.bd 5<stop w ∧ stop w<a.cuts.rawEnd) at other
    have near : (inSpan a false J).lo=a.armOrigin false := by
      change _=a.cuts.pp+(visible w (a.bd 0)-a.cuts.raw);rw [b0];simp only [inSpan,rawPos,J,windowRaw,Bool.false_eq_true,ite_false,visible];omega
    have far : (inSpan a false J).hi=farCut a false := by
      simp only [inSpan,rawPos,J,windowRaw,farCut,Bool.false_eq_true,ite_false];unfold visible at h;omega
    rw [near,far] at rd
    refine ⟨rd ▸ short,?_⟩
    rw [edge]; change a.cuts.pp+(visible w (a.bd 0)-a.cuts.raw)+(visible w (a.bd 1)-visible w (a.bd 0))≤a.cuts.qq
    rw [b0]; unfold visible at *;omega
  · change a.bd 5<stop w ∧ stop w<a.cuts.rawEnd at cl
    change ¬(a.cuts.raw<w.q ∧ w.q<a.bd 1) at other
    have near : (inSpan a true J).lo=a.armOrigin true := by
      change _=a.cuts.X.length-(a.cuts.pp+(visible w (a.bd 6)-a.cuts.raw));rw [b6]
      simp only [inSpan,rawPos,J,windowRaw,ite_true,visible];omega
    have far : (inSpan a true J).hi=farCut a true := by
      simp only [inSpan,rawPos,J,windowRaw,farCut,ite_true];unfold visible at l;omega
    rw [near,far] at rd
    constructor
    · rw [rd];simpa only [ite_true,ctxR_winv] using LayLarge.short_winv s.val (hyps s.val (by omega) (by decide) (by omega)).1 short
    · rw [edge];change a.cuts.X.length-(a.cuts.pp+(visible w (a.bd 6)-a.cuts.raw))+(visible w (a.bd 6)-visible w (a.bd 5))≤a.cuts.X.length-a.cuts.pp
      rw [b6];unfold visible at *;omega

theorem mixed_no_raw (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a) (r : Bool)
    (cl : a.clipped r) (other : ¬a.clipped (!r)) (alive : ∀ i,(a.arm i).lo<(a.arm i).hi)
    {P u S : Wd m} (oc : (ctxR s.val).LongOcc 53 (a.rawWord r) P u S)
    (near : a.armOrigin r≤P.length) (enter : P.length<(armPrefix a r).length) : False := by
  obtain ⟨sh,le⟩ := mixed_stream a floor tight r cl other alive
  obtain ⟨Q,v,R,gd,bf,sd⟩ := far_guard a floor old r (alive _)
  obtain ⟨b,hb,fr,big⟩ := oc.2.2
  have rd := GapMid.seg_eq oc.1
  have frac : FracPower b (seg (a.rawWord r) P.length (P.length+u.length)) := by rw [rd];exact fr
  have size := congrArg List.length oc.1
  simp only [List.length_append] at size
  have gsize := congrArg List.length gd.1
  simp only [List.length_append] at gsize
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have stream := piece ax hb frac (lo:=P.length) (hi:=farCut a r) rfl (sh.infix (seg_sub _ near le_rfl)) le_rfl (by omega)
  by_cases far : P.length+u.length<farCut a r
  · omega
  have tail := tail_short10 ax hb (enter.trans_le le) (by omega : farCut a r≤P.length+u.length) (by omega) frac gd bf sd
  omega

end BurnsideOdd.TenRows.RowConstruction
