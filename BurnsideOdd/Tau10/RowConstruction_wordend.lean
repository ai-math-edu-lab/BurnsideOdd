import BurnsideOdd.Tau10.RowConstruction_escape

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem beyond_guard (floor : 377≤n) (r : Bool) (cl : a.clipped r)
    (outside : ¬(a.cuts.raw≤w.q ∧ stop w≤a.cuts.rawEnd)) :
    (inSpan a r (windowRaw a)).hi=farCut a r ∧
    ∃ P u S, (ctxR s.val).LongOcc 53 (a.rawWord r) P u S ∧ farCut a r≤P.length ∧
      S47.Short (ctxR s.val) 10 (seg (a.rawWord r) (farCut a r) P.length) := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have re : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  cases r
  · change a.cuts.raw<w.q ∧ _ at cl
    exact ⟨by simp only [farCut,inSpan,rawPos,windowRaw,Bool.false_eq_true,ite_false];omega,
      right_outguard a floor (by omega)⟩
  · change _ ∧ stop w<a.cuts.rawEnd at cl
    constructor
    · simp only [farCut,inSpan,rawPos,windowRaw,ite_true];omega
    obtain ⟨P,u,S,tr,bf,sh⟩ := left_outguard a floor (by omega)
    have sz := congrArg List.length tr.1
    simp only [List.length_append] at sz
    have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
    have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    refine ⟨FreeGroup.invRev S,FreeGroup.invRev u,FreeGroup.invRev P,by change (ctxR s.val).LongOcc (5*10+3) (FreeGroup.invRev a.cuts.X) _ _ _; simpa only [ctxR_winv] using longOcc_winv ax tr,?_,?_⟩
    · change a.cuts.X.length-a.cuts.pp≤_; rw [FreeGroup.invRev_length];omega
    · rw [FreeGroup.invRev_length,show S.length=a.cuts.X.length-(P.length+u.length) by omega]
      change S47.Short _ _ (seg (FreeGroup.invRev _) (a.cuts.X.length-a.cuts.pp) _)
      rw [flipped_seg (s:=s) _ bf (by omega)]
      simpa only [ctxR_winv] using LayLarge.short_winv s.val ax sh

theorem clip_no_raw (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (t : Trims a) (r : Bool) (cl : a.clipped r)
    (mid : ∃ i, 1≤ i ∧ i≤4 ∧ (a.slot i).lo<(a.slot i).hi)
    {P u S : Wd m} (oc : (ctxR s.val).LongOcc 53 (a.rawWord r) P u S)
    (near : a.armOrigin r≤P.length) (enter : P.length<(armPrefix a r).length) : False := by
  have edge := one_edge a r (clip_live a r cl) mid
  by_cases full : a.cuts.raw≤w.q ∧ stop w≤a.cuts.rawEnd
  · exact full_escape a floor tight r cl full (clipped_five a odd floor tight old t r cl) oc near (by omega)
  have ⟨far,Q,v,R,gd,bf,sd⟩ := beyond_guard a floor r cl full
  have sh := landed_stream a floor tight r cl
  rw [far] at sh
  obtain ⟨i,il,ir,live⟩ := mid
  have inner := slot_open a live
  have s1 := slot_order a il
  have s5 := slot_order a (show i+1≤5 by omega)
  have cut := input_band a floor tight
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have size := congrArg List.length a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append] at size
  have le : (armPrefix a r).length≤farCut a r := by
    have b1 : inputCut a 1=a.p.near.length := by simp [inputCut,Spelling.words]
    have b5 : inputCut a 5=a.cuts.X.length-a.p.far.length := by simp [inputCut,Spelling.words];omega
    cases r <;> simp only [armPrefix,farCut,ite_true,ite_false,Bool.false_eq_true,FreeGroup.invRev_length] <;> omega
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
