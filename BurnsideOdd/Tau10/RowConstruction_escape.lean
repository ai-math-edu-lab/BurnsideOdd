import BurnsideOdd.Tau10.RowConstruction_remcost

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

noncomputable def beyond (r : Bool) : Span :=
  if r then ⟨w.q,(a.arm r).lo⟩ else ⟨(a.arm r).hi,stop w⟩

theorem beyond_two (r : Bool) (cl : a.clipped r) (few : ((a.arm r).marks w).card≤5) :
    2≤((beyond a r).marks w).card := by
  have endp := clip_end a r cl
  have g {z : ℕ} (h : z≤8) : z ∈ grid w := by rw [grid_eq,Finset.mem_range];omega
  have q (z : ℕ) : w.q≤start w z := by unfold start;omega
  have sep {x y : ℕ} (lt : x<y) : start w x+w.mark.length≤start w y := by
    have h := start_mono w (show x+1≤y by omega);rw [start_step] at h;have := lap_length w;omega
  have pack (I : Span) {z K : ℕ} (ok : z+K≤8) (lo : I.lo≤start w z) (hi : start w (z+K)+w.mark.length≤I.hi) :
      K+1≤(I.marks w).card := by
    have sub : Finset.Icc z (z+K) ⊆ I.marks w := by
      intro t ht
      obtain ⟨l,e⟩ := Finset.mem_Icc.mp ht
      exact Finset.mem_filter.mpr ⟨g (by omega),lo.trans (start_mono w l),(Nat.add_le_add_right (start_mono w e) _).trans hi⟩
    have sz := Finset.card_le_card sub;rw [Nat.card_Icc] at sz;omega
  cases r
  · have bd : (a.arm false).hi≤start w 7 := by
      by_contra! le
      have h := pack (a.arm false) (z:=0) (K:=5) (by decide) (endp ▸ q 0) ((sep (by decide : 0+5<7)).trans le.le)
      omega
    exact pack (beyond a false) (z:=7) (K:=1) (by decide) bd (Finset.mem_filter.mp (g (by decide : 7+1≤8))).2
  · have bd : start w 1+w.mark.length≤(a.arm true).lo := by
      by_contra! le
      have hi := (Finset.mem_filter.mp (g (by decide : 2+5≤8))).2
      have h := pack (a.arm true) (z:=2) (K:=5) (by decide) (le.le.trans (sep (by decide : 1<2))) (endp ▸ hi)
      omega
    exact pack (beyond a true) (z:=0) (K:=1) (by decide) (q 0) bd

theorem clipped_five (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (t : Trims a) (r : Bool) (cl : a.clipped r) : ((a.arm r).marks w).card≤5 := by
  have cap := (clipped_caps a odd floor tight old r cl t).1
  have term := terminal_one a floor t (terminal_read a floor t) r
  have sum := terminal_card a t r
  have card := net_add_debit a t r
  omega

theorem clip_origin (r : Bool) (cl : a.clipped r) :
    (inSpan a r (windowRaw a)).lo=a.armOrigin r := by
  have cut := clip_end a r cl
  cases r
  · change a.cuts.raw<w.q ∧ _ at cl
    change _=a.cuts.pp+((a.arm false).lo-a.cuts.raw)
    rw [cut];simp only [inSpan,rawPos,windowRaw,Bool.false_eq_true,ite_false];omega
  · change _ ∧ stop w<a.cuts.rawEnd at cl
    change _=a.cuts.X.length-(a.cuts.pp+((a.arm true).hi-a.cuts.raw))
    rw [cut];simp only [inSpan,rawPos,windowRaw,ite_true];omega

theorem landed_stream (floor : 377≤n) (tight : Tight s.val w.V) (r : Bool) (cl : a.clipped r) :
    S47.Short (ctxR s.val) 12 (seg (a.rawWord r) (a.armOrigin r) (inSpan a r (windowRaw a)).hi) := by
  have sh := (input_band a floor tight).2.2.2
  have lo := clip_origin a r cl
  rw [←lo]
  cases r
  · exact sh
  · have a1 := (input_band a floor tight).2.1
    have a2 := (input_band a floor tight).2.2.1
    have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    change S47.Short _ _ (seg (FreeGroup.invRev a.cuts.X) (a.cuts.X.length-upCut a) (a.cuts.X.length-lowCut a))
    rw [flipped_seg (s:=s) _ a1.le (a2.trans qe)]
    simpa only [ctxR_winv] using LayLarge.short_winv s.val (hyps s.val (by omega) (by decide) (by omega)).1 sh

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
theorem full_escape (floor : 377≤n) (tight : Tight s.val w.V) (r : Bool) (cl : a.clipped r)
    (full : a.cuts.raw≤w.q ∧ stop w≤a.cuts.rawEnd) (few : ((a.arm r).marks w).card≤5)
    {P u S : Wd m} (oc : (ctxR s.val).LongOcc 53 (a.rawWord r) P u S)
    (near : a.armOrigin r≤P.length) (hit : P.length<a.armOrigin r+(a.arm r).size) : False := by
  have win : windowRaw a=⟨w.q,stop w⟩ := by simp only [windowRaw,max_eq_left full.1,min_eq_left full.2]
  let I := beyond a r
  have inside := (partition a).bounds _ (show a.arm r ∈ a.pieces by cases r <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  have geo : w.q≤I.lo ∧ I.lo≤I.hi ∧ I.hi≤stop w := by
    cases r <;> simp only [I,beyond,Bool.false_eq_true,ite_true,ite_false] <;> omega
  have rd := inward_read a r I (full.1.trans geo.1) geo.2.1 (geo.2.2.trans full.2)
  have endp := clip_end a r cl
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have re : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  have pre : (inSpan a r I).lo=a.armOrigin r+(a.arm r).size := by
    cases r <;> simp only [I,beyond,inSpan,rawPos,Layout.armOrigin,Span.size,Bool.false_eq_true,ite_true,ite_false] <;> omega
  have far : (inSpan a r I).hi=(inSpan a r (windowRaw a)).hi := by rw [win];cases r <;> rfl
  obtain ⟨b,hb,fr,big⟩ := oc.2.2
  have eq := GapMid.seg_eq oc.1
  have sh := landed_stream a floor tight r cl
  have escape : (inSpan a r I).hi<P.length+u.length := by
    by_contra! endp
    have read : u <:+: seg (a.rawWord r) (a.armOrigin r) (inSpan a r (windowRaw a)).hi := by
      rw [←eq];exact seg_sub _ near (endp.trans far.le)
    have := sh b hb u read fr;omega
  have small := read_housing floor geo.1 geo.2.2 r rd ⟨b,hb,S47.frac_sub fr (eq ▸ seg_sub _ (hit.le.trans pre.ge) escape.le)⟩
  have large := beyond_two a r cl few
  change (I.marks w).card≤1 at small
  change 2≤(I.marks w).card at large;omega

end BurnsideOdd.TenRows.RowConstruction
