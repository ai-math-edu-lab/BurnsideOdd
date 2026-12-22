import BurnsideOdd.Tau10.EqualityRows_incident

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind GapMid S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem incident_frame (r : RealizedRow w true) (floor : 377≤n) (kind : r.kind=.P)
    {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B} (on : Ordinary.OnRow r.a c)
    {i v t} (xi : Cross w (cut r.a 2) i) (xt : Cross w (cut r.a 3) t)
    (hv : v∈(r.a.slot 2).marks w) (iv : i<v) (vt : v<t)
    (left : r.a.cuts.raw≤start w i) (right : start w t+w.mark.length≤r.a.cuts.rawEnd) :
    ScanBand c ∧ c.d≤rawPos r.a (start w v) ∧ rawPos r.a (start w v+w.mark.length)≤c.p := by
  obtain ⟨pp,qq,dl,pr⟩ := ordinary_coordinates r kind on
  obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
  obtain ⟨gv,lo,hi⟩ := Finset.mem_filter.mp hv
  change cut r.a 2≤start w v at lo
  change start w v+w.mark.length≤cut r.a 3 at hi
  have il := xi.2.1
  have tr := xt.2.2
  have l := marks_order (w:=w) iv
  have g := marks_order (w:=w) vt
  have mw := mark_positive (w:=w)
  rw [dl] at il lo
  rw [pr] at tr hi
  unfold rawCut at il tr lo hi
  have bc := raw_coordinates r.a.cuts
  have re : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
  have short := clipped_stream r floor left (by omega) right
    (by unfold start;omega) (Finset.mem_filter.mp xt.1).2
  have ldon : c.d≤rawPos r.a (start w v) := by unfold rawPos;omega
  have rdon : rawPos r.a (start w v+w.mark.length)≤c.p := by unfold rawPos;omega
  refine ⟨⟨rawPos r.a (start w i),rawPos r.a (start w v),rawPos r.a (start w v+w.mark.length),
    rawPos r.a (start w t+w.mark.length),?_,?_,?_,?_,?_,ldon,rdon,?_,short,
    mark_pair r.a floor xi.1 gv iv left (by omega),mark_pair r.a floor gv xt.1 vt (by omega) right⟩,ldon,rdon⟩
  all_goals unfold rawPos; omega

theorem incident_clip (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.P) (sides : 0<r.b.sides) (per : r.b.periodic=1)
    (price : r.b.marks=2*r.b.clips)
    (choose : (cut r.a 1<cut r.a 2 ∧ r.a.clipped false) ∨
              (cut r.a 3<cut r.a 4 ∧ r.a.clipped true)) : False := by
  obtain ⟨c,on,pos⟩ := equality_ordinary r odd floor full kind sides per
  have nil : r.a.p.forward=[] := by change r.a.p=_ at on;rw [on]
  obtain ⟨v,hv⟩ := periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [Spelling.words,nil])
  obtain ⟨a,i,t,b,xa,xi,xt,xb,ai,iv,vt,tb,sepL,sepR,rawL,rawR⟩ := incident_marks r full kind hv nil
  have mono {x y : ℕ} (h : x≤y) : start w x≤start w y := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have lm := mono ai
  have rm := mono tb
  have li := marks_order (w:=w) iv
  have ri := marks_order (w:=w) vt
  obtain ⟨frame,ld,pe⟩ := incident_frame r floor kind on xi xt hv iv vt (by omega) (by omega)
  have tight := r.hypotheses.1
  obtain ⟨⟨fl⟩,⟨fr⟩⟩ := c.both_factor_turns odd floor tight pos
  obtain ⟨sl,sr⟩ := band_scans c odd floor tight pos frame fl fr
  obtain ⟨ca,cb,_⟩ := c.selected
  obtain ⟨_,_,lx,ly⟩ := c.seam_lengths floor tight pos
  obtain ⟨lo,hi,_,_⟩ := ordinary_coordinates r kind on
  have orig := recut_original r kind
  have ct := raw_coordinates r.a.cuts
  have re : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
  rcases choose with ⟨live,cl⟩ | ⟨live,cl⟩
  · obtain ⟨P,u,S,D,S',guard,_,_,len,keep,_⟩ := original_guard_L c odd floor tight pos orig lo hi fl
    obtain ⟨_,wc⟩ := left_common c odd floor tight pos fl
    have net2 := p_individual r odd floor kind price false
    simp only [bit,if_pos cl] at net2
    apply clip_conflict85 floor (scanX _) sl (commonL_X c) wc (factor_return85 fl odd floor ca lx sl) guard keep
    exact band_clip_L r floor cl (by omega) xa (Finset.mem_filter.mp hv).1
      (by have := sepL live;omega) (by omega) (commonL_X c) wc (by rwa [commonL_len]) (by omega)
  · obtain ⟨P,u,S,S',_,after,_,_,guard,keep,_⟩ := original_guard_R c odd floor tight pos orig lo hi
      (RowConstruction.copy_not_frac r.a floor) fr
    obtain ⟨_,wc⟩ := right_common c odd floor tight pos fr
    have sx := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX r.a.cuts)
    have back := factor_return85 fr odd floor (ordinary_inverse_can odd floor cb) (by
      simpa [Ordinary.reflectedRoot,inverseWord,winv_length] using ly) sr
    have net2 := p_individual r odd floor kind price true
    simp only [bit,if_pos cl] at net2
    have eq := congrArg List.length guard.1.1
    simp only [inverseWord,winv_length,List.length_append] at eq
    apply clip_conflict85 floor sx sr (commonR_X c) wc back guard keep
    exact band_clip_R r floor cl (by omega) xb (Finset.mem_filter.mp hv).1
      (by have := sepR live;omega) (by omega) (commonR_X c) wc
      (by rw [commonR_eq,inverseWord,winv_length,List.length_drop];omega) (by rw [inverseWord,winv_length];omega)

theorem equality_one_side_two_clips (odd : n%2=1) (floor : 377≤n) :
    PLeaf10 m n (.P,0,2,2,1,1,4) := by
  intro k s w r key
  have full := full_of_group r (Or.inr (Or.inr (by simp [ledger,key])))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,_,cl,_,side,per,mk⟩ := key
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  apply incident_clip r odd floor full kind (by omega) per (by omega)
  have cc := ct.2.1
  have sc := ct.2.2.2.1
  change _=(if cut r.a 1<cut r.a 2 then 1 else 0)+(if cut r.a 3<cut r.a 4 then 1 else 0) at sc
  unfold bit at cc
  split_ifs at cc sc <;> first | exact Or.inl ⟨by assumption,by assumption⟩ | exact Or.inr ⟨by assumption,by assumption⟩ | omega

end BurnsideOdd.TenRows.EqualityRows
