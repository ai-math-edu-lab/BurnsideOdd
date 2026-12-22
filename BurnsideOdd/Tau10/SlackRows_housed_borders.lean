import BurnsideOdd.Tau10.SlackRows_two_clip_row

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind GapMid S71d EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem two_charged {C : ℕ → Prop} {l m h : ℕ} (lm : l<m) (mh : m<h)
    (one : C l ∨ C m) (two : C m ∨ C h) (three : C l ∨ C h) :
    ∃ x y, C x ∧ C y ∧ l≤x ∧ x<y ∧ y≤h := by
  by_cases mid : C m
  · rcases three with a|b
    · exact ⟨l,m,a,mid,le_rfl,lm,mh.le⟩
    · exact ⟨m,h,mid,b,lm.le,mh,le_rfl⟩
  · exact ⟨l,h,one.resolve_right mid,two.resolve_left mid,le_rfl,lm.trans mh,le_rfl⟩

open private assigned from BurnsideOdd.Tau10.SlackRows_splits in
theorem housed_borders (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (mid : r.a.p.ordinary≠[]) (nil : r.a.p.forward=[]) {v : ℕ} (don : v∈(r.a.slot 2).marks w) :
    ∃ l t, l∈grid w ∧ t∈grid w ∧ l<v ∧ v<t ∧
      r.a.cuts.raw≤start w l ∧ start w t+w.mark.length≤r.a.cuts.rawEnd ∧
      start w l<visible w (r.a.bd 2) ∧ visible w (r.a.bd 3)<start w t+w.mark.length := by
  classical
  let a := r.a
  let g := a.cuts
  let D i := visible w (a.bd i)
  let C x := x∈chargedCuts a
  have pair {x y} (xm : x∈nominal a) (ym : y∈nominal a) (lt : x<y) : C x ∨ C y := by
    by_contra! no
    have sub : ({x,y} : Finset ℕ)⊆(nominal a).toFinset \ chargedCuts a := by
      intro z mem;rcases Finset.mem_insert.mp mem with rfl|mem
      · exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr xm,no.1⟩
      · obtain rfl := Finset.mem_singleton.mp mem;exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ym,no.2⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_pair lt.ne] at le
    have one := missing_at_most_one r key
    change ((nominal a).toFinset \ chargedCuts a).card+_≤1 at one;omega
  have get {x} (mem : C x) : ∃ j, j∈grid w ∧ a.firstSplit j=some x ∧ start w j<x ∧ x<start w j+w.mark.length := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨gr,hit,l,h,_⟩ := assigned hj
    exact ⟨j,gr,hit,l,h⟩
  have im : D 1∈nominal a ∧ D 2∈nominal a ∧ D 3∈nominal a ∧ D 5∈nominal a := by
    simp [D,a,nominal,innerCuts,mid]
  obtain ⟨ls,rs,_,_⟩ := visible_sides r key
  have l12 : D 1<D 2 := by change bit (D 1<D 2)=1 at ls;by_contra bad;simp [bit,bad] at ls
  have bd45 : a.bd 4=a.bd 5 := by simp [Layout.bd,Spelling.words,List.take,a,nil]
  have l35 : D 3<D 5 := by change visible w (a.bd 3)<visible w (a.bd 5);rw [←bd45];change bit (visible w (a.bd 3)<visible w (a.bd 4))=1 at rs;by_contra bad;simp [bit,bad] at rs
  obtain ⟨e0,e6⟩ := RowConstruction.bd_ends a
  obtain ⟨al,ar⟩ := both_arms r key
  change D 0<D 1 at al;change D 5<D 6 at ar
  have leftEdge : D 0=visible w g.raw := congrArg (visible w) e0
  have rightEdge : D 6=visible w g.rawEnd := congrArg (visible w) e6
  obtain ⟨gv,lo,hi⟩ := Finset.mem_filter.mp don
  change D 2≤start w v at lo;change start w v+w.mark.length≤D 3 at hi
  have left : ∃ j, j∈grid w ∧ start w j<D 2 ∧ g.raw≤start w j := by
    by_cases clip : a.clipped false
    · rcases pair im.1 im.2.1 l12 with h|h
      all_goals obtain ⟨j,gj,_,l,_⟩ := get h
      all_goals exact ⟨j,gj,by omega,clip.1.le.trans (by unfold start;omega)⟩
    · have em : D 0∈nominal a := by rw [leftEdge];simp [nominal,clip,g]
      obtain ⟨x,y,cx,cy,low,xy,high⟩ := two_charged al l12 (pair em im.1 al) (pair im.1 im.2.1 l12) (pair em im.2.1 (al.trans l12))
      obtain ⟨i,_,si,_,ei⟩ := get cx
      obtain ⟨j,gj,sj,lj,_⟩ := get cy
      have gap := (split_order si sj xy).2
      have lim : g.raw≤D 0 := by
        rw [leftEdge];have l := al;rw [leftEdge] at l
        change visible w g.raw<visible w (a.bd 1) at l;unfold visible at l ⊢;omega
      exact ⟨j,gj,by omega,by omega⟩
  have right : ∃ j, j∈grid w ∧ D 3<start w j+w.mark.length ∧ start w j+w.mark.length≤g.rawEnd := by
    by_cases clip : a.clipped true
    · rcases pair im.2.2.1 im.2.2.2 l35 with h|h
      all_goals obtain ⟨j,gj,_,_,endj⟩ := get h
      all_goals exact ⟨j,gj,by omega,(Finset.mem_filter.mp gj).2.trans clip.2.le⟩
    · have em : D 6∈nominal a := by rw [rightEdge];simp [nominal,clip,g]
      obtain ⟨x,y,cx,cy,low,xy,high⟩ := two_charged l35 ar (pair im.2.2.1 im.2.2.2 l35) (pair im.2.2.2 em ar) (pair im.2.2.1 em (l35.trans ar))
      obtain ⟨i,gi,si,_,ei⟩ := get cx
      obtain ⟨j,_,sj,lj,_⟩ := get cy
      have gap := (split_order si sj xy).2
      have lim : D 6≤g.rawEnd := by
        rw [rightEdge];have l := ar;rw [rightEdge] at l
        change visible w (a.bd 5)<visible w g.rawEnd at l;unfold visible at l ⊢;omega
      exact ⟨i,gi,by omega,by omega⟩
  obtain ⟨l,gl,ll,lr⟩ := left
  obtain ⟨t,gt,tl,tr⟩ := right
  exact ⟨l,t,gl,gt,by by_contra! le;have := RowConstruction.start_mono w le;omega,
    by by_contra! le;have := Nat.add_le_add_right (RowConstruction.start_mono w le) w.mark.length;omega,lr,tr,ll,tl⟩

open private no_housing_empty from BurnsideOdd.Tau10.SlackRows_housed in
theorem housed_band (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) (used : r.a.middleHousing=1)
    {c : EqualityRows.Ordinary r.a.cuts r.a.ops.A r.a.ops.B} (on : EqualityRows.Ordinary.OnRow r.a c) (ne : c.center≠[]) :
    ∃ v, v∈(r.a.slot 2).marks w ∧ c.Positioned ∧ EqualityRows.ScanBand c ∧
      r.a.cuts.raw≤start w v ∧ start w v+w.mark.length≤r.a.cuts.rawEnd ∧
      c.d≤rawPos r.a (start w v) ∧ rawPos r.a (start w v+w.mark.length)≤c.p := by
  let a := r.a
  let g := a.cuts
  let p := EqualityRows.rawPos a
  have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
  have nil := no_housing_empty r 4 (slot_zero_of_nil _ (by simp [sp,Spelling.words]))
  change ((r.a.slot 2).marks w ∪ (r.a.slot 4).marks w).card=1 at used
  rw [nil,Finset.union_empty] at used
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<((r.a.slot 2).marks w).card by omega)
  have gv := (Finset.mem_filter.mp hv).1
  obtain ⟨l,t,gl,gt,lv,vt,low,high,out₁,out₂⟩ := housed_borders r key (by simpa only [sp] using ne) (by rw [sp]) hv
  have left := marks_order (w:=w) lv
  have right := marks_order (w:=w) vt
  have rl : g.raw≤start w l := low
  have rt : start w t+w.mark.length≤g.rawEnd := high
  have gvL : g.raw≤start w v := by omega
  have gvR : start w v+w.mark.length≤g.rawEnd := by omega
  have ql : w.q≤start w l := by unfold start;omega
  have qt := (Finset.mem_filter.mp gt).2
  have raw : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  obtain ⟨pq,qX,_,_⟩ := raw_coordinates g
  have iB := interior_visible r key
  dsimp only at iB
  rw [sp] at iB
  change g.pp<c.l ∧ c.l+(interior _).length<g.qq ∧ _ at iB
  have lE : c.l+(interior (⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ : Spelling m)).length=c.e := by
    simp [interior,EqualityRows.Ordinary.e,EqualityRows.Ordinary.p,EqualityRows.Ordinary.d,Nat.add_assoc]
  rw [lE] at iB
  have ⟨ld,dp,pe,_⟩ := c.recut_lengths
  have cut₂ : a.bd 2=project g c.d := by simp [a,g,Layout.bd,Spelling.words,sp,EqualityRows.Ordinary.d,EqualityRows.Ordinary.l,Nat.add_assoc]
  have cut₃ : a.bd 3=project g c.p := by simp [a,g,Layout.bd,Spelling.words,sp,EqualityRows.Ordinary.p,EqualityRows.Ordinary.d,EqualityRows.Ordinary.l,Nat.add_assoc]
  have marks := (Finset.mem_filter.mp hv).2
  change visible w (a.bd 2)≤start w v ∧ start w v+w.mark.length≤visible w (a.bd 3) at marks
  change start w l<visible w (a.bd 2) at out₁
  change visible w (a.bd 3)<start w t+w.mark.length at out₂
  rw [cut₂] at out₁;rw [cut₃] at out₂;rw [cut₂,cut₃] at marks
  unfold visible project at marks out₁ out₂
  have startV : w.q≤start w v := by unfold start;omega
  have ev := (Finset.mem_filter.mp gv).2
  have rawV : c.d≤p (start w v) ∧ p (start w v+w.mark.length)≤c.p := by
    change c.d≤g.pp+(start w v-g.raw) ∧ g.pp+(start w v+w.mark.length-g.raw)≤c.p;omega
  have lowK : p (start w l)≤c.d := by change g.pp+(start w l-g.raw)≤c.d;omega
  have highT : c.p≤p (start w t+w.mark.length) := by change c.p≤g.pp+(start w t+w.mark.length-g.raw);omega
  have sr := clipped_stream r floor low (by omega) high ql qt
  have read := EqualityRows.raw_read a gvL (Nat.le_add_right ..) gvR
  rw [r.reads _ gv] at read
  have pos : c.Positioned := by
    refine ⟨?_,?_⟩
    · rw [←read,←c.center_eq];exact seg_sub _ rawV.1 rawV.2
    · rw [←c.center_eq];exact sr.infix (seg_sub _ lowK highT)
  have mono {i j} (h : i≤j) : p i≤p j := Nat.add_le_add_left (Nat.sub_le_sub_right h _) _
  exact ⟨v,hv,pos,⟨p (start w l),p (start w v),p (start w v+w.mark.length),p (start w t+w.mark.length),
    mono (by omega),mono (Nat.le_add_right ..),mono (by omega),(by change g.pp+(start w t+w.mark.length-g.raw)≤g.X.length;omega),
    lowK,rawV.1,rawV.2,highT,sr,mark_pair r.a floor gl gv lv low gvR,mark_pair r.a floor gv gt vt gvL high⟩,gvL,gvR,rawV⟩

theorem housed_anchor_end (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (used : r.a.middleHousing=1)
    (h : PrepInput r.a.cuts r.a.ops) (ord : SlackRows.Ordinary r h) :
    ∃ d, ¬r.a.clipped d ∧ (flankCuts r.a d).Nodup ∧
      ∀ c∈flankCuts r.a d, ∃ i∈grid w, r.a.firstSplit i=some c ∧ EqualityRows.Cross w c i := by
  obtain ⟨c,on,ne,_,fl,fr,_,_⟩ := ordinary_faces r key odd floor h ord
  obtain ⟨v,hv,pos,band,gvL,gvR,vl,vr⟩ := housed_band r key floor used on ne
  let tight := r.hypotheses.1
  obtain ⟨sl,sr⟩ := band_scans c odd floor tight pos band fl fr
  obtain ⟨ca,cb,_⟩ := c.selected
  obtain ⟨_,_,lx,ly⟩ := c.seam_lengths floor tight pos
  have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
  have gv := (Finset.mem_filter.mp hv).1
  obtain ⟨d,nd,all⟩ := incident_end r key (by simpa only [sp] using ne)
  refine ⟨d,?_,nd,all⟩
  intro clip
  have gap := incident_gap_at r key (by rw [sp]) hv d all
  have many : 2≤net r.trims d := by simpa [bit,clip] using (selected_counts r key odd floor d).ge
  cases d
  · obtain ⟨j,jc,jv⟩ := gap
    obtain ⟨P,u,S,E,turn,_,_,loc,keep⟩ := SlackRows.left_guard r key
    obtain ⟨_,ew⟩ := left_common c odd floor tight pos fl
    apply clip_conflict85 floor (scanX _) sl (commonL_X c) ew (factor_return85 fl odd floor ca lx sl) turn keep
    exact band_clip_L r floor clip many jc gv jv
      gvR (commonL_X c) ew (by rwa [commonL_len]) (by omega)
  · obtain ⟨j,jc,jv⟩ := gap
    obtain ⟨P,u,S,turn,loc,keep⟩ := reflected_guard r key floor
    obtain ⟨_,ew⟩ := right_common c odd floor tight pos fr
    have sx := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX r.a.cuts)
    have bound : 11*c.reflectedRoot.length≤(inverseWord s c.y).length := by
      simpa [EqualityRows.Ordinary.reflectedRoot,inverseWord,winv_length] using ly
    apply clip_conflict85 floor sx sr (commonR_X c) ew (factor_return85 fr odd floor (ordinary_inverse_can odd floor cb) bound sr) turn keep
    exact band_clip_R r floor clip many jc gv jv
      gvL (commonR_X c) ew
      (by rw [commonR_eq,inverseWord,winv_length,List.length_drop];omega) loc

end BurnsideOdd.TenRows.SlackRows
