import BurnsideOdd.Tau10.RowConstruction_farblock

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem donor_of_high (floor : 377≤n) (tight : Tight s.val w.V) (sp : UnpreparedSpelling a.cuts a.ops a.p)
    (r : Bool) (edge : (armPrefix a r).length=a.armOrigin r+(a.arm r).size) {i j : ℕ}
    (mi : i ∈ (a.arm r).marks w) (mj : j ∈ (a.arm r).marks w)
    (ord : if r then i=j+1 else j=i+1) (last : ∀ z ∈ (a.arm r).marks w, if r then j≤z else z≤j)
    {P u S : Wd m} (oc : (ctxR s.val).LongOcc 53 (a.operand r) P u S)
    (lo : (readerMark a r i).lo<P.length) (pen : P.length<(readerMark a r i).hi)
    (far : P.length≤(readerMark a r j).lo) (reach : (readerMark a r j).hi≤P.length+u.length) : UDonor a r := by
  have ci := mark_coords a r mi
  have cj := mark_coords a r mj
  have early : P.length<(armPrefix a r).length := by omega
  have live : (a.arm r).lo<(a.arm r).hi := by have := (Finset.mem_filter.mp mj).2; have := mark_pos w; omega
  have sh := band_twelve a floor tight r true live
  have stream : S47.Short (ctxR s.val) 12 (seg (a.operand r) P.length (armPrefix a r).length) := by
    intro c hc Z hZ fZ; exact sh c hc Z (hZ.trans (seg_sub _ (by omega) edge.le)) fZ
  obtain ⟨b,hb,fr,big⟩ := oc.2.2
  let d := s.val.dec (k+1) a.ops.A a.ops.B
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨ps,_,ae,be,tri,_⟩ := sp
  obtain ⟨D,eq,side⟩ : ∃ D, a.operand r=armPrefix a r++D++d.X ∧ S47.Short (ctxR s.val) 10 D := by
    cases r
    · exact ⟨d.D₁,by change a.ops.A=a.p.near++d.D₁++d.X; rw [ps]; exact ae,S47.side_short ax ⟨_,_,_,tri,Or.inl rfl⟩⟩
    · refine ⟨FreeGroup.invRev d.D₂,?_,?_⟩
      · change FreeGroup.invRev a.ops.B=FreeGroup.invRev a.p.far++FreeGroup.invRev d.D₂++d.X
        rw [ps,be]; simp only [d,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
      · simpa only [d,ctxR_winv,ctxR_S] using LayLarge.short_winv s.val ax (S47.side_short ax ⟨_,_,_,tri,Or.inr (Or.inl rfl)⟩)
  obtain ⟨L,space,long,ends⟩ := high_tail_length ax eq side oc hb fr big early stream
  exact ⟨i,j,mj,mi,ord,last,P,u,S,b,L,oc,hb,fr,big,lo,pen,far,reach,space,long,ends⟩

theorem clip_mixed_donor (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V)
    (sp : UnpreparedSpelling a.cuts a.ops a.p) (t : Trims a) (r : Bool)
    (cl : a.clipped r) (anch : ¬a.clipped (!r)) (alive : ∀ i,(a.arm i).lo<(a.arm i).hi)
    (four : net t r=4) : UDonor a r := by
  have counts := net_add_debit a t r
  let h := (last_three a r (by omega)).some
  have old := original_u a sp
  obtain ⟨f,P,u,S,oc,lo,pen,far,reach⟩ := four_mark_high a odd floor tight old t r cl four h
  have ci := mark_coords a r h.pen
  have cj := mark_coords a r h.last
  have edge := arm_edge a alive r
  have yes : f=true := by
    cases f
    · exact False.elim (mixed_no_raw a floor tight old r cl anch alive oc (by omega) (by omega))
    · rfl
  subst f
  apply donor_of_high a floor tight sp r edge h.pen h.last _ h.inner oc lo pen far (by omega)
  have ord := h.order
  cases r <;> simp only [Bool.false_eq_true,ite_true,ite_false] at ord ⊢ <;> exact ord.1

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
theorem pair_not_housed (floor : 377≤n) (r : Bool) {p : ℕ}
    (mp : p ∈ (a.arm r).marks w) (ms : p+1 ∈ (a.arm r).marks w) {P u S : Wd m}
    (oc : (ctxR s.val).LongOcc 53 (a.operand r) P u S)
    (before : P.length≤(readerMark a r (if r then p+1 else p)).lo)
    (after : (readerMark a r (if r then p else p+1)).hi≤P.length+u.length) : False := by
  obtain ⟨gp,lp,ep⟩ := Finset.mem_filter.mp mp
  obtain ⟨gs,ls,es⟩ := Finset.mem_filter.mp ms
  let I : Span := ⟨start w p,start w (p+1)+w.mark.length⟩
  have step := start_step w p
  have lap := lap_length w
  have pos := mark_pos w
  have rd := arm_read a r true lp (show start w p<start w (p+1)+w.mark.length by omega) es
  obtain ⟨b,hb,fr,_⟩ := oc.2.2
  have inf := GapMid.seg_eq oc.1
  obtain ⟨c1,c2,c3⟩ := mark_coords a r mp
  obtain ⟨d1,d2,d3⟩ := mark_coords a r ms
  have read : (I.marks w).card≤1 := by
    apply read_housing floor (show w.q≤I.lo by change w.q≤w.q+w.kr%w.V.length+p*w.V.length;omega)
      (Finset.mem_filter.mp gs).2 r rd.symm
    refine ⟨b,hb,S47.frac_sub fr ?_⟩
    rw [←inf]
    apply seg_sub <;> cases r <;> simp only [ite_true,ite_false,Bool.false_eq_true,offset] at * <;> omega
  have sub : ({p,p+1}:Finset ℕ) ⊆ I.marks w := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with eq|eq <;> subst z <;> apply Finset.mem_filter.mpr
    · exact ⟨gp,le_rfl,by change _≤start w (p+1)+_;omega⟩
    · exact ⟨gs,by change start w p≤_;omega,le_rfl⟩
  have bound := Finset.card_le_card sub
  simp [show p≠p+1 by omega] at bound
  omega

theorem anchor_donor (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V)
    (sp : UnpreparedSpelling a.cuts a.ops a.p) (t : Trims a) (r : Bool) (anch : ¬a.clipped r)
    (edge : (armPrefix a r).length=a.armOrigin r+(a.arm r).size) (two : net t r=2) : UDonor a r := by
  have card : ((a.arm r).marks w).card=2 := by simpa only [net,debit,if_neg anch,Finset.card_empty,Nat.sub_zero] using two
  obtain ⟨p,eq⟩ := consecutive_marks (a.arm r) 1 card
  let i := if r then p+1 else p
  let j := if r then p else p+1
  have mm {z} : z ∈ (a.arm r).marks w ↔ p≤z ∧ z≤p+1 := by rw [eq,Finset.mem_Icc]
  have mp := mm.mpr (show p≤p ∧ p≤p+1 by omega)
  have ms := mm.mpr (show p≤p+1 ∧ p+1≤p+1 by omega)
  have mi : i ∈ (a.arm r).marks w := by cases r <;> first | exact mp | exact ms
  have mj : j ∈ (a.arm r).marks w := by cases r <;> first | exact ms | exact mp
  obtain ⟨q,u,b,⟨P,S,oc,sz⟩,hit,cross,_,_,_⟩ := anchored_high a odd floor tight (original_u a sp) r anch edge mi
  have ci := mark_coords a r mi
  have cj := mark_coords a r mj
  have reach : (readerMark a r j).hi≤P.length+u.length := by omega
  have lo : (readerMark a r i).lo<P.length := by
    by_contra! before
    exact pair_not_housed a floor r mp ms oc before reach
  have lt : (readerMark a r i).hi≤(readerMark a r j).lo := by
    have step := start_step w p;have lap := lap_length w
    have lm := (Finset.mem_filter.mp mp).2;have ls := (Finset.mem_filter.mp ms).2
    cases r <;> simp only [i,j,offset,ite_true,ite_false,Bool.false_eq_true] at ci cj ⊢ <;> omega
  apply donor_of_high a floor tight sp r edge mi mj _ _ oc lo (by omega) (by omega) reach
  · cases r <;> rfl
  · intro z zm;have h := mm.mp zm;cases r
    · exact h.2
    · exact h.1

end BurnsideOdd.TenRows.RowConstruction
