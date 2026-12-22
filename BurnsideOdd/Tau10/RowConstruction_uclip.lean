import BurnsideOdd.Tau10.RowConstruction_fourmark

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
theorem raw_opposite (floor : 377 ≤ n) (tight : Tight s.val w.V) (both : ∀ r, a.clipped r)
    (r : Bool) {P u S : Wd m} (hi : (ctxR s.val).LongOcc 53 (a.rawWord r) P u S)
    (after : a.armOrigin r ≤ P.length) (enter : P.length < (armPrefix a r).length) :
    ((a.arm (!r)).marks w).card ≤ 1 := by
  let J : Span := ⟨w.q,stop w⟩
  let I := a.arm (!r)
  have cuts := two_cuts a both r
  have rd := inward_read a r J cuts.raw.1 (by change w.q ≤ stop w; unfold stop; omega) cuts.raw.2
  have v := visible_short (w:=w) floor tight (x:=w.q) (y:=stop w) le_rfl le_rfl
  have sh : S47.Short (ctxR s.val) 12 (seg (a.rawWord r) (inSpan a r J).lo (inSpan a r J).hi) := by
    rw [rd]
    cases r
    · exact v
    · simpa only [J,ite_true,ctxR_winv] using LayLarge.short_winv s.val (hyps s.val (by omega) (by decide) (by omega)).1 v
  obtain ⟨b,hb,fu,big⟩ := hi.2.2
  have ru := GapMid.seg_eq hi.1
  have escape : (inSpan a r J).hi < P.length+u.length := by
    by_contra! stop
    have inf : u <:+: seg (a.rawWord r) (inSpan a r J).lo (inSpan a r J).hi := by
      rw [←ru]; exact seg_sub _ (cuts.near.trans_le after) stop
    have := sh b hb _ inf fu; omega
  have bounds := (partition a).bounds I (show a.arm (!r) ∈ a.pieces by cases r <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  have rd' := inward_read a r I (cuts.raw.1.trans bounds.1) (arm_order a _) (bounds.2.2.trans cuts.raw.2)
  apply read_housing floor bounds.1 bounds.2.2 r rd'
  exact ⟨b,hb,S47.frac_sub fu (ru ▸ seg_sub _ (enter.le.trans cuts.order) (cuts.far.trans escape.le))⟩

theorem high_tail_length {α : Type*} {C : RankCtx α} (ax : C.Axioms) {A U D T P u S b : List α}
    (eq : A=U++D++T) (side : S47.Short C 10 D) (oc : C.LongOcc 53 A P u S)
    (hb : b ∈ C.Root) (fr : FracPower b u) (big : 53*b.length ≤ u.length)
    (early : P.length<U.length) (stream : S47.Short C 12 (seg A P.length U.length)) :
    ∃ L, L≤T.length ∧ 31*b.length<L ∧ P.length+u.length=A.length-T.length+L := by
  have segU := GapMid.seg_eq oc.1
  have fr' : FracPower b (seg A P.length (P.length+u.length)) := by rw [segU]; exact fr
  have uCost := piece ax hb fr' rfl stream le_rfl (by rw [eq]; simp)
  have dCost := piece ax hb fr' (GapMid.seg_eq eq) side early.le (by rw [eq]; simp)
  have len := congrArg List.length eq
  have room := congrArg List.length oc.1
  simp only [List.length_append] at len room
  exact ⟨P.length+u.length-(U.length+D.length),by omega,by omega,by omega⟩

theorem u_clip_donor (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (sp : UnpreparedSpelling a.cuts a.ops a.p) (both : ∀ r, a.clipped r)
    (t : Trims a) (r : Bool) (four : net t r=4) (many : 1 < ((a.arm (!r)).marks w).card) :
    UDonor a r := by
  have counts := net_add_debit a t r
  let h := (last_three a r (by omega)).some
  obtain ⟨f,P,u,S,oc,lo,pen,far,reach⟩ := four_mark_high a odd floor tight (original_u a sp) t r (both r) four h
  have i := mark_coords a r h.pen
  have j := mark_coords a r h.last
  have cuts := two_cuts a both r
  have early : P.length<(armPrefix a r).length := by rw [cuts.edge]; omega
  have factor : f=true := by
    cases f
    · exact False.elim (many.not_ge (raw_opposite a floor tight both r oc (by omega) early))
    · rfl
  subst f
  change (ctxR s.val).LongOcc 53 (a.operand r) P u S at oc
  have live : (a.arm r).lo<(a.arm r).hi := by have := (Finset.mem_filter.mp h.last).2; have := mark_pos w; omega
  have sh := band_twelve a floor tight r true live
  have stream : S47.Short (ctxR s.val) 12 (seg (a.operand r) P.length (armPrefix a r).length) := by
    intro c hc Z hZ fZ; exact sh c hc Z (hZ.trans (seg_sub _ (by omega) cuts.edge.le)) fZ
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
  refine ⟨h.i,h.j,h.last,h.pen,?_,h.inner,P,u,S,b,L,oc,hb,fr,big,lo,pen,far,by omega,space,long,ends⟩
  have ord := h.order
  cases r <;> simp only [Bool.false_eq_true,ite_true,ite_false] at ord ⊢ <;> exact ord.1

end BurnsideOdd.TenRows.RowConstruction
