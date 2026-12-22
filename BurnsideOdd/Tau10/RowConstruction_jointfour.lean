import BurnsideOdd.Tau10.RowConstruction_uclip

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
theorem raw_through_last (floor : 377 ≤ n) (tight : Tight s.val w.V) (both : ∀ r, a.clipped r)
    (r : Bool) {P u S : Wd m} (hi : (ctxR s.val).LongOcc 53 (a.rawWord r) P u S)
    (after : a.armOrigin r ≤ P.length) {i} (mi : i ∈ (a.arm r).marks w)
    (covers : P.length ≤ (readerMark a r i).lo) : ((a.arm (!r)).marks w).card=0 := by
  let J : Span := ⟨w.q,stop w⟩
  let I : Span := if r then ⟨w.q,start w i+w.mark.length⟩ else ⟨start w i,stop w⟩
  have cuts := two_cuts a both r
  have rd := inward_read a r J cuts.raw.1 (by change w.q ≤ stop w; unfold stop; omega) cuts.raw.2
  have v := visible_short (w:=w) floor tight (x:=w.q) (y:=stop w) le_rfl le_rfl
  have sh : S47.Short (ctxR s.val) 12 (seg (a.rawWord r) (inSpan a r J).lo (inSpan a r J).hi) := by
    rw [rd]; cases r
    · exact v
    · simpa only [J,ite_true,ctxR_winv] using LayLarge.short_winv s.val (hyps s.val (by omega) (by decide) (by omega)).1 v
  obtain ⟨b,hb,fu,big⟩ := hi.2.2
  have ru := GapMid.seg_eq hi.1
  have escape : (inSpan a r J).hi < P.length+u.length := by
    by_contra! stop
    have inf : u <:+: seg (a.rawWord r) (inSpan a r J).lo (inSpan a r J).hi := by
      rw [←ru]; exact seg_sub _ (cuts.near.trans_le after) stop
    have := sh b hb _ inf fu; omega
  have ⟨gi,lo,up⟩ := Finset.mem_filter.mp mi
  have si : w.q ≤ start w i := by unfold start; omega
  have ei := (Finset.mem_filter.mp gi).2
  have pos := mark_pos w
  have bounds : w.q ≤ I.lo ∧ I.lo ≤ I.hi ∧ I.hi ≤ stop w := by
    cases r <;> simp only [I,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have eq1 : (inSpan a r I).lo=(readerMark a r i).lo := by
    have := cuts.raw.1.trans si
    cases r <;> simp only [I,inSpan,rawPos,readerMark,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have eq2 : (inSpan a r I).hi=(inSpan a r J).hi := by cases r <;> rfl
  have rd' := inward_read a r I (cuts.raw.1.trans bounds.1) bounds.2.1 (bounds.2.2.trans cuts.raw.2)
  have frac : (ctxR s.val).IsFrac (seg (a.rawWord r) (inSpan a r I).lo (inSpan a r I).hi) := by
    rw [eq1,eq2]; exact ⟨b,hb,S47.frac_sub fu (ru ▸ seg_sub _ covers escape.le)⟩
  have card := read_housing floor bounds.1 bounds.2.2 r rd' frac
  have i_in : i ∈ I.marks w := Finset.mem_filter.mpr ⟨gi,by cases r <;> simp only [I,Bool.false_eq_true,ite_false,ite_true] <;> omega⟩
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j mj
  obtain ⟨gj,lj,uj⟩ := Finset.mem_filter.mp mj
  have sj : w.q ≤ start w j := by unfold start; omega
  have ej := (Finset.mem_filter.mp gj).2
  have order : (a.arm false).hi ≤ (a.arm true).lo := max_le_max_left _ (min_le_min_right _ (bd_mono a (show 1≤5 by decide)))
  have j_in : j ∈ I.marks w := by
    apply Finset.mem_filter.mpr; refine ⟨gj,?_⟩
    cases r <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,I] at lj uj ⊢ <;> omega
  have eq := Finset.card_le_one.mp card i i_in j j_in
  subst j
  cases r <;> simp only [Bool.not_true,Bool.not_false] at lj uj <;> omega

theorem two_clip_four (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V) (old : Original a)
    (both : ∀ r, a.clipped r) (t : Trims a)
    (blocked : ∀ r, ¬ Reader (ctxR s.val) (a.operand r) (armPrefix a r)) :
    net t false+net t true ≤ 4 := by
  have ⟨ac,nc⟩ := arm_caps a odd floor tight old t
  have cap (r : Bool) : net t r≤4 := by simpa only [both,ite_true] using ac r
  have l := cap false
  have h := cap true
  by_cases many : ∀ i, 1 < ((a.arm i).marks w).card
  · have two (r : Bool) : net t r≤2 := by
      apply nc r (both r)
      exact (t.maxInner r (both r)).1.resolve_right (fun z => blocked r (two_clip_reader a floor tight both many r z))
    have := two false; have := two true; omega
  have ifFour (r : Bool) (cost : net t r=4) : net t (!r)=0 := by
    have size := net_add_debit a t r
    let h := (last_three a r (by omega)).some
    obtain ⟨f,P,u,S,oc,lo,up,far,reach⟩ := four_mark_high a odd floor tight old t r (both r) cost h
    have i := mark_coords a r h.pen
    have j := mark_coords a r h.last
    have cuts := two_cuts a both r
    have early : P.length < (armPrefix a r).length := by rw [cuts.edge]; omega
    have after : a.armOrigin r ≤ P.length := by omega
    cases f
    · have := raw_through_last a floor tight both r oc after h.last far
      unfold net; omega
    · change (ctxR s.val).LongOcc 53 (a.operand r) P u S at oc
      have live : (a.arm r).lo < (a.arm r).hi := by have := (Finset.mem_filter.mp h.last).2; have := mark_pos w; omega
      have sh := band_twelve a floor tight r true live
      obtain ⟨b,hb,fr,big⟩ := oc.2.2
      have len := congrArg List.length oc.1
      simp only [List.length_append] at len
      exact False.elim (blocked r ⟨b,hb,P.length,P.length+u.length,early,by omega,
        by rw [GapMid.seg_eq oc.1]; exact fr,by omega,
        fun c hc v hv fv => sh c hc v (hv.trans (seg_sub _ after cuts.edge.le)) fv⟩)
  push Not at many
  obtain ⟨r,low⟩ := many
  have sum := net_add_debit a t r
  cases r
  · by_cases hi : net t true=4
    · have := ifFour true hi; change net t false=0 at this; omega
    · omega
  · by_cases hi : net t false=4
    · have := ifFour false hi; change net t true=0 at this; omega
    · omega

end BurnsideOdd.TenRows.RowConstruction
