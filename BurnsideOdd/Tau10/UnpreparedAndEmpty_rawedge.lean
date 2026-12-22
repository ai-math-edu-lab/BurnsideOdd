import BurnsideOdd.Tau10.UnpreparedAndEmpty_four
import BurnsideOdd.Tau10.EqualityRows_off

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71c S71d GapMid RowConstruction WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

set_option maxHeartbeats 1200000

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
open private before_central from BurnsideOdd.Tau10.UnpreparedAndEmpty_cliphat in
open private facing_tenth from BurnsideOdd.Tau10.UnpreparedAndEmpty_prefix in
theorem raw_edge (floor : 377≤n) (row : RealizedRow w false) (r : Bool) (site : UDonor row.a r)
    {i} (mi : i∈(row.a.arm (!r)).marks w) {L z S : Wd m}
    (guard : (ctxR s.val).LongOcc 53 (row.a.rawWord (!r)) L z S)
    (stopZ : L.length+z.length≤(readerMark row.a (!r) i).lo)
    (lim : ∀ j v, OccAt (ctxR s.val) 53 (row.a.rawWord (!r)) j v → L.length<j →
      (readerMark row.a (!r) i).hi≤j) :
    ∀ q, succOf L.length (TState.ofWord (ctxR s.val) 53 (row.a.rawWord (!r))).labels=some q →
      ¬(TState.ofWord (ctxR s.val) 53 (row.a.rawWord (!r))).EssNonIso (ctxR s.val) L.length q := by
  let a := row.a
  let C := ctxR s.val
  let o := !r
  let W := a.rawWord o
  let I := readerMark a o i
  let J := windowRaw a
  let D := a.arm r
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have scan := EqualityRows.scanX row.a.cuts
  have H : C.WordHyp 53 W := by
    apply GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith)
    cases r
    · simpa only [W,a,o,Layout.rawWord,Bool.not_false,ite_true,ctxR_winv] using
        GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) scan
    · exact scan
  obtain ⟨l,lg,t,tg,lt,ll,lh,tl,th⟩ := central_labels row
  obtain ⟨rawL,rawR⟩ := central_raw row lg tg ⟨ll,lh⟩ ⟨tl,th⟩
  let j := if r then l else t
  have gj : j∈grid w := by cases r <;> assumption
  have cross : start w j<(if r then a.bd 1 else a.bd 5) ∧
      (if r then a.bd 1 else a.bd 5)<start w j+w.mark.length := by cases r <;> exact ⟨by assumption,by assumption⟩
  have ⟨early,readI⟩ := before_central row r mi gj cross
  have dis := mark_spacing w lt
  have ar := congrArg (fun q : Tuple => q.2.2.1) row.counts
  have live := live_pair a (ar.symm.trans (unprepared_tally row).2.1)
  have dl := live r
  obtain ⟨b0,b6⟩ := bd_ends a
  have ds : a.cuts.raw≤D.lo ∧ D.hi≤a.cuts.rawEnd := by
    have base := bd_mono a (by decide : 1≤5)
    have dl₀ := live false
    have dl₁ := live true
    change visible w (a.bd 0)<visible w (a.bd 1) at dl₀
    change visible w (a.bd 5)<visible w (a.bd 6) at dl₁
    rw [b0] at dl₀;rw [b6] at dl₁
    cases r
    · change _≤visible w (a.bd 0) ∧ visible w (a.bd 1)≤_
      rw [b0];unfold visible at dl₀ dl₁ ⊢;omega
    · change _≤visible w (a.bd 5) ∧ visible w (a.bd 6)≤_
      rw [b6];unfold visible at dl₀ dl₁ ⊢;omega
  have db := (partition a).bounds D (by cases r <;> simp [D,Layout.arm,Layout.pieces,List.range_succ])
  obtain ⟨i₁,i₂,m₂,m₁,adj,_⟩ := site
  have distinct : i₁≠i₂ := by cases r <;> dsimp at adj <;> omega
  have many : 1<(D.marks w).card := Finset.one_lt_card.mpr ⟨i₁,m₁,i₂,m₂,distinct⟩
  have dord := (live r).le
  have rd := inward_read a o D ds.1 dord ds.2
  have no : ¬C.IsFrac (seg W (inSpan a o D).lo (inSpan a o D).hi) := fun f =>
    many.not_ge (read_housing floor db.1 db.2.2 o rd f)
  have ii := (Finset.mem_filter.mp mi)
  have iq : w.q≤start w i := by unfold start;omega
  have ie := (Finset.mem_filter.mp ii.1).2
  have ci := mark_coords a o mi
  have spos := mark_pos w
  have lq : w.q≤start w l := by unfold start;omega
  have te := (Finset.mem_filter.mp tg).2
  have span : J.lo≤J.hi := by change max _ _≤min _ _;omega
  have rj := inward_read a o J (Nat.le_max_right ..) span (Nat.min_le_right ..)
  have sh : S47.Short C 12 (seg W (inSpan a o J).lo (inSpan a o J).hi) := by
    rw [rj];have v := visible_short floor row.hypotheses.1 (x:=J.lo) (y:=J.hi) (Nat.le_max_left ..) (Nat.min_le_left ..)
    cases r
    · simpa only [o,Bool.not_false,ite_true,ctxR_winv] using LayLarge.short_winv s.val ax v
    · exact v
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have rawE : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  change a.cuts.raw≤start w l at rawL
  change _≤a.cuts.rawEnd at rawR
  change start w l<a.bd 1 at ll
  change a.bd 5<start w t+w.mark.length at th
  have geom : (inSpan a o J).lo≤I.hi ∧ (readerMark a o j).hi≤(inSpan a o D).lo ∧
      (inSpan a o D).hi≤(inSpan a o J).hi := by
    have dsL := ds.1
    have dsR := ds.2
    have dw := db.1
    have de := db.2.2
    have ie' := ii.2.2
    have is' := ii.2.1
    have boundR : a.cuts.raw≤start w i ∧ start w i+w.mark.length≤a.cuts.rawEnd := by
      cases r
      · change visible w (a.bd 5)≤start w i at is'
        change _≤visible w (a.bd 6) at ie'
        rw [b6] at ie';unfold visible at is' ie'
        have raw : a.cuts.raw≤start w l := rawL
        have gap : start w l+w.mark.length≤start w t := dis
        have b5 : start w t<a.bd 5 := tl
        omega
      · change visible w (a.bd 0)≤start w i at is'
        change _≤visible w (a.bd 1) at ie'
        rw [b0] at is';unfold visible at is' ie'
        have raw : start w t+w.mark.length≤a.cuts.rawEnd := rawR
        have gap : start w l+w.mark.length≤start w t := dis
        have b1 : a.bd 1<start w l+w.mark.length := lh
        omega
    cases r
    · have donorEnd : D.hi≤start w t := by
        change visible w (a.bd 1)≤_;have lt : a.bd 1<start w l+w.mark.length := lh
        unfold visible;omega
      simp only [o,I,j,J,windowRaw,inSpan,RowConstruction.rawPos,readerMark,Bool.not_false,ite_true,ite_false,Bool.false_eq_true]
      omega
    · have donorStart : start w l+w.mark.length≤D.lo := by
        change _≤visible w (a.bd 5);have lt : start w t<a.bd 5 := tl
        unfold visible;omega
      simp only [o,I,j,J,windowRaw,inSpan,RowConstruction.rawPos,readerMark,Bool.not_true,ite_true,ite_false,Bool.false_eq_true]
      omega
  have far (q) (succ : succOf L.length (TState.ofWord C 53 W).labels=some q) :
      (readerMark a o j).hi≤q := by
    obtain ⟨v,P,R,oc,idx⟩ := OccAt.of_label ax H (succOf_mem _ succ)
    have after := lim q v ⟨P,R,oc,idx⟩ (ofWord_succOf_lt _ (TState.ofWord_sorted ax H) succ)
    obtain ⟨d,hd,fr,big⟩ := oc.2.2
    have rdv := GapMid.seg_eq oc.1
    have esc : (inSpan a o J).hi<P.length+v.length := by
      by_contra! stop
      have bound := sh d hd v (rdv ▸ seg_sub W (geom.1.trans (after.trans idx.ge)) stop) fr
      omega
    by_contra! bad
    apply no
    exact ⟨d,hd,S47.frac_sub fr (rdv ▸ seg_sub W (idx.le.trans (bad.le.trans geom.2.1))
      (geom.2.2.trans esc.le))⟩
  obtain ⟨d,hd,Q,mq⟩ := facing_tenth row floor r
  let M := if o then FreeGroup.invRev w.mark else w.mark
  have form : M=Q++GapMid.pw d 10 := by cases r <;> simpa [M,o] using mq
  have lo : a.cuts.raw≤start w j := by cases r <;> dsimp [j] <;> omega
  have hi : start w j+w.mark.length≤a.cuts.rawEnd := by cases r <;> dsimp [j] <;> omega
  have readJ := UnpreparedAndEmpty.raw_read row gj lo hi o
  change seg W I.lo I.hi=M at readI
  let cut := (readerMark a o j).hi
  let mid := (readerMark a o j).lo
  have bound : mid≤cut ∧ cut≤W.length := by
    cases r <;> simp only [W,cut,mid,o,j,readerMark,Layout.rawWord,FreeGroup.invRev_length,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have sp := take_seg W bound.1
  change seg W mid cut=M at readJ
  rw [readJ,form,←List.append_assoc] at sp
  let F := seg W I.lo mid++Q
  have wi : I.lo≤I.hi := by change (readerMark a o i).lo≤_;rw [ci.2.1];omega
  have ord : I.lo≤mid := wi.trans early
  have pre : W.take cut=W.take I.lo++F++GapMid.pw d 10 := by
    rw [←sp,←take_seg W ord];simp only [F,List.append_assoc]
  have sep : C.Sep F := ⟨_,d,hd,⟨10,List.infix_refl _⟩,(List.suffix_append Q _).isInfix.trans
    ((show Q++GapMid.pw d 10 <:+: seg W I.lo mid from by rw [←form,←readI];exact seg_sub W le_rfl early).trans
      (List.prefix_append _ Q).isInfix),by rw [GapMid.length_pw];rfl⟩
  exact EqualityRows.iso_of_far s.val floor (List.take_append_drop cut W).symm pre sep hd H guard
    (by rw [List.length_take];exact Nat.le_min.mpr ⟨stopZ,stopZ.trans (ord.trans (bound.1.trans bound.2))⟩)
    (fun q su => (List.length_take_le ..).trans (far q su))

end BurnsideOdd.TenRows.UnpreparedAndEmpty
