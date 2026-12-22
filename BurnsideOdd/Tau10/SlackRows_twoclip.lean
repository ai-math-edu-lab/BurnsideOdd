import BurnsideOdd.Tau10.SlackRows_recount
import BurnsideOdd.Tau10.RowConstruction_jointcaps

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind S71 S71c S71d RunCls Sp12E Sp12C GapMid WindowBranches RowConstruction

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private grid_gap from BurnsideOdd.Tau10.SlackRows_placement in
private theorem across (z : ℕ) : 9 ≤ (housed w w.q z).card+(housed w z (stop w)).card+1 := by
  let F := (grid w).filter fun i => start w i<z ∧ z<start w i+w.mark.length
  have one : F.card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have x := (Finset.mem_filter.mp hi).2
    have y := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i j with lt|eq|gt
    · have := grid_gap (w:=w) lt;omega
    · exact eq
    · have := grid_gap (w:=w) gt;omega
  let L := housed w w.q z
  let R := housed w z (stop w)
  have sub : grid w ⊆ L∪R∪F := by
    intro i ig
    have l : w.q≤start w i := by unfold start;omega
    have r := (Finset.mem_filter.mp ig).2
    simp only [L,R,F,housed,Finset.mem_union,Finset.mem_filter,ig,true_and]
    omega
  have count := Finset.card_le_card sub
  rw [RowConstruction.grid_card] at count
  have h₁ := Finset.card_union_le (L∪R) F
  have h₂ := Finset.card_union_le L R
  change 9≤L.card+R.card+1
  omega

private theorem rest_at_clip (a : Layout w) (both : ∀ d, a.clipped d) (d : Bool)
    (five : ((a.arm d).marks w).card≤5) :
    ∃ I : Span, w.q≤I.lo ∧ I.lo≤I.hi ∧ I.hi≤stop w ∧ 1<(I.marks w).card ∧
      (inSpan a d I).lo=a.armOrigin d+(a.arm d).size ∧
      (inSpan a d I).hi=(inSpan a d ⟨w.q,stop w⟩).hi := by
  have cuts := two_cuts a both d
  have pos := (partition a).bounds _ (show a.arm d∈a.pieces by cases d <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  have ll := pos.1
  have lr := pos.2.1
  have rr := pos.2.2
  obtain ⟨b0,b6⟩ := bd_ends a
  have raw := cuts.raw
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have fit := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have rawEnd : stop w≤a.cuts.raw+(a.cuts.qq-a.cuts.pp) := raw.2
  cases d
  · let V := a.arm false
    have edge : V.lo=w.q := by change visible w (a.bd 0)=_;rw [b0];have := (both false).1;unfold visible;omega
    have count := across (w:=w) V.hi
    change (housed w V.lo V.hi).card≤5 at five
    rw [edge] at five
    refine ⟨⟨V.hi,stop w⟩,ll.trans lr,rr,le_rfl,by change 1<(housed w V.hi (stop w)).card;omega,?_,rfl⟩
    change a.cuts.pp+(V.hi-a.cuts.raw)=a.cuts.pp+(V.lo-a.cuts.raw)+(V.hi-V.lo)
    have := (both false).1
    change w.q≤V.lo at ll;change V.lo≤V.hi at lr;omega
  · let V := a.arm true
    have edge : V.hi=stop w := by change visible w (a.bd 6)=_;rw [b6];unfold visible;rw [min_eq_right raw.2,max_eq_right (by unfold stop;omega)]
    have count := across (w:=w) V.lo
    change (housed w V.lo V.hi).card≤5 at five
    rw [edge] at five
    refine ⟨⟨w.q,V.lo⟩,le_rfl,ll,lr.trans rr,by change 1<(housed w w.q V.lo).card;omega,?_,rfl⟩
    change a.cuts.X.length-(a.cuts.pp+(V.lo-a.cuts.raw))=
      a.cuts.X.length-(a.cuts.pp+(V.hi-a.cuts.raw))+(V.hi-V.lo)
    change V.lo≤V.hi at lr;change V.hi≤stop w at rr;change w.q≤V.lo at ll
    have near := (both false).1
    omega

open private read_housing from BurnsideOdd.Tau10.RowConstruction_opposite in
theorem clipped_reader (a : Layout w) (floor : 377≤n) (tight : Tight s.val w.V)
    (both : ∀ d, a.clipped d) (d : Bool) (many : 1<((a.arm d).marks w).card)
    (five : ((a.arm d).marks w).card≤5) {len} (ent : a.entry d true len) :
    Reader (ctxR s.val) (a.operand d) (armPrefix a d) := by
  let O := a.armOrigin d
  let E := O+(a.arm d).size
  obtain ⟨f,P,u,S,occ,reach,_,_⟩ := ent
  change P.length<E ∧ E≤P.length+u.length at reach
  obtain ⟨c,hc,fr,big⟩ := occ.2.2
  have ru := GapMid.seg_eq occ.1
  have sub {x y : ℕ} (lx : P.length≤x) (ye : y≤P.length+u.length) :
      (ctxR s.val).IsFrac (seg (if f then a.operand d else a.rawWord d) x y) :=
    ⟨c,hc,S47.frac_sub fr (ru ▸ seg_sub _ lx ye)⟩
  have bounds := (partition a).bounds _ (show a.arm d∈a.pieces by cases d <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<((a.arm d).marks w).card by omega)
  have live : (a.arm d).lo<(a.arm d).hi := by have := (Finset.mem_filter.mp hj).2;have := mark_pos w;omega
  have after : O<P.length := by
    by_contra! before
    have rd := arm_read a d f le_rfl live le_rfl
    have eq : seg (if f then a.operand d else a.rawWord d) O E =
        (if d then FreeGroup.invRev (seg (output w) (a.arm d).lo (a.arm d).hi)
         else seg (output w) (a.arm d).lo (a.arm d).hi) := by
      cases d <;> simpa only [O,E,Span.size,Bool.false_eq_true,ite_false,ite_true,Nat.sub_self,Nat.add_zero] using rd.symm
    exact many.not_ge (read_housing floor bounds.1 bounds.2.2 d eq (sub before reach.2))
  have cuts := two_cuts a both d
  have ed : (armPrefix a d).length=E := cuts.edge
  cases f
  · obtain ⟨I,lo,ord,hi,count,near,far⟩ := rest_at_clip a both d five
    let J : Span := ⟨w.q,stop w⟩
    have rd := inward_read a d J cuts.raw.1 (by change w.q≤stop w;unfold stop;omega) cuts.raw.2
    have sh : S47.Short (ctxR s.val) 12 (seg (a.rawWord d) (inSpan a d J).lo (inSpan a d J).hi) := by
      rw [rd];have v := visible_short (w:=w) floor tight (x:=w.q) (y:=stop w) le_rfl le_rfl
      cases d
      · exact v
      · simpa only [J,ite_true,ctxR_winv] using LayLarge.short_winv s.val (hyps s.val (by omega) (by decide) (by omega)).1 v
    have escape : (inSpan a d J).hi≤P.length+u.length := by
      by_contra! ends
      have inf : u <:+: seg (a.rawWord d) (inSpan a d J).lo (inSpan a d J).hi := by
        rw [←ru];exact seg_sub _ (cuts.near.trans_le after.le) ends.le
      have := sh c hc _ inf fr;omega
    have rdI := inward_read a d I (cuts.raw.1.trans lo) ord (hi.trans cuts.raw.2)
    exact False.elim (count.not_ge (read_housing floor lo hi d rdI (sub
      (near ▸ reach.1.le) (far ▸ escape))))
  · have size := congrArg List.length occ.1
    simp only [ite_true,List.length_append] at size
    have band := band_twelve a floor tight d true live
    simp only [ite_true] at ru
    refine ⟨c,hc,P.length,P.length+u.length,by omega,by omega,by rw [ru];exact fr,by omega,?_⟩
    exact band.infix (seg_sub _ after.le ed.le)

end BurnsideOdd.TenRows.SlackRows
