import BurnsideOdd.Tau10.SlackRows_vacant
import BurnsideOdd.Tau10.RowConstruction_protected
import BurnsideOdd.Tau10.EqualityRows_barriers

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind S71c S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private grid_gap from BurnsideOdd.Tau10.SlackRows_placement in
theorem exterior_clear {a : Layout w} (t : Trims a) (cl : a.clipped false)
    (two : 2≤net t false) :
    ∃ j∈(a.arm false).marks w, (∀ l∈(a.arm false).marks w, l≤j) ∧
    ∀ (f : Bool) P u S, (ctxR s.val).LongOcc 53 (if f then a.operand false else a.rawWord false) P u S →
      P.length≤a.armOrigin false → P.length+u.length≤(readerMark a false j).lo := by
  let M := (a.arm false).marks w
  have count := RowConstruction.net_add_debit a t false
  change net t false+(debit t false).card=M.card at count
  have pos : M.Nonempty := Finset.card_pos.mp (by omega)
  let j := M.max' pos
  have mem := Finset.max'_mem M pos
  change j∈M at mem
  have last (l) (hl : l∈M) : l≤j := Finset.le_max' _ _ hl
  refine ⟨j,mem,last,?_⟩
  intro f P u S occ before
  by_contra! beyond
  let O := a.armOrigin false
  let E := O+(a.arm false).size
  let d := min E (P.length+u.length)-max O P.length
  obtain ⟨loc,_,fit⟩ := RowConstruction.mark_coords a false mem
  have mp := RowConstruction.mark_pos w
  have dist : d≥RowConstruction.offset a false j := by dsimp only [d,E,O];omega
  have ent : a.entry false false d := ⟨f,P,u,S,occ,⟨before,by omega⟩,rfl,by dsimp only [d,E,O];omega⟩
  have reach := (t.maxOuter false cl).2 _ ent
  have subset : M.erase j ⊆ debit t false := by
    intro l hl
    obtain ⟨ne,meml⟩ := Finset.mem_erase.mp hl
    have gap := grid_gap (w:=w) (lt_of_le_of_ne (last l meml) ne)
    apply RowConstruction.charged_of_cover a cl meml
    have low := (Finset.mem_filter.mp meml).2.1
    change start w l-(a.arm false).lo+w.mark.length ≤ t.outer false
    change d≥start w j-(a.arm false).lo at dist
    omega
  have le := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem mem] at le
  omega

open private grid_gap from BurnsideOdd.Tau10.SlackRows_placement in
theorem vacant_stream_clear (r : RealizedRow w true) (floor : 377≤n) (cl : r.a.clipped false)
    {i : ℕ} (ig : i+3∈grid w) (lo : r.a.cuts.raw≤start w i)
    (hi : start w (i+3)+w.mark.length≤r.a.cuts.rawEnd) :
    ∀ b v, OccAt (ctxR s.val) 53 r.a.cuts.X b v → r.a.armOrigin false≤b →
      b<(readerMark r.a false i).hi → False := by
  let a := r.a
  let p := EqualityRows.rawPos a
  let I : Span := ⟨start w (i+1),start w (i+2)+w.mark.length⟩
  have mpos := RowConstruction.mark_pos w
  have raw : a.cuts.raw<w.q := cl.1
  have g₁ := grid_gap (w:=w) (show i < i+1 by omega)
  have g₂ := grid_gap (w:=w) (show i+1 < i+2 by omega)
  have g₃ := grid_gap (w:=w) (show i+2 < i+3 by omega)
  have begin : w.q≤start w i := by unfold start;omega
  obtain ⟨range,limit⟩ := Finset.mem_filter.mp ig
  have idx := Finset.mem_range.mp range
  have pair : 1<(I.marks w).card := by
    apply Finset.one_lt_card.mpr
    refine ⟨i+1,?_,i+2,?_,by omega⟩ <;>
      apply Finset.mem_filter.mpr <;> refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩,?_⟩ <;>
      dsimp [I] <;> omega
  change a.cuts.raw≤start w i at lo
  change start w (i+3)+w.mark.length≤a.cuts.rawEnd at hi
  have nf := EqualityRows.housed_nonfraction a floor pair (by dsimp [I];omega) (by dsimp [I];omega)
  have tight := EqualityRows.clipped_stream r floor (b:=w.q) (e:=I.hi) raw.le (by dsimp [I];omega)
    (by change I.hi≤a.cuts.rawEnd; dsimp [I];omega) le_rfl (by dsimp [I];omega)
  have arm : (a.arm false).lo=w.q := by
    change visible w (a.bd 0)=w.q;rw [(RowConstruction.bd_ends a).1];unfold visible;omega
  have loc : r.a.armOrigin false=p w.q := by change a.cuts.pp+((a.arm false).lo-a.cuts.raw)=_;rw [arm];rfl
  intro b v occ inside before
  rw [loc] at inside
  change b<a.cuts.pp+(start w i-a.cuts.raw)+w.mark.length at before
  obtain ⟨c,root,fr,big⟩ := occ.root
  have lt : b<p I.lo := by dsimp [p,EqualityRows.rawPos,I];omega
  have ord : p I.lo≤p I.hi := by dsimp [p,EqualityRows.rawPos,I];omega
  by_cases pass : p I.hi≤b+v.length
  · exact nf ⟨c,root,Sp12U.occ_segment occ fr lt.le pass ord⟩
  · obtain ⟨P,S,h,site⟩ := occ
    have sub : v <:+: seg a.cuts.X (p w.q) (p I.hi) := by
      rw [←GapMid.seg_eq h.1]; apply seg_sub <;> omega
    have bound := tight c root v sub fr
    omega

open private entrant_false from BurnsideOdd.Tau10.EqualityRows_barriers in
theorem factor_clearance (floor : 377≤n) {X W A q : Wd m} {o f b e q₀ : ℕ}
    (px : A <+: X) (pw : A <+: W)
    (covered : ¬(ctxR s.val).IsFrac (seg X o A.length)) (room : o≤A.length)
    (clear : ∀ i v, OccAt (ctxR s.val) 53 X i v → i<b → i+v.length≤f)
    (cut : b≤e) (gap : e≤q₀) (tight : S47.Short (ctxR s.val) 12 (seg W o e))
    (side : S47.Short (ctxR s.val) 10 (seg W e q₀)) (high : OccAt (ctxR s.val) 53 W q₀ q) :
    ∀ i v, OccAt (ctxR s.val) 53 W i v → i<b → i+v.length≤f := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  intro i v occ early
  obtain ⟨c,hc,fr,big⟩ := occ.root
  by_cases outside : i≤o
  · have stop : i+v.length<A.length := by
      by_contra! past
      apply covered;rw [Sp12U.common_seg (b:=o) px pw le_rfl]
      exact ⟨c,hc,Sp12U.occ_segment occ fr outside past room⟩
    obtain ⟨P,S,h,whereAt⟩ := occ
    obtain ⟨S',eq,mx⟩ := L510.maxOcc_prefix_transfer pw px h.1 h.2.1 (by omega)
    exact clear i v ⟨P,S',⟨eq,mx,h.2.2⟩,whereAt⟩ early
  · obtain ⟨d,hd,fd,_⟩ := high.root
    have over := occ.overlap ax high (by omega) hc fr hd fd
    change i+v.length < q₀+11*min c.length d.length at over
    have bound := min_le_left c.length d.length
    exact False.elim (entrant_false occ hc fr big (by omega) (by omega) gap tight
      (side.mono (by decide)) (by omega))

end BurnsideOdd.TenRows.SlackRows
