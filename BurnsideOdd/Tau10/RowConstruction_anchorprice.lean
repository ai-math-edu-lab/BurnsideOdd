import BurnsideOdd.Tau10.RowConstruction_frame
import BurnsideOdd.Tau10.RowConstruction_anchorword

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem arm_prefixes (r : Bool) : armPrefix a r <+: a.rawWord r ∧ armPrefix a r <+: a.operand r := by
  cases r
  · exact ⟨(raw_ends a).1,a.sharedL⟩
  · exact ⟨flip_sub (raw_ends a).2,flip_sub a.sharedR⟩

private theorem mark_copy {r : Bool} {i : ℕ} (mem : i ∈ (a.arm r).marks w) :
    (readerMark a r i).hi ≤ outsideCut a r+(rawBand a r).length := by
  obtain ⟨_,lo,up⟩ := Finset.mem_filter.mp mem
  obtain ⟨b0,b6⟩ := bd_ends a
  have l := bd_mono a (show 0≤5 by decide)
  have e := bd_mono a (show 1≤6 by decide)
  rw [b0] at l;rw [b6] at e
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have len := GapMid.length_seg a.cuts.X pq qe
  have re : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  have pos := mark_pos w
  cases r
  · change visible w (a.bd 0) ≤ _ at lo; change _ ≤ visible w (a.bd 1) at up
    rw [b0] at lo; unfold visible at lo up
    simp only [readerMark,outsideCut,rawBand,Bool.false_eq_true,ite_false];omega
  · change visible w (a.bd 5) ≤ _ at lo; change _ ≤ visible w (a.bd 6) at up
    rw [b6] at up; unfold visible at lo up
    simp only [readerMark,outsideCut,rawBand,ite_true,FreeGroup.invRev_length];omega

open private block_prefix from BurnsideOdd.Tau10.RowConstruction_block in
private theorem frame_mark (r : Bool) {i : ℕ} (mem : i ∈ (a.arm r).marks w) :
    ∃ H : Wd m, H.length=(readerMark a r i).lo ∧ H++turnedMark (w:=w) r <+: a.rawWord r ∧
      H++turnedMark (w:=w) r <+: a.operand r := by
  obtain ⟨gi,lo,up⟩ := Finset.mem_filter.mp mem
  have pos := mark_pos w
  have c := mark_coords a r mem
  have rd := arm_read a r false lo (show start w i < start w i+w.mark.length by omega) up
  rw [grid_reads w i gi] at rd
  have room := reader_mark_bound a r mem
  apply block_prefix (arm_prefixes a r).1 (arm_prefixes a r).2
  · cases r <;> simp only [armPrefix,turnedMark,Bool.false_eq_true,ite_false,ite_true,FreeGroup.invRev_length] at * <;> omega
  · cases r <;> simp only [turnedMark,offset,Bool.false_eq_true,ite_false,ite_true,FreeGroup.invRev_length] at c rd ⊢
    · convert rd.symm using 2 <;> omega
    · convert rd.symm using 2 <;> omega

theorem anchored_high (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (r : Bool) (anch : ¬a.clipped r) (edge : (armPrefix a r).length=a.armOrigin r+(a.arm r).size)
    {i : ℕ} (mem : i ∈ (a.arm r).marks w) :
    ∃ q v b, OccAt (ctxR s.val) 53 (a.operand r) q v ∧ q<(readerMark a r i).hi ∧
      (armPrefix a r).length<q+v.length ∧ b ∈ (ctxR s.val).Root ∧ FracPower b v ∧
      53*b.length≤q+v.length-max q (a.armOrigin r) := by
  obtain ⟨_,lm,rm⟩ := Finset.mem_filter.mp mem
  have mpos := mark_pos w
  have live : (a.arm r).lo<(a.arm r).hi := by omega
  have cut := (frame_cut a r anch live).2
  have mc := mark_coords a r mem
  let G := (a.rawWord r).take (outsideCut a r)
  have zpre : G <+: a.rawWord r := List.take_prefix ..
  have len : G.length=outsideCut a r := by
    have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
    have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
    cases r <;> simp only [G,Layout.rawWord,outsideCut,Bool.false_eq_true,ite_true,ite_false,List.length_take,FreeGroup.invRev_length] <;> omega
  obtain ⟨H,hlen,hz,ha⟩ := frame_mark a r mem
  obtain ⟨E,he⟩ := List.prefix_of_prefix_length_le zpre ((List.prefix_append _ _).trans hz) (show G.length≤H.length by omega)
  have el := congrArg List.length he
  simp only [List.length_append] at el
  rw [←he] at hz ha
  have ml : (turnedMark (w:=w) r).length=w.mark.length := by cases r <;> simp only [turnedMark,Bool.false_eq_true,ite_true,ite_false,FreeGroup.invRev_length]
  have span : (G++E++turnedMark (w:=w) r).length=(readerMark a r i).hi := by rw [List.length_append,List.length_append,ml,el,hlen,mc.2.1]
  obtain ⟨p,far,four,gp,fp,fb,sh⟩ := four_frame a floor tight r anch live
  have scan := a.cuts.win.1.2.2.2.1.1.2.2.2.2.1
  change a.cuts.X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) at scan
  have sz : a.rawWord r ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) := by
    cases r
    · exact scan
    · simpa only [Layout.rawWord,ite_true,ctxR_winv] using GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) scan
  have can : a.operand r ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases r
    · exact a.ops.fixedA
    · exact inverse_fixed a odd floor
  obtain ⟨gap,root,D⟩ : ∃ gap root, PatD (ctxR s.val) (turnedLap (w:=w) r) (turnedMark (w:=w) r) gap root := by
    cases r
    · exact ⟨_,_,pattern floor⟩
    · have h := patD_inv s.val (hyps s.val (by omega) (by decide) (by omega)).1 (pattern (w:=w) floor)
      simp only [ctxR_winv] at h; exact ⟨_,_,h⟩
  have shA := band_twelve a floor tight r true live
  have raw := mark_copy a mem
  have face : ExactFacing s.val (a.rawWord r) G (rawBand a r) := facing_at_cut a floor old r live
  have res := anchor_word s.val s.property.1 odd floor (G:=G) D sz can face hz ha
    (by omega) (L:=armPrefix a r) (by omega) (arm_prefixes a r).2.length_le
    (by rw [len,←cut,edge];exact shA) four (by rw [len];exact gp) fp fb (by rw [len];exact sh)
  rwa [span,len,←cut] at res

theorem anchor_reader (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (r : Bool) (anch : ¬a.clipped r) (edge : (armPrefix a r).length=a.armOrigin r+(a.arm r).size)
    {i : ℕ} (mem : i ∈ (a.arm r).marks w) : Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
  obtain ⟨q,v,b,oc,hit,cross,hb,fr,cost⟩ := anchored_high a odd floor tight old r anch edge mem
  have coord := mark_coords a r mem
  have pos := mark_pos w
  have live : (a.arm r).lo<(a.arm r).hi := by have := (Finset.mem_filter.mp mem).2;omega
  have sh := band_twelve a floor tight r true live
  exact ⟨b,hb,_,_,by omega,oc.end_le,CLUnprep.occ_segment oc fr (le_max_left ..) le_rfl (by omega),
    cost,sh.infix (seg_sub _ (le_max_right ..) edge.le)⟩

end BurnsideOdd.TenRows.RowConstruction
