import BurnsideOdd.Tau10.RowConstruction_mixedcaps

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

def inputCut (i : ℕ) := (a.p.words.take i).flatten.length

noncomputable def lowCut := a.cuts.pp+((windowRaw a).lo-a.cuts.raw)

noncomputable def upCut := a.cuts.pp+((windowRaw a).hi-a.cuts.raw)

theorem input_band (floor : 377≤n) (tight : Tight s.val w.V) :
    a.cuts.pp≤lowCut a ∧ lowCut a<upCut a ∧ upCut a≤a.cuts.qq ∧
      S47.Short (ctxR s.val) 12 (seg a.cuts.X (lowCut a) (upCut a)) := by
  let J := windowRaw a
  obtain ⟨i,ok,l,e⟩ := raw_four w floor a.cuts
  have q : w.q≤start w i := by unfold start;omega
  have gi : i+3∈grid w := by rw [grid_eq,Finset.mem_range];omega
  have en := (Finset.mem_filter.mp gi).2
  have pos := mark_pos w
  have ord := start_mono w (show i≤ i+3 by omega)
  have bound : J.lo<J.hi := by change max _ _<min _ _;omega
  have read := raw_read a (show a.cuts.raw≤J.lo from Nat.le_max_right ..) bound.le (show J.hi≤_ from Nat.min_le_right ..)
  have sh := visible_short (w:=w) floor tight (x:=J.lo) (y:=J.hi) (Nat.le_max_left ..) (Nat.min_le_left ..)
  rw [read] at sh
  have re : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  exact ⟨Nat.le_add_right ..,by dsimp [lowCut,upCut,windowRaw,J] at *;omega,
    by dsimp [upCut,windowRaw];omega,sh⟩

theorem slot_open {i : ℕ} (live : (a.slot i).lo<(a.slot i).hi) :
    lowCut a< inputCut a (i+1) ∧ inputCut a i<upCut a := by
  change visible w (project a.cuts (inputCut a i))<visible w (project a.cuts (inputCut a (i+1))) at live
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have re : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  unfold lowCut upCut windowRaw
  unfold visible project at live
  dsimp only;omega

theorem slot_order {i j : ℕ} (ij : i≤j) : inputCut a i≤ inputCut a j :=
  (List.take_prefix_take_left (l:=a.p.words) ij).flatten.length_le

theorem one_edge (r : Bool) (live : (a.arm r).lo<(a.arm r).hi)
    (mid : ∃ i, 1≤ i ∧ i≤4 ∧ (a.slot i).lo<(a.slot i).hi) :
    (armPrefix a r).length=a.armOrigin r+(a.arm r).size := by
  obtain ⟨i,li,ri,ml⟩ := mid
  have inner := slot_open a ml
  have nl := slot_order a li
  have nr := slot_order a (show i+1≤5 by omega)
  have sz := congrArg List.length a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append] at sz
  have b1 : inputCut a 1=a.p.near.length := by simp [inputCut,Spelling.words]
  have b5 : inputCut a 5=a.cuts.X.length-a.p.far.length := by simp [inputCut,Spelling.words];omega
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have re : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  obtain ⟨b0,b6⟩ := bd_ends a
  have bd1 : a.bd 1=project a.cuts a.p.near.length := congrArg (project a.cuts) b1
  have bd5 : a.bd 5=project a.cuts (a.cuts.X.length-a.p.far.length) := congrArg (project a.cuts) b5
  have proj {x : ℕ} (lo : lowCut a<x) (hi : x<upCut a) : visible w (project a.cuts x)=a.cuts.raw+(x-a.cuts.pp) := by
    dsimp only [lowCut,upCut,windowRaw] at lo hi
    unfold visible project;omega
  cases r
  · have lo := (slot_open a (i:=0) live).1
    have hi := nl.trans_lt inner.2
    rw [b1] at lo hi
    have vp := proj lo hi
    change visible w (a.bd 0)<visible w (a.bd 1) at live
    change a.p.near.length=a.cuts.pp+(visible w (a.bd 0)-a.cuts.raw)+(visible w (a.bd 1)-visible w (a.bd 0))
    rw [b0,bd1,vp] at live ⊢
    dsimp only [lowCut,upCut,windowRaw] at lo hi;unfold visible at live ⊢;omega
  · have lo := inner.1.trans_le nr
    have hi := (slot_open a (i:=5) live).2
    rw [b5] at lo hi
    have vp := proj lo hi
    change visible w (a.bd 5)<visible w (a.bd 6) at live
    change (FreeGroup.invRev a.p.far).length=a.cuts.X.length-(a.cuts.pp+(visible w (a.bd 6)-a.cuts.raw))+(visible w (a.bd 6)-visible w (a.bd 5))
    rw [bd5,b6,vp] at live ⊢
    rw [FreeGroup.invRev_length]
    dsimp only [lowCut,upCut,windowRaw] at lo hi;unfold visible at live ⊢;omega

end BurnsideOdd.TenRows.RowConstruction
