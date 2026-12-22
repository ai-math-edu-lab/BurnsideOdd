import BurnsideOdd.Tau10.RowConstruction_tailprice
import BurnsideOdd.Tau10.RowConstruction_clipped

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

def rawPos (r : Bool) (z : ℕ) :=
  let x := a.cuts.pp + (z-a.cuts.raw)
  if r then a.cuts.X.length-x else x

def inSpan (r : Bool) (I : Span) : Span :=
  ⟨rawPos a r (if r then I.hi else I.lo),rawPos a r (if r then I.lo else I.hi)⟩

theorem inward_read (r : Bool) (I : Span) (lo : a.cuts.raw ≤ I.lo)
    (ord : I.lo ≤ I.hi) (hi : I.hi ≤ a.cuts.rawEnd) :
    seg (a.rawWord r) (inSpan a r I).lo (inSpan a r I).hi =
      if r then FreeGroup.invRev (seg (output w) I.lo I.hi) else seg (output w) I.lo I.hi := by
  have rd := raw_read a lo ord hi
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  unfold ProductCuts.rawEnd at hi
  cases r
  · exact rd.symm
  · simp only [Layout.rawWord,inSpan,rawPos,ite_true]
    rw [flipped_seg (s:=s) _ (by omega) (by omega),rd]

structure TwoCuts (a : Layout w) (r : Bool) : Prop where
  raw : a.cuts.raw ≤ w.q ∧ stop w ≤ a.cuts.rawEnd
  near : (inSpan a r ⟨w.q,stop w⟩).lo = a.armOrigin r
  edge : (armPrefix a r).length = a.armOrigin r + (a.arm r).size
  order : (armPrefix a r).length ≤ (inSpan a r (a.arm (!r))).lo
  far : (inSpan a r (a.arm (!r))).hi ≤ (inSpan a r ⟨w.q,stop w⟩).hi

theorem two_cuts (both : ∀ i, a.clipped i) (r : Bool) : TwoCuts a r := by
  have l := both false
  have h := both true
  change a.cuts.raw < w.q ∧ w.q < a.bd 1 at l
  change a.bd 5 < stop w ∧ stop w < a.cuts.rawEnd at h
  obtain ⟨b0,b6⟩ := bd_ends a
  have step := bd_mono a (show 1≤5 by decide)
  have b1 : a.bd 1 = project a.cuts a.p.near.length := by simp [Layout.bd,Spelling.words]
  have eq := a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.append_nil] at eq
  have sz := congrArg List.length eq
  simp only [List.length_append] at sz
  have b5 : a.bd 5 = project a.cuts (a.cuts.X.length-a.p.far.length) := by
    unfold Layout.bd; congr 1; simp [Spelling.words]; omega
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  unfold project at b1 b5
  have endp : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  have left : a.arm false=⟨w.q,a.bd 1⟩ := by
    change (⟨visible w (a.bd 0),visible w (a.bd 1)⟩ : Span)=_
    rw [b0]; unfold visible; congr 1 <;> omega
  have right : a.arm true=⟨a.bd 5,stop w⟩ := by
    change (⟨visible w (a.bd 5),visible w (a.bd 6)⟩ : Span)=_
    rw [b6]; unfold visible; congr 1 <;> omega
  cases r <;> constructor <;>
    (try simp only [armPrefix,FreeGroup.invRev_length,inSpan,rawPos,Layout.armOrigin,Span.size,
      Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,left,right]) <;>
    first | exact ⟨l.1.le,h.2.le⟩ | omega

theorem band_twelve (floor : 377 ≤ n) (tight : Tight s.val w.V) (r f : Bool)
    (pos : (a.arm r).lo < (a.arm r).hi) : S47.Short (ctxR s.val) 12
      (seg (if f then a.operand r else a.rawWord r) (a.armOrigin r) (a.armOrigin r+(a.arm r).size)) := by
  have bounds := (partition a).bounds _ (show a.arm r ∈ a.pieces by cases r <;> simp [Layout.arm,Layout.pieces,List.range_succ])
  have sh := visible_short floor tight bounds.1 bounds.2.2
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have read := arm_read a r f le_rfl pos le_rfl
  unfold Span.size
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.sub_self,Nat.add_zero] at read
  · rwa [←read]
  · rw [←read]; simpa only [ctxR_winv] using LayLarge.short_winv s.val ax sh

end BurnsideOdd.TenRows.RowConstruction
