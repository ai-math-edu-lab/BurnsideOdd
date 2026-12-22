import BurnsideOdd.Tau10.RowConstruction_uclip
import BurnsideOdd.Tau10.RowConstruction_exactfacing

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

def outsideCut (r : Bool) := if r then a.cuts.X.length-a.cuts.qq else a.cuts.pp

def rawBand (r : Bool) := if r then FreeGroup.invRev (seg a.cuts.X a.cuts.pp a.cuts.qq) else seg a.cuts.X a.cuts.pp a.cuts.qq

noncomputable def windowRaw : Span := ⟨max w.q a.cuts.raw,min (stop w) a.cuts.rawEnd⟩

def turnedMark (r : Bool) := if r then FreeGroup.invRev w.mark else w.mark

def turnedLap (r : Bool) := if r then FreeGroup.invRev (w.G++w.mark) else w.V.rotate w.kr

theorem facing_at_cut (floor : 377 ≤ n) (old : Original a) (r : Bool) (live : (a.arm r).lo<(a.arm r).hi) :
    ExactFacing s.val (a.rawWord r) ((a.rawWord r).take (outsideCut a r)) (rawBand a r) := by
  have op := original_positive a old r live
  have sc := a.cuts.win.1.2.2.2.1.1.2.2.2.2.1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) sc
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have non := copy_not_frac a floor
  have pos : a.cuts.pp<a.cuts.qq := by
    by_contra! bad
    have len := GapMid.length_seg a.cuts.X pq qe
    have nil : seg a.cuts.X a.cuts.pp a.cuts.qq=[] := List.length_eq_zero_iff.mp (by omega)
    apply non; rw [nil]; exact ⟨_,(pattern (w:=w) floor).root,0,List.nil_infix⟩
  cases r
  · exact exact_left s.val floor H a.cuts.guards.1.2 (List.take_prefix _ _)
      (by change (a.cuts.X.take a.cuts.pp).length=a.cuts.pp; rw [List.length_take]; omega) op pos qe
  · have rd := exact_right s.val (G:=(winv (ctxR s.val).inv a.cuts.X).take (a.cuts.X.length-a.cuts.qq))
        floor H a.cuts.guards.2 (List.take_prefix _ _) (by rw [List.length_take,winv_length]; omega) op pos non
    simpa only [Layout.rawWord,rawBand,outsideCut,ite_true,ctxR_winv] using rd

theorem arm_edge (alive : ∀ i, (a.arm i).lo<(a.arm i).hi) (r : Bool) :
    (armPrefix a r).length=a.armOrigin r+(a.arm r).size := by
  obtain ⟨b0,b6⟩ := bd_ends a
  have eq := congrArg List.length a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append] at eq
  have b1 : a.bd 1=project a.cuts a.p.near.length := by simp [Layout.bd,Spelling.words]
  have b5 : a.bd 5=project a.cuts (a.cuts.X.length-a.p.far.length) := by
    unfold Layout.bd; congr 1; simp [Spelling.words]; omega
  have l := alive false
  have h := alive true
  change visible w (a.bd 0)<visible w (a.bd 1) at l
  change visible w (a.bd 5)<visible w (a.bd 6) at h
  have order := bd_mono a (show 1≤5 by decide)
  rw [b0] at l; rw [b6] at h
  unfold visible at l h
  unfold project at b1 b5
  have rawEnd : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  cases r <;> simp only [armPrefix,Layout.armOrigin,Layout.arm,Layout.slot,Layout.span,Span.size,
    Bool.false_eq_true,ite_true,ite_false,b0,b6,FreeGroup.invRev_length,visible] <;>
    first | omega | change _ = _; simp only [show 0+1=1 from rfl,show 5+1=6 from rfl,b6]; omega

theorem frame_cut (r : Bool) (anch : ¬a.clipped r) (pos : (a.arm r).lo<(a.arm r).hi) :
    (inSpan a r (windowRaw a)).lo=outsideCut a r ∧ a.armOrigin r=outsideCut a r := by
  obtain ⟨b0,b6⟩ := bd_ends a
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have rawEnd : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  cases r
  · change ¬(a.cuts.raw<w.q ∧ w.q<a.bd 1) at anch
    change visible w (a.bd 0)<visible w (a.bd 1) at pos
    rw [b0] at pos; unfold visible at pos
    change _=a.cuts.pp ∧ a.cuts.pp+(visible w (a.bd 0)-a.cuts.raw)=a.cuts.pp
    rw [b0]; simp only [inSpan,rawPos,windowRaw,visible,Bool.false_eq_true,ite_false]; omega
  · change ¬(a.bd 5<stop w ∧ stop w<a.cuts.rawEnd) at anch
    change visible w (a.bd 5)<visible w (a.bd 6) at pos
    rw [b6] at pos; unfold visible at pos
    change _=a.cuts.X.length-a.cuts.qq ∧ a.cuts.X.length-(a.cuts.pp+(visible w (a.bd 6)-a.cuts.raw))=a.cuts.X.length-a.cuts.qq
    rw [b6]; simp only [inSpan,rawPos,windowRaw,visible,ite_true]; omega

theorem four_frame (floor : 377≤n) (tight : Tight s.val w.V) (r : Bool) (anch : ¬a.clipped r)
    (live : (a.arm r).lo<(a.arm r).hi) :
    ∃ p far, seg (a.rawWord r) p (p+(Pat (turnedLap (w:=w) r) (turnedMark (w:=w) r) 3).length)=
      Pat (turnedLap (w:=w) r) (turnedMark (w:=w) r) 3 ∧ outsideCut a r ≤ p ∧
      p+(Pat (turnedLap (w:=w) r) (turnedMark (w:=w) r) 3).length≤far ∧ far≤(a.rawWord r).length ∧
      S47.Short (ctxR s.val) 12 (seg (a.rawWord r) (outsideCut a r) far) := by
  obtain ⟨i,ok,l,e⟩ := raw_four w floor a.cuts
  have gi : i+3 ∈ grid w := by rw [grid_eq,Finset.mem_range]; omega
  let J := windowRaw a
  let I : Span := ⟨start w i,start w (i+3)+w.mark.length⟩
  have i0 : w.q ≤ I.lo := by change w.q ≤ w.q + w.kr % w.V.length + i * w.V.length; omega
  have i1 : I.hi ≤ stop w := (Finset.mem_filter.mp gi).2
  have ord : I.lo ≤ I.hi := (start_mono w (show i ≤ i+3 by omega)).trans (Nat.le_add_right ..)
  have jl : J.lo ≤ I.lo := max_le i0 l
  have je : I.hi ≤ J.hi := le_min i1 e
  have js := inward_read a r J (Nat.le_max_right ..) (jl.trans (ord.trans je)) (Nat.min_le_right ..)
  have shortV := visible_short (w:=w) floor tight (x:=J.lo) (y:=J.hi) (Nat.le_max_left ..) (Nat.min_le_left ..)
  have cut := (frame_cut a r anch live).1
  change (inSpan a r J).lo=outsideCut a r at cut
  have sh : S47.Short (ctxR s.val) 12 (seg (a.rawWord r) (outsideCut a r) (inSpan a r J).hi) := by
    rw [←cut,js]; cases r
    · exact shortV
    · simpa only [ite_true,ctxR_winv] using LayLarge.short_winv s.val (hyps s.val (by omega) (by decide) (by omega)).1 shortV
  have rd := inward_read a r I l ord e
  have gr : seg (output w) I.lo I.hi=Pat (w.V.rotate w.kr) w.mark 3 := grid_run i 3 gi
  rw [gr] at rd
  have g : seg (a.rawWord r) (inSpan a r I).lo (inSpan a r I).hi=Pat (turnedLap (w:=w) r) (turnedMark (w:=w) r) 3 := by
    cases r
    · exact rd
    · exact rd.trans (flip_run floor 3)
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have rawEnd : a.cuts.rawEnd=a.cuts.raw+(a.cuts.qq-a.cuts.pp) := rfl
  have Jb : a.cuts.raw ≤ J.lo ∧ J.hi ≤ a.cuts.rawEnd := ⟨Nat.le_max_right ..,Nat.min_le_right ..⟩
  change a.cuts.raw ≤ I.lo at l; change I.hi≤a.cuts.rawEnd at e
  have geo : (inSpan a r J).lo ≤ (inSpan a r I).lo ∧ (inSpan a r I).lo≤(inSpan a r I).hi ∧
      (inSpan a r I).hi≤(inSpan a r J).hi ∧ (inSpan a r J).hi≤(a.rawWord r).length := by
    cases r <;> simp only [inSpan,rawPos,Layout.rawWord,Bool.false_eq_true,ite_false,ite_true,FreeGroup.invRev_length] <;> omega
  have sz := congrArg List.length g
  rw [GapMid.length_seg _ geo.2.1 (geo.2.2.1.trans geo.2.2.2)] at sz
  rw [cut] at geo
  refine ⟨(inSpan a r I).lo,(inSpan a r J).hi,?_,geo.1,by omega,geo.2.2.2,sh⟩
  rwa [show (inSpan a r I).lo+_=(inSpan a r I).hi by omega]

end BurnsideOdd.TenRows.RowConstruction
