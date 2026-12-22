import BurnsideOdd.Tau10.RowConstruction_suffix
import BurnsideOdd.Tau10.RowConstruction_price

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem reader_mark_bound (r : Bool) {i} (hi : i ∈ (a.arm r).marks w) :
    (readerMark a r i).hi ≤ (if r then a.p.far else a.p.near).length := by
  obtain ⟨_,lo,up⟩ := Finset.mem_filter.mp hi
  obtain ⟨b0,b6⟩ := bd_ends a
  have pos := mark_pos w
  have eq := congrArg List.length a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil] at eq
  cases r
  · change visible w (a.bd 0) ≤ start w i at lo
    change start w i+w.mark.length ≤ visible w (a.bd 1) at up
    rw [b0] at lo
    have b1 : a.bd 1 = project a.cuts a.p.near.length := by simp [Layout.bd,Spelling.words]
    rw [b1] at up
    unfold visible at lo up
    unfold project at up
    change a.cuts.pp+(start w i-a.cuts.raw)+w.mark.length ≤ a.p.near.length
    omega
  · change visible w (a.bd 5) ≤ start w i at lo
    change start w i+w.mark.length ≤ visible w (a.bd 6) at up
    rw [b6] at up
    have b5 : a.bd 5 = project a.cuts (a.cuts.X.length-a.p.far.length) := by
      unfold Layout.bd; congr 1; simp [Spelling.words]; omega
    rw [b5] at lo
    unfold visible at lo up
    unfold project at lo
    unfold ProductCuts.rawEnd at up
    change a.cuts.X.length-(a.cuts.pp+(start w i-a.cuts.raw)) ≤ a.p.far.length
    omega

private theorem tail_read {α} {C : RankCtx α} {A H T P u S b : List α} {L : ℕ}
    (Aeq : A = H++T) (occ : C.LongOcc 53 A P u S) (root : b ∈ C.Root) (fr : FracPower b u)
    (before : P.length < H.length) (endp : P.length+u.length=H.length+L)
    (room : L ≤ T.length) (long : 31*b.length < L) : Reads31 C H T := by
  have hne : H ≠ [] := fun nil => by simp only [nil,List.length_nil] at before; omega
  let c := H.getLast hne
  have head : H = H.dropLast ++ [c] := (List.dropLast_append_getLast hne).symm
  have hlen := congrArg List.length head
  simp only [List.length_append,List.length_singleton] at hlen
  have word : A = H.dropLast ++ ([c] ++ T.take L) ++ T.drop L := by
    rw [Aeq]; conv_lhs => rw [head]
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.take_append_drop]
  have cut := GapMid.seg_eq word
  have len : ([c] ++ T.take L).length = 1+L := by simp only [List.length_append,List.length_singleton,List.length_take,min_eq_left room]
  rw [len] at cut
  refine ⟨b,root,c,_,L,head,room,long,?_⟩
  rw [← cut]
  apply S47.frac_sub fr
  rw [← GapMid.seg_eq occ.1]
  exact seg_sub A (by omega) (by omega)

def beforeTail (a : Layout w) (r : Bool) :=
  let d := s.val.dec (k+1) a.ops.A a.ops.B
  if r then FreeGroup.invRev (d.D₂++w.right) else w.left++d.D₁

theorem donor_reads (sp : UnpreparedSpelling a.cuts a.ops a.p) (r : Bool) (site : UDonor a r) :
    Reads31 (ctxR s.val) (beforeTail a r) (s.val.dec (k+1) a.ops.A a.ops.B).X := by
  let d := s.val.dec (k+1) a.ops.A a.ops.B
  obtain ⟨ps,_,ae,be,_,_⟩ := sp
  obtain ⟨i,j,_,mi,_,_,P,u,S,b,L,occ,hb,fr,_,_,pHi,_,_,room,long,endp⟩ := site
  have shell := reader_mark_bound a r mi
  have word : a.operand r = beforeTail a r ++ d.X := by
    cases r
    · exact ae
    · change FreeGroup.invRev a.ops.B = FreeGroup.invRev (d.D₂++w.right)++d.X
      exact (congrArg FreeGroup.invRev be).trans (by simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc,d])
  have cutlen : (if r then a.p.far else a.p.near).length ≤ (beforeTail a r).length := by
    cases r <;> simp [ps,beforeTail]
  have len := congrArg List.length word
  rw [List.length_append] at len
  change P.length+u.length=(a.operand r).length-d.X.length+L at endp
  exact tail_read word occ hb fr (by omega) (by omega) room long

end BurnsideOdd.TenRows.RowConstruction
