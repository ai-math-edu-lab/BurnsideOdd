import BurnsideOdd.Tau10.RowConstruction_entry
import BurnsideOdd.Tau10.RowConstruction_pfactor

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

theorem live_pair (two : arms a=2) (r : Bool) : (a.arm r).lo<(a.arm r).hi := by
  unfold arms Span.live bit at two
  cases r <;> split_ifs at two <;> omega

theorem positive_reader (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (two : arms a=2) (t : Trims a) (r : Bool) (anch : ¬a.clipped r) (pos : 0<net t r) :
    Reader (ctxR s.val) (a.operand r) (armPrefix a r) := by
  obtain ⟨i,mem⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos (Nat.sub_le ..))
  exact anchor_reader a odd floor tight old r anch (arm_edge a (live_pair a two) r) mem

theorem clip_nil (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a) (two : arms a=2)
    (t : Trims a) (r : Bool) (cl : a.clipped r) (anch : ¬a.clipped (!r)) (many : 1<net t r)
    (no : ¬Reader (ctxR s.val) (a.operand r) (armPrefix a r)) : t.inner r=0 := by
  by_contra h
  have size := net_add_debit a t r
  have alive := live_pair a two
  exact no (entry_reader a floor tight r (by omega) (arm_edge a alive r)
    (fun _ _ _ => mixed_no_raw a floor tight old r cl anch alive) ((t.maxInner r cl).1.resolve_left h))

theorem other_block {r : Bool} (blocked : ¬(Reader (ctxR s.val) (a.operand false) (armPrefix a false) ∧
    Reader (ctxR s.val) (a.operand true) (armPrefix a true)))
    (read : Reader (ctxR s.val) (a.operand r) (armPrefix a r)) :
    ¬Reader (ctxR s.val) (a.operand (!r)) (armPrefix a (!r)) := by
  intro opp;cases r
  · exact blocked ⟨read,opp⟩
  · exact blocked ⟨opp,read⟩

theorem other_cap (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (two : arms a=2) (t : Trims a) (r : Bool) (anch : ¬a.clipped r) (pos : 0<net t r)
    (blocked : ¬(Reader (ctxR s.val) (a.operand false) (armPrefix a false) ∧
      Reader (ctxR s.val) (a.operand true) (armPrefix a true))) :
    (if a.clipped (!r) then net t (!r)≤2 ∧ (net t (!r)=2 → t.inner (!r)=0)
      else net t (!r)=0) := by
  have no := other_block a blocked (positive_reader a odd floor tight old two t r anch pos)
  split
  next cl =>
    by_cases many : 1<net t (!r)
    · have nil := clip_nil a floor tight old two t (!r) cl (by simpa using anch) many no
      exact ⟨(arm_caps a odd floor tight old t).2 _ cl nil,fun _=>nil⟩
    · exact ⟨by omega,by omega⟩
  next ac =>
    by_contra! pos'
    exact no (positive_reader a odd floor tight old two t _ ac (by omega))

theorem pair_cap (odd : n%2=1) (floor : 377≤n) (tight : Tight s.val w.V) (old : Original a)
    (two : arms a=2) (t : Trims a)
    (blocked : ¬(Reader (ctxR s.val) (a.operand false) (armPrefix a false) ∧
      Reader (ctxR s.val) (a.operand true) (armPrefix a true))) :
    net t false+net t true≤2+2*clips a := by
  have caps := (arm_caps a odd floor tight old t).1
  by_cases both : ∀ r, a.clipped r
  · have h := two_clip_six a odd floor tight old both t blocked
    simpa [clips,bit,both] using h
  push_neg at both
  obtain ⟨r,ac⟩ := both
  have cc := caps (!r)
  have ar := caps r
  simp only [ac,ite_false] at ar
  by_cases cl : a.clipped (!r) <;> by_cases pos : 0<net t r
  all_goals
    try have h := other_cap a odd floor tight old two t r ac pos blocked
    cases r <;> simp only [Bool.not_false,Bool.not_true] at * <;>
      simp_all only [clips,bit,ite_true,ite_false] <;> omega

end BurnsideOdd.TenRows.RowConstruction
