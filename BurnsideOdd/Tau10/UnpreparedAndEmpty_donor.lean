import BurnsideOdd.Tau10.UnpreparedAndEmpty_recount
import BurnsideOdd.Tau10.RowConstruction_uclip

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem before_piece {l e : ℕ} {ss : List Span} (part : Partition l ss e)
    {I : Span} (mem : I ∈ ss) (after : l < I.lo) :
    ∃ J ∈ ss, J.lo < J.hi ∧ J.hi = I.lo := by
  induction part with
  | nil => simp at mem
  | @cons l b e ss lb tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · simp at after
    · have head := (tail.bounds I later).1
      by_cases eq : b=I.lo
      · exact ⟨_,List.mem_cons_self,by dsimp; omega,eq⟩
      obtain ⟨J,j,ok,hit⟩ := ih later (by omega)
      exact ⟨_,List.mem_cons_of_mem _ j,ok,hit⟩

theorem arm_cut_live (a : Layout w) (arms : arms a=2) (r : Bool) :
    let c := if r then (a.arm r).lo else (a.arm r).hi
    w.q ≤ c ∧ c < stop w ∧ c ∈ a.ordered.map Span.hi := by
  have mem (z : Bool) : a.arm z ∈ a.pieces := by cases z <;> simp [Layout.arm,Layout.pieces,List.range_succ]
  have live (z : Bool) : (a.arm z).lo < (a.arm z).hi := by
    unfold RowConstruction.arms Span.live bit at arms
    cases z <;> split_ifs at arms <;> omega
  have bl := (partition a).bounds _ (mem false)
  have br := (partition a).bounds _ (mem true)
  have le : (a.arm false).hi ≤ (a.arm true).lo := by
    have h := bd_mono a (by decide : 1 ≤ 5)
    change visible w (a.bd 1) ≤ visible w (a.bd 5)
    unfold visible; omega
  have hl := live false
  have hr := live true
  cases r
  · exact ⟨by dsimp; omega,by dsimp; omega,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨mem false,by simpa using hl⟩,rfl⟩⟩
  · obtain ⟨J,j,ok,hit⟩ := before_piece (partition a) (mem true) (by omega)
    exact ⟨br.1,by dsimp; omega,List.mem_map.mpr
      ⟨J,List.mem_filter.mpr ⟨j,by simpa using ok⟩,hit⟩⟩

def Located (a : Layout w) (r : Bool) (b : Wd m) : Prop :=
  ∃ i ∈ (a.arm r).marks w, ∃ P u S, (ctxR s.val).LongOcc 53 (a.operand r) P u S ∧
    b ∈ (ctxR s.val).Root ∧ FracPower b u ∧ 53*b.length ≤ u.length ∧
    P.length ≤ (readerMark a r i).lo ∧ a.armOrigin r+(a.arm r).size ≤ P.length+u.length ∧
    a.armOrigin r ≤ P.length

theorem located_recount (floor : 377 ≤ n) (row : RealizedRow w true) (r : Bool) {b : Wd m}
    (donor : Located row.a r b) (gap : w.G=[]) (eq : b.length=(w.a₀++w.a₁).length)
    (sp : PreparedSpelling row.a.cuts row.a.ops row.a.p true) (arms : arms row.a=2) :
    let c := if r then (row.a.arm r).lo else (row.a.arm r).hi
    ∃ u v, ∃ rot : R78Data s.val w.V u v [] ((c-w.q)%w.V.length) 10,
      let a' := translatedLayout floor row.hypotheses.1 row.a rot
      ∀ t : Trims a', 3+2*clips row.a ≤ net t false+net t true := by
  obtain ⟨i,mark,P,u,S,oc,root,fr,_,beg,reach,_⟩ := donor
  obtain ⟨u',v',rot,_,_⟩ := donor_rotation floor row r mark gap oc root fr beg reach eq
  refine ⟨u',v',rot,fun t => ?_⟩
  let c := if r then (row.a.arm r).lo else (row.a.arm r).hi
  let w' := translatedWindow (w:=w) row.hypotheses.1 rot
  let a' := translatedLayout floor row.hypotheses.1 row.a rot
  obtain ⟨lo,hi,mem⟩ := arm_cut_live row.a arms r
  have uns := (translated_grid lo w.pre.2.1.1.length_pos).2
  have len := lap_length w'
  change w'.mark.length + ([] : Wd m).length = w.V.length at len
  simp only [List.length_nil,Nat.add_zero] at len
  apply empty_recount a' floor (translated_prepared floor row.hypotheses.1 rot sp) t (c:=c) mem hi
  intro i
  change ¬ (w.q+((c-w.q)%w.V.length)%w.V.length+i*w.V.length<c ∧
    c<w.q+((c-w.q)%w.V.length)%w.V.length+i*w.V.length+w'.mark.length)
  rw [Nat.mod_mod,len]
  exact uns i

end BurnsideOdd.TenRows.UnpreparedAndEmpty
