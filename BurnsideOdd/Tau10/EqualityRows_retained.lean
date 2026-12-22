import BurnsideOdd.Tau10.EqualityRows_equality_final
import BurnsideOdd.Tau10.ExtendedRealization_leaves

namespace BurnsideOdd.TenRows.EqualityRows

open RankR WindowBranches

variable {m n : ℕ}

theorem p7Equality_retained (odd : n%2=1) (floor : 377≤n) : PGroup10X m n .p7Equality := by
  intro key mem k s w r eq
  by_cases rem : key∈rightKeys
  · rw [←eq] at rem
    have rt := remaining_right r.toRealizedRow odd floor rem
    obtain ⟨i,_,left,right⟩ := r.rawFour
    have ord := marks_order (w:=w) (show i < i+3 by omega)
    have mw := mark_positive (w:=w)
    unfold ProductCuts.rawEnd at right
    apply equality_located r.toRealizedRow odd floor rem
    exact SlackRows.next_at_retained r floor (by omega) rt.2.2.2
  · simp only [ledger,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact equality_one_clip odd floor k s w r.toRealizedRow eq
                    | exact equality_one_side_two_clips odd floor k s w r.toRealizedRow eq
                    | exact equality_two_clips odd floor k s w r.toRealizedRow eq
                    | exact False.elim (rem (by simp [rightKeys]))

end BurnsideOdd.TenRows.EqualityRows
