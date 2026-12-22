import BurnsideOdd.Tau10.UnpreparedAndEmpty_ulaps
import BurnsideOdd.Tau10.UnpreparedAndEmpty_elaps
import BurnsideOdd.Tau10.EqualityRows_p6F
import BurnsideOdd.Tau10.EqualityRows_retained
import BurnsideOdd.Tau10.SlackRows_endpoint_leaves

namespace BurnsideOdd.TenRows

private theorem preparedGroups377 {m n : ℕ} (odd : n%2=1) (floor : 377≤n) (g : Group) :
    PGroup10X m n g := by
  intro key mem
  cases g with
  | p6F => exact prepared_leaf_lift (EqualityRows.p6F odd floor key mem)
  | p6P => exact prepared_leaf_lift (EqualityRows.p6P odd floor key mem)
  | p7Equality => exact EqualityRows.p7Equality_retained odd floor key mem
  | p8Slack => exact SlackRows.p8SlackX odd floor key mem
  | p7Empty =>
    simp only [ledger,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact UnpreparedAndEmpty.e_twoClips odd floor
    · exact UnpreparedAndEmpty.e_mixed odd floor
    · exact UnpreparedAndEmpty.e_anchors odd floor

open private prepared_coverage from BurnsideOdd.Tau10.RowAssembly_row in
private theorem preparedBase377 {m n : ℕ} (odd : n%2=1) (floor : 377≤n) (g : Group) :
    PGroup10 m n g := by
  intro _ _ k s w row _
  obtain ⟨extended⟩ := ExtendedRealization.realize10X odd floor k s w true row.a.cuts row.hypotheses
  obtain ⟨group,mem⟩ := prepared_coverage extended.toRealizedRow
  exact preparedGroups377 odd floor group _ mem k s w extended rfl

theorem burnside_infinite_of_odd_377_le {m n : ℕ} (hm : 2≤m) (odd : n%2=1) (floor : 377≤n) : Infinite (Burnside m n) := by
  apply odd377X hm odd floor (ExtendedRealization.realize10X odd floor)
  · intro c
    cases c with
    | ten => exact u_leaf_lift (UnpreparedAndEmpty.u_ten odd floor)
    | nine => exact u_leaf_lift (UnpreparedAndEmpty.u_nine odd floor)
    | marked => exact u_leaf_lift (UnpreparedAndEmpty.u_marked odd floor)
    | unmarked => exact UnpreparedAndEmpty.u_unmarked odd floor
    | twoClips => exact u_leaf_lift (UnpreparedAndEmpty.u_twoClips odd floor)
  · exact fun g _ => preparedBase377 odd floor g
  · exact preparedGroups377 odd floor .p7Empty

end BurnsideOdd.TenRows
