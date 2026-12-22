import BurnsideOdd.Tau10.LayoutReduction_cond3
import BurnsideOdd.Tau10.RankPlacement_exclusion

namespace BurnsideOdd.LayoutReduction

open WindowBranches

theorem odd377_of_tight {m n : ℕ} (hm : 2 ≤ m) (odd : n%2=1) (floor : 377≤n)
    (unprep : TightExcluded m n false) (prep : TightExcluded m n true) :
    Infinite (Burnside m n) :=
  odd377_of_three hm odd floor (RankPlacement.twoExcluded odd floor) unprep prep

end BurnsideOdd.LayoutReduction
