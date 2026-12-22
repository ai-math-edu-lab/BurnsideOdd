import BurnsideOdd.Tau10.LayoutReduction_cond
import BurnsideOdd.Tau10.LayoutReduction_prefix
import BurnsideOdd.Tau10.PreparedLayout_main

namespace BurnsideOdd.LayoutReduction

open WindowBranches

theorem odd377_of_three {m n : ℕ} (hm : 2 ≤ m) (odd : n%2=1) (floor : 377≤n)
    (two : TwoExcluded m n) (unprep : TightExcluded m n false) (prep : TightExcluded m n true) :
    Infinite (Burnside m n) :=
  odd377_of_five hm odd floor (prefixExcluded10 odd floor) two
    (PreparedLayout.passingExcluded10 odd floor) unprep prep

end BurnsideOdd.LayoutReduction
