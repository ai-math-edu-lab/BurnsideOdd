import BurnsideOdd.Tau10.WindowLayout_branches
import BurnsideOdd.Tau10.ShiftCount_cor

namespace BurnsideOdd.LayoutReduction

open WindowBranches

theorem space718_10_of_five {m n : ℕ} (odd : n%2=1) (floor : 377≤n)
    (pre : PrefixExcluded m n) (two : TwoExcluded m n) (pass : PassingExcluded m n)
    (unprep : TightExcluded m n false) (prep : TightExcluded m n true) :
    R557.Space718 m n 10 :=
  (space10_iff odd floor).2 ⟨pre,two,pass,unprep,prep⟩

theorem odd377_of_five {m n : ℕ} (hm : 2 ≤ m) (odd : n%2=1) (floor : 377≤n)
    (pre : PrefixExcluded m n) (two : TwoExcluded m n) (pass : PassingExcluded m n)
    (unprep : TightExcluded m n false) (prep : TightExcluded m n true) :
    Infinite (Burnside m n) :=
  ShiftCount.odd377_of_space hm odd floor (space718_10_of_five odd floor pre two pass unprep prep)

end BurnsideOdd.LayoutReduction
