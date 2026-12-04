import BurnsideOdd.Sp12DC
import BurnsideOdd.LemH12XG

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12D

open Sp12C

theorem space718_12_of_named {m n : ℕ} (hodd : n % 2 = 1) (hn : 449 ≤ n)
    (two : RankTwoProduct m n 12) (thick : ThickProduct m n 12)
    (cap : UnprepCap m n 12) (trim : UnprepClipTrim m n 12) (both : UnprepTwoFlank m n 12)
    (p0 : TightPrepNone m n 12) (p1 : TightPrepOne m n 12) (p2 : TightPrepBoth m n 12) :
    R557.Space718 m n 12 :=
  space718_12_of_rows hodd hn two thick
    (tightUnprepNone_of_cap le_rfl hodd (by omega) cap)
    (tightUnprepOne_of_cap le_rfl hodd (by omega) cap trim)
    (tightUnprepBoth_of_cap le_rfl hodd (by omega) both) p0 p1 p2

theorem burnside_infinite_449_of_named {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 449 ≤ n)
    (two : RankTwoProduct m n 12) (thick : ThickProduct m n 12)
    (cap : UnprepCap m n 12) (trim : UnprepClipTrim m n 12) (both : UnprepTwoFlank m n 12)
    (p0 : TightPrepNone m n 12) (p1 : TightPrepOne m n 12) (p2 : TightPrepBoth m n 12) :
    Infinite (Burnside m n) :=
  Shifts12.burnside_infinite_449_of_LH hm hodd hn
    (space718_12_of_named hodd hn two thick cap trim both p0 p1 p2)

end BurnsideOdd.Sp12D
