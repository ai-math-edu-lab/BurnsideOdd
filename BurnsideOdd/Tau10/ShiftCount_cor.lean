import BurnsideOdd.Tau10.ShiftCount_finish
import BurnsideOdd.Tau10.ShiftCount_lad

namespace BurnsideOdd.ShiftCount

theorem odd377_of_space {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1) (hn : 377 ≤ n)
    (space : R557.Space718 m n 10) : Infinite (Burnside m n) :=
  TenLetter.odd377_of_windows hm odd hn space (shifts719_10 odd hn)

end BurnsideOdd.ShiftCount
