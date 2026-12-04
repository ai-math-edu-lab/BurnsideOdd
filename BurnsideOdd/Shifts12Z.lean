import BurnsideOdd.Shifts12C
import BurnsideOdd.Splice12C

namespace BurnsideOdd.Shifts12

theorem burnside_infinite_449_of_space_of {m n : ℕ} (hm : 2 ≤ m) (odd : n % 2 = 1)
    (hn : 449 ≤ n) (HS : HighStructAt m n 12) (HF : LemmaFAt m n 12)
    (space : R557.Space718 m n 12) : Infinite (Burnside m n) :=
  Splice12.burnside_infinite_449_of hm odd hn space (shifts719_12_of_struct odd hn HS HF)

end BurnsideOdd.Shifts12
