import BurnsideOdd.Final5
import BurnsideOdd.Prop719ActF
import BurnsideOdd.Rank2V

namespace BurnsideOdd

namespace Final7

open P719a Ind S71d Final5

set_option linter.unusedSectionVars false

variable {m n τ : ℕ}

theorem cor714LetterAll_holds (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) :
    Cor714LetterAll m n τ :=
  fun T hT hcan1 => Rank2.cor714Letter_holds T hT hcan1 hodd hτ hn

end Final7

end BurnsideOdd
