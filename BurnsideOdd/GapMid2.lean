import BurnsideOdd.GapMid
import BurnsideOdd.Final5

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid2

open Ind S71d GapMid

section Rank2

open RankR

variable {m n τ : ℕ}

def MidLetter2 (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) : Prop :=
  ∀ A B A'' E B'' : Wd m, Inst T (tieCR T) (T.dec 1) A B A'' E B'' →
    ∀ V : Wd m, NonRoot T V → (∃ d : Fin m × Bool, CycContains V (List.replicate τ d)) →
    (∀ c ∈ (ctxR T).Root, ¬ CycContains V (List.replicate τ c).flatten) →
    ¬ (List.replicate τ V).flatten <:+: P719.mid (Final.DF T) A'' E B''

end Rank2

end GapMid2

end BurnsideOdd
