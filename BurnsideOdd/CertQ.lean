import BurnsideOdd.CertL
import BurnsideOdd.CertPos
import BurnsideOdd.CertPosD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

open GapMid CertP S71c CanAlt

section TowerR3

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def PosTE' (X : Wd m) (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) (E : ℕ ≃ ℕ) : Prop :=
  ∀ j, j < (turnedX T X).length → LiveT T X ((turnedX T X).getD j 0) →
    ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) w ∧
      E ((turnedX T X).getD j 0) ≤ remPos X q₀ Bk j ∧
      ∀ P x k y S b, (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T)
        ((turnedX T X).getD j 0) P x k y S b →
        remPos X q₀ Bk j + (τ + 1) * b.length ≤ E ((turnedX T X).getD j 0) + w.length

end TowerR3

end CertM

end BurnsideOdd
