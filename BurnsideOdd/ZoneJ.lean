import BurnsideOdd.ZoneI

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section HypT

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def MirrorExtraHypT : Prop :=
  ∀ (X : Wd m) (E Em : ℕ ≃ ℕ),
    X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) →
    CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X) →
    CertM.Corr0 (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv X)
      (turnedX T (winv (RankR.ctxR T).inv X))
      (RankR.canRw T (RankR.tieCR T) (winv (RankR.ctxR T).inv X)) Em
      (CertM.LiveAT T (winv (RankR.ctxR T).inv X)) →
    (∀ x, CertM.LiveAT T X x → Em (RankR.mirLab (RankR.ctxR T) (5 * τ + 3) X x) =
      RankR.mirLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x)) →
    ∃ (q₀' : ℕ) (Bk' : ℕ → CanAlt.Blk (Fin m × Bool)),
      CertP.AltDecFull T (winv (RankR.ctxR T).inv X) q₀' Bk' ∧
      (∀ y, CertM.LiveAT T (winv (RankR.ctxR T).inv X) y → y < q₀' → Em y = y) ∧
      (0 < (turnedX T (winv (RankR.ctxR T).inv X)).length →
        Em ((turnedX T (winv (RankR.ctxR T).inv X)).getD 0 0) ≤
          CertP.remPos (winv (RankR.ctxR T).inv X) q₀' Bk' 0)

end HypT

end GapMid

end BurnsideOdd
