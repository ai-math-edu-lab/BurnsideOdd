import BurnsideOdd.GapMid2C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid2

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR

section Named

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞))

def AltLetter2 (κ : ℚ) : Prop :=
  ∀ X : Wd m, X ∈ S47.SCan (ctxR T) κ →
    ∃ (q₀ t : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)),
      canRw T (tieCR T) X = CanAlt.altWord X q₀ Bk t ∧ AltL2 T X q₀ t Bk

def ProdSC (A'' E B'' : Wd m) (κ : ℚ) : Prop :=
  A'' ++ E ++ B'' ∈ S47.SCan (ctxR T) κ ∧
    ∃ A0 B0 : Wd m, A0 ∈ (rankData T (tieCR T) (T.dec 1)).Can ∧
      B0 ∈ (rankData T (tieCR T) (T.dec 1)).Can ∧ (T.dec 1 A0 B0).A' = A'' ∧
      (T.dec 1 A0 B0).D₃ = E ∧ (T.dec 1 A0 B0).B' = B''

end Named

end GapMid2

end BurnsideOdd
