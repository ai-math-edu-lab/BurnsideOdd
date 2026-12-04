import BurnsideOdd.GapLongE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Window

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem wordHyp_canRw (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {κ : ℚ} (hκ0 : κ ≤ (n : ℚ) - (9 * (τ : ℚ) + 5)) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) κ) :
    RankR.canRw T (RankR.tieCR T) X ∈ (RankR.rankData T (RankR.tieCR T) (T.dec k)).Can ∧
      (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := by
  have hmem : RankR.canRw T (RankR.tieCR T) X ∈ (RankR.rankData T (RankR.tieCR T) (T.dec k)).Can :=
    ⟨X, P719a.canEqAt_ext T (T.dec k) hτ hn hodd hT X (S47.scan_mono hκ0 hX)⟩
  exact ⟨hmem, (canon_data T (T.dec k) hT hodd hτ hn hmem).1⟩

end Window

end GapMid

end BurnsideOdd
