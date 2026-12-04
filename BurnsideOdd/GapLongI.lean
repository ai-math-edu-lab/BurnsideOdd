import BurnsideOdd.CoverSplit

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Anchor

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def AnchorD (d : ℕ) (A'' E B'' X L₀ M R₀ : Wd m) : Prop :=
  X = L₀ ++ M ++ R₀ ∧ L₀ <+: A'' ∧ R₀ <:+ B'' ∧
  ((A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) ∧ L₀ = A'' ∧ M = E ∧ R₀ = B'') ∨
   (A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) ∧
    ∃ r r' x y a : Wd m, A'' = L₀ ++ r ∧ B'' = r' ++ R₀ ∧ x <:+: r ∧ y <:+: r' ∧
      a ∈ (RankR.ctxR T).Root ∧ FracPower a x ∧ FracPower a y ∧
      ((n : ℚ) - d - 4 * τ) * a.length < (x.length : ℚ) + y.length ∧
      S47.Short (RankR.ctxR T) (2 * τ + d) M ∧ P719a.MidForm (RankR.ctxR T) M))

def SeamDataA (d : ℕ) : Prop :=
  ∀ A B A'' E B'' : Wd m, Inst T (RankR.tieCR T) dec A B A'' E B'' →
    A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) →
    ∃ X L₀ M R₀ : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) ∧
      cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X ∧
      AnchorD T d A'' E B'' X L₀ M R₀

end Anchor

end GapMid

end BurnsideOdd
