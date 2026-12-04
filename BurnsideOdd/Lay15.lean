import BurnsideOdd.LayLargeZ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def Product15At : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L R : Wd m} {kr mm : ℕ},
    Pre T (tieCR T) dec A B A' E B' V a₀ a₁ G kr mm τ L R → (τ+1 ≤ mm ∨ Tight T V) →
    A' ++ E ++ B' ∉ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ))

def ThickEarlyPast15At : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → mm ≤ 2*τ →
    s₀ ≤ q0 T dec A' E B' L₁ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ → False

def ThickNoGapLatePast15At : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G = [] →
    q0 T dec A' E B' L₁ < s₀ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ → False

end BurnsideOdd.Lay15
