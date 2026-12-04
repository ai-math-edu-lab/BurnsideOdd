import BurnsideOdd.LayLarge
import BurnsideOdd.LayLargeG
import BurnsideOdd.LayLargeJ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def TightEarlyPastLargeAtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R →
    Tight T V → s₀ ≤ q0 T dec A' E B' L₁ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ → False

def TightEarlyInLargeAtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R →
    Tight T V → s₀ ≤ q0 T dec A' E B' L₁ → s₃ < q0 T dec A' E B' L₁ + τ*V.length → False

def TightLatePastLargeAtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R →
    Tight T V → q0 T dec A' E B' L₁ < s₀ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ → False

end BurnsideOdd.LayLarge
