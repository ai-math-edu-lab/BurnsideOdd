import BurnsideOdd.Lay15H
import BurnsideOdd.Lay15I
import BurnsideOdd.Cnt15F

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def TightLateIn15AtR : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₃ pp qq J₀ : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R →
    Tight T V → q0 T dec A' E B' L₁ < s₀ → s₃ < q0 T dec A' E B' L₁ + τ*V.length →
    s₀ ≤ U.length + J₀*V.length →
    U.length + (J₀+10)*V.length + (w0 a₀ a₁ τ).length ≤ s₃ → J₀ + 11 ≤ τ - 1 → False

end BurnsideOdd.Lay15
