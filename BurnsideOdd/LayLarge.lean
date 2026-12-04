import BurnsideOdd.FinWideD

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.LayLarge

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def WinLarge (A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m) (kr mm s₀ s₃ pp qq : ℕ)
    (S₀ S₁ U W : Wd m) : Prop :=
  FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr mm τ L₁ R₁ Z L M R ∧
  A' ++ E ++ B' ∉ S47.SCan (ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) ∧
  Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁ ∧
  RightS T Z L M pp qq ∧
  SeamZ T A' Z L M ∧
  Cw T dec A' E B' = U ++ GapMid.pw (V.rotate kr) (τ-1) ++ W ∧
  U.length = q0 T dec A' E B' L₁ + kr % V.length ∧
  s₀ ≤ q0 T dec A' E B' L₁ + 2*V.length ∧
  q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ + 2*V.length ∧
  (s₃ ≤ q0 T dec A' E B' L₁ + τ*V.length → ∃ b ∈ (ctxR T).Root,
    FracPower b (S71d.seg (Cw T dec A' E B') s₃ (q0 T dec A' E B' L₁ + τ*V.length))) ∧
  (q0 T dec A' E B' L₁ < s₀ → ∃ b ∈ (ctxR T).Root,
    FracPower b (S71d.seg (Cw T dec A' E B') (q0 T dec A' E B' L₁) s₀))

end BurnsideOdd.LayLarge
