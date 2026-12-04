import BurnsideOdd.Lay15ZC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem fourMarkR15S_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : FourMarkR15S T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ j win seam thick hG frame0
    hU0 hU0' hbq hj4 hj a4 b4 a3 b1 m2 m3
  by_cases hden : LapDense (ctxR T) (winv (ctxR T).inv (V.rotate kr))
  · have m0 : s₀ + S₀.length ≤ U₀.length - 1 + (j - 1) * V.length := by
      have := Nat.mul_le_mul_right V.length (show j - 4 ≤ j - 1 by omega); omega
    exact fourMarkR15D_holds T dec hT hodd h hn win thick hG frame0 hU0 hU0' hbq (j := j) (by omega)
      hj m2 m3 m0 hden
  · exact fourMarkR15Sp_holds T dec hT hodd h hn win seam thick hG frame0 hU0 hU0' hbq hj4 hj a4 b4 a3
      b1 m2 m3 hden

end BurnsideOdd.Lay15
