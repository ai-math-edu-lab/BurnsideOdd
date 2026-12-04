import BurnsideOdd.RunClsF

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718

section Defs8

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def FreeCrossB8 (d K : ℕ) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr mm N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m)
    (s₀ s₁ s₂ s₃ pp qq : ℕ) (S₀ S₁ U W : Wd m),
    FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ →
    WinLow.Stretch T (RankR.tieCR T) X L₀ Mm (Cw T dec A'' E B'') s₀ s₃ pp qq S₀ S₁ →
    s₁ = s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)) →
    s₂ = s₁ + (WinLow.cut2 L₀ Mm pp qq - WinLow.cut1 L₀ pp qq) →
    Cw T dec A'' E B'' = U ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) K ++ W →
    min (max s₀ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) ≤ U.length →
    U.length < min (max s₁ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) →
    min (max s₂ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) <
      U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length →
    U.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length ≤
      min (max s₃ (q0 T dec A'' E B'' L₁)) (q0 T dec A'' E B'' L₁ + N * V.length) → False

theorem freeCrossB8_of {d K : ℕ} (HB : FreeCrossB T dec d K) : FreeCrossB8 T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hFW hSt
    hs₁ hs₂ hUW p0 p1 p2 p3
  obtain ⟨g₀, g₁, h₀, h₁, Xp, e0, hg₁, hgT, hF, e1, hXp, hh₀, hhT⟩ :=
    WinLow.assembleSpace3 T (RankR.tieCR T) hFW.2.2.2.2.2.1.1 hSt.1 hSt.2.1 hSt.2.2.1
      hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2 hs₁ hs₂
  exact HB A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ U W
    hFW ⟨e0, hSt.2.2.2.2.2.1, hg₁, hgT, hF, e1, hSt.2.2.2.2.2.2.1, hXp, hh₀, hhT⟩ hUW
    ⟨p0, p1, p2, p3⟩

theorem freeCrossB8_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 19 ≤ K) :
    FreeCrossB8 T dec d K :=
  freeCrossB8_of T dec (freeCrossB_holds T dec hk hT hodd hτ hn hd hK)

end Defs8

end RunCls

end BurnsideOdd
