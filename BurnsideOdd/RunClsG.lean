import BurnsideOdd.RunClsFB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718

section Prod

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem mid_noCore_prod (hk : 1 ≤ k) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ}
    {A B A'' E B'' V a₀ a₁ X₁ : Wd m} {kr mm N : ℕ} {L₁ R₁ X L₀ Mm R₀ : Wd m}
    (hFW : FreeWin T dec d A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀)
    (hP : A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d))
    {F : Wd m} (hF : F <:+: Mm) : ¬ GapMid.pw (a₀ ++ a₁) mm ++ a₀ <:+: F := by
  obtain ⟨hI, -, hR, -, -, hanc, -, -⟩ := hFW
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hME : Mm = E := by
    rcases hanc.2.2.2 with ⟨-, -, hME, -⟩ | ⟨hnS, -⟩
    · exact hME
    · exact absurd hP hnS
  subst hME
  intro h
  exact E_noPow T hk (by omega) hC hI.1.2.2.2.2.1 hR.1
    ((pw_infix_of_le _ hR.2.2.1 a₀).trans (h.trans hF))

def FreeCrossB8P (d K : ℕ) : Prop :=
  ∀ (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr mm N : ℕ) (L₁ R₁ X L₀ Mm R₀ : Wd m)
    (s₀ s₁ s₂ s₃ pp qq : ℕ) (S₀ S₁ U W : Wd m),
    A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) →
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

theorem freeCrossB8P_holds (hk : 1 ≤ k) (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1)
    (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {d : ℕ} (hd : 7 * τ + 4 ≤ d) {K : ℕ} (hK : 16 ≤ K) :
    FreeCrossB8P T dec d K := by
  intro A B A'' E B'' V a₀ a₁ X₁ kr mm N L₁ R₁ X L₀ Mm R₀ s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W hP hFW hSt
    hs₁ hs₂ hUW p0 p1 p2 p3
  obtain ⟨g₀, g₁, h₀, h₁, Xp, e0, hg₁, hgT, hF, e1, hXp, hh₀, hhT⟩ :=
    WinLow.assembleSpace3 T (RankR.tieCR T) hFW.2.2.2.2.2.1.1 hSt.1 hSt.2.1 hSt.2.2.1
      hSt.2.2.2.1 hSt.2.2.2.2.1 hSt.2.2.2.2.2.2.2.1 hSt.2.2.2.2.2.2.2.2 hs₁ hs₂
  have hLay : Layout T X L₀ Mm (Cw T dec A'' E B'') s₀ s₁ s₂ s₃ g₀ g₁ h₀ h₁ S₀ Xp S₁ :=
    ⟨e0, hSt.2.2.2.2.2.1, hg₁, hgT, hF, e1, hSt.2.2.2.2.2.2.1, hXp, hh₀, hhT⟩
  obtain ⟨c0, -, c1⟩ := side_facts T dec hk hT hodd hτ hn hd hFW hLay
  have cM : ¬ Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) mm ++ a₀) 0 <:+:
      S71d.seg (cZ T (RankR.tieCR T) dec A'' E B'')
        (min (max s₁ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length))
        (min (max s₂ (off T (RankR.tieCR T) dec A'' E B'' + L₁.length))
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) := by
    rw [GapMid.pat_zero]
    exact mid_noCore_prod T dec hk hτ hn hFW hP
      ((L718.seg_clip _ (Nat.le_add_right _ _) s₁ s₂).trans hF)
  exact cross_core2 (a := 7) (b := 0) (c := 7) hFW.2.2.1.2.2.2.1 hUW (by omega) p0 p3 c0 cM c1

end Prod

end RunCls

end BurnsideOdd
