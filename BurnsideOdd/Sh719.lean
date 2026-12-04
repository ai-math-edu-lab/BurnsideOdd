import BurnsideOdd.FloorWideB
import BurnsideOdd.R557E

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Sh719

open RankCtx Ind S71 S71b S71c S71d GapMid RunCls

section Window

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem longIn_of_fam {C : Wd m} {q₀ q₁ c p M : ℕ} {u : Wd m} (hM : 1 ≤ M)
    (hF : Fam T C q₀ q₁ c p M u) : LongIn T C q₀ q₁ := by
  obtain ⟨hp, hend, hocc⟩ := hF
  obtain ⟨P, S, ⟨hA, hmax, a, ha, hf, hm⟩, hP⟩ := hocc 0 (by omega)
  rw [Nat.zero_mul, Nat.add_zero] at hP
  exact ⟨P, u, S, a, hA, hmax, ha, hf, hm, by omega, by omega⟩

theorem longWin_of (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) {d : ℕ} (hd : 9 * τ + 5 ≤ d) (hdn : 2 * d + 14 * τ + 2 ≤ n)
    {A B A'' E B'' V L₁ R₁ : Wd m} {N : ℕ}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (h78 : R78 (RankR.ctxR T) V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hl : LongIn T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
      (q0 T dec A'' E B'' L₁ + N * V.length)) :
    ∃ X L₀ Mm R₀ : Wd m, LongWin T dec d A B A'' E B'' V N L₁ R₁ X L₀ Mm R₀ := by
  have hdq : ((9 * τ + 5 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hκ0 : (n : ℚ) - d ≤ (n : ℚ) - (9 * (τ : ℚ) + 5) := by push_cast at hdq; linarith
  have hκ : ((n : ℚ) - d) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    have h7 : ((7 * τ + 4 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast (by omega : 7 * τ + 4 ≤ d)
    linarith
  by_cases hZ : A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d)
  · refine ⟨A'' ++ E ++ B'', A'', E, B'', hI, hV, h78, hw, hZ,
      ⟨rfl, List.prefix_refl _, List.suffix_refl _, Or.inl ⟨hZ, rfl, rfl, rfl⟩⟩,
      wordHyp_Z T hτ hκ hZ, ?_, hl⟩
    exact FloorWide.W.N37.W.N37.S.P719a.canEqAt_ext T dec hτ hn hodd hT _ (S47.scan_mono hκ0 hZ)
  · obtain ⟨X, L₀, Mm, R₀, hX, hcZ, hanc⟩ :=
      FloorWide.W.N37.W.N37.S.GapMid.seamDataA_holds_n T dec hτ d hd hdn hn hodd hT
        A B A'' E B'' hI hZ
    exact ⟨X, L₀, Mm, R₀, hI, hV, h78, hw, hX, hanc, wordHyp_Z T hτ hκ hX, hcZ, hl⟩

end Window

end Sh719

end BurnsideOdd
