import BurnsideOdd.Cnt3J

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt3

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 Flank CntBaseF Cnt8 Seam3 Sh719 RunCls
open Cnt6

section NTX

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def ZoneCountNTX (d b b₂ : ℕ) : Prop :=
  ∀ A B A'' E B'' : Wd m, Inst T (RankR.tieCR T) dec A B A'' E B'' →
    ∀ V : Wd m, NonRoot T V → ∀ (N : ℕ) (L₁ R₁ : Wd m),
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁ →
      ∀ X L₀ Mm R₀ : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - d) →
      AnchorD T d A'' E B'' X L₀ Mm R₀ → (RankR.ctxR T).WordHyp (5 * τ + 3) X →
      R78 (RankR.ctxR T) V →
      cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X →
      LongIn T (cZ T (RankR.tieCR T) dec A'' E B'')
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
        (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) →
      ∀ (p M : ℕ) (u : Wd m), 1 ≤ M →
        Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u →
        ∃ eA eB : ℕ,
          (p ≤ eA → ZoneSide T (cZ T (RankR.tieCR T) dec A'' E B'')
            (off T (RankR.tieCR T) dec A'' E B'' + L₁.length) eA) ∧
          ((cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
            ZoneSide T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B''))
              ((cZ T (RankR.tieCR T) dec A'' E B'').length -
                (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) eB) ∧
          (∀ s t, s ≤ t → t < M → eA < p + s * V.length →
            eB < (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + t * V.length + u.length) →
            t - s < b) ∧
          (p ≤ eA →
            (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
            ∀ s t, s ≤ t → t + 1 < M → eA < p + s * V.length →
              eB < (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + t * V.length + u.length) →
              t - s < b₂)

theorem fam_le_NTX (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) {b b₂ : ℕ} (HZ : ZoneCountNTX T dec (11 * τ + 6) b b₂)
    {A B A'' E B'' V L₁ R₁ : Wd m} {N p M : ℕ} {u : Wd m}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'') (hV : NonRoot T V)
    (h78 : R78 (RankR.ctxR T) V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hF : Fam T (Cw T dec A'' E B'') (q0 T dec A'' E B'' L₁)
      (q0 T dec A'' E B'' L₁ + N * V.length) V.length p M u) : M ≤ max (b + 4) (b₂ + 8) := by
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · omega
  obtain ⟨X, L₀, Mm, R₀, hLW⟩ := longWin_of T dec hT hodd hτ hn (d := 11 * τ + 6) (by omega)
    (by omega) hI hV h78 hw (longIn_of_fam T hM hF)
  obtain ⟨hI', hV', h78', hw', hX, hanc, hWX, hcZ, hl⟩ := hLW
  obtain ⟨eA, eB, hZA, hZB, hcnt, hcnt2⟩ :=
    HZ A B A'' E B'' hI' V hV' N L₁ R₁ hw' X L₀ Mm R₀ hX hanc hWX h78' hcZ hl p M u hM hF
  obtain ⟨K, hK3, hKM, hK1⟩ :=
    Cnt4.left_cover3_large T dec (by omega) (by omega) (by omega) (by omega) hV hw hM hF hZA
  obtain ⟨K', hK3', hKM', hK1'⟩ :=
    Cnt4.right_cover3_large T dec (by omega) (by omega) (by omega) (by omega) hV hw hM hF hZB
  by_cases hA : p ≤ eA
  · by_cases hB : (cZ T (RankR.tieCR T) dec A'' E B'').length -
        (p + (M - 1) * V.length + u.length) ≤ eB
    · have h2 := hcnt2 hA hB
      rcases Nat.lt_or_ge K (M - 1) with hlt | hge
      · rcases Nat.lt_or_ge K' (M - 1) with hlt' | hge'
        · by_cases hst : K + 1 ≤ M - 2 - K'
          · have := h2 (K + 1) (M - 2 - K') hst (by omega) (hK1 hlt) (hK1' hlt')
            omega
          · omega
        · omega
      · omega
    · rcases Nat.lt_or_ge K (M - 1) with hlt | hge
      · have := hcnt (K + 1) (M - 1) (by omega) (by omega) (hK1 hlt) (by omega)
        omega
      · omega
  · rcases Nat.lt_or_ge K' (M - 1) with hlt' | hge'
    · have := hcnt 0 (M - 2 - K') (Nat.zero_le _) (by omega)
        (by rw [Nat.zero_mul, Nat.add_zero]; omega) (hK1' hlt')
      omega
    · omega

end NTX

end BurnsideOdd.Cnt3
