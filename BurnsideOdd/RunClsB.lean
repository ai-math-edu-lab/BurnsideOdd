import BurnsideOdd.RunCls
import BurnsideOdd.L718C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718

section Proved

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem zoneSide_mono {W : Wd m} {st e e' : ℕ} (h : ZoneSide T W st e) (he : e' ≤ e) :
    ZoneSide T W st e' := by
  obtain ⟨G, D, Rest, kind, seq, σ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨G, D, Rest, kind, seq, σ, h1, h2, h3, h4, h5, h6, le_trans he h7⟩

theorem window_split {A'' E B'' V L₁ R₁ : Wd m} {N : ℕ}
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁) :
    ∃ Pre Post : Wd m, cZ T (RankR.tieCR T) dec A'' E B'' = Pre ++ GapMid.pw V N ++ Post ∧
      Pre.length = off T (RankR.tieCR T) dec A'' E B'' + L₁.length := by
  have e := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
  have hm : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
  rw [hm, hw] at e
  refine ⟨P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁,
    R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'', ?_, ?_⟩
  · conv_lhs => rw [e]
    simp only [List.append_assoc]
  · simp only [List.length_append, off]

theorem unreachedRun_of_zones {d b' : ℕ} (HZ : L718.ZoneCountL T dec d b') :
    UnreachedRun T dec d b' := by
  intro A B A'' E B'' V N L₁ R₁ X L₀ Mm R₀ p M u hLW hM hF hk
  obtain ⟨hnA, hnB⟩ := hk
  dsimp only [Cw, q0, ReachL, ReachR] at hnA hnB hF
  obtain ⟨hI, hV, h78, hw, hX, hanc, hWX, hcZ, hl⟩ := hLW
  obtain ⟨eA, eB, hZA, hZB, hcnt⟩ :=
    HZ A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hX hanc hWX h78 hcZ hl p M u hM hF
  have h1 : eA < p + 0 * V.length := by
    by_contra h
    exact hnA (zoneSide_mono T (hZA (by omega)) (by omega))
  have h2 : eB < (cZ T (RankR.tieCR T) dec A'' E B'').length -
      (p + (M - 1) * V.length + u.length) := by
    by_contra h
    exact hnB (zoneSide_mono T (hZB (by omega)) (by omega))
  have := hcnt 0 (M - 1) (by omega) (by omega) h1 h2
  omega

end Proved

end RunCls

end BurnsideOdd
