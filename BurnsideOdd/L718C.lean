import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneO
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace L718

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp GapMid

section Named

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def ZoneCountL (d b' : ℕ) : Prop :=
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
            t - s < b')

def CoverSplitL (d b : ℕ) : Prop :=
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
        ∃ i₀ j₀ : ℕ, i₀ ≤ j₀ ∧ j₀ ≤ M ∧ j₀ ≤ i₀ + b ∧
          (0 < i₀ → Cover T (cZ T (RankR.tieCR T) dec A'' E B'') V u p i₀) ∧
          (j₀ < M → ∃ (Y' u' : Wd m) (p' : ℕ),
            Cover T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B'')) Y' u' p' (M - j₀))

end Named

section Chain

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem coverSplitL_of_zones (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) {d b' : ℕ}
    (HZ : ZoneCountL T dec d b') : CoverSplitL T dec d (b' + 2) := by
  intro A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hX hanc hWX h78 hcZ hr p M u hM hF
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  obtain ⟨eA, eB, hZA, hZB, hcnt⟩ := HZ A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hX hanc hWX h78 hcZ hr p M u hM hF
  obtain ⟨hp, hend, hocc⟩ := hF
  have hVp := hV.1
  have hVl := hVp.length_pos
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  have e := P719.decomp (cZ T (RankR.tieCR T) dec A'' E B'') A'' B''
  have hm : P719.dM (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' =
      P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' := rfl
  rw [hm, hw] at e
  have hoff : off T (RankR.tieCR T) dec A'' E B'' =
      (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'').length := rfl
  have e' : cZ T (RankR.tieCR T) dec A'' E B'' =
      (P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁) ++ GapMid.pw V N ++
        (R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'') := by
    conv_lhs => rw [e]
    simp only [List.append_assoc]
  generalize hPre : P719.lcp (cZ T (RankR.tieCR T) dec A'' E B'') A'' ++ L₁ = Pre at e'
  generalize hPost : R₁ ++ P719.dQ (cZ T (RankR.tieCR T) dec A'' E B'') A'' B'' = Post at e'
  have hPrel : Pre.length = off T (RankR.tieCR T) dec A'' E B'' + L₁.length := by
    rw [← hPre, List.length_append, hoff]
  rw [hPrel.symm] at hp hend hZA hZB
  generalize hCg : cZ T (RankR.tieCR T) dec A'' E B'' = C at hZA hZB hcnt hocc e' ⊢
  have eC : C = Pre ++ GapMid.pw V N ++ Post := e'
  have hpwl : (GapMid.pw V N).length = N * V.length := length_pw _ _
  have hCl : C.length = Pre.length + N * V.length + Post.length := by
    rw [eC]; simp only [List.length_append, hpwl]
  obtain ⟨KA, hKA, hKA1, hKAc⟩ := coverA_core T hC eC hVp hVR hM hp (by omega) hocc hZA
  have eCi : winv (RankR.ctxR T).inv C =
      winv (RankR.ctxR T).inv Post ++ GapMid.pw (winv (RankR.ctxR T).inv V) N ++
        winv (RankR.ctxR T).inv Pre := by
    rw [eC, winv_append, winv_append, winv_pw]; simp only [List.append_assoc]
  have hVil : (winv (RankR.ctxR T).inv V).length = V.length := winv_length _ _
  have hPostl : (winv (RankR.ctxR T).inv Post).length = Post.length := winv_length _ _
  obtain ⟨p', hp'⟩ : ∃ p', p' = C.length - (p + (M - 1) * V.length + u.length) := ⟨_, rfl⟩
  have hoccB : ∀ s, s < M → OccAt (RankR.ctxR T) (5 * τ + 3) (winv (RankR.ctxR T).inv C)
      (p' + s * (winv (RankR.ctxR T).inv V).length) (winv (RankR.ctxR T).inv u) := by
    intro s hs
    have h1 := occAt_winv T hC (hocc (M - 1 - s) (by omega))
    have hsplit : (M - 1) * V.length = (M - 1 - s) * V.length + s * V.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hmM : (M - 1 - s) * V.length ≤ (M - 1) * V.length := Nat.mul_le_mul_right _ (by omega)
    rw [hVil]
    have : p' + s * V.length = C.length - (p + (M - 1 - s) * V.length) - u.length := by omega
    rw [this]; exact h1
  have hZB' : p' ≤ eB → ZoneSide T (winv (RankR.ctxR T).inv C)
      (winv (RankR.ctxR T).inv Post).length eB := by
    intro h
    have := hZB (by rw [← hp']; exact h)
    rw [show C.length - (Pre.length + N * V.length) = Post.length by omega] at this
    rwa [hPostl]
  obtain ⟨KB, hKB, hKB1, hKBc⟩ := coverA_core T hC eCi (primitive_winv hC.inv_inv hVp)
    (notRoot_winv T hC hVR) hM (by rw [hPostl]; omega) (by rw [hPostl, hVil, winv_length]; omega) hoccB hZB'
  rw [hVil] at hKB1
  refine ⟨KA, max KA (M - KB), le_max_left _ _, by omega, ?_, hKAc, fun hj => ?_⟩
  · by_cases h : M - KB ≤ KA
    · rw [Nat.max_eq_left h]; omega
    rw [Nat.max_eq_right (by omega)]
    by_contra hc
    have hs1 : KA < M - 1 := by omega
    have hs2 : KB < M - 1 := by omega
    have h1 := hKA1 hs1
    have h2 := hKB1 hs2
    have hsplit : (M - 1) * V.length = (M - 2 - KB) * V.length + (KB + 1) * V.length := by
      rw [← Nat.add_mul, show M - 2 - KB + (KB + 1) = M - 1 by omega]
    have := hcnt (KA + 1) (M - 2 - KB) (by omega) (by omega) h1 (by omega)
    omega
  · refine ⟨winv (RankR.ctxR T).inv V, winv (RankR.ctxR T).inv u, p', ?_⟩
    have hKB0 : 1 ≤ KB := by omega
    exact cover_mono T (by omega) (hKBc hKB0)

end Chain

end L718

end BurnsideOdd
