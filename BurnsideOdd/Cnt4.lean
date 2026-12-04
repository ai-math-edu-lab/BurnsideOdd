import BurnsideOdd.CovWider

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt4

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Sh719 RunCls

section Covers

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem left_cover_le (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) {b : ℕ}
    (hcov : ∀ {W Y u : Wd m} {p K : ℕ}, Cover T W Y u p K → 0 < K → K ≤ b)
    {A'' E B'' V L₁ R₁ : Wd m} {N p M eA : ℕ} {u : Wd m} (hV : NonRoot T V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hM : 1 ≤ M)
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u)
    (hZA : p ≤ eA → ZoneSide T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length) eA) :
    ∃ K, K ≤ b ∧ K ≤ M - 1 ∧ (K < M - 1 → eA < p + (K + 1) * V.length) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨Pre, Post, eC, hPrel⟩ := window_split T dec hw
  obtain ⟨hp, hend, hocc⟩ := hF
  obtain ⟨K, hK, hK1, hKc⟩ := coverA_core T hC eC hV.1 hVR hM (by omega) (by omega) hocc
    (e := eA) (fun h => by rw [hPrel]; exact hZA h)
  refine ⟨K, ?_, hK, hK1⟩
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · omega
  · exact hcov (hKc hpos) hpos

theorem right_cover_le (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) {b : ℕ}
    (hcov : ∀ {W Y u : Wd m} {p K : ℕ}, Cover T W Y u p K → 0 < K → K ≤ b)
    {A'' E B'' V L₁ R₁ : Wd m} {N p M eB : ℕ} {u : Wd m} (hV : NonRoot T V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hM : 1 ≤ M)
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u)
    (hZB : (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
      ZoneSide T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B''))
        ((cZ T (RankR.tieCR T) dec A'' E B'').length -
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) eB) :
    ∃ K, K ≤ b ∧ K ≤ M - 1 ∧ (K < M - 1 →
      eB < (cZ T (RankR.tieCR T) dec A'' E B'').length -
        (p + (M - 2 - K) * V.length + u.length)) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hVp := hV.1
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨Pre, Post, eC, hPrel⟩ := window_split T dec hw
  obtain ⟨hp, hend, hocc⟩ := hF
  generalize hCg : cZ T (RankR.tieCR T) dec A'' E B'' = C at eC hocc hZB hend hp ⊢
  have hpwl : (GapMid.pw V N).length = N * V.length := length_pw _ _
  have hCl : C.length = Pre.length + N * V.length + Post.length := by
    rw [eC]; simp only [List.length_append, hpwl]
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
  have hZ : p' ≤ eB → ZoneSide T (winv (RankR.ctxR T).inv C)
      (winv (RankR.ctxR T).inv Post).length eB := by
    intro h
    have h1 : C.length - (Pre.length + N * V.length) = Post.length := by omega
    have := hZB (by omega)
    rw [hPrel.symm, h1, ← hPostl] at this
    exact this
  obtain ⟨K, hK, hK1, hKc⟩ := coverA_core T hC eCi (primitive_winv hC.inv_inv hVp)
    (notRoot_winv T hC hVR) hM (by rw [hPostl]; omega)
    (by rw [hPostl, hVil, winv_length]; omega) hoccB (e := eB) hZ
  have hK3 : K ≤ b := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · omega
    · exact hcov (hKc hpos) hpos
  refine ⟨K, hK3, hK, fun hlt => ?_⟩
  have h1 := hK1 hlt
  rw [hVil] at h1
  have hsplit : (M - 1) * V.length = (M - 2 - K) * V.length + (K + 1) * V.length := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

theorem left_cover3_large (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {A'' E B'' V L₁ R₁ : Wd m} {N p M eA : ℕ} {u : Wd m} (hV : NonRoot T V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hM : 1 ≤ M)
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u)
    (hZA : p ≤ eA → ZoneSide T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length) eA) :
    ∃ K, K ≤ 3 ∧ K ≤ M - 1 ∧ (K < M - 1 → eA < p + (K + 1) * V.length) :=
  left_cover_le T dec hn1 hτ hτn (fun h _ => CovWider.cover_le3_large T hn1 hτ hτn hn h) hV hw hM hF hZA

theorem right_cover3_large (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 16 ≤ n)
    {A'' E B'' V L₁ R₁ : Wd m} {N p M eB : ℕ} {u : Wd m} (hV : NonRoot T V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hM : 1 ≤ M)
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u)
    (hZB : (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
      ZoneSide T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B''))
        ((cZ T (RankR.tieCR T) dec A'' E B'').length -
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) eB) :
    ∃ K, K ≤ 3 ∧ K ≤ M - 1 ∧ (K < M - 1 →
      eB < (cZ T (RankR.tieCR T) dec A'' E B'').length -
        (p + (M - 2 - K) * V.length + u.length)) :=
  right_cover_le T dec hn1 hτ hτn (fun h _ => CovWider.cover_le3_large T hn1 hτ hτn hn h) hV hw hM hF hZB

end Covers

end BurnsideOdd.Cnt4
