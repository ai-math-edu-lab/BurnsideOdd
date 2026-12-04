import BurnsideOdd.RunClsB
import BurnsideOdd.ToggleE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Deep38

open RankCtx Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

section Covers

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem chainRunL5 (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n)
    (d : ℕ) : ChainRunL T dec d 5 := by
  intro A B A'' E B'' V N L₁ R₁ X L₀ Mm R₀ p M u hLW hM hF hreach
  dsimp only [RunCls.Cw, RunCls.q0, RunCls.ReachL, RunCls.ReachR] at hF hreach
  obtain ⟨-, hV, -, hw, -⟩ := hLW
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨Pre, Post, eC, hPrel⟩ := window_split T dec hw
  obtain ⟨hp, hend, hocc⟩ := hF
  obtain ⟨K, hK, hK1, hKc⟩ := coverA_core T hC eC hV.1 hVR hM (by omega) (by omega) hocc
    (e := p + (M - 1) * V.length) (fun _ => by rw [hPrel]; exact hreach)
  have hKM : K = M - 1 := by
    by_contra hne
    have h1 := hK1 (by omega)
    have h2 : (K + 1) * V.length ≤ (M - 1) * V.length := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · omega
  · have := cover_le4S T hn1 hτ hτn hn (hKc hpos)
    omega

theorem chainRunR5 (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n)
    (d : ℕ) : ChainRunR T dec d 5 := by
  intro A B A'' E B'' V N L₁ R₁ X L₀ Mm R₀ p M u hLW hM hF hreach
  dsimp only [RunCls.Cw, RunCls.q0, RunCls.ReachL, RunCls.ReachR] at hF hreach
  obtain ⟨-, hV, -, hw, -⟩ := hLW
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hVp := hV.1
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨Pre, Post, eC, hPrel⟩ := window_split T dec hw
  obtain ⟨hp, hend, hocc⟩ := hF
  generalize hCg : cZ T (RankR.tieCR T) dec A'' E B'' = C at eC hocc hreach hend hp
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
  have hZ : ZoneSide T (winv (RankR.ctxR T).inv C) (winv (RankR.ctxR T).inv Post).length
      (p' + (M - 1) * (winv (RankR.ctxR T).inv V).length) := by
    have h1 : C.length - (Pre.length + N * V.length) = Post.length := by omega
    have := hreach
    rw [hPrel.symm, h1, ← hPostl] at this
    refine zoneSide_mono T this ?_
    rw [hVil]; omega
  obtain ⟨K, hK, hK1, hKc⟩ := coverA_core T hC eCi (primitive_winv hC.inv_inv hVp)
    (notRoot_winv T hC hVR) hM (by rw [hPostl]; omega)
    (by rw [hPostl, hVil, winv_length]; omega) hoccB (e := p' + (M - 1) * (winv (RankR.ctxR T).inv V).length)
    (fun _ => hZ)
  have hKM : K = M - 1 := by
    by_contra hne
    have h1 := hK1 (by omega)
    have h2 : (K + 1) * (winv (RankR.ctxR T).inv V).length ≤
        (M - 1) * (winv (RankR.ctxR T).inv V).length := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · omega
  · have := cover_le4S T hn1 hτ hτn hn (hKc hpos)
    omega

theorem left_cover4 (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n)
    {A'' E B'' V L₁ R₁ : Wd m} {N p M eA : ℕ} {u : Wd m} (hV : NonRoot T V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hM : 1 ≤ M)
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u)
    (hZA : p ≤ eA → ZoneSide T (cZ T (RankR.tieCR T) dec A'' E B'')
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length) eA) :
    ∃ K, K ≤ 4 ∧ K ≤ M - 1 ∧ (K < M - 1 → eA < p + (K + 1) * V.length) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T hn1 hτ hτn).1
  have hVR : V ∉ (RankR.ctxR T).Root := fun h => hV.2.2.2 ((RankR.mem_root T).1 h)
  obtain ⟨Pre, Post, eC, hPrel⟩ := window_split T dec hw
  obtain ⟨hp, hend, hocc⟩ := hF
  obtain ⟨K, hK, hK1, hKc⟩ := coverA_core T hC eC hV.1 hVR hM (by omega) (by omega) hocc
    (e := eA) (fun h => by rw [hPrel]; exact hZA h)
  refine ⟨K, ?_, hK, hK1⟩
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · omega
  · exact cover_le4S T hn1 hτ hτn hn (hKc hpos)

theorem right_cover4 (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n)
    {A'' E B'' V L₁ R₁ : Wd m} {N p M eB : ℕ} {u : Wd m} (hV : NonRoot T V)
    (hw : P719.mid (RankR.rankData T (RankR.tieCR T) dec) A'' E B'' = L₁ ++ GapMid.pw V N ++ R₁)
    (hM : 1 ≤ M)
    (hF : Fam T (cZ T (RankR.tieCR T) dec A'' E B'') (off T (RankR.tieCR T) dec A'' E B'' + L₁.length)
      (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length) V.length p M u)
    (hZB : (cZ T (RankR.tieCR T) dec A'' E B'').length - (p + (M - 1) * V.length + u.length) ≤ eB →
      ZoneSide T (winv (RankR.ctxR T).inv (cZ T (RankR.tieCR T) dec A'' E B''))
        ((cZ T (RankR.tieCR T) dec A'' E B'').length -
          (off T (RankR.tieCR T) dec A'' E B'' + L₁.length + N * V.length)) eB) :
    ∃ K, K ≤ 4 ∧ K ≤ M - 1 ∧ (K < M - 1 →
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
  have hK4 : K ≤ 4 := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · omega
    · exact cover_le4S T hn1 hτ hτn hn (hKc hpos)
  refine ⟨K, hK4, hK, fun hlt => ?_⟩
  have h1 := hK1 hlt
  rw [hVil] at h1
  have hsplit : (M - 1) * V.length = (M - 2 - K) * V.length + (K + 1) * V.length := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

end Covers

section Runs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem oneEndRunL_of_zones5 (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n)
    {d b' : ℕ} (HZ : L718.ZoneCountL T dec d b') : OneEndRunL T dec d (b' + 5) := by
  intro A B A'' E B'' V N L₁ R₁ X L₀ Mm R₀ p M u hLW hM hF hk
  obtain ⟨-, -, hnB⟩ := hk
  dsimp only [RunCls.Cw, RunCls.q0, RunCls.ReachL, RunCls.ReachR] at hnB hF
  obtain ⟨hI, hV, h78, hw, hX, hanc, hWX, hcZ, hl⟩ := hLW
  obtain ⟨eA, eB, hZA, hZB, hcnt⟩ :=
    HZ A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hX hanc hWX h78 hcZ hl p M u hM hF
  obtain ⟨K, hK3, hKM, hK1⟩ := left_cover4 T dec hn1 hτ hτn hn hV hw hM hF hZA
  rcases Nat.lt_or_ge K (M - 1) with hlt | hge
  · have h1 := hK1 hlt
    have h2 : eB < (cZ T (RankR.tieCR T) dec A'' E B'').length -
        (p + (M - 1) * V.length + u.length) := by
      by_contra h
      exact hnB (zoneSide_mono T (hZB (by omega)) (by omega))
    have := hcnt (K + 1) (M - 1) (by omega) (by omega) h1 h2
    omega
  · omega

theorem oneEndRunR_of_zones5 (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n)
    {d b' : ℕ} (HZ : L718.ZoneCountL T dec d b') : OneEndRunR T dec d (b' + 5) := by
  intro A B A'' E B'' V N L₁ R₁ X L₀ Mm R₀ p M u hLW hM hF hk
  obtain ⟨-, -, hnA⟩ := hk
  dsimp only [RunCls.Cw, RunCls.q0, RunCls.ReachL, RunCls.ReachR] at hnA hF
  obtain ⟨hI, hV, h78, hw, hX, hanc, hWX, hcZ, hl⟩ := hLW
  obtain ⟨eA, eB, hZA, hZB, hcnt⟩ :=
    HZ A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hX hanc hWX h78 hcZ hl p M u hM hF
  obtain ⟨K, hK3, hKM, hK1⟩ := right_cover4 T dec hn1 hτ hτn hn hV hw hM hF hZB
  rcases Nat.lt_or_ge K (M - 1) with hlt | hge
  · have h2 := hK1 hlt
    have h1 : eA < p + 0 * V.length := by
      by_contra h
      exact hnA (zoneSide_mono T (hZA (by omega)) (by omega))
    have := hcnt 0 (M - 2 - K) (by omega) (by omega) h1 h2
    omega
  · omega

theorem straddleRun_of_zonesMid (hn1 : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n) (hn : 36 * τ + 18 ≤ n)
    {d b' : ℕ} (HZ : L718.ZoneCountL T dec d b') : StraddleRun T dec d (b' + 10) := by
  intro A B A'' E B'' V N L₁ R₁ X L₀ Mm R₀ p M u hLW hM hF _hk
  dsimp only [RunCls.Cw, RunCls.q0] at hF
  obtain ⟨hI, hV, h78, hw, hX, hanc, hWX, hcZ, hl⟩ := hLW
  obtain ⟨eA, eB, hZA, hZB, hcnt⟩ :=
    HZ A B A'' E B'' hI V hV N L₁ R₁ hw X L₀ Mm R₀ hX hanc hWX h78 hcZ hl p M u hM hF
  obtain ⟨K, hK3, hKM, hK1⟩ := left_cover4 T dec hn1 hτ hτn hn hV hw hM hF hZA
  obtain ⟨K', hK3', hKM', hK1'⟩ := right_cover4 T dec hn1 hτ hτn hn hV hw hM hF hZB
  rcases Nat.lt_or_ge K (M - 1) with hlt | hge
  · rcases Nat.lt_or_ge K' (M - 1) with hlt' | hge'
    · by_cases hst : K + 1 ≤ M - 2 - K'
      · have := hcnt (K + 1) (M - 2 - K') hst (by omega) (hK1 hlt) (hK1' hlt')
        omega
      · omega
    · omega
  · omega

end Runs

end Deep38

end BurnsideOdd
