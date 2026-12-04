import BurnsideOdd.Cnt3L

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CntLarge

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 4000000 in
theorem copy_lab (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    {g : ℕ} (hg1 : g + 1 < (turnedX T X).length)
    {u ρ : Wd m} (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ u)
    {A' B' c : ℕ}
    (hA1 : (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ ≤ A')
    (hBQ : B' < (CanAlt.altWord X q₀ Bk (g + 1)).length)
    (hlen : (5 * τ + 3) * ρ.length ≤ B' - A') (hAB : A' ≤ B')
    (hY : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X) A' (B' - A')))
    (hc : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c u)
    (hcA : c ≤ A') (hcB : B' = c + u.length)
    (hBC : B' < (RankR.canRw T (RankR.tieCR T) X).length) :
    ∃ (P₀ xz kz yz S₀ bz : Wd m),
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) P₀.length P₀ xz kz yz S₀
        bz ∧
      P₀.length ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels ∧
      bz ∈ (RankR.ctxR T).Root ∧ bz.length = ρ.length ∧ FracPower bz (xz ++ kz ++ yz) ∧
      (turnedX T X).getD g 0 < P₀.length ∧ P₀.length < (turnedX T X).getD (g + 1) 0 ∧
      P₀.length ≤ (Bk g).p + (A' - ((CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ)) ∧
      P₀.length + (xz ++ kz ++ yz).length =
        (Bk g).p + (B' - ((CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ)) := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hg : g < (turnedX T X).length := by omega
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  have hρp := (hC.root_primitive ρ hρ).length_pos
  have hm1 : (τ + 1) * ρ.length ≤ (5 * τ + 3) * ρ.length := Nat.mul_le_mul_right _ (by omega)
  have hm0 : 0 < (τ + 1) * ρ.length := Nat.mul_pos (by omega) hρp
  obtain ⟨P, x, k, y, S, b, h0⟩ := CorrT.occ_turned T hC HX hg
  obtain ⟨a, B1, -, -, -, hpos1, hf1⟩ := CorrT.blk_data T hC HX hX hA hg
  obtain ⟨-, hend0⟩ := hf1 P x k y S b h0
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hg1
  have hQ2 := GapMid.altLen_succ X q₀ Bk g hpos1
  obtain ⟨hℓ1, hpq1, hqX1⟩ := hpos1
  have hKl : (((Bk g).D ++ (Bk g).v ++ (Bk g).E).take (Bk g).ℓ).length = (Bk g).ℓ := by
    rw [List.length_take]; omega
  obtain ⟨hPl, hlj⟩ := TState.ofWord_occ hC HX h0
  have hoj : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD g 0) (x ++ k ++ y) :=
    ⟨P, S, hlj, hPl⟩
  obtain ⟨hPl', hlj'⟩ := TState.ofWord_occ hC HX h0'
  have hoj' : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD (g + 1) 0)
      (x' ++ k' ++ y') := ⟨P', S', hlj', hPl'⟩
  obtain ⟨-, hb'r, hfb', hkb'⟩ := occAux_data _ _ _ h0'
  have hcore := hA.2.2.1 g hg1 P' x' k' y' S' b' h0'
  simp only [List.length_append] at hcore hend0
  rw [hττ] at hkb'
  have hb'p := (hC.root_primitive b' hb'r).length_pos
  have hk'p : 0 < (τ + 1) * b'.length := Nat.mul_pos (by omega) hb'p
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ := ⟨_, rfl⟩
  rw [← hA₁] at hA1 hQ2 ⊢
  have hQK : (CanAlt.altWord X q₀ Bk g).length +
      (((Bk g).D ++ (Bk g).v ++ (Bk g).E).take (Bk g).ℓ).length = A₁ := by rw [hKl, hA₁]
  obtain ⟨i₀, hi₀⟩ : ∃ v, v = (Bk g).p + (A' - A₁) := ⟨_, rfl⟩
  have hwin : win (RankR.canRw T (RankR.tieCR T) X) A' (B' - A') = win X i₀ (B' - A') := by
    have := win_stretch B1.word hpq1 hqX1 (i := A') (l := B' - A') (by omega) (by omega)
    rw [hQK, ← hi₀] at this
    exact this
  have hYc : FracPower ρ (win X i₀ (B' - A')) := by rw [← hwin]; exact hY
  have hYl : (win X i₀ (B' - A')).length = B' - A' := win_length (by omega)
  have hsplit := split_win (X := X) (i := i₀) (l := B' - A')
  obtain ⟨P₀, xz, wz', S₀, hP₀, hS₀, hmax⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
    ⟨ρ, hρ, hYc⟩ (X.take i₀) (X.drop (i₀ + (B' - A')))
  have hXz : X = P₀ ++ (xz ++ win X i₀ (B' - A') ++ wz') ++ S₀ := by
    conv_lhs => rw [hsplit, hP₀, hS₀]
    simp only [List.append_assoc]
  have hPx : P₀.length + xz.length = i₀ := by
    have := congrArg List.length hP₀
    rw [List.length_take, List.length_append] at this
    omega
  obtain ⟨r, hr, hfr⟩ := hmax.1
  have hYr : FracPower r (win X i₀ (B' - A')) := S71.fracPower_infix hfr ⟨xz, wz', rfl⟩
  have hrl : r.length = ρ.length :=
    hC.root_length_eq hρ hr hYc hYr (by rw [hττ, hYl]; omega)
  have hlong : (RankR.ctxR T).LongOcc (5 * τ + 3) X P₀ (xz ++ win X i₀ (B' - A') ++ wz') S₀ :=
    ⟨hXz, hmax, r, hr, hfr, by rw [hrl]; simp only [List.length_append]; omega⟩
  have hoz : OccAt (RankR.ctxR T) (5 * τ + 3) X P₀.length (xz ++ win X i₀ (B' - A') ++ wz') :=
    ⟨P₀, S₀, hlong, rfl⟩
  have hWzl : (xz ++ win X i₀ (B' - A') ++ wz').length = xz.length + (B' - A') + wz'.length := by
    simp only [List.length_append, hYl]
  have hXl := congrArg List.length hXz
  simp only [List.length_append, hYl] at hXl
  have hwz : wz'.length = 0 := by
    by_contra hne
    have hsub := win_sub X (i := P₀.length) (l := (xz ++ win X i₀ (B' - A') ++ wz').length)
      (j := i₀) (m := B' - A' + 1) (by omega) (by rw [hWzl]; omega) (by rw [hWzl]; omega)
    rw [win_of_eq hXz] at hsub
    have hfr1 : FracPower r (win X i₀ (B' - A' + 1)) := S71.fracPower_infix hfr hsub
    have hws := win_stretch B1.word hpq1 hqX1 (i := A') (l := B' - A' + 1) (by omega) (by omega)
    rw [hQK, ← hi₀] at hws
    have hv : FracPower r (win (RankR.canRw T (RankR.tieCR T) X) A' (B' - A' + 1)) := by
      rw [hws]; exact hfr1
    obtain ⟨-, hcv, -⟩ := TurnProp.occ_cover hC hc hr hv (by omega) (by rw [hττ, hrl]; omega)
    omega
  have hendz : P₀.length + (xz ++ win X i₀ (B' - A') ++ wz').length = (Bk g).p + (B' - A₁) := by
    rw [hWzl]; omega
  have hzj : (turnedX T X).getD g 0 < P₀.length := by
    by_contra hle
    push Not at hle
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · rw [he] at hoz
      have := OccAt.unique hoz hoj
      have := congrArg List.length this
      simp only [List.length_append, hYl] at this
      omega
    · have := OccAt.lt_end hC hθ1 hoz hoj hlt
      rw [hWzl] at this
      simp only [List.length_append] at this
      omega
  have hzj1 : P₀.length < (turnedX T X).getD (g + 1) 0 := by
    by_contra hge
    push Not at hge
    rcases Nat.eq_or_lt_of_le hge with he | hlt
    · rw [he] at hoj'
      have eW := OccAt.unique hoz hoj'
      have := congrArg List.length eW
      simp only [List.length_append, hYl] at this
      omega
    · have := OccAt.lt_end hC hθ1 hoj' hoz hlt
      rw [hWzl] at this
      simp only [List.length_append] at this
      omega
  obtain ⟨hzlab, xz', kz, yz, bz, hWz, hoccz⟩ := TState.ofWord_occ_of_long hC HX hlong
  obtain ⟨-, hbz, hfbz, -⟩ := occAux_data _ _ _ hoccz
  have hbzl : bz.length = ρ.length := by
    have hYbz : FracPower bz (win X i₀ (B' - A')) :=
      S71.fracPower_infix hfbz (by rw [← hWz]; exact ⟨xz, wz', rfl⟩)
    exact hC.root_length_eq hρ hbz hYc hYbz (by rw [hττ, hYl]; omega)
  refine ⟨P₀, xz', kz, yz, S₀, bz, hoccz, hzlab, hbz, hbzl, hfbz, hzj, hzj1, by omega, ?_⟩
  rw [← hWz]; exact hendz

end Tower

end BurnsideOdd.CntLarge
