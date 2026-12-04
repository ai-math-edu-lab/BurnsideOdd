import BurnsideOdd.DeepZD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp

section CutGap

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in
theorem cut_gap_empty (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length)
    (hcut : (Bk j).ℓ < ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length)
    {c : ℕ} {w : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (h1 : E ((turnedX T X).getD j 0) < c)
    (h2 : j + 1 < (turnedX T X).length → c < E ((turnedX T X).getD (j + 1) 0)) : False := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  obtain ⟨ρ, hρ, hfρ, hθρ⟩ := ho.root
  have hρl := (hC.root_primitive ρ hρ).length_pos
  have hend := ho.end_le
  have eR1 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
  rw [eR1] at hθρ
  have hτR : 0 < τ * ρ.length := Nat.mul_pos (by omega) hρl
  have noSide : ∀ s (D : Wd m), (RankR.ctxR T).Side D → c ≤ s → s + τ * ρ.length ≤ c + w.length →
      win (RankR.canRw T (RankR.tieCR T) X) s (τ * ρ.length) <:+: D → False := by
    intro s D hD hs1 hs2 hin
    obtain ⟨Po, So, hlo, hPo⟩ := ho
    have hCw : (RankR.canRw T (RankR.tieCR T) X) = Po ++ w ++ So := hlo.1
    have hinw : win (RankR.canRw T (RankR.tieCR T) X) s (τ * ρ.length) <:+: w := win_in hCw (by omega) (by omega)
    have hfr := S71.fracPower_infix hfρ hinw
    have hlt := CanAlt.frac_in_side hC hD hρ hfr hin
    rw [win_length (by omega), hSτ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨P, x, k', y, S, b, h0⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨a, B1, -, -, hcutq, -, hf1⟩ := CorrT.blk_data T hC HX hX hA hj
  obtain ⟨hba, -⟩ := hf1 P x k' y S b h0
  obtain ⟨w1, c1, ho1, hle1, hcov1, hc1, hfc1, hcl1⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h0
  have hl := B1.len
  have hDl := B1.Dl
  have hvl := B1.vl
  rw [hττ] at hDl hvl
  have hcla : c1.length = a.length := by rw [hcl1, hba]
  simp only [CertP.remPos] at hle1 hcov1
  obtain ⟨Q₁, hQ₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk j).length := ⟨_, rfl⟩
  obtain ⟨l, hlv⟩ : ∃ v, v = min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length := ⟨_, rfl⟩
  have hρv : FracPower (winv (RankR.ctxR T).inv a)
      (win (RankR.canRw T (RankR.tieCR T) X) (Q₁ + (Bk j).D.length) l) := by
    rw [hQ₁, hlv]; exact B1.vk
  have hWsplit := split_win (X := (RankR.canRw T (RankR.tieCR T) X)) (i := Q₁ + (Bk j).D.length) (l := l)
  have hPl : ((RankR.canRw T (RankR.tieCR T) X).take (Q₁ + (Bk j).D.length)).length = Q₁ + (Bk j).D.length := by
    rw [List.length_take]; omega
  have hρl' : (win (RankR.canRw T (RankR.tieCR T) X) (Q₁ + (Bk j).D.length) l).length = l := win_length (by omega)
  have hal := (hC.root_primitive a B1.root).length_pos
  have cov := P719C.cover_rho hC hWsplit (hC.root_inv a B1.root) hρv ho1 hc1 hfc1
    (i := Q₁ + (Bk j).D.length) (by rw [hQ₁]; exact hle1) (by rw [hPl])
    (by rw [hττ, hcla, hQ₁]; rw [hba] at hcov1; exact hcov1)
    (by rw [hPl, hρl', hττ, hcla]; omega)
  rw [hPl, hρl'] at cov
  obtain ⟨-, hcov⟩ := cov
  have ov1 := ho1.overlap hC ho h1 hc1 hfc1 hρ hfρ
  rw [hττ] at ov1
  have m1 : (τ + 1) * min c1.length ρ.length ≤ (τ + 1) * ρ.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have eR2 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  rw [eR2] at m1
  have hq := hcutq hcut
  obtain ⟨Q', hQ'⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk (j + 1)).length := ⟨_, rfl⟩
  have hQ'e : Q' = Q₁ + (Bk j).ℓ := by
    rw [hQ', CanAlt.altWord_succ, List.length_append, ← hQ₁]
    unfold CanAlt.Blk.word CanAlt.wseg
    rw [List.length_append, List.length_take, List.length_take, hq, Nat.sub_self,
      Nat.min_eq_left (le_of_lt hcut)]
    simp
  have hℓB := B1.hℓ
  simp only [List.length_append] at hℓB hcut
  set s1 := max c (E ((turnedX T X).getD j 0) + w1.length) with hs1
  have claimA : Q' < s1 + τ * ρ.length := by
    by_contra hA'
    push Not at hA'
    by_cases hDv : (Bk j).ℓ ≤ (Bk j).D.length + (Bk j).v.length
    · have : l = (Bk j).ℓ - (Bk j).D.length := by rw [hlv]; omega
      omega
    · push Not at hDv
      have : l = (Bk j).v.length := by rw [hlv]; omega
      have hw := blk_win (i := s1) (L := τ * ρ.length) B1.word B1.hℓ (by omega)
      have hin : win (RankR.canRw T (RankR.tieCR T) X) s1 (τ * ρ.length) <:+: (Bk j).E := by
        rw [hw]
        refine win_in (P := CanAlt.altWord X q₀ Bk j ++ (Bk j).D ++ (Bk j).v) (Q := [])
          (by simp only [List.append_nil]) ?_ ?_
        · simp only [List.length_append]; omega
        · simp only [List.length_append]; omega
      exact noSide s1 _ B1.sE (by omega) (by omega) hin
  rcases Nat.lt_or_ge (j + 1) (turnedX T X).length with hj1 | hj1
  ·
    obtain ⟨P2, x2, k2, y2, S2, b2, h02⟩ := CorrT.occ_turned T hC HX hj1
    obtain ⟨a2, B2, -, -, -, -, hf2⟩ := CorrT.blk_data T hC HX hX hA hj1
    obtain ⟨w2, c2, ho2, hle2, -, hc2, hfc2, -⟩ :=
      CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj1 h02
    simp only [CertP.remPos] at hle2
    rw [← hQ'] at hle2
    have hD2 := B2.Dl
    have hl2 := B2.len
    rw [hττ] at hD2
    have ov2 := ho.overlap hC ho2 (h2 hj1) hρ hfρ hc2 hfc2
    rw [hττ] at ov2
    have m2 : (τ + 1) * min ρ.length c2.length ≤ (τ + 1) * ρ.length :=
      Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    rw [eR2] at m2
    set s2 := max c Q' with hs2
    have claimB : Q' + (Bk (j + 1)).D.length < s2 + τ * ρ.length := by
      by_contra hB'
      push Not at hB'
      have hw := blk_win (i := s2) (L := τ * ρ.length) B2.word B2.hℓ (by rw [← hQ']; omega)
      have hin : win (RankR.canRw T (RankR.tieCR T) X) s2 (τ * ρ.length) <:+: (Bk (j + 1)).D := by
        rw [hw]
        refine win_in (P := CanAlt.altWord X q₀ Bk (j + 1))
          (Q := (Bk (j + 1)).v ++ (Bk (j + 1)).E) (by simp only [List.append_assoc]) ?_ ?_
        · rw [← hQ']; omega
        · rw [← hQ']; omega
      exact noSide s2 _ B2.sD (by omega) (by omega) hin
    omega
  ·
    have hlast : (RankR.canRw T (RankR.tieCR T) X).length = Q' := by
      rw [hA.1, hQ', show (turnedX T X).length = j + 1 by omega]
    omega

set_option maxHeartbeats 1600000 in
theorem uncut_gap_part (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length)
    (hunc : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length)
    {c : ℕ} {w : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (h1 : E ((turnedX T X).getD j 0) < c)
    (h2 : j + 1 < (turnedX T X).length → c < E ((turnedX T X).getD (j + 1) 0))
    {ρ : Wd m} (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ w)
    (hbig : (9 * τ + 5) * ρ.length ≤ w.length) :
    (CanAlt.altWord X q₀ Bk (j + 1)).length =
        (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ + ((Bk j).q - (Bk j).p) ∧
      (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ < c + (2 * τ + 1) * ρ.length ∧
      c + w.length < (CanAlt.altWord X q₀ Bk (j + 1)).length + (2 * τ + 1) * ρ.length := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hρl := (hC.root_primitive ρ hρ).length_pos
  have hend := ho.end_le
  have eR1 : (9 * τ + 5) * ρ.length = 9 * (τ * ρ.length) + 5 * ρ.length := by ring
  rw [eR1] at hbig
  have hτR : 0 < τ * ρ.length := Nat.mul_pos (by omega) hρl
  have noSide : ∀ s (D : Wd m), (RankR.ctxR T).Side D → c ≤ s → s + τ * ρ.length ≤ c + w.length →
      win (RankR.canRw T (RankR.tieCR T) X) s (τ * ρ.length) <:+: D → False := by
    intro s D hD hs1 hs2 hin
    obtain ⟨Po, So, hlo, hPo⟩ := ho
    have hCw : (RankR.canRw T (RankR.tieCR T) X) = Po ++ w ++ So := hlo.1
    have hinw : win (RankR.canRw T (RankR.tieCR T) X) s (τ * ρ.length) <:+: w := win_in hCw (by omega) (by omega)
    have hfr := S71.fracPower_infix hfρ hinw
    have hlt := CanAlt.frac_in_side hC hD hρ hfr hin
    rw [win_length (by omega), hSτ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨P, x, k', y, S, b, h0⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨a, B1, -, -, -, ⟨-, hpq, hqX⟩, hf1⟩ := CorrT.blk_data T hC HX hX hA hj
  obtain ⟨hba, -⟩ := hf1 P x k' y S b h0
  obtain ⟨w1, c1, ho1, hle1, hcov1, hc1, hfc1, hcl1⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h0
  have hl := B1.len
  have hDl := B1.Dl
  have hvl := B1.vl
  rw [hττ] at hDl hvl
  have hcla : c1.length = a.length := by rw [hcl1, hba]
  simp only [CertP.remPos] at hle1 hcov1
  obtain ⟨Q₁, hQ₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk j).length := ⟨_, rfl⟩
  obtain ⟨l, hlv⟩ : ∃ v, v = min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length := ⟨_, rfl⟩
  have hρv : FracPower (winv (RankR.ctxR T).inv a)
      (win (RankR.canRw T (RankR.tieCR T) X) (Q₁ + (Bk j).D.length) l) := by
    rw [hQ₁, hlv]; exact B1.vk
  have hWsplit := split_win (X := (RankR.canRw T (RankR.tieCR T) X)) (i := Q₁ + (Bk j).D.length) (l := l)
  have hPl : ((RankR.canRw T (RankR.tieCR T) X).take (Q₁ + (Bk j).D.length)).length = Q₁ + (Bk j).D.length := by
    rw [List.length_take]; omega
  have hρl' : (win (RankR.canRw T (RankR.tieCR T) X) (Q₁ + (Bk j).D.length) l).length = l := win_length (by omega)
  have hal := (hC.root_primitive a B1.root).length_pos
  have cov := P719C.cover_rho hC hWsplit (hC.root_inv a B1.root) hρv ho1 hc1 hfc1
    (i := Q₁ + (Bk j).D.length) (by rw [hQ₁]; exact hle1) (by rw [hPl])
    (by rw [hττ, hcla, hQ₁]; rw [hba] at hcov1; exact hcov1)
    (by rw [hPl, hρl', hττ, hcla]; omega)
  rw [hPl, hρl'] at cov
  obtain ⟨-, hcov⟩ := cov
  have ov1 := ho1.overlap hC ho h1 hc1 hfc1 hρ hfρ
  rw [hττ] at ov1
  have m1 : (τ + 1) * min c1.length ρ.length ≤ (τ + 1) * ρ.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have eR2 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  have eR3 : (2 * τ + 1) * ρ.length = 2 * (τ * ρ.length) + ρ.length := by ring
  rw [eR2] at m1
  rw [eR3]
  obtain ⟨Q', hQ'⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk (j + 1)).length := ⟨_, rfl⟩
  have hQ'e : Q' = Q₁ + (Bk j).ℓ + ((Bk j).q - (Bk j).p) := by
    rw [hQ', CanAlt.altWord_succ, List.length_append, ← hQ₁]
    unfold CanAlt.Blk.word CanAlt.wseg
    rw [List.length_append, List.length_take, List.length_take, ← hunc, Nat.min_self,
      List.length_drop]
    omega
  rw [← hQ', ← hQ₁]
  have hℓB := B1.hℓ
  simp only [List.length_append] at hℓB hunc
  have hlv' : l = (Bk j).v.length := by rw [hlv]; omega
  set s1 := max c (E ((turnedX T X).getD j 0) + w1.length) with hs1
  have claimA : Q₁ + (Bk j).ℓ < c + (2 * (τ * ρ.length) + ρ.length) := by
    by_contra hA'
    push Not at hA'
    have hw := blk_win (i := s1) (L := τ * ρ.length) B1.word B1.hℓ (by omega)
    have hin : win (RankR.canRw T (RankR.tieCR T) X) s1 (τ * ρ.length) <:+: (Bk j).E := by
      rw [hw]
      refine win_in (P := CanAlt.altWord X q₀ Bk j ++ (Bk j).D ++ (Bk j).v) (Q := [])
        (by simp only [List.append_nil]) ?_ ?_
      · simp only [List.length_append]; omega
      · simp only [List.length_append]; omega
    exact noSide s1 _ B1.sE (by omega) (by omega) hin
  refine ⟨hQ'e, claimA, ?_⟩
  rcases Nat.lt_or_ge (j + 1) (turnedX T X).length with hj1 | hj1
  ·
    obtain ⟨P2, x2, k2, y2, S2, b2, h02⟩ := CorrT.occ_turned T hC HX hj1
    obtain ⟨a2, B2, -, -, -, -, hf2⟩ := CorrT.blk_data T hC HX hX hA hj1
    obtain ⟨w2, c2, ho2, hle2, -, hc2, hfc2, -⟩ :=
      CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj1 h02
    simp only [CertP.remPos] at hle2
    rw [← hQ'] at hle2
    have hD2 := B2.Dl
    have hl2 := B2.len
    rw [hττ] at hD2
    have ov2 := ho.overlap hC ho2 (h2 hj1) hρ hfρ hc2 hfc2
    rw [hττ] at ov2
    have m2 : (τ + 1) * min ρ.length c2.length ≤ (τ + 1) * ρ.length :=
      Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    rw [eR2] at m2
    by_contra hB'
    push Not at hB'
    set s2 := max c Q' with hs2
    have claimB : Q' + (Bk (j + 1)).D.length < s2 + τ * ρ.length := by
      by_contra hB''
      push Not at hB''
      have hw := blk_win (i := s2) (L := τ * ρ.length) B2.word B2.hℓ (by rw [← hQ']; omega)
      have hin : win (RankR.canRw T (RankR.tieCR T) X) s2 (τ * ρ.length) <:+: (Bk (j + 1)).D := by
        rw [hw]
        refine win_in (P := CanAlt.altWord X q₀ Bk (j + 1))
          (Q := (Bk (j + 1)).v ++ (Bk (j + 1)).E) (by simp only [List.append_assoc]) ?_ ?_
        · rw [← hQ']; omega
        · rw [← hQ']; omega
      exact noSide s2 _ B2.sD (by omega) (by omega) hin
    omega
  ·
    have hlast : (RankR.canRw T (RankR.tieCR T) X).length = Q' := by
      rw [hA.1, hQ', show (turnedX T X).length = j + 1 by omega]
    have hρ0 : 0 < ρ.length := hρl
    omega

end CutGap

end GapMid

end BurnsideOdd
