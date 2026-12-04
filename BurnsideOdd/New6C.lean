import BurnsideOdd.New6B

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.New6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1000000 in
theorem img_uncut_long (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length)
    (hunc : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length) {w : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) w) :
    ∃ a : Wd m, a ∈ (RankR.ctxR T).Root ∧ FracPower a w ∧
      (∀ ρ ∈ (RankR.ctxR T).Root, FracPower ρ w → ρ.length = a.length) ∧
      (7 * τ + 5) * a.length < w.length ∧
      CertP.remPos X q₀ Bk j + (Bk j).v.length ≤ E ((turnedX T X).getD j 0) + w.length := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  obtain ⟨P, x, k', y, S, b, h0⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨a, B1, -, -, -, -, hf1⟩ := CorrT.blk_data T hC HX hX hA hj
  obtain ⟨hba, -⟩ := hf1 P x k' y S b h0
  obtain ⟨w1, c1, ho1, hle1, hcov1, hc1, hfc1, hcl1⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h0
  have ew : w1 = w := OccAt.unique ho1 ho
  subst ew
  obtain ⟨a2, hBA⟩ := hA.2.1 j hj
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) + ((11 * τ + 6 : ℕ) : ℚ) ≤ (n : ℚ) := by
    linarith
  have hvb := TurnProp.blk_vbig7 T hC HX hX hκ hBA
  obtain ⟨P0, x0, k0, y0, S0, b0, -, -, -, -, -, -, -, -, -, h0', -, hab, -⟩ := hBA
  have e2 : a2.length = a.length := by rw [hab]; exact (hf1 _ _ _ _ _ _ h0').1
  rw [e2] at hvb
  have hl := B1.len
  have hDl := B1.Dl
  have hvl := B1.vl
  rw [hττ] at hDl hvl
  have hcla : c1.length = a.length := by rw [hcl1, hba]
  simp only [CertP.remPos] at hle1 hcov1 ⊢
  obtain ⟨Q₁, hQ₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk j).length := ⟨_, rfl⟩
  obtain ⟨l, hlv⟩ : ∃ v, v = min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length := ⟨_, rfl⟩
  have hρ : FracPower (winv (RankR.ctxR T).inv a)
      (win (RankR.canRw T (RankR.tieCR T) X) (Q₁ + (Bk j).D.length) l) := by
    rw [hQ₁, hlv]; exact B1.vk
  have hWsplit := split_win (X := RankR.canRw T (RankR.tieCR T) X) (i := Q₁ + (Bk j).D.length)
    (l := l)
  have hPl : ((RankR.canRw T (RankR.tieCR T) X).take (Q₁ + (Bk j).D.length)).length =
      Q₁ + (Bk j).D.length := by rw [List.length_take]; omega
  have hρl : (win (RankR.canRw T (RankR.tieCR T) X) (Q₁ + (Bk j).D.length) l).length = l :=
    win_length (by omega)
  have hal := (hC.root_primitive a B1.root).length_pos
  have hτl : (τ + 1) * a.length ≤ l := by rw [hlv]; omega
  have cov := P719C.cover_rho hC hWsplit (hC.root_inv a B1.root) hρ ho1 hc1 hfc1
    (i := Q₁ + (Bk j).D.length) (by rw [hQ₁]; exact hle1) (by rw [hPl])
    (by rw [hττ, hcla, hQ₁]; rw [hba] at hcov1; exact hcov1)
    (by rw [hPl, hρl, hττ, hcla]; omega)
  rw [hPl, hρl] at cov
  obtain ⟨-, hcov⟩ := cov
  have hle1' : E ((turnedX T X).getD j 0) ≤ Q₁ + (Bk j).D.length := by rw [hQ₁]; exact hle1
  have hlw : l ≤ w1.length := by omega
  have hu1 : ((RankR.ctxR T).τ + 1) * c1.length ≤ w1.length := by rw [hττ, hcla]; omega
  have hlv' : l = (Bk j).v.length := by
    simp only [List.length_append] at hunc
    rw [hlv]; omega
  refine ⟨c1, hc1, hfc1, fun ρ hρr hfρ => hC.root_length_eq hc1 hρr hfc1 hfρ hu1, ?_, ?_⟩
  · rw [hcla]; omega
  · omega

set_option maxHeartbeats 2000000 in
theorem last_img_long (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {Pre V u : Wd m} {Nw p s t : ℕ}
    (hend : p + t * V.length + u.length < Pre.length + Nw * V.length)
    (hocc : ∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u)
    (hall : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        Pre.length < c → c + w.length < Pre.length + Nw * V.length →
        c % V.length = p % V.length ∧ w = u)
    {N₂ : ℕ} (hN₂ : NewAt T X E p V.length s t N₂) {j : ℕ} (hj : j < (turnedX T X).length)
    (hj1 : Pre.length < E ((turnedX T X).getD j 0)) (hj2 : E ((turnedX T X).getD j 0) < N₂) :
    ∀ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u → (7 * τ + 5) * ρ.length < u.length := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hθ : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hlive : ∀ i, i < (turnedX T X).length → CertM.LiveT T X ((turnedX T X).getD i 0) :=
    fun i hi =>
      CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hi) _
  have Tmono : ∀ i i', i ≤ i' → i' < (turnedX T X).length →
      E ((turnedX T X).getD i 0) ≤ E ((turnedX T X).getD i' 0) := by
    intro i i' h hi'
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · exact (HT.1.mono _ _ (hlive i (by omega)) (hlive i' hi')
        (CertP.getD_lt_getD hσs h hi')).le
  obtain ⟨⟨i₂, hi2, hi2', e2⟩, n2⟩ := hN₂
  have oN2 := hocc i₂ hi2 hi2'
  rw [e2] at oN2
  have hm2 : i₂ * V.length ≤ t * V.length := Nat.mul_le_mul_right _ hi2'
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.findGreatest (fun g => E ((turnedX T X).getD g 0) < N₂)
      ((turnedX T X).length - 1) := ⟨_, rfl⟩
  have hjg : j ≤ g := by rw [hgdef]; exact Nat.le_findGreatest (by omega) hj2
  have hgle : g ≤ (turnedX T X).length - 1 := by rw [hgdef]; exact Nat.findGreatest_le _
  have hgl : g < (turnedX T X).length := by omega
  have hPg : E ((turnedX T X).getD g 0) < N₂ := by
    rw [hgdef]
    exact Nat.findGreatest_spec (P := fun g => E ((turnedX T X).getD g 0) < N₂) (by omega) hj2
  have hgmax : g + 1 < (turnedX T X).length → N₂ < E ((turnedX T X).getD (g + 1) 0) := by
    intro hg1
    have := Nat.findGreatest_is_greatest (P := fun g => E ((turnedX T X).getD g 0) < N₂)
      (show Nat.findGreatest (fun g => E ((turnedX T X).getD g 0) < N₂)
        ((turnedX T X).length - 1) < g + 1 by rw [← hgdef]; omega) (by omega)
    push Not at this
    exact lt_of_le_of_ne this (fun he => n2 ⟨_, hlive _ hg1, he.symm⟩)
  have hjgE := Tmono j g hjg hgl
  rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hgl with hcut | hunc
  · exact (FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hgl hcut oN2 hPg
      hgmax).elim
  obtain ⟨w, ho⟩ := OccAt.of_label hC HCw (HT.1.mem _ (hlive g hgl)).2
  have hend' := OccAt.lt_end hC hθ ho oN2 hPg
  obtain ⟨-, ew⟩ := hall _ w ho (by omega) (by omega)
  rw [ew] at ho
  obtain ⟨a, -, -, hlen, hlong, -⟩ := img_uncut_long T hτ hn hX hA hS HT hgl hunc ho
  intro ρ hρ hfρ
  rw [hlen ρ hρ hfρ]
  exact hlong

theorem not_earlyA (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {Pre V u : Wd m} {Nw p s t : ℕ} (hp : Pre.length < p)
    (hend : p + t * V.length + u.length < Pre.length + Nw * V.length)
    (hocc : ∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u)
    (hall : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        Pre.length < c → c + w.length < Pre.length + Nw * V.length →
        c % V.length = p % V.length ∧ w = u) :
    ¬ EarlyA T X E q₀ p V.length s t u := by
  rintro ⟨N, N₂, j, ρ, ⟨⟨i₁, -, -, e1⟩, -⟩, hN2, hj, hjl, hjr, -, -, -, -, hρ, hfρ, -, -,
    hlt, -⟩
  have hNp : p ≤ N := by rw [← e1]; exact Nat.le_add_right _ _
  have hl := last_img_long T hτ hn hX hA hS HT hend hocc hall hN2 hj (by omega) hjr ρ hρ hfρ
  have e7 : (7 * τ + 5) * ρ.length = 7 * (τ * ρ.length) + 5 * ρ.length := by ring
  have e6 : (6 * τ + 4) * ρ.length = 6 * (τ * ρ.length) + 4 * ρ.length := by ring
  omega

end Tower

end BurnsideOdd.New6
