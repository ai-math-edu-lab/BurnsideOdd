import BurnsideOdd.NewLab

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CorrT

open TC CertM CertP GapMid S71 S71b S71c TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem not_newLab_of {X : Wd m} {E : ℕ ≃ ℕ} {x y : ℕ} (hx : LiveT T X x) (h : E x = y) :
    ¬ CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E
      (LiveT T X) y := fun hN => hN.2 ⟨x, hx, h⟩

theorem q0_le (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hA : AltDecFull T X q₀ Bk) (ht : 0 < (turnedX T X).length) : q₀ ≤ X.length := by
  obtain ⟨P1, x1, k1, y1, S1, b1, h01⟩ := occ_turned T hC HX ht
  obtain ⟨hq, -⟩ := (hA.2.2.2.2 ht).2 P1 x1 k1 y1 S1 b1 h01
  have hX1 := TState.occ_word h01
  rw [TState.ofWord_word] at hX1
  have lX1 := congrArg List.length hX1
  simp only [List.length_append] at lX1 hq
  omega

theorem newLab_block (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    (hS : AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length) :
    ¬ ∃ y₁ y₂ y₃ : ℕ, y₁ < y₂ ∧ y₂ < y₃ ∧ (CanAlt.altWord X q₀ Bk j).length ≤ y₁ ∧
      y₃ < (CanAlt.altWord X q₀ Bk (j + 1)).length ∧
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X) y₁ ∧
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X) y₂ ∧
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X) y₃ := by
  rintro ⟨y₁, y₂, y₃, h12, h23, hlo, hhi, n₁, n₂, n₃⟩
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hS1 : 1 ≤ (RankR.ctxR T).S := by rw [hSτ]; omega
  have hθ : (RankR.ctxR T).S + 2 * ((RankR.ctxR T).τ + 1) ≤ 5 * τ + 3 := by
    rw [hSτ, hττ]; omega
  have hlj : LiveT T X ((turnedX T X).getD j 0) :=
    live_turned_tower T hτ hn (RankR.tieCR T) hX (getD_mem hj) _
  obtain ⟨P, x, k', y, S, b, h0⟩ := occ_turned T hC HX hj
  obtain ⟨a, B, hvb, hDl, -, hpos, hfacts⟩ := blk_data T hC HX hX hA hj
  obtain ⟨hba, -⟩ := hfacts P x k' y S b h0
  have hlen := altLen_succ X q₀ Bk j hpos
  have hBℓ := B.hℓ
  simp only [List.length_append] at hBℓ
  have e2 : (3 * τ + 2) * a.length = 2 * (τ * a.length) + (τ + 1) * a.length + a.length := by
    ring
  have after_r : ∀ y, (CanAlt.altWord X q₀ Bk j).length ≤ y →
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E
        (LiveT T X) y → remPos X q₀ Bk j < y := by
    intro y hy hN
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := OccAt.of_label hC HCw hN.1
    apply not_newLab_of T hlj _ hN
    by_cases hE : E ((turnedX T X).getD j 0) ≤ y
    · exact (eq_img_turn T hτ hn hX hA hS HT hj h0 hw hcon (Or.inl hE)).symm
    · push Not at hE
      obtain ⟨_, _, -, h1, -, -, -, -⟩ := img_turn T hτ hn hX hA hS HT hj h0
      simp only [remPos] at h1 hcon
      have hcov := cover_from_D hC hS1 B hθ hw hy (by omega)
      refine (eq_img_turn T hτ hn hX hA hS HT hj h0 hw (by simp only [remPos]; omega)
        (Or.inr ?_)).symm
      simp only [remPos]
      rw [hba]
      omega
  have reach : ∀ y, (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ < y →
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E
        (LiveT T X) y → ∀ w, OccAt (RankR.ctxR T) (5 * τ + 3)
          (RankR.canRw T (RankR.tieCR T) X) y w →
        (CanAlt.altWord X q₀ Bk (j + 1)).length ≤ y + w.length := by
    intro y hy hN w hw
    by_contra hcon
    push Not at hcon
    obtain ⟨x', hx', hE, -, -⟩ := img_kind4 T hτ hn hX hA hS HT hj hw hy hcon
    exact not_newLab_of T hx' hE hN
  have r₁ := after_r y₁ hlo n₁
  obtain ⟨w₂, hw₂⟩ := OccAt.of_label hC HCw n₂.1
  obtain ⟨w₃, hw₃⟩ := OccAt.of_label hC HCw n₃.1
  have hy₂ : (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ < y₂ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w₁, hw₁⟩ := OccAt.of_label hC HCw n₁.1
    simp only [remPos] at r₁
    exact region_vE hC hS1 B hθ hw₁ hw₂ r₁ h12 hcon
  have e₂ := reach y₂ hy₂ n₂ w₂ hw₂
  have e₃ := reach y₃ (by omega) n₃ w₃ hw₃
  obtain ⟨c₂, hc₂, hf₂, -⟩ := hw₂.root
  obtain ⟨c₃, hc₃, hf₃, hθ₃⟩ := hw₃.root
  have hov := hw₂.overlap hC hw₃ h23 hc₂ hf₂ hc₃ hf₃
  have hm : ((RankR.ctxR T).τ + 1) * min c₂.length c₃.length ≤
      ((RankR.ctxR T).τ + 1) * c₃.length := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  rcases Nat.lt_or_ge (j + 1) (turnedX T X).length with hj1 | hj1
  ·
    obtain ⟨P1, x1, k1, y1, S1, b1, h01⟩ := occ_turned T hC HX hj1
    obtain ⟨a1, B1, hvb1, hDl1, -, -, hfacts1⟩ := blk_data T hC HX hX hA hj1
    obtain ⟨hba1, -⟩ := hfacts1 P1 x1 k1 y1 S1 b1 h01
    have hl1 : LiveT T X ((turnedX T X).getD (j + 1) 0) :=
      live_turned_tower T hτ hn (RankR.tieCR T) hX (getD_mem hj1) _
    have hcov := (cover_next hC hS1 B1 hθ hw₃ hc₃ hf₃ hθ₃ (by omega) (by omega)).1
    have e3 : (3 * τ + 2) * a1.length = 2 * (τ * a1.length) + (τ + 1) * a1.length +
        a1.length := by ring
    have := eq_img_turn T hτ hn hX hA hS HT hj1 h01 hw₃ (by simp only [remPos]; omega)
      (Or.inr (by simp only [remPos]; rw [hba1]; omega))
    exact not_newLab_of T hl1 this.symm n₃
  ·
    have hjt : j + 1 = (turnedX T X).length := by omega
    have hCl : (RankR.canRw T (RankR.tieCR T) X).length =
        (CanAlt.altWord X q₀ Bk (j + 1)).length := by rw [hA.1, hjt]
    have := hw₂.lt_end hC (by rw [hττ]; omega) hw₃ h23
    have := hw₃.end_le
    omega

theorem newLab_prefix (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : AltDecFull T X q₀ Bk)
    (hS : AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X)) :
    ¬ ∃ y₁ y₂ : ℕ, y₁ < y₂ ∧ y₂ < q₀ ∧
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X) y₁ ∧
      CertM.NewLab (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X) y₂ := by
  rintro ⟨y₁, y₂, h12, h2q, n₁, n₂⟩
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hS1 : 1 ≤ (RankR.ctxR T).S := by rw [hSτ]; omega
  have hθ : (RankR.ctxR T).S + 2 * ((RankR.ctxR T).τ + 1) ≤ 5 * τ + 3 := by
    rw [hSτ, hττ]; omega
  obtain ⟨w₁, hw₁⟩ := OccAt.of_label hC HCw n₁.1
  obtain ⟨w₂, hw₂⟩ := OccAt.of_label hC HCw n₂.1
  have e₁ : q₀ ≤ y₁ + w₁.length := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x', hx', hE, -⟩ := img_pre T hτ hn hX hA hS HT hw₁ hcon
    exact not_newLab_of T hx' hE n₁
  have hlt := hw₁.lt_end hC (by rw [hττ]; omega) hw₂ h12
  rcases Nat.eq_zero_or_pos (turnedX T X).length with ht | ht
  ·
    have hCl : (RankR.canRw T (RankR.tieCR T) X).length ≤ q₀ := by
      rw [hA.1, ht]; unfold CanAlt.altWord; simp
    have := hw₂.end_le
    omega
  · obtain ⟨P1, x1, k1, y1, S1, b1, h01⟩ := occ_turned T hC HX ht
    obtain ⟨a1, B1, hvb1, hDl1, -, -, hfacts1⟩ := blk_data T hC HX hX hA ht
    obtain ⟨hba1, -⟩ := hfacts1 P1 x1 k1 y1 S1 b1 h01
    have hl0 : LiveT T X ((turnedX T X).getD 0 0) :=
      live_turned_tower T hτ hn (RankR.tieCR T) hX (getD_mem ht) _
    obtain ⟨hq, -⟩ := (hA.2.2.2.2 ht).2 P1 x1 k1 y1 S1 b1 h01
    have hX1 := TState.occ_word h01
    rw [TState.ofWord_word] at hX1
    have lX1 := congrArg List.length hX1
    simp only [List.length_append] at lX1 hq
    have hQ0 := altLen_zero X q₀ Bk (show q₀ ≤ X.length by omega)
    obtain ⟨c₁, hc₁, hf₁, -⟩ := hw₁.root
    obtain ⟨c₂, hc₂, hf₂, hθ₂⟩ := hw₂.root
    have hov := hw₁.overlap hC hw₂ h12 hc₁ hf₁ hc₂ hf₂
    have hm : ((RankR.ctxR T).τ + 1) * min c₁.length c₂.length ≤
        ((RankR.ctxR T).τ + 1) * c₂.length := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    have hcov := (cover_next hC hS1 B1 hθ hw₂ hc₂ hf₂ hθ₂ (by omega) (by omega)).1
    have e3 : (3 * τ + 2) * a1.length = 2 * (τ * a1.length) + (τ + 1) * a1.length +
        a1.length := by ring
    have := eq_img_turn T hτ hn hX hA hS HT ht h01 hw₂ (by simp only [remPos]; omega)
      (Or.inr (by simp only [remPos]; rw [hba1]; omega))
    exact not_newLab_of T hl0 this.symm n₂

end Tower

end CorrT

end BurnsideOdd
