import BurnsideOdd.CntMidE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Cnt8

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Gen

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem three_meet_window (hC : C.Axioms) (hθ : 5 * C.τ + 3 ≤ θ) {W : List α} {l Q c₁ c₂ c₃ : ℕ}
    {w₁ w₂ w₃ : List α} (o₁ : OccAt C θ W c₁ w₁) (o₂ : OccAt C θ W c₂ w₂) (o₃ : OccAt C θ W c₃ w₃)
    (h12 : c₁ < c₂) (h23 : c₂ < c₃) (h1 : l ≤ c₁ + w₁.length) (h3 : c₃ ≤ Q) :
    ∃ a ∈ C.Root, FracPower a w₂ ∧ θ * a.length ≤ w₂.length ∧ ∃ i, l ≤ i ∧ c₂ ≤ i ∧
      i + (3 * C.τ + 1) * a.length ≤ Q ∧ i + (3 * C.τ + 1) * a.length ≤ c₂ + w₂.length := by
  obtain ⟨a₁, ha₁, hf₁, -⟩ := o₁.root
  obtain ⟨a, ha, hf, hθa⟩ := o₂.root
  obtain ⟨a₃, ha₃, hf₃, -⟩ := o₃.root
  have ov1 := o₁.overlap hC o₂ h12 ha₁ hf₁ ha hf
  have ov2 := o₂.overlap hC o₃ h23 ha hf ha₃ hf₃
  have m1 : (C.τ + 1) * min a₁.length a.length ≤ (C.τ + 1) * a.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have m2 : (C.τ + 1) * min a.length a₃.length ≤ (C.τ + 1) * a.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have m3 : (5 * C.τ + 3) * a.length ≤ θ * a.length := Nat.mul_le_mul_right _ hθ
  have e : (5 * C.τ + 3) * a.length = (3 * C.τ + 1) * a.length + 2 * ((C.τ + 1) * a.length) := by
    ring
  refine ⟨a, ha, hf, hθa, ?_⟩
  rcases le_total l c₂ with h | h
  · exact ⟨c₂, h, le_rfl, by omega, by omega⟩
  · exact ⟨l, le_rfl, h, by omega, by omega⟩

theorem meet2_core (hC : C.Axioms) (hθ : 5 * C.τ + 3 ≤ θ) {W : List α} {l Q : ℕ}
    (hD : ∀ c w a i, OccAt C θ W c w → a ∈ C.Root → FracPower a w → l ≤ i → c ≤ i →
      i + (3 * C.τ + 1) * a.length ≤ Q → i + (3 * C.τ + 1) * a.length ≤ c + w.length → False)
    (s : Finset ℕ) (hs : ∀ c ∈ s, ∃ w, OccAt C θ W c w ∧ l ≤ c + w.length ∧ c ≤ Q) :
    s.card ≤ 2 := by
  apply GapMid.card_le_two_of
  intro x hx y hy z hz hxy hyz
  obtain ⟨wx, ox, ex, -⟩ := hs x hx
  obtain ⟨wy, oy, -, -⟩ := hs y hy
  obtain ⟨wz, oz, -, ez⟩ := hs z hz
  obtain ⟨a, ha, hf, -, i, g1, g2, g3, g4⟩ := three_meet_window hC hθ ox oy oz hxy hyz ex ez
  exact hD y wy a i oy ha hf g1 g2 g3 g4

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem meet2_free (hC : (RankR.ctxR T).Axioms) {W L Mid R : Wd m} (hW : W = L ++ Mid ++ R)
    (hfree : ∀ a ∈ (RankR.ctxR T).Root, ¬ (List.replicate τ a).flatten <:+: Mid) (s : Finset ℕ)
    (hs : ∀ c ∈ s, ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w ∧ L.length ≤ c + w.length ∧
      c ≤ L.length + Mid.length) : s.card ≤ 2 := by
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  refine meet2_core hC (by rw [hττ]) (fun c w a i o ha hf hi1 hi2 hi3 hi4 => ?_) s hs
  rw [hττ] at hi3 hi4
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  have hWl : W.length = L.length + Mid.length + R.length := by
    rw [hW]; simp only [List.length_append]
  have hπM : win W i ((3 * τ + 1) * a.length) <:+: Mid := TurnProp.win_in hW hi1 hi3
  obtain ⟨Po, So, hlo, hPo⟩ := o
  have hπw : win W i ((3 * τ + 1) * a.length) <:+: w :=
    TurnProp.win_in hlo.1 (by omega) (by omega)
  have hπl : (win W i ((3 * τ + 1) * a.length)).length = (3 * τ + 1) * a.length :=
    win_length (by omega)
  have hle : (τ + 1) * a.length ≤ (win W i ((3 * τ + 1) * a.length)).length := by
    rw [hπl]; exact Nat.mul_le_mul_right _ (by omega)
  exact hfree a ha ((pow_infix_of_frac hal (S71.fracPower_infix hf hπw) hle).trans hπM)

theorem seam_three_rho (hC : (RankR.ctxR T).Axioms) (hτ : 1 ≤ τ)
    {W L s₁ s₂ ρ s₃ R r : Wd m} (hW : W = L ++ (s₁ ++ s₂ ++ ρ ++ s₃) ++ R)
    (h23 : s₂ = [] ∨ s₃ = []) (b1 : P719a.SideBitC (RankR.ctxR T) s₁)
    (b2 : P719a.SideBitC (RankR.ctxR T) s₂) (b3 : P719a.SideBitC (RankR.ctxR T) s₃)
    (hr : r ∈ (RankR.ctxR T).Root) (hρ : FracPower r ρ)
    {c₁ c₂ c₃ : ℕ} {w₁ w₂ w₃ : Wd m} (o₁ : OccAt (RankR.ctxR T) (5 * τ + 3) W c₁ w₁)
    (o₂ : OccAt (RankR.ctxR T) (5 * τ + 3) W c₂ w₂) (o₃ : OccAt (RankR.ctxR T) (5 * τ + 3) W c₃ w₃)
    (h12 : c₁ < c₂) (h23' : c₂ < c₃) (h1 : L.length ≤ c₁ + w₁.length)
    (h3 : c₃ ≤ L.length + (s₁ ++ s₂ ++ ρ ++ s₃).length) :
    c₂ ≤ L.length + s₁.length + s₂.length ∧
      L.length + s₁.length + s₂.length + ρ.length ≤ c₂ + w₂.length := by
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hMl : (s₁ ++ s₂ ++ ρ ++ s₃).length = s₁.length + s₂.length + ρ.length + s₃.length := by
    simp only [List.length_append]
  obtain ⟨a, ha, hf, -, i₀, g1, g2, g3, g4⟩ :=
    three_meet_window hC (by rw [hττ]) o₁ o₂ o₃ h12 h23' h1 h3
  rw [hττ, hMl] at g3
  rw [hττ] at g4
  have W' : W = L ++ s₁ ++ s₂ ++ ρ ++ s₃ ++ R := by rw [hW]; simp only [List.append_assoc]
  have W4 : W = (L ++ s₁ ++ s₂) ++ ρ ++ (s₃ ++ R) := by rw [hW]; simp only [List.append_assoc]
  have l4 : (L ++ s₁ ++ s₂).length = L.length + s₁.length + s₂.length := by
    simp only [List.length_append]
  obtain ⟨i, e1, e2, e3, e4⟩ := CntMid.rho_window3 T hC hτ W' h23 b1 b2 b3 o₂ ha hf g1 g2
    (by omega) g4
  have := P719C.cover_rho hC W4 hr hρ o₂ ha hf e1 (by rw [l4]; exact e2) (by rw [hττ]; exact e3)
    (by rw [l4, hττ]; exact e4)
  rw [l4] at this
  exact this

end Tower

end Cnt8

end BurnsideOdd
