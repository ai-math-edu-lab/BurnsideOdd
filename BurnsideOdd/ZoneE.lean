import BurnsideOdd.ZoneD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Cover

variable {α : Type*} [DecidableEq α] {C : RankCtx α} {θ : ℕ}

theorem three_cover (hC : C.Axioms) (hθ : 2 * (C.τ + 1) ≤ θ) {W w₁ w₂ w₃ : List α}
    {c₁ c₂ c₃ P : ℕ} (o₁ : OccAt C θ W c₁ w₁) (o₂ : OccAt C θ W c₂ w₂) (o₃ : OccAt C θ W c₃ w₃)
    (h12 : c₁ < c₂) (h23 : c₂ < c₃) (hP3 : c₃ ≤ P) (hP1 : P < c₁ + w₁.length) : False := by
  obtain ⟨a₁, ha₁, hf₁, -⟩ := o₁.root
  obtain ⟨a₂, ha₂, hf₂, hθ₂⟩ := o₂.root
  obtain ⟨a₃, ha₃, hf₃, -⟩ := o₃.root
  have v12 := o₁.overlap hC o₂ h12 ha₁ hf₁ ha₂ hf₂
  have v23 := o₂.overlap hC o₃ h23 ha₂ hf₂ ha₃ hf₃
  have m1 : (C.τ + 1) * min a₁.length a₂.length ≤ (C.τ + 1) * a₂.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have m2 : (C.τ + 1) * min a₂.length a₃.length ≤ (C.τ + 1) * a₂.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have m3 : 2 * (C.τ + 1) * a₂.length ≤ θ * a₂.length := Nat.mul_le_mul_right _ hθ
  have e : 2 * (C.τ + 1) * a₂.length = 2 * ((C.τ + 1) * a₂.length) := by ring
  omega

theorem occ_inside {W L Mid R w : List α} {c : ℕ} (hW : W = L ++ Mid ++ R)
    (o : OccAt C θ W c w) (h1 : L.length ≤ c) (h2 : c + w.length ≤ L.length + Mid.length) :
    w <:+: Mid := by
  have := TurnProp.win_in hW (i := c) (L := w.length) h1 h2
  rwa [o.win] at this

end Cover

end GapMid

end BurnsideOdd
