import BurnsideOdd.Sp12AZOnA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

variable {α : Type*} {C : RankCtx α}

theorem maxOcc_same_core (hC : C.Axioms) {W P₁ x₁ k y₁ S₁ P₂ x₂ y₂ S₂ b : List α}
    (h₁ : C.MaxOcc P₁ (x₁ ++ k ++ y₁) S₁) (h₂ : C.MaxOcc P₂ (x₂ ++ k ++ y₂) S₂)
    (w₁ : W = P₁ ++ (x₁ ++ k ++ y₁) ++ S₁) (w₂ : W = P₂ ++ (x₂ ++ k ++ y₂) ++ S₂)
    (pos : (P₁ ++ x₁).length = (P₂ ++ x₂).length) (hb : b ∈ C.Root) (fk : FracPower b k)
    (hk : (C.τ + 1) * b.length ≤ k.length) : x₁ = x₂ ∧ y₁ = y₂ := by
  have e₁ : W = (P₁ ++ x₁) ++ (k ++ (y₁ ++ S₁)) := by rw [w₁]; simp only [List.append_assoc]
  have e₂ : W = (P₂ ++ x₂) ++ (k ++ (y₂ ++ S₂)) := by rw [w₂]; simp only [List.append_assoc]
  have hP : P₁ ++ x₁ = P₂ ++ x₂ := by
    have t₁ : W.take (P₁ ++ x₁).length = P₁ ++ x₁ := by rw [e₁, List.take_left]
    have t₂ : W.take (P₂ ++ x₂).length = P₂ ++ x₂ := by rw [e₂, List.take_left]
    rw [← t₁, ← t₂, pos]
  have hS : y₁ ++ S₁ = y₂ ++ S₂ := by
    have d₁ : W.drop ((P₁ ++ x₁).length + k.length) = y₁ ++ S₁ := by
      have e' : W = (P₁ ++ x₁ ++ k) ++ (y₁ ++ S₁) := by rw [w₁]; simp only [List.append_assoc]
      rw [e', ← List.length_append, List.drop_left]
    have d₂ : W.drop ((P₂ ++ x₂).length + k.length) = y₂ ++ S₂ := by
      have e' : W = (P₂ ++ x₂ ++ k) ++ (y₂ ++ S₂) := by rw [w₂]; simp only [List.append_assoc]
      rw [e', ← List.length_append, List.drop_left]
    rw [← d₁, ← d₂, pos]
  exact hC.maxOcc_unique h₁ h₂ hP hS hb fk hk

theorem side_turned_eq {ι : Type*} [DecidableEq ι] {s : TState ι α} (hC : C.Axioms)
    {g h : ι} (hgh : h ≠ g) {u : List α} {B : ℕ} (side : s.Side C [g] h u B)
    {P'' x'' k y'' S'' b : List α}
    (h₂ : C.MaxOcc P'' (x'' ++ k ++ y'') S'')
    (w₂ : (s.run C [g]).word = P'' ++ (x'' ++ k ++ y'') ++ S'')
    (core : ∀ P x k' y S b', (s.run C [g]).Occ C h P x k' y S b' → k' = k ∧ (P ++ x).length = (P'' ++ x'').length) :
    u = x'' ++ k ++ y'' := by
  have hn : h ∉ [g] := by simp [hgh]
  obtain ⟨P, x, k', y, S, b', o, hu, hB⟩ := (TState.side_of_not_mem hn).mp side
  obtain ⟨hk, pos⟩ := core P x k' y S b' o
  subst hk
  have w₁ := TState.occ_word o
  obtain ⟨hm, hb, fb, hlen⟩ := occAux_data _ _ _ o
  have fk : FracPower b' k' := S47.frac_sub fb ⟨x, y, rfl⟩
  obtain ⟨ex, ey⟩ := maxOcc_same_core hC hm h₂ w₁ w₂ pos hb fk hlen
  rw [hu, ex, ey]

end BurnsideOdd.Sp12AZ
