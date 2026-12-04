import BurnsideOdd.GapMidE
import BurnsideOdd.GapSeam

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open Ind S71d

section Budget

variable {α : Type*}

theorem pat_splitF {Y w₀ X₁ : List α} (hY : Y = w₀ ++ X₁) (w₁ w₂ : ℕ) :
    Pat Y w₀ (w₁ + w₂ + 1) = Pat Y w₀ w₁ ++ (X₁ ++ Pat Y w₀ w₂) := by
  simp only [Pat]
  rw [show w₁ + w₂ + 1 = w₁ + (1 + w₂) by omega, pw_add, pw_add, pw_succ']
  simp [pw, hY, List.append_assoc]

theorem concat_budget {O P' Y w₀ X₁ : List α} (hY : Y = w₀ ++ X₁) {w₁ w₂ : ℕ}
    (hO : ¬ Pat Y w₀ w₁ <:+: O) (hP : ¬ Pat Y w₀ w₂ <:+: P') :
    ¬ Pat Y w₀ (w₁ + w₂ + 1) <:+: O ++ P' := by
  rintro ⟨s, t, h⟩
  rw [pat_splitF hY] at h
  by_cases hl : s.length + (Pat Y w₀ w₁).length ≤ O.length
  · apply hO
    have h' : (s ++ Pat Y w₀ w₁) ++ (X₁ ++ Pat Y w₀ w₂ ++ t) = O ++ P' := by
      rw [← h]; simp [List.append_assoc]
    rcases List.append_eq_append_iff.1 h' with ⟨a', hO', -⟩ | ⟨c', hc', -⟩
    · exact ⟨s, a', by rw [hO']⟩
    · have hl' := congrArg List.length hc'
      simp only [List.length_append] at hl'
      have : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp only [List.append_nil] at hc'
      exact ⟨s, [], by rw [List.append_nil, hc']⟩
  · apply hP
    have h' : (s ++ Pat Y w₀ w₁ ++ X₁) ++ (Pat Y w₀ w₂ ++ t) = O ++ P' := by
      rw [← h]; simp [List.append_assoc]
    rcases List.append_eq_append_iff.1 h' with ⟨a', hO', -⟩ | ⟨c', -, hP'⟩
    · exfalso
      have hl' := congrArg List.length hO'
      simp only [List.length_append] at hl'
      omega
    · exact ⟨c', t, by rw [hP', List.append_assoc]⟩

end Budget

section Piece

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem piece_budget (hC : (RankR.ctxR T).Axioms) {V a₀ a₁ X₁ c Xp : Wd m} {kr mm : ℕ}
    (hVp : Primitive V) (hVR : V ∉ (RankR.ctxR T).Root) (ha : a₀ ++ a₁ ∈ (RankR.ctxR T).Root)
    (hmm : τ ≤ mm) (hrot : V.rotate kr = pw (a₀ ++ a₁) mm ++ a₀ ++ X₁)
    (hc : c ∈ (RankR.ctxR T).Root) (hXp : FracPower c Xp) :
    ¬ Pat (V.rotate kr) (pw (a₀ ++ a₁) mm ++ a₀) 1 <:+: Xp := by
  intro h
  have hak : pw (a₀ ++ a₁) τ <:+: V.rotate kr := by
    rw [hrot]; exact (pw_infix_of_le _ hmm a₀).trans (List.prefix_append _ _).isInfix
  have hY : V.rotate kr = (pw (a₀ ++ a₁) mm ++ a₀) ++ X₁ := hrot
  have hfV : FracPower V (Pat (V.rotate kr) (pw (a₀ ++ a₁) mm ++ a₀) 1) := by
    apply frac_rotate kr
    refine ⟨2, ?_⟩
    show pw (V.rotate kr) 1 ++ (pw (a₀ ++ a₁) mm ++ a₀) <:+: pw (V.rotate kr) 2
    have e1 : pw (V.rotate kr) 1 = V.rotate kr := by simp [pw]
    have e2 : pw (V.rotate kr) 2 = V.rotate kr ++ V.rotate kr := by simp [pw]
    rw [e1, e2]
    exact ((List.prefix_append_right_inj (V.rotate kr)).mpr ⟨X₁, hY.symm⟩).isInfix
  have hlt := S71b.frac_window_lt hC hVp hVR ha hak hc hfV (S71.fracPower_infix hXp h)
  have hw₀ := (pw_infix_of_le (a₀ ++ a₁) hmm a₀).length_le
  rw [length_pw] at hw₀
  have hP : (Pat (V.rotate kr) (pw (a₀ ++ a₁) mm ++ a₀) 1).length =
      V.length + (pw (a₀ ++ a₁) mm ++ a₀).length := by
    simp only [Pat, length_pw, Nat.one_mul, List.length_append, List.length_rotate]
  rw [hP] at hlt
  change V.length + (pw (a₀ ++ a₁) mm ++ a₀).length < V.length + τ * (a₀ ++ a₁).length at hlt
  omega

end Piece

end GapMid

end BurnsideOdd
