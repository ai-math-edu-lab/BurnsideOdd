import BurnsideOdd.NoFarB
import BurnsideOdd.SeamShapeB
import BurnsideOdd.TurnProp

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace FShape

open RankCtx Ind S71 S71b S71c L510 GapMid L718 RunCls

section Lists

variable {α : Type*}

theorem frac_cons_left {a w : List α} (ha : a ≠ []) (h : FracPower a w) :
    ∃ z, FracPower a ([z] ++ w) := by
  obtain ⟨N, s, t, hst⟩ := h
  have hne : a ++ s ≠ [] := fun h0 => ha (List.append_eq_nil_iff.1 h0).1
  refine ⟨(a ++ s).getLast hne, N + 1, (a ++ s).dropLast, t, ?_⟩
  rw [List.replicate_succ, List.flatten_cons, ← hst]
  have e := List.dropLast_append_getLast hne
  calc (a ++ s).dropLast ++ ([(a ++ s).getLast hne] ++ w) ++ t
      = ((a ++ s).dropLast ++ [(a ++ s).getLast hne]) ++ w ++ t := by
        simp only [List.append_assoc]
    _ = a ++ (s ++ w ++ t) := by rw [e]; simp only [List.append_assoc]

theorem win_pre_eq {A X L₀ : List α} (hA : L₀ <+: A) (hX : L₀ <+: X) {i l : ℕ}
    (h : i + l ≤ L₀.length) : win A i l = win X i l := by
  obtain ⟨A₁, rfl⟩ := hA
  obtain ⟨X₁, rfl⟩ := hX
  unfold win
  rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

end Lists

end FShape

end BurnsideOdd
