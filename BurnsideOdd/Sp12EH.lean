import BurnsideOdd.Sp12EG

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12E

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D

theorem flag_of (Pr : Prop) : ∃ x : ℕ, (Pr → x = 1) ∧ (¬ Pr → x = 0) ∧ x ≤ 1 := by
  classical
  by_cases h : Pr
  · exact ⟨1, fun _ => rfl, fun h' => absurd h h', le_rfl⟩
  · exact ⟨0, fun h' => absurd h' h, fun _ => rfl, Nat.zero_le _⟩

theorem flag_one {Pr : Prop} {x : ℕ} (h0 : ¬ Pr → x = 0) (h : x = 1) : Pr := by
  by_contra hh; have := h0 hh; omega

theorem flag_zero {Pr : Prop} {x : ℕ} (h1 : Pr → x = 1) (h : x = 0) : ¬ Pr := by
  intro hh; have := h1 hh; omega

end BurnsideOdd.Sp12E
