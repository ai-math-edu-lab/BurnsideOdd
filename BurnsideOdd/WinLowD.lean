import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace WinLow

open RankCtx Ind S71 S71b S71c S71d L510 GapMid

theorem pat_mono {α : Type*} {Y w₀ F : List α} {a b : ℕ} (hab : a ≤ b)
    (h : ¬ Pat Y w₀ a <:+: F) : ¬ Pat Y w₀ b <:+: F := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + a := ⟨b - a, by omega⟩
  intro hb
  apply h
  refine List.IsInfix.trans ⟨GapMid.pw Y d, [], ?_⟩ hb
  simp only [Pat, GapMid.pw_add, List.append_assoc, List.append_nil]

end WinLow

end BurnsideOdd
