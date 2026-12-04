import BurnsideOdd.Rank2
import BurnsideOdd.BlockD
import BurnsideOdd.Section71l

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open S71 S71b S71c RankR Ind

variable {m n τ : ℕ}

theorem cyc_of_r78 {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) {X : Wd m} (h : R78 (ctxR T) X) :
    ∃ c ∈ (ctxR T).Root, CycContains X (List.replicate τ c).flatten := by
  obtain ⟨a₀, a₁, X₁, kr, mm, ha, -, hmm, hrot, -⟩ := h
  refine ⟨a₀ ++ a₁, ha, kr, ?_⟩
  rw [hrot]
  exact (pow_infix_block a₀ hmm).trans (List.prefix_append _ _).isInfix

end Rank2

end BurnsideOdd
