import BurnsideOdd.Sp12AZOne

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

variable {α : Type*} {C : RankCtx α}

theorem line_overlap (hC : C.Axioms) (tau : C.τ = 12) {c b u : List α} (hc : c ∈ C.Root)
    (hb : b ∈ C.Root) (fc : FracPower c u) (fb : FracPower b u)
    (nrot : ∀ k, c ≠ b.rotate k) : u.length < 13 * b.length := by
  rcases Sp12W.line_split hC tau hb hc fb fc with ⟨k, e⟩ | ⟨h1, h2⟩
  · exact absurd e (nrot k)
  · by_contra! big
    have := h2 (by omega)
    omega

end BurnsideOdd.Sp12AZ
