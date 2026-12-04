import BurnsideOdd.ZoneC
import BurnsideOdd.CanRwInv

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Suffix

variable {α : Type*} [DecidableEq α]

theorem suffix_le_dQ {C A B Q' : List α} (h1 : Q' <:+ C) (h2 : Q' <:+ B)
    (hM : 0 < (P719.dM C A B).length) : Q'.length ≤ (P719.dQ C A B).length := by
  have hRC : P719.dR C A <:+ C := ⟨P719.lcp C A, (P719.C_eq_PR C A).symm⟩
  have hlen := congrArg List.length (P719.C_eq_PR C A)
  have hRl := congrArg List.length (P719.R_eq_MQ C A B)
  rw [List.length_append] at hlen hRl
  by_cases h : Q'.length ≤ (P719.dR C A).length
  · have hQR : Q' <:+ P719.dR C A := List.suffix_of_suffix_length_le h1 hRC h
    exact (P719.suffix_lcs hQR h2).length_le
  · exfalso
    have hRQ : P719.dR C A <:+ Q' := List.suffix_of_suffix_length_le hRC h1 (by omega)
    have := (P719.suffix_lcs List.suffix_rfl (hRQ.trans h2)).length_le
    have e : P719.lcs (P719.dR C A) B = P719.dQ C A B := rfl
    rw [e] at this
    omega

end Suffix

end GapMid

end BurnsideOdd
