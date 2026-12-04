import BurnsideOdd.GapLongE
import BurnsideOdd.GapStructB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 CanAlt

section Pos

variable {α : Type*}

def BlkPos (X : List α) (b : Blk α) : Prop :=
  b.ℓ ≤ (b.D ++ b.v ++ b.E).length ∧ b.p ≤ b.q ∧ b.q ≤ X.length

theorem altLen_zero (X : List α) (q₀ : ℕ) (Bk : ℕ → Blk α) (hq₀ : q₀ ≤ X.length) :
    (altWord X q₀ Bk 0).length = q₀ := by
  simp [altWord, List.length_take, Nat.min_eq_left hq₀]

theorem altLen_succ (X : List α) (q₀ : ℕ) (Bk : ℕ → Blk α) (i : ℕ) (h : BlkPos X (Bk i)) :
    (altWord X q₀ Bk (i + 1)).length =
      (altWord X q₀ Bk i).length + (Bk i).ℓ + ((Bk i).q - (Bk i).p) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [altWord_succ, List.length_append, Blk.word, List.length_append, List.length_take,
    Nat.min_eq_left h1]
  unfold wseg
  rw [List.length_take, List.length_drop]
  omega

end Pos

end GapMid

end BurnsideOdd
