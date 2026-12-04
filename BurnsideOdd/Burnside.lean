import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The free Burnside group

`Burnside m n` is the free group on `m` generators modulo the normal closure of all `n`-th powers.
-/

namespace BurnsideOdd

/-- The set of `n`-th powers in the free group on `m` generators. -/
def powers (m n : ℕ) : Set (FreeGroup (Fin m)) := {g | ∃ x, g = x ^ n}

/-- The free Burnside group `B(m, n)`: the free group on `m` generators modulo
the normal closure of all `n`-th powers. -/
abbrev Burnside (m n : ℕ) : Type :=
  FreeGroup (Fin m) ⧸ Subgroup.normalClosure (powers m n)

end BurnsideOdd
