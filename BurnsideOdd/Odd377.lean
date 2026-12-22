import BurnsideOdd.Tau10.RowAssembly_final

/-!
# Odd exponents `n ≥ 377`

The free Burnside group `B(m, n)` is infinite for `m ≥ 2` and every odd `n ≥ 377`.
The proof follows Atkarskaya, Rips and Tent, with nesting constant `τ = 10`.
-/

namespace BurnsideOdd.Odd377

/-- `B(m, n)` is infinite for `m ≥ 2` and every odd `n ≥ 377`. -/
theorem burnside_infinite_odd_377 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 377 ≤ n) :
    Infinite (Burnside m n) :=
  TenRows.burnside_infinite_of_odd_377_le hm hodd hn

/-- The free group of rank at least two modulo all `n`-th powers is infinite for every odd
exponent `n ≥ 377` (Mathlib terms only). -/
theorem burnside_infinite_odd_377_plain (m n : ℕ) (hm : 2 ≤ m) (hodd : Odd n) (hn : 377 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸
      Subgroup.normalClosure {g : FreeGroup (Fin m) | ∃ x, g = x ^ n}) :=
  burnside_infinite_odd_377 hm (Nat.odd_iff.mp hodd) hn

end BurnsideOdd.Odd377
