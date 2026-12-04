import BurnsideOdd.Lay15ZX

/-!
# Odd exponents `n ≥ 557`

The free Burnside group `B(m, n)` is infinite for `m ≥ 2` and every odd `n ≥ 557`.
The proof follows Atkarskaya, Rips and Tent, with nesting constant `τ = 15`.
-/

namespace BurnsideOdd.Odd557

/-- `B(m, n)` is infinite for `m ≥ 2` and every odd `n ≥ 557`. -/
theorem burnside_infinite_odd_557 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 557 ≤ n) :
    Infinite (Burnside m n) :=
  Lay15.burnside_infinite_15_uncond hm hodd (by omega)

/-- The free group of rank at least two modulo all `n`-th powers is infinite for every odd
exponent `n ≥ 557` (Mathlib terms only). -/
theorem burnside_infinite_odd_557_plain (m n : ℕ) (hm : 2 ≤ m) (hodd : Odd n) (hn : 557 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸
      Subgroup.normalClosure {g : FreeGroup (Fin m) | ∃ x, g = x ^ n}) :=
  burnside_infinite_odd_557 hm (Nat.odd_iff.mp hodd) hn

end BurnsideOdd.Odd557
