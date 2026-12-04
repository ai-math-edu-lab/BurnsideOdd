import BurnsideOdd.Sp12AZRL

/-!
# Odd exponents `n ≥ 449`

The free Burnside group `B(m, n)` is infinite for `m ≥ 2` and every odd `n ≥ 449`.
The proof follows Atkarskaya, Rips and Tent, with nesting constant `τ = 12`.
-/

namespace BurnsideOdd.Odd449

/-- `B(m, n)` is infinite for `m ≥ 2` and every odd `n ≥ 449`. -/
theorem burnside_infinite_odd_449 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 449 ≤ n) :
    Infinite (Burnside m n) :=
  Sp12AZ.burnside_infinite_odd_449_R hm hodd hn

/-- The free group of rank at least two modulo all `n`-th powers is infinite for every odd
exponent `n ≥ 449` (Mathlib terms only). -/
theorem burnside_infinite_odd_449_plain (m n : ℕ) (hm : 2 ≤ m) (hodd : Odd n) (hn : 449 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸
      Subgroup.normalClosure {g : FreeGroup (Fin m) | ∃ x, g = x ^ n}) :=
  burnside_infinite_odd_449 hm (Nat.odd_iff.mp hodd) hn

end BurnsideOdd.Odd449
