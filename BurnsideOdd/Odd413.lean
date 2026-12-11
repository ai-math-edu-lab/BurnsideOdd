import BurnsideOdd.Tau11.LayoutAssembly_odd

/-!
# Odd exponents `n ≥ 413`

The free Burnside group `B(m, n)` is infinite for `m ≥ 2` and every odd `n ≥ 413`.
The proof follows Atkarskaya, Rips and Tent, with nesting constant `τ = 11`.
-/

namespace BurnsideOdd.Odd413

/-- `B(m, n)` is infinite for `m ≥ 2` and every odd `n ≥ 413`. -/
theorem burnside_infinite_odd_413 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 413 ≤ n) :
    Infinite (Burnside m n) :=
  LayoutAssembly.odd413 m n hm hodd hn

/-- The free group of rank at least two modulo all `n`-th powers is infinite for every odd
exponent `n ≥ 413` (Mathlib terms only). -/
theorem burnside_infinite_odd_413_plain (m n : ℕ) (hm : 2 ≤ m) (hodd : Odd n) (hn : 413 ≤ n) :
    Infinite (FreeGroup (Fin m) ⧸
      Subgroup.normalClosure {g : FreeGroup (Fin m) | ∃ x, g = x ^ n}) :=
  burnside_infinite_odd_413 hm (Nat.odd_iff.mp hodd) hn

end BurnsideOdd.Odd413
