import BurnsideOdd.Tau11.LayoutCheck

namespace BurnsideOdd.LayoutChains

theorem prefixGeometry {m n : ℕ} (odd : n % 2 = 1) (floor : 413 ≤ n) :
    AssemblyGeometry.PrefixGeometry m n :=
  LayoutCheck.prefixGeometry_proved odd floor

end BurnsideOdd.LayoutChains
