import BurnsideOdd.Tau11.LayoutAssembly_main
import BurnsideOdd.Tau11.LayoutAssembly_land

namespace BurnsideOdd.LayoutAssembly

theorem odd413 : ∀ m n, 2 ≤ m → n % 2 = 1 → 413 ≤ n → Infinite (Burnside m n) :=
  fun _ _ rank odd floor =>
    Reduction.infinite_of_three rank odd floor
      (space718_final odd floor (LayoutChains.prefixGeometry odd floor) (LayoutChains.rankTwoCover odd floor)
        (LayoutPassing.passingGeometry odd floor) (CLUnprep.unpreparedGeometry11 odd floor)
        (preparedGeometryWith_land odd floor))
      (CountEleven.shifts719_11 odd floor) (Splice11.splice11 odd floor)

end BurnsideOdd.LayoutAssembly
