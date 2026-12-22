import BurnsideOdd.Tau10.UnpreparedAndEmpty_gaplaw

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem u_ten (odd : n%2=1) (floor : 377≤n) : ULeaf10 m n .ten := by
  intro k s w row test
  obtain ⟨r,site,anch,guard⟩ := ten_nine_guard odd floor row (Or.inl test)
  exact u_price_contradiction odd floor row r site anch guard

theorem u_nine (odd : n%2=1) (floor : 377≤n) : ULeaf10 m n .nine := by
  intro k s w row test
  obtain ⟨r,site,anch,guard⟩ := ten_nine_guard odd floor row (Or.inr test)
  exact u_price_contradiction odd floor row r site anch guard

theorem u_unmarked (odd : n%2=1) (floor : 377≤n) : ULeaf10X m n .unmarked := by
  intro k s w row test
  obtain ⟨r,site,anch,guard⟩ := unmarked_guard odd floor row test
  exact u_price_contradiction odd floor row.toRealizedRow r site anch guard

end BurnsideOdd.TenRows.UnpreparedAndEmpty
