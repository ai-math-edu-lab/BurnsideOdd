import BurnsideOdd.Tau10.UnpreparedAndEmpty_inversepieces
import BurnsideOdd.Tau10.UnpreparedAndEmpty_period

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12Y WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def facing (r : Bool) (x : Wd m) := if r then FreeGroup.invRev x else x

end BurnsideOdd.TenRows.UnpreparedAndEmpty
