import BurnsideOdd.Tau10.EqualityRows_right_rows

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

abbrev LocatedNext (a : Layout w) := a.cuts.qq≤(labels a.cuts).getD a.edits.gap 0

theorem equality_located (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (key : (r.kind,Budget.tuple r.b)∈rightKeys) (located : LocatedNext r.a) : False := by
  have rt := remaining_right r odd floor key
  simp only [rightKeys,List.mem_cons,List.not_mem_nil,or_false] at key
  rcases key with f|a|b|c
  · exact equality_right_F r odd floor f rt located
  all_goals
    have eq : (r.kind,Budget.tuple r.b)∈ledger .p7Equality := by first | simp [ledger,a] | simp [ledger,b] | simp [ledger,c]
    have full := full_of_group r (Or.inr (Or.inr eq))
    simp only [Budget.tuple,Prod.mk.injEq] at *
    apply equality_right_P r odd floor full (by omega) (by tauto) (by omega) (by omega) rt located

end BurnsideOdd.TenRows.EqualityRows
