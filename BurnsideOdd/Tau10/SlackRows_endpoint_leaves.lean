import BurnsideOdd.Tau10.SlackRows_endpoint_vacant
import BurnsideOdd.Tau10.SlackRows_endpoint_housed
import BurnsideOdd.Tau10.ExtendedRealization_leaves

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind S71d GapMid EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem slack_excluded (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (next : ¬r.a.clipped true → NextBound r.a) : False := by
  by_cases zero : r.a.middleHousing=0
  · exact vacant_excluded r key odd floor zero next
  · have bound := r.housingBound
    have one := (parameters r key).2.2.2.2.1
    exact housed_excluded r key odd floor (by omega) next

theorem two_anchor_leaf (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.P,2,0,2,2,1,0) := by
  intro k s w r row
  have key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack := by simp [ledger,row]
  have cl := congrArg (fun u : Key => u.2.2.1) row
  change r.b.clips=0 at cl
  have ct := congrArg (fun u : Tuple => u.2.1) r.counts
  change r.b.clips=bit (r.a.clipped false)+bit (r.a.clipped true) at ct
  have left : ¬r.a.clipped false := by intro yes;simp [cl,yes,bit] at ct;omega
  exact slack_excluded r key odd floor (next_at_visible r key floor left)

theorem mixed_of_position (r : RealizedRow w true) (row : (r.kind,Budget.tuple r.b)=(.P,1,1,2,2,1,2))
    (odd : n%2=1) (floor : 377≤n) (next : r.a.clipped false → ¬r.a.clipped true → NextBound r.a) : False := by
  have key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack := by simp [ledger,row]
  apply slack_excluded r key odd floor
  intro right
  by_cases left : r.a.clipped false
  · exact next left right
  · exact next_at_visible r key floor left right

theorem mixed_leafX (odd : n%2=1) (floor : 377≤n) : ELeaf10X m n (.P,1,1,2,2,1,2) := by
  intro k s w r row
  apply mixed_of_position r.toRealizedRow row odd floor
  intro _ _
  have key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack := by simp [ledger,row]
  have b := interior_visible r.toRealizedRow key
  exact next_at_retained r floor (b.1.trans ((Nat.le_add_right ..).trans_lt b.2.1))

theorem p8SlackX (odd : n%2=1) (floor : 377≤n) : PGroup10X m n .p8Slack := by
  intro key mem
  simp only [ledger,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact prepared_leaf_lift (two_clip_leaf odd floor)
  · exact mixed_leafX odd floor
  · exact prepared_leaf_lift (two_anchor_leaf odd floor)

end BurnsideOdd.TenRows.SlackRows
