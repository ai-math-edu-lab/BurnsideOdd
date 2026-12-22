import BurnsideOdd.Tau10.SlackRows_endpoint_right
import BurnsideOdd.Tau10.EqualityRows_right_mark
import BurnsideOdd.Tau10.EqualityRows_reflected_inverse

namespace BurnsideOdd.TenRows.EqualityRows

open RankR RankCtx Ind S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem right_singleton_at (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (ends : r.b.flanks+r.b.clips=2) (anch : ¬r.a.clipped true) (arm : cut r.a 5<cut r.a 6)
    {i : ℕ} (ei : chosenCut r.a i=cut r.a 5) (xi : Cross w (cut r.a 5) i)
    (raw : r.a.cuts.raw≤start w i) (located : r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0) :
    let g := r.a.cuts
    SlackRows.GuardAt s (inverseWord s g.X) (g.X.length-g.qq) (g.X.length-rawPos r.a (start w i)) := by
  obtain ⟨hi,rest⟩ := right_restores r full ends anch arm ei xi raw
  apply SlackRows.right_singleton_at r floor xi.1 raw hi ((live_edits r full).2 anch).2 located
  simpa only [inverseWord,winv_append] using S47.winv_infix (ctxR s.val).inv rest

end BurnsideOdd.TenRows.EqualityRows
