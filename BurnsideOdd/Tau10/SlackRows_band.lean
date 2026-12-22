import BurnsideOdd.Tau10.SlackRows_grid

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem raw_mark (r : RealizedRow w true) {i : ℕ} (ig : i∈grid w)
    (lo : r.a.cuts.raw≤start w i) (hi : start w i+w.mark.length≤r.a.cuts.rawEnd) :
    let j := r.a.cuts.pp+(start w i-r.a.cuts.raw)
    seg r.a.cuts.X j (j+w.mark.length)=w.mark := by
  let g := r.a.cuts
  let j := g.pp+(start w i-g.raw)
  change start w i+w.mark.length ≤ g.raw+(g.qq-g.pp) at hi
  have st := r.a.cuts.win.1.2.2.2.1.2.1.1
  have pq : g.pp≤g.qq := st.2.2.1
  have left : g.raw≤start w i := lo
  have tr := MiddlePhase.transport st (a:=j) (b:=j+w.mark.length) (by change g.pp≤j; dsimp [j]; omega)
    (by omega) (by change j+w.mark.length≤g.qq; dsimp [j]; omega)
  change seg (output w) (g.raw+(j-g.pp)) (g.raw+(j+w.mark.length-g.pp))=seg g.X j (j+w.mark.length) at tr
  change seg g.X j (j+w.mark.length)=w.mark
  rw [←tr, show g.raw+(j-g.pp)=start w i by dsimp [j]; omega,
    show g.raw+(j+w.mark.length-g.pp)=start w i+w.mark.length by dsimp [j]; omega]
  exact r.reads i ig

end BurnsideOdd.TenRows.SlackRows
