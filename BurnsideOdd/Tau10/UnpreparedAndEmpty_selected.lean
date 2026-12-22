import BurnsideOdd.Tau10.RowAssembly_rowX
import BurnsideOdd.Tau10.EqualityRows_next_edit

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open RowConstruction RankCtx RankR Ind S71 S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem selected_position {p} (row : RealizedRowX w p) (floor : 377≤n)
    (ix : row.a.edits.gap<(labels row.a.cuts).length) :
    row.a.cuts.qq≤(labels row.a.cuts).getD row.a.edits.gap 0 := by
  let g := row.a.cuts
  obtain ⟨P,x,core,y,S,b,occ,_,land,alt,_⟩ := row.selectedNext ix
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (EqualityRows.scanX g)
  have idx := (TState.ofWord_occ (hyps s.val (by omega) (by decide) (by omega)).1 H occ).1
  rw [←idx]
  rcases alt with yes | ⟨_,_,c,hc,fr⟩
  · exact yes
  apply (land _).1
  by_contra! before
  exact copy_not_frac row.a floor ⟨c,hc,S47.frac_sub fr (seg_sub g.X before le_rfl)⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
