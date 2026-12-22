import BurnsideOdd.Tau10.UnpreparedAndEmpty_anchor_shared

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71c S71d GapMid RowConstruction WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def VisibleGuard (a : Layout w) (r : Bool) : Prop :=
  ∃ P z S, Turned s.val (tieCR s.val) (a.rawWord (!r)) P z S ∧
    P.length+z.length≤outsideCut a (!r) ∧ S47.Short (ctxR s.val) 10
      (seg (a.rawWord (!r)) (P.length+z.length) (outsideCut a (!r))) ∧ SharedGuard a (!r) P.length

theorem ten_nine_guard (odd : n%2=1) (floor : 377≤n) (row : RealizedRow w false)
    (test : USite .ten row ∨ USite .nine row) :
    ∃ r, UDonor row.a r ∧ ¬row.a.clipped (!r) ∧ VisibleGuard row.a r := by
  have zero : row.b.clips=0 := test.elim (fun t => t.2.1) (fun t => t.2.1)
  have cc := congrArg (fun q : Tuple => q.2.1) row.counts
  change row.b.clips=bit (row.a.clipped false)+bit (row.a.clipped true) at cc
  have clear (o : Bool) : ¬row.a.clipped o := by
    cases o <;> unfold bit at cc <;> split_ifs at cc <;> first | assumption | omega
  obtain ⟨r,site,_⟩ := donor_receiver row
  exact ⟨r,site,clear _,visible_shared odd floor row r site (clear _) (fun _ =>
    Anchor.visible_next_label row floor (u_full row) (clear _) (clear _))⟩

theorem unmarked_guard (odd : n%2=1) (floor : 377≤n) (row : RealizedRowX w false)
    (test : USite .unmarked row.toRealizedRow) :
    ∃ r, UDonor row.a r ∧ ¬row.a.clipped (!r) ∧ VisibleGuard row.a r := by
  obtain ⟨_,onec,un⟩ := test
  obtain ⟨r,site,recv⟩ := donor_receiver row.toRealizedRow
  have cc := congrArg (fun q : Tuple => q.2.1) row.counts
  change row.b.clips=bit (row.a.clipped false)+bit (row.a.clipped true) at cc
  have copy := site
  obtain ⟨i,j,mj,_⟩ := copy
  have clip : row.a.clipped r := by
    by_contra other
    exact un ⟨r,other,j,mj⟩
  have anchor : ¬row.a.clipped (!r) := by
    intro both
    cases r <;> simp_all [bit]
  refine ⟨r,site,anchor,visible_shared odd floor row.toRealizedRow r site anchor ?_⟩
  intro eq
  rw [eq] at anchor
  exact selected_position row floor ((EqualityRows.live_edits row.toRealizedRow (u_full _)).2 anchor).2

end BurnsideOdd.TenRows.UnpreparedAndEmpty
