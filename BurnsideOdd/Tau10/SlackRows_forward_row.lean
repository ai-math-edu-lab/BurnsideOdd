import BurnsideOdd.Tau10.SlackRows_clip

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem two_clip_counts (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (both : ∀ d, r.a.clipped d) :
    ∀ d, net r.trims d=2 ∧ r.trims.inner d=0 := by
  have src := r.source
  rw [(parameters r key).1] at src
  have bound := two_clip_caps r.a odd floor r.hypotheses.1 (RowConstruction.original_p _ src.2.2.2)
    both r.trims (selected_blocked r key floor)
  have cnt := r.counts
  simp only [Budget.tuple,Prod.mk.injEq,both,bit,ite_true] at cnt
  have := (parameters r key).2.2.2.2.2
  have := (bound false).1
  have := (bound true).1
  intro d
  have val : net r.trims d=2 := by cases d <;> omega
  exact ⟨val,(bound d).2 val.ge⟩

theorem two_clip_forward (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (both : ∀ d, r.a.clipped d)
    (h : PrepInput r.a.cuts r.a.ops) (fw : Forward r h) : False := by
  by_cases vac : r.a.middleHousing=0
  · exact vacant_forward_clip r key odd floor vac (both _) ((two_clip_counts r key odd floor both _).1.ge) h fw
  · have per := (parameters r key).2.2.2.2.1
    have bound := r.housingBound
    have lit := ((occupied_donor r key floor (by omega) h).2 fw).2.2
    exact no_literal_two_clips r key odd floor both h fw lit

end BurnsideOdd.TenRows.SlackRows
