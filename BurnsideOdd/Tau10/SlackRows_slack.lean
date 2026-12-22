import BurnsideOdd.Tau10.RowAssembly_row

namespace BurnsideOdd.TenRows.SlackRows

open WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem parameters (r : RealizedRow w true)
    (key : (r.kind, Budget.tuple r.b) ∈ ledger .p8Slack) :
    r.kind = .P ∧ r.b.flanks+r.b.clips=2 ∧ r.b.arms=2 ∧
    r.b.sides=2 ∧ r.b.periodic=1 ∧ r.b.marks=2*r.b.clips := by
  simp only [ledger, List.mem_cons, List.not_mem_nil, or_false,
    Budget.tuple, Prod.mk.injEq] at key
  rcases key with h | h | h <;> exact ⟨h.1,by omega,h.2.2.2.1,
    h.2.2.2.2.1,h.2.2.2.2.2.1,by omega⟩

theorem exact_slack (r : RealizedRow w true)
    (key : (r.kind, Budget.tuple r.b) ∈ ledger .p8Slack) :
    let t := (terminal r.trims false).card + (terminal r.trims true).card
    let D := r.a.splits.card
    let B := 8 - 2*r.b.clips
    (r.a.middleHousing=0 ∧ t=1+delta w ∧ D=B) ∨
    (r.a.middleHousing=1 ∧ t=delta w ∧ D=B) ∨
    (r.a.middleHousing=1 ∧ t=1+delta w ∧ D+1=B) := by
  obtain ⟨_,fe,ar,si,pe,ma⟩ := parameters r key
  have price := r.price
  have bound := r.splitBound
  have house := r.housingBound
  have tally := r.tally
  rw [fe] at price
  dsimp only
  omega

theorem slot_zero_of_nil (a : Layout w) {i : ℕ} (nil : a.p.words[i]? = some []) :
    (a.slot i).live = 0 := by
  have take : (a.p.words.take (i+1)).flatten = (a.p.words.take i).flatten := by
    simp [List.take_add_one, nil]
  simp [Layout.slot,Layout.span,Layout.bd,take,Span.live,bit]

theorem visible_sides (r : RealizedRow w true)
    (key : (r.kind, Budget.tuple r.b) ∈ ledger .p8Slack) :
    (r.a.slot 1).live=1 ∧ (r.a.slot 3).live=1 ∧
    r.a.p.side₁ ≠ [] ∧ r.a.p.side₂ ≠ [] := by
  have h := (parameters r key).2.2.2.1
  have counts := congrArg (fun t : Tuple => t.2.2.2.1) r.counts
  change r.b.sides = (r.a.slot 1).live + (r.a.slot 3).live at counts
  have le (i : ℕ) : (r.a.slot i).live ≤ 1 := by simp [Span.live, bit]; split <;> decide
  have l := le 1
  have u := le 3
  refine ⟨by omega,by omega,?_,?_⟩
  · intro nil
    have := slot_zero_of_nil r.a (i := 1) (by simp [Spelling.words,nil])
    omega
  · intro nil
    have := slot_zero_of_nil r.a (i := 3) (by simp [Spelling.words,nil])
    omega

end BurnsideOdd.TenRows.SlackRows
