import BurnsideOdd.Tau10.SlackRows_slack
import BurnsideOdd.Tau10.MiddlePhase_phase

namespace BurnsideOdd.TenRows.SlackRows

open WindowBranches GapMid S71d RankR

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

abbrev interior (p : Spelling m) := p.side₁ ++ p.ordinary ++ p.side₂ ++ p.forward

private theorem starts (a : Layout w) :
    a.bd 1 = project a.cuts a.p.near.length ∧
    a.bd 5 = project a.cuts (a.p.near.length+(interior a.p).length) := by
  simp [Layout.bd,Spelling.words,interior,List.take,List.append_assoc]

theorem both_arms (r : RealizedRow w true)
    (key : (r.kind, Budget.tuple r.b) ∈ ledger .p8Slack) :
    visible w (r.a.bd 0) < visible w (r.a.bd 1) ∧
    visible w (r.a.bd 5) < visible w (r.a.bd 6) := by
  have counts := congrArg (fun t : Tuple => t.2.2.1) r.counts
  have ar := (parameters r key).2.2.1
  change r.b.arms = bit (visible w (r.a.bd 0) < visible w (r.a.bd 1)) +
    bit (visible w (r.a.bd 5) < visible w (r.a.bd 6)) at counts
  by_contra! bad
  unfold bit at counts
  split at counts <;> split at counts <;> simp_all <;> omega

theorem interior_visible (r : RealizedRow w true)
    (key : (r.kind, Budget.tuple r.b) ∈ ledger .p8Slack) :
    let a := r.a
    let l := a.p.near.length
    let e := l+(interior a.p).length
    a.cuts.pp < l ∧ e < a.cuts.qq ∧
      w.q < a.cuts.raw+(l-a.cuts.pp) ∧ a.cuts.raw+(e-a.cuts.pp) < stop w := by
  obtain ⟨h,j⟩ := both_arms r key
  rw [(starts r.a).1] at h
  rw [(starts r.a).2] at j
  let g := r.a.cuts
  have zero : g.raw ≤ r.a.bd 0 := Nat.le_add_right _ _
  have six : r.a.bd 6 ≤ g.raw+(g.qq-g.pp) := by
    unfold Layout.bd project
    dsimp only [g]
    omega
  unfold visible project at h j
  dsimp only [g] at zero six
  dsimp only
  omega

theorem interior_short (r : RealizedRow w true)
    (key : (r.kind, Budget.tuple r.b) ∈ ledger .p8Slack) (floor : 377 ≤ n) :
    S47.Short (ctxR s.val) 12 (interior r.a.p) := by
  let a := r.a
  let l := a.p.near.length
  let e := l + (interior a.p).length
  obtain ⟨pl,eq,lo,hi⟩ := interior_visible r key
  have spell : a.cuts.X = a.p.near ++ interior a.p ++ a.p.far := by
    simpa [interior,Spelling.words,List.append_assoc] using a.spell
  have tile : seg a.cuts.X l e = interior a.p := GapMid.seg_eq spell
  have tr := MiddlePhase.transport a.cuts.win.1.2.2.2.1.2.1.1 pl.le (Nat.le_add_right l _) eq.le
  change seg (output w) (a.cuts.raw+(l-a.cuts.pp)) (a.cuts.raw+(e-a.cuts.pp)) =
    seg a.cuts.X l e at tr
  have band := seg_sub (output w) lo.le hi.le
  rw [tr,tile] at band
  have pw := (WindowStream.pre_window s.val w.pre).1
  change seg (output w) w.q (stop w) = _ at pw
  rw [pw] at band
  exact LayoutReduction.tight_band12 (hyps s.val (by omega) (by decide) (by omega)).1 w.pre.2.1.1
    (fun h => w.pre.2.1.2.2.2 ((mem_root s.val).1 h)) r.hypotheses.1 _ ⟨10,band⟩

theorem two_original_of_unstripped (r : RealizedRow w true)
    (key : (r.kind, Budget.tuple r.b) ∈ ledger .p8Slack)
    {d M e : Wd m} (mid : r.a.cuts.middle = d++M++e)
    (p : r.a.p = ⟨r.a.cuts.left,d,M,e,[],r.a.cuts.right⟩) : twoOriginal r.a.cuts := by
  obtain ⟨pl,eq,lo,hi⟩ := interior_visible r key
  simp only [p,interior,List.append_nil,List.length_append] at pl eq lo hi
  unfold twoOriginal visible project ProductCuts.rawEnd
  simp only [mid,List.length_append]
  omega

end BurnsideOdd.TenRows.SlackRows
