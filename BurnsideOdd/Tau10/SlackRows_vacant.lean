import BurnsideOdd.Tau10.SlackRows_band
import BurnsideOdd.Tau10.SlackRows_scan
import BurnsideOdd.Tau10.SlackRows_guard

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private grid_gap from BurnsideOdd.Tau10.SlackRows_placement in
theorem first_protected (r : RealizedRow w true)
    (key : (r.kind,Budget.tuple r.b) ∈ ledger .p8Slack) (floor : 377≤n) (vac : r.a.middleHousing=0) :
    ∃ i∈grid w, r.a.firstSplit i=some (visible w (r.a.bd 1)) ∧
      seg r.a.cuts.X (readerMark r.a false i).lo (readerMark r.a false i).hi=w.mark ∧
      (readerMark r.a false i).hi ≤ (r.a.p.near++r.a.p.side₁).length := by
  obtain ⟨i,split,last,le,hi⟩ := four_consecutive r key floor vac
  have left : r.a.firstSplit i=some (visible w (r.a.bd 1)) := by
    exact (List.cons.inj split).1
  have right : r.a.firstSplit (i+1)=some (visible w (r.a.bd 2)) := by
    exact (List.cons.inj (List.cons.inj split).2).1
  have gap := grid_gap (w:=w) (show i < i+1 by omega)
  have gap' := grid_gap (w:=w) (show i < i+3 by omega)
  obtain ⟨rg,stop'⟩ := Finset.mem_filter.mp last
  have ig : i∈grid w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp rg; omega),by omega⟩
  have ok := raw_mark r ig le (by omega)
  refine ⟨i,ig,left,ok,?_⟩
  have begin := (by simpa using List.find?_some (show (r.a.ordered.map Span.hi).find? _=some _ from right) :
    start w (i+1)<visible w (r.a.bd 2) ∧ _).1
  have bd : r.a.bd 2=project r.a.cuts (r.a.p.near++r.a.p.side₁).length := by
    simp [Layout.bd,Spelling.words,List.take]
  rw [bd] at begin
  have a := (interior_visible r key).1
  change r.a.cuts.pp<r.a.p.near.length at a
  have inside : w.q≤start w (i+1) := by unfold start; omega
  change r.a.cuts.pp+(start w i-r.a.cuts.raw)+w.mark.length≤(r.a.p.near++r.a.p.side₁).length
  have plen : (r.a.p.near++r.a.p.side₁).length=r.a.p.near.length+r.a.p.side₁.length := List.length_append
  rw [plen] at begin ⊢
  unfold project visible at begin; omega

end BurnsideOdd.TenRows.SlackRows
