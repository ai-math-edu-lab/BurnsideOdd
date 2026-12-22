import BurnsideOdd.Tau10.UnpreparedAndEmpty_eprefix
import BurnsideOdd.Tau10.UnpreparedAndEmpty_anchor_site

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RankCtx RankR Ind S71 S71c S71d GapMid EqualityRows RowConstruction WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem empty_central (row : RealizedRow w true) (e : ℕ)
    (key : (row.kind,Budget.tuple row.b)=(.E,2-e,e,2,1,0,2+2*e))
    (slots : row.a.p=⟨row.a.cuts.left,[],[],row.a.cuts.middle,[],row.a.cuts.right⟩) :
    ∃ l∈grid w, ∃ t∈grid w,l<t ∧
      (start w l<row.a.bd 1 ∧ row.a.bd 1<start w l+w.mark.length) ∧
      (start w t<row.a.bd 5 ∧ row.a.bd 5<start w t+w.mark.length) ∧
      row.a.cuts.raw≤start w l ∧ start w t+w.mark.length≤row.a.cuts.rawEnd ∧
      chosenCut row.a l=cut row.a 1 ∧ chosenCut row.a t=cut row.a 5 := by
  have keys := key
  simp only [Budget.tuple,Prod.mk.injEq] at keys
  obtain ⟨_,fl,cl,ar,si,pe,mk⟩ := keys
  have cap := row.b.ends
  have ends : row.b.flanks+row.b.clips=2 := by omega
  have full : Full row.b := by unfold Full;omega
  have arms := congrArg (fun t : Tuple => t.2.2.1) row.counts
  have live := live_pair row.a (arms.symm.trans ar)
  have larm := live false
  have rarm := live true
  change cut row.a 0<cut row.a 1 at larm
  change cut row.a 5<cut row.a 6 at rarm
  have flat := slot_dead row.a 1 (by simp [Spelling.words]) (by simp [slots,Spelling.words])
  have sides := congrArg (fun q : Tuple => q.2.2.2.1) row.counts
  change row.b.sides=(row.a.slot 1).live+(row.a.slot 3).live at sides
  rw [flat] at sides
  have one : cut row.a 1=cut row.a 3 := by simp [cut,Layout.bd,slots,Spelling.words]
  have five : cut row.a 4=cut row.a 5 := by simp [cut,Layout.bd,slots,Spelling.words]
  have middle : cut row.a 3<cut row.a 4 := by
    change _=0+bit (cut row.a 3<cut row.a 4) at sides
    unfold bit at sides;split at sides <;> omega
  have ed : cut row.a 6≤stop w := by unfold cut visible;have := w.V.length;unfold stop;omega
  obtain ⟨l,el,xl⟩ := cut_cross row full 0 (by decide) larm (by change cut row.a 1<stop w;omega)
  obtain ⟨t,et,xt⟩ := cut_cross row full 3 (by decide) middle (by change cut row.a 4<stop w;omega)
  change chosenCut row.a l=cut row.a 1 at el
  change Cross w (cut row.a 1) l at xl
  rw [five] at et xt
  have ne : l≠t := by rintro rfl;omega
  have ord := cross_order xl xt (by omega) ne
  have sep := mark_spacing w ord
  have qs (i) : w.q≤start w i := by unfold start;omega
  have all {i c : ℕ} (h : Cross w (visible w c) i) : visible w c=c := by
    have z := qs i
    have e := (Finset.mem_filter.mp h.1).2
    obtain ⟨_,l,r⟩ := h
    unfold visible at l r ⊢;omega
  have v1 := all xl
  have v5 := all xt
  have l₀ := xl.2
  have t₀ := xt.2
  change start w l<visible w _ ∧ visible w _<_ at l₀
  change start w t<visible w _ ∧ visible w _<_ at t₀
  rw [v1] at l₀;rw [v5] at t₀
  obtain ⟨base,last⟩ := bd_ends row.a
  have lower : row.a.cuts.raw<row.a.bd 1 := by unfold cut at larm;rw [base] at larm;unfold visible at larm;omega
  have upper : row.a.bd 5<row.a.cuts.rawEnd := by unfold cut at rarm;rw [last] at rarm;unfold visible at rarm;omega
  refine ⟨l,xl.1,t,xt.1,ord,l₀,t₀,?_,?_,el,et⟩
  · by_cases nc : row.a.clipped false
    · change row.a.cuts.raw<w.q ∧ _ at nc;exact nc.1.le.trans (qs l)
    exact (Anchor.left_restores row full ends nc larm el xl (by omega)).1
  · by_cases nc : row.a.clipped true
    · change _ ∧ stop w<row.a.cuts.rawEnd at nc;exact (Finset.mem_filter.mp xt.1).2.trans nc.2.le
    exact (Anchor.right_restores row full ends nc rarm et xt (by omega)).1

end BurnsideOdd.TenRows.UnpreparedAndEmpty
