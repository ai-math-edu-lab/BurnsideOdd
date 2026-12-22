import BurnsideOdd.Tau10.RowAssembly_row

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem unprepared_data (r : RealizedRow w false) :
    UPlacement r.a r.trims ∧ UnpreparedSpelling r.a.cuts r.a.ops r.a.p := by
  have src := r.source
  cases h : r.kind <;> rw [h] at src
  · exact src.2
  all_goals simp at src

theorem tight_tally {p : Bool} (r : RealizedRow w p)
    (ends : r.b.flanks + r.b.clips = 2) (arms : r.b.arms = 2)
    (side : r.b.sides = 1) (per : r.b.periodic = 0)
    (marks : r.b.marks = 2+2*r.b.clips) :
    (terminal r.trims false).card + (terminal r.trims true).card = 1 + delta w ∧
    r.a.splits.card + 2*r.b.clips = 6 ∧ r.a.middleHousing = 0 := by
  have t := r.tally
  have pr := r.price
  have sp := r.splitBound
  have mid := r.housingBound
  rw [ends] at pr
  omega

theorem unprepared_tally (r : RealizedRow w false) :
    r.b.flanks + r.b.clips = 2 ∧ r.b.arms = 2 ∧ r.b.sides = 1 ∧
    r.b.periodic = 0 ∧ r.b.marks = 2+2*r.b.clips ∧
    (terminal r.trims false).card + (terminal r.trims true).card = 1 + delta w ∧
    r.a.splits.card + 2*r.b.clips = 6 ∧ r.a.middleHousing = 0 := by
  obtain ⟨side,per,marks⟩ := (show Caps false r.b from r.cap)
  have e := r.b.ends
  have a := r.b.armMax
  have d := r.b.demand
  have ends : r.b.flanks+r.b.clips = 2 := by omega
  have arms : r.b.arms = 2 := by omega
  have sides : r.b.sides = 1 := by omega
  have count : r.b.marks = 2+2*r.b.clips := by omega
  exact ⟨ends,arms,sides,per,count,tight_tally r ends arms sides per count⟩

theorem empty_data (r : RealizedRow w true) (e : ℕ)
    (key : (r.kind, Budget.tuple r.b) = (.E,2-e,e,2,1,0,2+2*e)) :
    PreparedSpelling r.a.cuts r.a.ops r.a.p true ∧
    (terminal r.trims false).card + (terminal r.trims true).card = 1 + delta w ∧
    r.a.splits.card + 2*e = 6 ∧ r.a.middleHousing = 0 := by
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,fl,cl,ar,si,pe,mk⟩ := key
  have h := r.source
  rw [kind] at h
  have cap := r.b.ends
  subst e
  exact ⟨h.2.2.2.2.2, tight_tally r (by omega) ar si pe mk⟩

theorem donor_receiver (r : RealizedRow w false) :
    ∃ d : Bool, UDonor r.a d ∧
      ((¬ r.a.clipped (!d) ∧ ((r.a.arm (!d)).marks w) = ∅) ∨
       (r.a.clipped (!d) ∧ ∃ i ∈ (r.a.arm (!d)).marks w,
         (∀ j ∈ (r.a.arm (!d)).marks w, if !d then i ≤ j else j ≤ i) ∧ untouched r.a (!d) i)) := by
  classical
  obtain ⟨anc,clip,unt,⟨d,orient⟩⟩ := (unprepared_data r).1
  refine ⟨d,?_,?_⟩
  · rcases orient with ⟨h,cap,_⟩ | ⟨h,cap,_⟩
    · exact anc d h cap
    · exact clip d h cap
  · have recv :=  orient.elim (fun h => h.2.2) (fun h => h.2.2)
    rcases recv with ⟨no,z⟩ | ⟨yes,two⟩
    · left
      exact ⟨no,Finset.card_eq_zero.mp (by simpa [net,debit,no] using z)⟩
    · exact Or.inr ⟨yes,unt _ yes two⟩

end

end BurnsideOdd.TenRows.UnpreparedAndEmpty
