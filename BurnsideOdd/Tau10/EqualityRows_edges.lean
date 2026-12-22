import BurnsideOdd.Tau10.EqualityRows_count

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR S71d

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def facing (a : Layout w) (r : Bool) : Span :=
  if r then Layout.span (w:=w) a.cuts.rawEnd a.cuts.s₃ else Layout.span (w:=w) a.cuts.s₀ a.cuts.raw

private theorem bd0 (a : Layout w) : a.bd 0 = a.cuts.raw := by simp [Layout.bd,project]

private theorem bd6 (a : Layout w) : a.bd 6 = a.cuts.rawEnd := by
  have hx := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  change a.cuts.qq ≤ a.cuts.X.length at hx
  have size : (a.p.words.take 6).flatten.length = a.cuts.X.length := by
    rw [a.spell]
    rfl
  simp only [Layout.bd,project,size,Nat.min_eq_right hx,ProductCuts.rawEnd]

private def walk (w : WindowBranches.Window s) (x : ℕ) : List ℕ → List Span
  | [] => []
  | y::ys => Layout.span (w:=w) x y :: walk w y ys

private theorem pieces_walk (a : Layout w) : a.pieces = walk w w.q
    [a.cuts.s₀,a.bd 0,a.bd 1,a.bd 2,a.bd 3,a.bd 4,a.bd 5,a.bd 6,a.cuts.s₃,stop w] := by
  change [a.flank false,facing a false,a.slot 0,a.slot 1,a.slot 2,a.slot 3,a.slot 4,a.slot 5,
    facing a true,a.flank true] = _
  simp only [walk,Layout.flank,facing,Layout.slot,Bool.false_eq_true,ite_false,ite_true,bd0,bd6]
  rw [show 5+1=6 by decide,bd6]

private theorem reaches {l : List ℕ} {x : ℕ} (hx : visible w x < stop w) :
    ∃ I ∈ walk w x (l ++ [stop w]), I.lo < I.hi ∧ I.hi = stop w := by
  have base : w.q ≤ stop w := Nat.le_add_right ..
  have done' : visible w (stop w) = stop w := by simp [visible,base]
  induction l generalizing x with
  | nil =>
    exact ⟨_,List.mem_cons_self,by simpa [Layout.span,done'],done'⟩
  | cons y ys ih =>
    by_cases eq : visible w y = stop w
    · exact ⟨_,List.mem_cons_self,by simpa [Layout.span,eq],eq⟩
    · have hy : visible w y ≤ stop w := max_le base (min_le_right ..)
      obtain ⟨I,mem,h⟩ := ih (lt_of_le_of_ne hy eq)
      exact ⟨I,List.mem_cons_of_mem _ mem,h⟩

theorem last_boundary (a : Layout w) : stop w ∈ a.ordered.map Span.hi := by
  have pos := w.pre.2.1.1.length_pos
  have hq : visible w w.q < stop w := by simp [visible,stop]; omega
  obtain ⟨I,mem,h,eq⟩ := reaches (l:=[a.cuts.s₀,a.bd 0,a.bd 1,a.bd 2,a.bd 3,a.bd 4,a.bd 5,
      a.bd 6,a.cuts.s₃]) hq
  apply List.mem_map.mpr
  exact ⟨I,List.mem_filter.mpr ⟨by rwa [pieces_walk],decide_eq_true h⟩,eq⟩

private def ends (a : Layout w) := (a.ordered.map Span.hi).toFinset

private def used (a : Layout w) := insert (stop w) (a.splits.image (chosenCut a))

private theorem used_subset (a : Layout w) : used a ⊆ ends a := by
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | h
  · exact List.mem_toFinset.mpr (last_boundary a)
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact List.mem_toFinset.mpr (chosen_spec a hi).1

private theorem used_card (a : Layout w) : (used a).card = a.splits.card+1 := by
  have absent : stop w ∉ a.splits.image (chosenCut a) := by
    rintro h
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
    have := (chosen_spec a hi).2.2.2
    omega
  rw [used,Finset.card_insert_of_notMem absent,Finset.card_image_of_injOn (chosen_injective a)]

private theorem length_cons (I : Span) (l : List Span) :
    ((I::l).filter (fun u => decide (u.lo<u.hi))).length =
    I.live + (l.filter (fun u => decide (u.lo<u.hi))).length := by
  by_cases h : I.lo<I.hi <;> simp [h,Span.live,bit,Nat.add_comm]

theorem ordered_length {p} (r : RealizedRow w p) : r.a.ordered.length =
    r.b.flanks + r.b.arms + r.b.sides + r.b.periodic +
      (facing r.a false).live + (facing r.a true).live := by
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  change (([r.a.flank false,facing r.a false,r.a.arm false,r.a.slot 1,r.a.slot 2,
    r.a.slot 3,r.a.slot 4,r.a.arm true,facing r.a true,r.a.flank true] : List Span).filter
    (fun u => decide (u.lo<u.hi))).length = _
  simp only [length_cons,List.filter_nil,List.length_nil]
  omega

private theorem end_limit (a : Layout w) (d : Bool) :
    (facing a d).live + bit (a.clipped d) ≤ 1 := by
  by_cases hc : a.clipped d
  · cases d <;> simp [Layout.clipped] at hc
    · simp [facing,Layout.span,Span.live,visible,bit,Layout.clipped,hc]
      have raw := hc.1
      omega
    · have h := a.endSide
      simp [facing,Layout.span,Span.live,visible,bit,Layout.clipped,hc]
      omega
  · simp only [bit,hc,ite_false,Nat.add_zero]
    unfold Span.live bit
    split <;> decide

theorem facing_equality {p} (r : RealizedRow w p) (full : Full r.b) :
    (∀ d, (facing r.a d).live+bit (r.a.clipped d)=1) ∧
    r.a.ordered.length = r.a.splits.card+1 := by
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have h := (saturated r full).2.2
  have len := ordered_length r
  have lo := Finset.card_le_card (used_subset r.a)
  have hi : (ends r.a).card ≤ r.a.ordered.length := by
    simpa [ends] using (List.toFinset_card_le (r.a.ordered.map Span.hi))
  rw [used_card] at lo
  have left := end_limit r.a false
  have right := end_limit r.a true
  exact ⟨fun d => by cases d <;> omega,by omega⟩

theorem boundary_label {p} (r : RealizedRow w p) (full : Full r.b)
    {I : Span} (piece : I ∈ r.a.ordered) (inside : I.hi < stop w) :
    ∃! i, i ∈ r.a.splits ∧ chosenCut r.a i = I.hi := by
  have hi : (ends r.a).card ≤ r.a.ordered.length := by
    simpa [ends] using (List.toFinset_card_le (r.a.ordered.map Span.hi))
  have eq : used r.a = ends r.a := Finset.eq_of_subset_of_card_le (used_subset _) (by
    rw [used_card,←(facing_equality r full).2]; exact hi)
  have mem : I.hi ∈ ends r.a := List.mem_toFinset.mpr (List.mem_map_of_mem piece)
  rw [←eq] at mem
  have h := (Finset.mem_insert.mp mem).resolve_left (Nat.ne_of_lt inside)
  obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp h
  exact ⟨i,⟨hi,ei⟩,fun j hj => chosen_injective _ hj.1 hi (hj.2.trans ei.symm)⟩

end

end BurnsideOdd.TenRows.EqualityRows
