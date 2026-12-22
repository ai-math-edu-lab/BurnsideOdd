import BurnsideOdd.Tau10.RowConstruction_price

namespace BurnsideOdd.TenRows.RowConstruction

open Classical WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

private theorem Partition.last_live {l r : ℕ} {ss : List Span} (p : Partition l ss r)
    (pos : l < r) : ∃ I ∈ ss, I.lo < I.hi ∧ I.hi = r := by
  induction p with
  | nil => omega
  | @cons l b e ss lb tail ih =>
    by_cases h : b < e
    · obtain ⟨I,mem,ok,eq⟩ := ih h
      exact ⟨I,List.mem_cons_of_mem _ mem,ok,eq⟩
    · have le {x y : ℕ} {ps} (c : Partition x ps y) : x ≤ y := by
        induction c with
        | nil => rfl
        | cons f _ ih => exact f.trans ih
      have := le tail
      exact ⟨_,List.mem_cons_self,by dsimp; omega,by dsimp; omega⟩

theorem split_cost : a.splits.card+1 ≤ a.ordered.length := by
  classical
  let cuts := (a.ordered.map Span.hi).toFinset
  have pos := w.pre.2.1.1.length_pos
  obtain ⟨I,inP,live,last⟩ := (partition a).last_live (by unfold stop; omega)
  have endMem : stop w ∈ cuts := List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨I,List.mem_filter.mpr ⟨inP,by simpa only [decide_eq_true_eq] using live⟩,last⟩)
  have chooseCut (i : ℕ) (h : i ∈ a.splits) :
      ∃ c ∈ cuts.erase (stop w), start w i < c ∧ c < start w i + w.mark.length := by
    obtain ⟨gi,has⟩ := Finset.mem_filter.mp h
    obtain ⟨I,ip,li,left,right⟩ := (split_iff a i).mp has
    have bound := (Finset.mem_filter.mp gi).2
    exact ⟨I.hi,Finset.mem_erase.mpr ⟨by omega,List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨I,List.mem_filter.mpr ⟨ip,by simpa only [decide_eq_true_eq] using li⟩,rfl⟩)⟩,left,right⟩
  let f (i : ℕ) := if h : i ∈ a.splits then (chooseCut i h).choose else 0
  have spec (i : ℕ) (h : i ∈ a.splits) :
      f i ∈ cuts.erase (stop w) ∧ start w i < f i ∧ f i < start w i + w.mark.length := by
    simpa only [f,dite_eq_left h] using (chooseCut i h).choose_spec
  have apart (i j : ℕ) (lt : i < j) : start w i + w.mark.length ≤ start w j := by
    have diff := Nat.mul_le_mul_right w.V.length (show i+1 ≤ j by omega)
    rw [Nat.add_mul,Nat.one_mul] at diff
    have lap := lap_length w
    unfold start; omega
  have card := Finset.card_le_card_of_injOn (s:=a.splits) (t:=cuts.erase (stop w)) f
    (fun i h => (spec i h).1) (by
      intro i hi j hj eq
      have pi := (spec i hi).2
      have pj := (spec j hj).2
      rcases lt_trichotomy i j with lt | h | gt
      · have := apart i j lt; omega
      · exact h
      · have := apart j i gt; omega)
  have ub : cuts.card ≤ a.ordered.length := by simpa [cuts] using (a.ordered.map Span.hi).toFinset_card_le
  have nonzero : 0 < cuts.card := Finset.card_pos.mpr ⟨_,endMem⟩
  rw [Finset.card_erase_of_mem endMem] at card
  omega

theorem split_bound : a.splits.card + (bit (a.clipped false)+bit (a.clipped true)) ≤
    (a.flank false).live+(a.flank true).live+1+
    ((a.arm false).live+(a.arm true).live)+((a.slot 1).live+(a.slot 3).live)+
    ((a.slot 2).live+(a.slot 4).live) := by
  have count (ss : List Span) :
      (ss.filter (fun I => I.lo < I.hi)).length = (ss.map Span.live).sum := by
    induction ss with
    | nil => rfl
    | cons I ss ih =>
      by_cases ok : I.lo < I.hi <;> simp [Span.live,bit,ok,ih,Nat.add_comm]
  have h := split_cost a
  unfold Layout.ordered at h
  rw [count] at h
  let L := Layout.span (w:=w) a.cuts.s₀ a.cuts.raw
  let R := Layout.span (w:=w) a.cuts.rawEnd a.cuts.s₃
  change a.splits.card+1 ≤ (a.flank false).live+(L.live+((a.arm false).live+
    ((a.slot 1).live+((a.slot 2).live+((a.slot 3).live+((a.slot 4).live+
    ((a.arm true).live+(R.live+((a.flank true).live+0))))))))) at h
  have bitMax (I : Span) : I.live ≤ 1 := by unfold Span.live bit; split <;> omega
  have ll : L.live + bit (a.clipped false) ≤ 1 := by
    by_cases c : a.clipped false
    · have gone : L.live=0 := (clip_absent a false c).2
      simp [bit,c,gone]
    · simpa only [bit,ite_eq_right c,Nat.add_zero] using bitMax L
  have rr : R.live + bit (a.clipped true) ≤ 1 := by
    by_cases c : a.clipped true
    · have gone : R.live=0 := (clip_absent a true c).2
      simp [bit,c,gone]
    · simpa only [bit,ite_eq_right c,Nat.add_zero] using bitMax R
  omega

end BurnsideOdd.TenRows.RowConstruction
