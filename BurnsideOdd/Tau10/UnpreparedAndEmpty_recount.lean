import BurnsideOdd.Tau10.UnpreparedAndEmpty_translated
import BurnsideOdd.Tau10.UnpreparedAndEmpty_grid

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open Classical RowConstruction WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem unused_cost {c : ℕ} (mem : c ∈ a.ordered.map Span.hi) (inside : c < stop w)
    (unused : ∀ i, ¬ (start w i < c ∧ c < start w i + w.mark.length)) :
    a.splits.card+2 ≤ a.ordered.length := by
  classical
  let cuts := (a.ordered.map Span.hi).toFinset
  have last : ∀ {l r : ℕ} {ss : List Span}, Partition l ss r → l < r →
      ∃ I ∈ ss, I.lo < I.hi ∧ I.hi = r := by
    intro l r ss part
    induction part with
    | nil => omega
    | @cons l b e ss lb tail ih =>
      intro le
      by_cases h : b<e
      · obtain ⟨I,hm,p,last⟩ := ih h
        exact ⟨_,List.mem_cons_of_mem _ hm,p,last⟩
      · have ord {x y : ℕ} {ps} (p : Partition x ps y) : x ≤ y := by
          induction p with
          | nil => rfl
          | cons h _ ih => exact h.trans ih
        have := ord tail
        exact ⟨_,List.mem_cons_self,by dsimp; omega,by dsimp; omega⟩
  have pos := w.pre.2.1.1.length_pos
  obtain ⟨I,ip,li,eq⟩ := last (partition a) (by unfold stop; omega)
  have ends : stop w ∈ cuts := List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨I,List.mem_filter.mpr ⟨ip,by simpa using li⟩,eq⟩)
  have cp : c ∈ cuts.erase (stop w) := Finset.mem_erase.mpr ⟨inside.ne,List.mem_toFinset.mpr mem⟩
  let S := ((cuts.erase (stop w)).erase c).image some
  have sub : a.splits.image a.firstSplit ⊆ S := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨gi,has⟩ := Finset.mem_filter.mp hi
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp has
    have found := List.find?_some (show _ = some d from hd)
    have strict : start w i < d ∧ d < start w i + w.mark.length := by simpa using found
    have dmem : d ∈ a.ordered.map Span.hi := List.mem_of_find?_eq_some hd
    have bound := (Finset.mem_filter.mp gi).2
    exact Finset.mem_image.mpr ⟨d,Finset.mem_erase.mpr ⟨fun eq => unused i (eq ▸ strict),
      Finset.mem_erase.mpr ⟨by omega,List.mem_toFinset.mpr dmem⟩⟩,hd.symm⟩
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (split_injective a)] at card
  have lim : S.card ≤ ((cuts.erase (stop w)).erase c).card := Finset.card_image_le
  rw [Finset.card_erase_of_mem cp,Finset.card_erase_of_mem ends] at lim
  have cpos := Finset.card_pos.mpr ⟨_,cp⟩
  rw [Finset.card_erase_of_mem ends] at cpos
  have len : cuts.card ≤ a.ordered.length := by simpa [cuts] using (a.ordered.map Span.hi).toFinset_card_le
  omega

theorem unused_bound {c : ℕ} (mem : c ∈ a.ordered.map Span.hi) (inside : c < stop w)
    (unused : ∀ i, ¬ (start w i < c ∧ c < start w i + w.mark.length)) : a.splits.card + (bit (a.clipped false)+bit (a.clipped true)) ≤
    (a.flank false).live+(a.flank true).live+
    ((a.arm false).live+(a.arm true).live)+((a.slot 1).live+(a.slot 3).live)+
    ((a.slot 2).live+(a.slot 4).live) := by
  have count (ss : List Span) :
      (ss.filter (fun I => I.lo < I.hi)).length = (ss.map Span.live).sum := by
    induction ss with
    | nil => rfl
    | cons I ss ih =>
      by_cases ok : I.lo < I.hi <;> simp [Span.live,bit,ok,ih,Nat.add_comm]
  have h := unused_cost a mem inside unused
  unfold Layout.ordered at h
  rw [count] at h
  let L := Layout.span (w:=w) a.cuts.s₀ a.cuts.raw
  let R := Layout.span (w:=w) a.cuts.rawEnd a.cuts.s₃
  change a.splits.card+2 ≤ (a.flank false).live+(L.live+((a.arm false).live+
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

theorem empty_recount (floor : 377 ≤ n) (sp : PreparedSpelling a.cuts a.ops a.p true)
    (t : Trims a) {c : ℕ} (mem : c ∈ a.ordered.map Span.hi) (inside : c < stop w)
    (unused : ∀ i, ¬ (start w i < c ∧ c < start w i + w.mark.length)) :
    3+2*clips a ≤ net t false+net t true := by
  let par := parents_p floor sp
  have count := tally a floor par t
  have cost := price a floor t
  have split := unused_bound a mem inside unused
  have mh := (middle_counts a floor par).2.1
  have ⟨side,per⟩ := empty4_counts a sp
  have basic := counts_basic a
  unfold flanks clips arms sides periodic at *
  omega

end BurnsideOdd.TenRows.UnpreparedAndEmpty
