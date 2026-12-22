import BurnsideOdd.Tau10.RowConstruction_terminal

namespace BurnsideOdd.TenRows.RowConstruction

open Classical

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem live_of_mark {I : Span} {i : ℕ} (h : i ∈ I.marks w) : I.live = 1 := by
  have h' := (Finset.mem_filter.mp h).2
  have pos := mark_pos w
  exact ite_eq_left (by omega)

theorem debit_subset (t : Trims a) (r : Bool) : debit t r ⊆ (a.arm r).marks w := by
  intro i h
  unfold debit at h
  split at h
  next clip =>
    obtain ⟨grid,lo,hi⟩ := Finset.mem_filter.mp h
    have maxO := (t.maxOuter r clip).1
    have bound : t.outer r ≤ (a.arm r).size := maxO.elim (fun e => e ▸ Nat.zero_le _) (entry_bound a)
    unfold Span.size at bound
    have ord := arm_order a r
    apply Finset.mem_filter.mpr
    refine ⟨grid,?_⟩
    cases r <;> simp only [Layout.outerSpan,Bool.false_eq_true,ite_false,ite_true] at lo hi <;> constructor <;> omega
  next => simp at h

theorem net_add_debit (t : Trims a) (r : Bool) :
    net t r + (debit t r).card = ((a.arm r).marks w).card :=
  Nat.sub_add_cancel (Finset.card_le_card (debit_subset a t r))

theorem clip_absent (r : Bool) (cl : a.clipped r) :
    (a.flank r).live = 0 ∧
    (if r then Layout.span (w:=w) a.cuts.rawEnd a.cuts.s₃
      else Layout.span (w:=w) a.cuts.s₀ a.cuts.raw).live = 0 := by
  have l : a.cuts.s₀ ≤ a.cuts.raw := by unfold ProductCuts.raw; omega
  have h := a.endSide
  have lim : w.q ≤ stop w := by unfold stop; omega
  cases r <;> simp only [Layout.clipped,Bool.false_eq_true,ite_false,ite_true] at cl ⊢ <;>
    simp only [Span.live,bit,Layout.flank,Layout.span,visible,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> apply ite_eq_right <;> omega

theorem terminal_card (t : Trims a) (r : Bool) :
    (terminal t r).card = (debit t r).card + ((a.flank r).marks w).card := by
  classical
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro i h f
  by_cases c : a.clipped r
  · have := (clip_absent a r c).1
    have := live_of_mark f
    omega
  · simp [debit,c] at h

theorem price (floor : 377 ≤ n) (t : Trims a) :
    (terminal t false).card + (terminal t true).card ≤
      min 1 ((a.flank false).live + (a.flank true).live +
        (bit (a.clipped false)+bit (a.clipped true))) + delta w := by
  classical
  have reads := terminal_read a floor t
  have one := terminal_one a floor t reads
  have l := one false
  have r := one true
  have cost (i : Bool) : (terminal t i).card ≤ (a.flank i).live+bit (a.clipped i) := by
    by_cases pos : (terminal t i).Nonempty
    · obtain ⟨j,h⟩ := pos
      rcases Finset.mem_union.mp h with d | f
      · by_cases c : a.clipped i
        · simp only [bit,c,ite_true]; have := one i; omega
        · simp [debit,c] at d
      · rw [live_of_mark f]; have := one i; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp pos]; simp
  have lc := cost false
  have rc := cost true
  by_cases nine : delta w = 0
  · have ex := charges_incompatible a floor t nine reads
    simp only [← Finset.card_pos] at ex
    omega
  · omega

end BurnsideOdd.TenRows.RowConstruction
