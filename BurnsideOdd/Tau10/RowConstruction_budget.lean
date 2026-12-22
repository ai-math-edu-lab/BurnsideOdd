import BurnsideOdd.Tau10.RowConstruction_splits
import BurnsideOdd.Tau10.RowConstruction_housing

namespace BurnsideOdd.TenRows.RowConstruction

open Classical WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

noncomputable abbrev flanks := (a.flank false).live+(a.flank true).live

noncomputable abbrev clips := bit (a.clipped false)+bit (a.clipped true)

noncomputable abbrev arms := (a.arm false).live+(a.arm true).live

noncomputable abbrev sides := (a.slot 1).live+(a.slot 3).live

noncomputable abbrev periodic := (a.slot 2).live+(a.slot 4).live

theorem middle_counts (floor : 377 ≤ n) (p : Parents w a.p) :
    a.middleHousing = ((a.slot 2).marks w).card+((a.slot 4).marks w).card ∧
    a.middleHousing ≤ periodic a ∧ periodic a ≤ 1 := by
  have ord := frac_slot a floor 2 (by simp [Spelling.words]) p.ordinary
  have fwd := frac_slot a floor 4 (by simp [Spelling.words]) p.forward
  have upper (I : Span) : I.live ≤ 1 := by unfold Span.live bit; split <;> omega
  have lo := upper (a.slot 2)
  have hi := upper (a.slot 4)
  unfold Layout.middleHousing periodic
  rcases p.exclusive with nil | nil
  · have zero := slot_dead a 2 (by simp [Spelling.words]) nil
    have empty := Finset.card_eq_zero.mp (show ((a.slot 2).marks w).card=0 by omega)
    simp only [empty,Finset.empty_union,Finset.card_empty,Nat.zero_add,zero]
    exact ⟨trivial,fwd,hi⟩
  · have zero := slot_dead a 4 (by simp [Spelling.words]) nil
    have empty := Finset.card_eq_zero.mp (show ((a.slot 4).marks w).card=0 by omega)
    simp only [empty,Finset.union_empty,Finset.card_empty,Nat.add_zero,zero]
    exact ⟨trivial,ord,lo⟩

theorem tally (floor : 377 ≤ n) (p : Parents w a.p) (t : Trims a) :
    9+delta w = net t false+net t true+(terminal t false).card+(terminal t true).card+
      a.middleHousing+a.splits.card := by
  have h := whole_partition a
  let L := Layout.span (w:=w) a.cuts.s₀ a.cuts.raw
  let R := Layout.span (w:=w) a.cuts.rawEnd a.cuts.s₃
  change 9+delta w =
    ((a.flank false).marks w).card+( (L.marks w).card+(((a.arm false).marks w).card+
    (((a.slot 1).marks w).card+(((a.slot 2).marks w).card+(((a.slot 3).marks w).card+
    (((a.slot 4).marks w).card+(((a.arm true).marks w).card+((R.marks w).card+
    (((a.flank true).marks w).card+0)))))))))+a.splits.card at h
  obtain ⟨hl,hr⟩ := facing_empty a floor
  change L.marks w = ∅ at hl
  change R.marks w = ∅ at hr
  rw [side_slot a floor 1 (by simp [Spelling.words]) p.first,
    side_slot a floor 3 (by simp [Spelling.words]) p.second,hl,hr] at h
  simp only [Finset.card_empty,Nat.zero_add,Nat.add_zero] at h
  rw [terminal_card a t false,terminal_card a t true,(middle_counts a floor p).1]
  have := net_add_debit a t false
  have := net_add_debit a t true
  omega

theorem counts_basic : flanks a + clips a ≤ 2 ∧ clips a ≤ arms a ∧ arms a ≤ 2 ∧ sides a ≤ 2 := by
  have pos := w.pre.2.1.1.length_pos
  have window : w.q < stop w := by unfold stop; omega
  obtain ⟨b0,b6⟩ := bd_ends a
  have single (I : Span) : I.live ≤ 1 := by unfold Span.live bit; split <;> omega
  have ends (r : Bool) : (a.flank r).live+bit (a.clipped r) ≤ 1 := by
    by_cases cl : a.clipped r
    · simp [bit,cl,(clip_absent a r cl).1]
    · simpa only [bit,ite_eq_right cl,Nat.add_zero] using single (a.flank r)
  have clip (r : Bool) : bit (a.clipped r) ≤ (a.arm r).live := by
    by_cases cl : a.clipped r
    · simp only [bit,ite_eq_left cl]
      change 1 ≤ (if _ then 1 else 0)
      suffices ll : (a.arm r).lo < (a.arm r).hi by simp [ll]
      cases r <;> simp only [Layout.clipped,Bool.false_eq_true,ite_false,ite_true] at cl <;>
        simp only [Layout.arm,Layout.slot,Layout.span,Bool.false_eq_true,ite_false,ite_true,
          show 0+1=1 by decide,show 5+1=6 by decide,b0,b6,visible] <;> omega
    · simp [bit,cl]
  have := ends false; have := ends true
  have := clip false; have := clip true
  have := single (a.arm false); have := single (a.arm true)
  have := single (a.slot 1); have := single (a.slot 3)
  unfold flanks clips arms sides; omega

noncomputable def budget (floor : 377 ≤ n) (p : Parents w a.p) (t : Trims a) : Budget where
  flanks := flanks a
  clips := clips a
  arms := arms a
  sides := sides a
  periodic := periodic a
  marks := net t false+net t true
  ends := (counts_basic a).1
  clipArms := (counts_basic a).2.1
  armMax := (counts_basic a).2.2.1
  sideMax := (counts_basic a).2.2.2
  perMax := (middle_counts a floor p).2.2
  demand := by
    have tally := tally a floor p t
    have price := price a floor t
    have split := split_bound a
    have house := (middle_counts a floor p).2.1
    unfold flanks clips arms sides periodic at *
    omega

theorem inside_eq (l r : ℕ) : (Layout.span (w:=w) l r).marks w =
    Sp12D.inside (start w) w.mark.length 9 (max w.q l) (min (stop w) r) := by
  ext i
  change i ∈ (grid w).filter _ ↔ i ∈ (Finset.range (9+1)).filter _
  rw [Finset.mem_filter,Finset.mem_filter]
  change (i ∈ (Finset.range 10).filter _ ∧ visible w l ≤ start w i ∧ start w i+w.mark.length ≤ visible w r) ↔ _
  rw [Finset.mem_filter]
  unfold visible
  have pos := mark_pos w
  have begin : w.q ≤ start w i := by unfold start; omega
  simp only [Finset.mem_range]
  omega

theorem actual_arms (floor : 377 ≤ n) (p : Parents w a.p) (t : Trims a) :
    ActualArms w a.cuts (budget a floor p t) (a.bd 1) (a.bd 5) := by
  obtain ⟨b0,b6⟩ := bd_ends a
  have pos := w.pre.2.1.1.length_pos
  have width : w.q < stop w := by unfold stop; omega
  have live (l r : ℕ) : (Layout.span (w:=w) l r).live =
      bit (max w.q l < min (stop w) r) := by
    change (if visible w l < visible w r then 1 else 0) = _
    unfold visible bit; split_ifs <;> omega
  refine ⟨b0 ▸ bd_mono a (by decide : 0≤1),bd_mono a (by decide : 1≤5),
    b6 ▸ bd_mono a (by decide : 5≤6),?_,?_,?_,?_⟩
  · change (a.flank false).live+(a.flank true).live = _
    unfold Layout.flank; simp only [Bool.false_eq_true,ite_false,ite_true,live]
    change _ = (if w.q<a.cuts.s₀ then 1 else 0)+(if a.cuts.s₃<stop w then 1 else 0)
    unfold bit; split_ifs <;> omega
  · change clips a = _
    simp only [clips,bit,Layout.clipped,Bool.false_eq_true,ite_false,ite_true,stop]
  · change (a.arm false).live+(a.arm true).live = _
    simp only [Layout.arm,Layout.slot,Bool.false_eq_true,ite_true,ite_false,
      show 0+1=1 by decide,show 5+1=6 by decide,b0,b6,live]
    unfold bit stop; split_ifs <;> rfl
  · refine ⟨(debit t false).card+(debit t true).card,?_,?_⟩
    · have cost (r : Bool) : (debit t r).card ≤ bit (a.clipped r) := by
        by_cases cl : a.clipped r
        · have := terminal_one a floor t (terminal_read a floor t) r
          rw [terminal_card a t r] at this
          simp only [bit,ite_eq_left cl]; omega
        · simp [bit,debit,cl]
      exact Nat.add_le_add (cost false) (cost true)
    · have l := net_add_debit a t false
      have r := net_add_debit a t true
      simp only [Layout.arm,Layout.slot,Bool.false_eq_true,ite_false,ite_true,b0,b6,
        show 0+1=1 by decide,show 5+1=6 by decide,inside_eq] at l r
      change net t false+net t true+_ = (Sp12D.inside (start w) _ 9 _ _).card+
        (Sp12D.inside (start w) _ 9 _ _).card
      unfold stop at l r
      omega

end BurnsideOdd.TenRows.RowConstruction
