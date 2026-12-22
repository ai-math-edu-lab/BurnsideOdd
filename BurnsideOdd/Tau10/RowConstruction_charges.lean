import BurnsideOdd.Tau10.RowConstruction_grid

namespace BurnsideOdd.TenRows.RowConstruction

open WindowBranches RankCtx RankR Ind S71 S71c S71d GapMid RunCls Sp12C Sp12E

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem entry_bound {r inner : Bool} {d : ℕ} (h : a.entry r inner d) :
    d ≤ (a.arm r).size := by
  obtain ⟨_,P,u,_,_,_,eq,_⟩ := h
  omega

theorem longest_exists (r inner : Bool) : ∃ d, a.longest r inner d := by
  classical
  let N := (a.arm r).size
  let valid := fun d => d = 0 ∨ a.entry r inner d
  let d := Nat.findGreatest valid N
  refine ⟨d,Nat.findGreatest_spec (P:=valid) (Nat.zero_le N) (Or.inl rfl),?_⟩
  intro j h
  exact Nat.le_findGreatest (entry_bound a h) (Or.inr h)

theorem trims_exist : Nonempty (Trims a) := by
  classical
  choose d spec using longest_exists a
  refine ⟨⟨fun r => if a.clipped r then d r false else 0,
    fun r => if a.clipped r then d r true else 0, ?_, ?_, ?_⟩⟩
  · intro r h; simpa [h] using spec r false
  · intro r h; simpa [h] using spec r true
  · intro r h; simp [h]

theorem fraction_housing (floor : 377 ≤ n) {lo hi : ℕ} (l : w.q ≤ lo) (h : hi ≤ stop w)
    (frac : ∃ b ∈ (ctxR s.val).Root, FracPower b (seg (output w) lo hi)) :
    (housed w lo hi).card ≤ 1 := by
  have data := w.pre.2.2.1
  have first : 10*(w.a₀++w.a₁).length ≤ w.mark.length := by
    have hm : 10 ≤ w.mm := data.2.2.1
    have le := Nat.mul_le_mul_right (w.a₀++w.a₁).length hm
    change _ ≤ (w0 _ _ _).length
    rw [Sp12D.w0_length]; omega
  have step (i j : ℕ) (ij : i < j) : start w i + w.V.length ≤ start w j := by
    have le := Nat.mul_le_mul_right w.V.length (show i+1 ≤ j by omega)
    simp only [Nat.add_mul,Nat.one_mul] at le
    unfold start; omega
  have impossible (i j : ℕ) (ij : i < j) (li : lo ≤ start w i) (rj : start w j + w.mark.length ≤ hi) : False := by
    have next := step i j ij
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    have short := frac_short s.val ax w.pre.2.1 data (window_segment w).1 l (by omega : lo ≤ hi)
      h (window_segment w).2 frac
    omega
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨_,li,ri⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,lj,rj⟩ := Finset.mem_filter.mp hj
  rcases lt_trichotomy i j with ij | ij | ji
  · exact (impossible i j ij li rj).elim
  · exact ij
  · exact (impossible j i ji lj ri).elim

theorem charges_incompatible (floor : 377 ≤ n) (t : Trims a) (nine : delta w = 0)
    (reads : ∀ r i, i ∈ terminal t r → ∃ root ∈ (ctxR s.val).Root,
      FracPower root (if r then seg (output w) (start w i) (stop w)
        else seg (output w) w.q (start w i + w.mark.length))) :
    ¬ ((terminal t false).Nonempty ∧ (terminal t true).Nonempty) := by
  rintro ⟨⟨i,li⟩,⟨j,rj⟩⟩
  have member {r i} (h : i ∈ terminal t r) : i ∈ grid w := by
    rcases Finset.mem_union.mp h with d | f
    · unfold debit at d
      split at d
      · exact (Finset.mem_filter.mp d).1
      · simp at d
    · exact (Finset.mem_filter.mp f).1
  have fit := (Finset.mem_filter.mp (member li)).2
  have jlt := member rj
  rw [grid_eq,nine] at jlt
  have jb : j ≤ 8 := by have := Finset.mem_range.mp jlt; omega
  have mul := Nat.mul_le_mul_right w.V.length jb
  apply Sp12D.twoEnd_contra s.val (by decide) floor w.pre.2.1 w.pre.2.2.1 (N:=10)
    (by decide) (window_segment w).1 (window_segment w).2 (x:=start w i+w.mark.length)
    (by change w.q + w.kr % w.V.length + w.mark.length ≤ _; unfold start; omega) fit (reads false i li) (y:=start w j) ?_ (reads true j rj)
  change w.q+w.kr%w.V.length+j*w.V.length ≤ w.q+w.kr%w.V.length+8*w.V.length
  omega

theorem terminal_one (floor : 377 ≤ n) (t : Trims a)
    (reads : ∀ r i, i ∈ terminal t r → ∃ root ∈ (ctxR s.val).Root,
      FracPower root (if r then seg (output w) (start w i) (stop w)
        else seg (output w) w.q (start w i + w.mark.length))) :
    ∀ r, (terminal t r).card ≤ 1 := by
  intro r
  have member {j} (h : j ∈ terminal t r) : j ∈ grid w := by
    rcases Finset.mem_union.mp h with d | f
    · unfold debit at d
      split at d
      · exact (Finset.mem_filter.mp d).1
      · simp at d
    · exact (Finset.mem_filter.mp f).1
  have unique (i j : ℕ) (ij : i < j) (hi : i ∈ terminal t r) (hj : j ∈ terminal t r) : False := by
    have gi := member hi
    have gj := member hj
    have fi := (Finset.mem_filter.mp gi).2
    have fj := (Finset.mem_filter.mp gj).2
    have qi : w.q ≤ start w i := by unfold start; omega
    have qj : w.q ≤ start w j := by unfold start; omega
    have next : start w i ≤ start w j := by
      have h := Nat.mul_le_mul_right w.V.length ij.le
      unfold start; omega
    cases r
    · have one := fraction_housing (w:=w) floor le_rfl fj (reads false j hj)
      exact (Nat.ne_of_lt ij) (Finset.card_le_one.mp one i
        (Finset.mem_filter.mpr ⟨gi,qi,by omega⟩) j (Finset.mem_filter.mpr ⟨gj,qj,le_rfl⟩))
    · have one := fraction_housing (w:=w) floor qi le_rfl (reads true i hi)
      exact (Nat.ne_of_lt ij) (Finset.card_le_one.mp one i
        (Finset.mem_filter.mpr ⟨gi,le_rfl,fi⟩) j (Finset.mem_filter.mpr ⟨gj,next,fj⟩))
  apply Finset.card_le_one.mpr
  intro i hi j hj
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (unique i j lt hi hj).elim
  · exact eq
  · exact (unique j i gt hj hi).elim

end BurnsideOdd.TenRows.RowConstruction
