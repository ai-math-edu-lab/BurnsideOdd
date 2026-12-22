import BurnsideOdd.Tau10.RowConstruction_clipped

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

noncomputable def offset (r : Bool) (i : ℕ) := if r then (a.arm r).hi-(start w i+w.mark.length)
  else start w i-(a.arm r).lo

theorem mark_coords (r : Bool) {i : ℕ} (h : i ∈ (a.arm r).marks w) :
    (readerMark a r i).lo=a.armOrigin r+offset a r i ∧
    (readerMark a r i).hi=(readerMark a r i).lo+w.mark.length ∧
    offset a r i+w.mark.length ≤ (a.arm r).size := by
  obtain ⟨_,l,e⟩ := Finset.mem_filter.mp h
  have pos := mark_pos w
  obtain ⟨b0,b6⟩ := bd_ends a
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have qe := a.cuts.win.1.2.2.2.1.2.1.1.2.2.2.1
  have ord := arm_order a r
  cases r
  · have begin : a.cuts.raw ≤ (a.arm false).lo := by
      change a.cuts.raw ≤ visible w (a.bd 0); rw [b0]
      change visible w (a.bd 0) ≤ _ at l; rw [b0] at l
      change _ ≤ visible w _ at e
      unfold visible at *; omega
    simp only [readerMark,Layout.armOrigin,offset,Bool.false_eq_true,ite_false,Span.size]
    refine ⟨?_,?_,?_⟩ <;> first | trivial | omega
  · have begin : a.cuts.raw ≤ start w i ∧ (a.arm true).hi ≤ a.cuts.rawEnd := by
      have q := bd_mono a (by decide : 0≤5)
      rw [b0] at q
      change visible w (a.bd 5) ≤ _ at l; change _ ≤ visible w (a.bd 6) at e
      change _ ∧ visible w (a.bd 6) ≤ _
      rw [b6] at e ⊢; unfold visible at *; omega
    have raw := begin.1
    have endp := begin.2
    unfold ProductCuts.rawEnd at endp
    simp only [readerMark,Layout.armOrigin,offset,ite_true,Span.size]
    refine ⟨?_,?_,?_⟩ <;> first | trivial | omega

theorem charged_of_cover {t : Trims a} {r i} (cl : a.clipped r) (hi : i ∈ (a.arm r).marks w)
    (reach : offset a r i+w.mark.length ≤ t.outer r) : i ∈ debit t r := by
  rw [debit,ite_eq_left cl]
  obtain ⟨g,l,e⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  cases r <;> simp only [Layout.outerSpan,offset,Bool.false_eq_true,ite_false,ite_true] at reach ⊢ <;>
    exact ⟨g,by omega,by omega⟩

theorem innermost_clear (floor : 377 ≤ n) (tight : Tight s.val w.V) (t : Trims a) (r : Bool)
    (cl : a.clipped r) (nil : t.inner r=0) (two : 2 ≤ net t r) :
    ∃ i ∈ (a.arm r).marks w,
      (∀ j ∈ (a.arm r).marks w, if r then i ≤ j else j ≤ i) ∧ untouched a r i := by
  let M := (a.arm r).marks w
  have cnt := net_add_debit a t r
  change net t r + (debit t r).card = M.card at cnt
  have nonempty : M.Nonempty := Finset.card_pos.mp (by omega)
  let i := if r then M.min' nonempty else M.max' nonempty
  have mem : i ∈ M := by cases r <;> simp [i,Finset.min'_mem,Finset.max'_mem]
  have last (j : ℕ) (h : j ∈ M) : if r then i ≤ j else j ≤ i := by
    cases r <;> simp only [i,Bool.false_eq_true,ite_false,ite_true]
    · exact Finset.le_max' _ _ h
    · exact Finset.min'_le _ _ h
  refine ⟨i,mem,last,?_⟩
  have spatial {j l : ℕ} (lt : j<l) : start w j+w.mark.length ≤ start w l := by
    have := start_mono w (show j+1 ≤ l by omega)
    rw [start_step] at this; have := lap_length w; omega
  have prior (j) (h : j ∈ M) (ne : j≠i) : offset a r j+w.mark.length ≤ offset a r i := by
    have order := last j h
    have ji := (Finset.mem_filter.mp h).2
    have ii := (Finset.mem_filter.mp mem).2
    cases r <;> simp only [offset,Bool.false_eq_true,ite_false,ite_true] at order ⊢
    · have := spatial (show j < i by omega); omega
    · have := spatial (show i < j by omega); omega
  intro f P u S occ
  by_contra! hit
  let O := a.armOrigin r
  let E := O+(a.arm r).size
  obtain ⟨startEq,finEq,size⟩ := mark_coords a r mem
  change (readerMark a r i).lo=O+offset a r i at startEq
  obtain ⟨g,lo,hi⟩ := Finset.mem_filter.mp mem
  have pos := mark_pos w
  have live : (a.arm r).lo < (a.arm r).hi := by omega
  have before : P.length<E := by dsimp only [E]; omega
  have after : O<P.length+u.length := by omega
  have ends : P.length+u.length<E := by
    by_contra! beyond
    let d := min E (P.length+u.length)-max O P.length
    have entry : a.entry r true d := ⟨f,P,u,S,occ,⟨before,beyond⟩,rfl,by dsimp [d,E,O] at *; omega⟩
    have := (t.maxInner r cl).2 d entry
    dsimp only [d] at this; omega
  have enters : P.length ≤ O := by
    by_contra! inside
    have sh := oriented_band a floor tight r f live
    obtain ⟨b,hb,fu,big⟩ := occ.2.2
    have sub : u <:+: seg (if f then a.operand r else a.rawWord r) O E := by
      rw [← GapMid.seg_eq occ.1]; exact seg_sub _ inside.le ends.le
    exact (Nat.not_lt_of_ge big) (sh b hb _ sub fu)
  let d := min E (P.length+u.length)-max O P.length
  have ent : a.entry r false d := ⟨f,P,u,S,occ,⟨enters,after⟩,rfl,by dsimp [d,E,O] at *; omega⟩
  have maxO := (t.maxOuter r cl).2 d ent
  have reached : offset a r i ≤ t.outer r := by dsimp only [d] at maxO; omega
  have subset : M.erase i ⊆ debit t r := by
    intro j hj
    obtain ⟨ne,mj⟩ := Finset.mem_erase.mp hj
    exact charged_of_cover a cl mj ((prior j mj ne).trans reached)
  have bound := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem mem] at bound
  omega

end BurnsideOdd.TenRows.RowConstruction
