import BurnsideOdd.Tau10.RowConstruction_guards
import BurnsideOdd.Tau10.RowConstruction_donor

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem four_at_arm (floor : 377 ≤ n) (r : Bool) (many : 2 < ((a.arm r).marks w).card) :
    ∃ j, j+3 ∈ grid w ∧ a.cuts.raw ≤ start w j ∧
      start w (j+3)+w.mark.length ≤ a.cuts.rawEnd ∧
      (if r then j+1 else j+2) ∈ (a.arm r).marks w := by
  obtain ⟨i,gi,l,h⟩ := mark_span (a.arm r) 2 many
  obtain ⟨g,hg,gl,gh⟩ := raw_four w floor a.cuts
  have gg : g+3 ∈ grid w := by rw [grid_eq,Finset.mem_range]; omega
  have down {x y : ℕ} (hy : y ∈ grid w) (le : x ≤ y) : x ∈ grid w := by
    rw [grid_eq,Finset.mem_range] at *; omega
  have upper (j : ℕ) : w.q ≤ start w j := by unfold start; omega
  have pos := mark_pos w
  have vp := w.pre.2.1.1.length_pos
  have ib := (Finset.mem_filter.mp gi).2
  obtain ⟨b0,b6⟩ := bd_ends a
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
  · let j := min i g
    have ji : j ≤ i := Nat.min_le_left _ _
    have jg : j ≤ g := Nat.min_le_right _ _
    have near : a.cuts.raw ≤ start w i := by
      change visible w (a.bd 0) ≤ start w i at l
      rw [b0] at l; unfold visible at l
      have glim := (Finset.mem_filter.mp gg).2
      have := start_mono w (show g ≤ g+3 by omega); omega
    have left : a.cuts.raw ≤ start w j := by
      rcases min_cases i g with ⟨e,_⟩|⟨e,_⟩ <;> dsimp [j] <;> rw [e] <;> assumption
    have gj := down gg (show j+3 ≤ g+3 by omega)
    have last := start_mono w (show j+3 ≤ g+3 by omega)
    have mid := start_mono w (show j+2 ≤ i+2 by omega)
    refine ⟨j,gj,left,by omega,Finset.mem_filter.mpr ⟨down gj (by simp),?_,by omega⟩⟩
    change visible w (a.bd 0) ≤ start w (j+2)
    rw [b0]
    have := start_mono w (show j ≤ j+2 by omega)
    have := upper (j+2); unfold visible; omega
  · let j := max (i-1) g
    have ij : i-1 ≤ j := Nat.le_max_left ..
    have gj : g ≤ j := Nat.le_max_right ..
    have left := start_mono w gj
    change start w (i+2)+w.mark.length ≤ visible w (a.bd 6) at h
    rw [b6] at h
    have endi : start w (i+2)+w.mark.length ≤ a.cuts.rawEnd := by
      have := upper (i+2); unfold visible at h; omega
    obtain ⟨last,rr,mid⟩ : j+3 ∈ grid w ∧ start w (j+3)+w.mark.length ≤ a.cuts.rawEnd ∧
        start w (j+1)+w.mark.length ≤ stop w := by
      by_cases cmp : i-1 ≤ g
      · have eq : j=g := Nat.max_eq_right cmp
        rw [eq]; exact ⟨gg,gh,(Finset.mem_filter.mp (down gg (by omega : g + 1 ≤ g + 3))).2⟩
      · have eq : j=i-1 := Nat.max_eq_left (by omega)
        have fin : j+3=i+2 := by omega
        exact ⟨fin ▸ gi,fin ▸ endi,(Finset.mem_filter.mp (down gi (by omega : j + 1 ≤ i + 2))).2⟩
    have ll := start_mono w (show i ≤ j+1 by omega)
    have qq := start_mono w (show j+1 ≤ j+3 by omega)
    refine ⟨j,last,by omega,rr,Finset.mem_filter.mpr ⟨down last (by simp),by simpa using l.trans ll,?_⟩⟩
    change start w (j+1)+w.mark.length ≤ visible w (a.bd 6)
    rw [b6]; unfold visible; omega

include s in
theorem flipped_seg (W : Wd m) {x y : ℕ} (xy : x ≤ y) (endp : y ≤ W.length) :
    seg (FreeGroup.invRev W) (W.length-y) (W.length-x) = FreeGroup.invRev (seg W x y) := by
  have h := LayLarge.seg_winv (ctxR s.val).inv W (i:=W.length-y) (j:=W.length-x) (by omega) (by omega)
  simpa only [ctxR_winv,show W.length-(W.length-x)=x by omega,
    show W.length-(W.length-y)=y by omega] using h

end BurnsideOdd.TenRows.RowConstruction
