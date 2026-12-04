import BurnsideOdd.Sp12AZOnB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P Sp12W

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem retained_len (hn : 449 ≤ n) {A L D tail hq b : Wd m} {q pp : ℕ}
    (ov : OccAt (ctxR T) 63 A q hq) (hb : b ∈ (ctxR T).Root) (fb : FracPower b hq)
    (hA : A = L++D++tail) (qL : q < L.length) (ppL : pp ≤ L.length)
    (sh : S47.Short (ctxR T) 14 (seg A pp L.length))
    (sD : S47.Short (ctxR T) 12 D) (nr : ¬ ReadsInto (ctxR T) (L++D) tail) :
    q + hq.length - max q pp < 63*b.length := by
  have ew := ov.end_le
  have Al : A.length = L.length+D.length+tail.length := by rw [hA]; simp only [List.length_append]
  let e := q+hq.length
  have hseg : seg A q e = hq := by
    rw [L718.seg_eq_win, show e-q = hq.length by dsimp [e]; omega]; exact ov.win
  have fsub {i j : ℕ} (hi : q ≤ i) (hj : j ≤ e) : FracPower b (seg A i j) :=
    S47.frac_sub fb (hseg ▸ seg_sub A hi hj)
  let c1 := max q pp
  have pTop {j : ℕ} (hj : j ≤ e) (hjL : j ≤ L.length) (hc : c1 ≤ j) : j-c1 < 14*b.length := by
    have := sh b hb (seg A c1 j) (seg_sub A (le_max_right _ _) hjL) (fsub (le_max_left _ _) hj)
    rwa [GapMid.length_seg A hc (by omega)] at this
  have hD : seg A L.length (L.length+D.length) = D := GapMid.seg_eq hA
  have bp := (((hyps T (by omega) (by decide) (by omega)).1).root_primitive b hb).length_pos
  by_cases eL : e ≤ L.length
  · by_cases ce : c1 ≤ e
    · have := pTop le_rfl eL ce
      dsimp [c1, e] at this ce ⊢; omega
    · dsimp [c1, e] at ce ⊢; omega
  · have h1 := pTop (j:=L.length) (by omega) le_rfl (by dsimp [c1]; omega)
    by_cases eD : e ≤ L.length+D.length
    · have := sD b hb (seg A L.length e) (hD ▸ seg_sub A le_rfl eD) (fsub (by omega) le_rfl)
      rw [GapMid.length_seg A (by omega) (by omega)] at this
      dsimp [c1, e] at h1 this eL ⊢; omega
    · have h2 := sD b hb D (List.infix_refl _) (hD ▸ fsub (by omega) (by omega))
      have h3 := read_le T (U:=L++D) (by rw [hA]) ov (by simp only [List.length_append]; omega)
        hb fb nr
      simp only [List.length_append] at h3
      dsimp [c1, e] at h1 eL ⊢; omega

end BurnsideOdd.Sp12AZ
