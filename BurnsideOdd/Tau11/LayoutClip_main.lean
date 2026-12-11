import BurnsideOdd.Tau11.LayoutClip_left
import BurnsideOdd.Tau11.LayoutClip_right

namespace BurnsideOdd.LayoutClip
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts LayoutOrdinary

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem ms_mono {a b : ℕ} (h : a ≤ b) : markStart w a ≤ markStart w b := by
  simp only [markStart]
  have := Nat.mul_le_mul_right w.V.length h
  omega

theorem left_count {c : LayoutCuts.Seam g A B} {j : ℕ} (pa : PosAt c j) :
    (Sp12D.inside (markStart w) w.mark.length 10 (max g.raw w.q) (rawCut g c.l)).card ≤ j := by
  obtain ⟨_,_,_,_,sp0,_⟩ := pa
  refine le_trans (Finset.card_le_card (t := Finset.range j) ?_) (by simp)
  intro i hi
  simp only [Sp12D.inside, Finset.mem_filter, Finset.mem_range] at hi ⊢
  obtain ⟨_, _, h2⟩ := hi
  by_contra hij
  have := ms_mono (w := w) (show j ≤ i by omega)
  omega

theorem right_fit {c : LayoutCuts.Seam g A B} {j : ℕ} (pa : PosAt c j)
    (cnt : 1 ≤ (Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd)).card) :
    markStart w (j+5) + w.mark.length ≤ w.q+11*w.V.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,sp4⟩ := pa
  have ne : (Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd)).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := ne
  simp only [Sp12D.inside, Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨_, h1, h2⟩ := hi
  have hji : j + 5 ≤ i := by
    by_contra hij
    have := ms_mono (w := w) (show i ≤ j+4 by omega)
    omega
  have := ms_mono (w := w) hji
  have := min_le_left (w.q+11*w.V.length) g.rawEnd
  omega

theorem right_three {c : LayoutCuts.Seam g A B} {j : ℕ} (pa : PosAt c j)
    (cnt : 3 ≤ (Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd)).card) :
    markStart w (j+7) + w.mark.length ≤ w.q+11*w.V.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,sp4⟩ := pa
  by_contra h7
  have sub : Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd) ⊆ {j+5, j+6} := by
    intro i hi
    simp only [Sp12D.inside, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨_, h1, h2⟩ := hi
    have := min_le_left (w.q+11*w.V.length) g.rawEnd
    have hji : j + 5 ≤ i := by
      by_contra hij
      have := ms_mono (w := w) (show i ≤ j+4 by omega)
      omega
    have hi7 : i < j + 7 := by
      by_contra hij
      have := ms_mono (w := w) (show j+7 ≤ i by omega)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  simp only [Finset.card_singleton] at this
  omega

theorem clipL (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c) {j : ℕ} (pa : PosAt c j)
    (hend : markStart w (j+4) + w.mark.length ≤ g.rawEnd)
    (f : FactorTurn s A c.P c.x c.b) {P u S D : Wd m}
    (on : Turned s.val (tieCR s.val) g.X P u S) (len : P.length+u.length+D.length = g.pp)
    (flank : ¬ w.q < g.s₀) (entry : j < 3 → EntryL g j) :
    ClipRest s g.X f.W (commonL c) P := by
  have pos := pl.positioned
  obtain ⟨f1, _, f3, _, _⟩ := pl
  have cl := f1.resolve_left flank
  have cnt := f3.1 cl
  have le := left_count pa
  have j2 : 2 ≤ j := by omega
  refine left_clip odd floor tight c pos pa hend cl (by omega) f on len ?_
  by_cases h3 : 3 ≤ j
  · exact entryL_of_three (le_of_lt cl.1) h3
  · exact entry (by omega)

theorem clipR (odd : n%2=1) (floor : 413 ≤ n) (tight : Tight s.val w.V)
    (c : LayoutCuts.Seam g A B) (pl : Placed c) {j : ℕ} (pa : PosAt c j)
    (hraw : g.raw ≤ markStart w j)
    (f : FactorTurn s (inverseWord s B) (inverseWord s c.S) (inverseWord s c.y) c.reflectedRoot)
    {P u S : Wd m} (on : Turned s.val (tieCR s.val) g.X P u S) (hqq : g.qq ≤ P.length)
    (flank : ¬ g.s₃ < w.q + 11*w.V.length)
    (entry : ¬ markStart w (j+7) + w.mark.length ≤ w.q + 11*w.V.length → EntryR g j) :
    ClipRest s (inverseWord s g.X) f.W (commonR c) (inverseWord s S) := by
  have pos := pl.positioned
  obtain ⟨_, f2, _, f4, _⟩ := pl
  have cr := f2.resolve_left flank
  have cnt := f4.1 cr
  have m5 := right_fit pa (by omega)
  refine right_clip odd floor tight c pos pa hraw cr m5 f on hqq ?_
  by_cases h7 : markStart w (j+7) + w.mark.length ≤ w.q + 11*w.V.length
  · exact entryR_of_three (le_trans hraw (ms_mono (by omega))) (le_of_lt cr.2) h7
  · exact entry h7

theorem left_open_two (c : LayoutCuts.Seam g A B) (pl : Placed c) {j : ℕ} (pa : PosAt c j)
    (flank : ¬ w.q < g.s₀) (h : j < 3) :
    j = 2 ∧ (Sp12D.inside (markStart w) w.mark.length 10 (max g.raw w.q) (rawCut g c.l)).card = 2 := by
  obtain ⟨f1, _, f3, _, _⟩ := pl
  have cnt := f3.1 (f1.resolve_left flank)
  have le := left_count pa
  omega

theorem right_open_two (c : LayoutCuts.Seam g A B) (pl : Placed c) {j : ℕ} (pa : PosAt c j)
    (flank : ¬ g.s₃ < w.q + 11*w.V.length)
    (h : ¬ markStart w (j+7) + w.mark.length ≤ w.q + 11*w.V.length) :
    (Sp12D.inside (markStart w) w.mark.length 10 (rawCut g c.e)
      (min (w.q+11*w.V.length) g.rawEnd)).card = 2 := by
  obtain ⟨_, f2, _, f4, _⟩ := pl
  have cnt := f4.1 (f2.resolve_left flank)
  rcases cnt with h2 | h3
  · exact h2
  · exact absurd (right_three pa (by omega)) h

end BurnsideOdd.LayoutClip
