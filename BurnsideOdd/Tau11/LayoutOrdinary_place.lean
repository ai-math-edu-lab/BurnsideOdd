import BurnsideOdd.Tau11.LayoutOrdinary_succ

namespace BurnsideOdd.LayoutOrdinary
open AssemblyGeometry RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls LayoutCuts

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)} {w : AssemblyGeometry.Window s}
  {g : ProductCuts w} {A B : Wd m}

def PosAt (c : LayoutCuts.Seam g A B) (j : ℕ) : Prop :=
  let z := markStart w
  let h := w.mark.length
  let stop := w.q+11*w.V.length
  g.pp < c.l ∧ c.e < g.qq ∧ w.q ≤ z j ∧ z (j+4)+h ≤ stop ∧
    (z j < rawCut g c.l ∧ rawCut g c.l < z j+h) ∧
    (z (j+1) < rawCut g c.d ∧ rawCut g c.d < z (j+1)+h) ∧
    rawCut g c.d ≤ z (j+2) ∧ z (j+2)+h ≤ rawCut g c.p ∧
    (z (j+3) < rawCut g c.p ∧ rawCut g c.p < z (j+3)+h) ∧
    (z (j+4) < rawCut g c.e ∧ rawCut g c.e < z (j+4)+h)

def Placed (c : LayoutCuts.Seam g A B) : Prop :=
  let z := markStart w
  let h := w.mark.length
  let stop := w.q+11*w.V.length
  let cl := g.raw < w.q ∧ w.q < rawCut g c.l
  let cr := rawCut g c.e < stop ∧ stop < g.rawEnd
  (w.q < g.s₀ ∨ cl) ∧ (g.s₃ < stop ∨ cr) ∧
  EqualEnd cl (Sp12D.inside z h 10 (max g.raw w.q) (rawCut g c.l)).card ∧
  EqualEnd cr (Sp12D.inside z h 10 (rawCut g c.e) (min stop g.rawEnd)).card ∧
  ∃ j, PosAt c j ∧ g.raw ≤ z j ∧ z (j+4) + h ≤ g.rawEnd

theorem Placed.positioned {c : LayoutCuts.Seam g A B} (h : Placed c) : c.Positioned := by
  obtain ⟨f1,f2,f3,f4,j,pa,_,_⟩ := h
  exact ⟨f1,f2,f3,f4,j,pa⟩

theorem rawEnd_le (g : ProductCuts w) : g.s₀ ≤ g.raw ∧ g.rawEnd ≤ g.s₃ := by
  obtain ⟨start, stop, pq, bound, copy, _, _, _, _⟩ := g.win.1.2.2.2.1.2.1.1
  have h : seg (output w) g.s₀ g.s₃ = g.sL ++ (seg g.X g.pp g.qq ++ g.sR) := by
    simpa only [List.append_assoc] using copy
  have size := congrArg List.length h
  rw [GapMid.length_seg _ start stop] at size
  simp only [List.length_append, GapMid.length_seg g.X pq bound] at size
  constructor
  · simp only [ProductCuts.raw]; omega
  · simp only [ProductCuts.rawEnd, ProductCuts.raw]; omega

end BurnsideOdd.LayoutOrdinary
