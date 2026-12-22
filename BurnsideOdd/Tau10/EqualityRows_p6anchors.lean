import BurnsideOdd.Tau10.EqualityRows_compare
import BurnsideOdd.Tau10.EqualityRows_clearl
import BurnsideOdd.Tau10.EqualityRows_clearr

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

theorem row_five_conflict (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (full : Full r.b) (kind : r.kind=.P) (sides : r.b.sides=2) (per : r.b.periodic=1)
    (L : ∀ (c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (j : ℕ), Ordinary.OnRow r.a c →
      PosAt c j → r.a.cuts.raw ≤ start w j → start w (j+4)+w.mark.length ≤ r.a.cuts.rawEnd →
      r.a.clipped false → 3≤j)
    (R : ∀ (c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (j : ℕ), Ordinary.OnRow r.a c →
      PosAt c j → r.a.cuts.raw ≤ start w j → start w (j+4)+w.mark.length ≤ r.a.cuts.rawEnd →
      r.a.clipped true → start w (j+7)+w.mark.length≤stop w) : False := by
  obtain ⟨c,on⟩ := Ordinary.on_row r floor full kind sides per
  obtain ⟨pos,j,pa,lraw,rraw⟩ := placed_five r floor full kind sides per on
  have orig := original_visible r floor full kind sides per
  have tight := r.hypotheses.1
  apply five_conflict odd floor tight c pos orig (fun ⟨b,hb,fb⟩ => raw_not_fraction r floor hb fb)
    pa lraw rraw
  · intro f P u S D guard len h
    have ⟨lo,hi,low,stop',⟨left,_⟩,_⟩ := pa
    have mono : w.q≤start w j := by unfold start;omega
    have cl : r.a.cuts.raw<w.q ∧ w.q<rawCut r.a.cuts c.l := ⟨by omega,lt_of_le_of_lt mono left⟩
    have bd : r.a.bd 1=rawCut r.a.cuts c.l := by
      change r.a.p=_ at on
      obtain ⟨ld,dp,pe,_⟩ := c.recut_lengths
      simpa [Layout.bd,Spelling.words,on,Ordinary.l,project,rawCut,Nat.min_eq_left (show c.l≤r.a.cuts.qq by omega)] using
        (show project r.a.cuts c.l=rawCut r.a.cuts c.l by unfold project rawCut;rw [min_eq_left (by omega)])
    have count := L c j on pa lraw rraw (show r.a.clipped false from ⟨cl.1,bd ▸ cl.2⟩)
    exact left_clip odd floor tight c pos pa rraw cl (by omega) f guard len (entryL_of_three cl.1.le count)
  · intro f P u S guard qq h
    have ⟨lo,hi,_,stop',_,_,_,_,_,sp⟩ := pa
    have cl : rawCut r.a.cuts c.e<stop w ∧ stop w<r.a.cuts.rawEnd := ⟨sp.2.trans_le stop',by omega⟩
    have bd : r.a.bd 5=rawCut r.a.cuts c.e := by
      change r.a.p=_ at on
      calc _=project r.a.cuts c.e := by
             simp [Layout.bd,Spelling.words,on,Ordinary.e,Ordinary.p,Ordinary.d,Ordinary.l,Nat.add_assoc]
           _=_ := by unfold project rawCut;rw [min_eq_left hi.le]
    have count := R c j on pa lraw rraw (show r.a.clipped true from ⟨bd ▸ cl.1,cl.2⟩)
    have z := marks_order (w:=w) (show j+5<j+7 by omega)
    have posm := mark_positive (w:=w)
    have z' := marks_order (w:=w) (show j<j+5 by omega)
    change start w (j+7)+w.mark.length≤w.q+10*w.V.length at count
    exact right_clip odd floor tight c pos pa lraw cl (by omega) f guard qq (entryR_of_three (by omega) cl.2.le count)

theorem ordinary_two_anchors (odd : n%2=1) (floor : 377≤n) : PLeaf10 m n (.P,1,0,2,2,1,0) := by
  intro k s w r key
  have full := full_of_group r (Or.inr (Or.inl (by simp [ledger,key])))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,_,clips,_,side,per,_⟩ := key
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have no (d) : ¬r.a.clipped d := by
    have eq := ct.2.1
    cases d <;> intro h <;> simp [h,bit,clips] at eq <;> omega
  exact row_five_conflict r odd floor full kind side per (fun _ _ _ _ _ _ h => (no false h).elim)
    (fun _ _ _ _ _ _ h => (no true h).elim)

end BurnsideOdd.TenRows.EqualityRows
