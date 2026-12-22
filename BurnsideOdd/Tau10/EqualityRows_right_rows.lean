import BurnsideOdd.Tau10.EqualityRows_right_grid

namespace BurnsideOdd.TenRows.EqualityRows

open RankR RankCtx Ind GapMid RunCls S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem right_labels (r : RealizedRow w true) (full : Full r.b) (rgt : IncidentRight r)
    {v t : ℕ} (hv : v∈(r.a.slot 2).marks w) (xt : Cross w (cut r.a 3) t) (nil : r.a.p.forward=[]) :
    ∃ a, chosenCut r.a a=cut r.a 5 ∧ Cross w (cut r.a 5) a ∧ t<a := by
  have eq : cut r.a 4=cut r.a 5 := by simp [cut,Layout.bd,Spelling.words,nil]
  obtain ⟨arm,live,_⟩ := rgt
  have h := (Finset.mem_filter.mp hv).2
  change cut r.a 2≤start w v ∧ start w v+w.mark.length≤cut r.a 3 at h
  have mw := mark_positive (w:=w)
  have mx : cut r.a 6≤stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  obtain ⟨j,ej,xj⟩ := cut_cross r full 2 (by decide) (by change cut r.a 2<cut r.a 3;omega)
    (by change cut r.a 3<_;omega)
  change chosenCut r.a j=cut r.a 3 at ej
  change Cross w (cut r.a 3) j at xj
  obtain rfl : t=j := by
    obtain ⟨_,tl,tr⟩ := xt
    obtain ⟨_,jl,jr⟩ := xj
    rcases lt_trichotomy t j with lt|same|gt
    · have := marks_order (w:=w) lt;omega
    · exact same
    · have := marks_order (w:=w) gt;omega
  obtain ⟨a,ea,xa⟩ := cut_cross r full 3 (by decide) live (by change cut r.a 4<_;omega)
  change chosenCut r.a a=cut r.a 4 at ea
  change Cross w (cut r.a 4) a at xa
  exact ⟨a,ea.trans eq,eq ▸ xa,cross_order xt xa live (by rintro rfl;omega)⟩

theorem equality_right_P (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (ends : r.b.flanks+r.b.clips=2) (kind : r.kind=.P) (sides : 0<r.b.sides) (per : r.b.periodic=1)
    (rt : IncidentRight r) (located : r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0) : False := by
  obtain ⟨c,on,pos⟩ := equality_ordinary r odd floor full kind sides per
  have nil : r.a.p.forward=[] := by change r.a.p=_ at on;rw [on]
  obtain ⟨v,hv⟩ := periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [Spelling.words,nil])
  obtain ⟨b,i,t,b',_,xi,xt,_,bi,iv,vt,tb,_,_,rawL,rawR⟩ := incident_marks r full kind hv nil
  obtain ⟨a,ea,xa,ta⟩ := right_labels r full rt hv xt nil
  have lm := RowConstruction.start_mono w bi
  have rm := RowConstruction.start_mono w tb
  have ⟨_,dl,pr⟩ := incident_frame r floor kind on xi xt hv iv vt (by omega) (by omega)
  obtain ⟨loss,eq⟩ := P719.dQ_suffix c.E₃ c.E₁ c.E₂
  apply right_three r odd floor full ends rt.2.2.1 rt.1 located c pos ea xa xi.1
    (Finset.mem_filter.mp hv).1 xt.1 iv vt ta (by omega) dl pr (loss:=loss)
  · change r.a.p=_ at on
    rw [on,c.two.hR,←eq];simp only [Ordinary.armR,List.append_assoc]
  · exact (S47.side_short (hyps s.val (by omega) (by decide) (by omega)).1 (Blk.side_E₂ c.two)).infix
      (eq ▸ (List.prefix_append _ _).isInfix)

theorem equality_right_F (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (key : (r.kind,Budget.tuple r.b)=(.F,2,0,1,2,1,0)) (rt : IncidentRight r)
    (located : r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0) : False := by
  have full := full_of_group r (Or.inr (Or.inr (by simp [ledger,key])))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,fl,cl,ar,side,per,_⟩ := key
  obtain ⟨c,pos,sp⟩ := F_positioned r floor full kind ar side per
  obtain ⟨v,hv⟩ := periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [sp,Spelling.words])
  obtain ⟨i,t,xi,xt,iv,vt,rawL,rawR⟩ := unstripped_borders r full side hv
  obtain ⟨a,ea,xa,ta⟩ := right_labels r full rt hv xt (by rw [sp])
  have l := marks_order (w:=w) iv
  have h := marks_order (w:=w) vt
  obtain ⟨dl,pr⟩ := F_donor r sp hv (by omega) (by omega)
  apply right_three r odd floor full (by omega) rt.2.2.1 rt.1 located c pos ea xa xi.1
    (Finset.mem_filter.mp hv).1 xt.1 iv vt ta rawL dl pr (loss:=c.E₂)
  · simpa [sp] using c.two.hR
  · exact S47.side_short (hyps s.val (by omega) (by decide) (by omega)).1 (Blk.side_E₂ c.two)

end BurnsideOdd.TenRows.EqualityRows
