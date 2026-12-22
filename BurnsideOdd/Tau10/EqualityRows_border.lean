import BurnsideOdd.Tau10.EqualityRows_reductions

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankCtx RankR WindowBranches S71d GapMid S47h

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem unstripped_borders {p} (r : RealizedRow w p) (full : Full r.b)
    (sides : r.b.sides=2) {id} (don : id∈(r.a.slot 2).marks w) :
    ∃ i t, Cross w (cut r.a 2) i ∧ Cross w (cut r.a 3) t ∧
      i < id ∧ id < t ∧ r.a.cuts.raw ≤ start w i ∧ start w t+w.mark.length≤r.a.cuts.rawEnd := by
  obtain ⟨ls,rs⟩ := sides_live r sides
  obtain ⟨grid',low,high⟩ := Finset.mem_filter.mp don
  change cut r.a 2≤start w id at low
  change start w id+w.mark.length≤cut r.a 3 at high
  have pos := mark_positive (w:=w)
  have mid : cut r.a 2<cut r.a 3 := by omega
  have bound : cut r.a 4≤stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  obtain ⟨i,ei,xi⟩ := cut_cross r full 1 (by decide) ls (by change cut r.a 2 < stop w;omega)
  obtain ⟨t,et,xt⟩ := cut_cross r full 2 (by decide) mid (by change cut r.a 3 < stop w;omega)
  change Cross w (cut r.a 2) i at xi
  change Cross w (cut r.a 3) t at xt
  change chosenCut r.a i=cut r.a 2 at ei
  change chosenCut r.a t=cut r.a 3 at et
  have ix : start w i < cut r.a 2 := xi.2.1
  have tx : cut r.a 3 < start w t+w.mark.length := xt.2.2
  have mono {a b : ℕ} (ab : a≤b) : start w a≤start w b := by
    have := Nat.mul_le_mul_right w.V.length ab;unfold start;omega
  have bef : i < id := by by_contra! h;have := mono h;omega
  have aft : id < t := by by_contra! h;have := mono h;omega
  obtain ⟨u,eu,xu⟩ := arm_cut_left r full (by omega)
  have ui := cross_order xu xi ls (by rintro rfl;omega)
  have lu := marks_order (w:=w) ui
  have h0 := cut_mono r.a (show 0≤1 by decide)
  have cap0 : cut r.a 0=visible w r.a.cuts.raw := by simp [cut,bd0]
  rw [cap0] at h0
  have raw : r.a.cuts.raw≤start w i := by
    have e := xu.2.2
    unfold visible at h0;omega
  refine ⟨i,t,xi,xt,bef,aft,raw,?_⟩
  by_cases edge : stop w≤r.a.cuts.rawEnd
  · exact ((Finset.mem_filter.mp xt.1).2).trans edge
  have h6 := cut_mono r.a (show 4≤6 by decide)
  have cap6 : cut r.a 6=visible w r.a.cuts.rawEnd := by simp [cut,bd6]
  rw [cap6] at h6
  have q3 : w.q≤cut r.a 3 := le_max_left ..
  have lr : cut r.a 4 ≤ r.a.cuts.rawEnd := by unfold visible at h6;omega
  obtain ⟨v,ev,xv⟩ := cut_cross r full 3 (by decide) rs (by change cut r.a 4 < stop w;omega)
  change Cross w (cut r.a 4) v at xv
  change chosenCut r.a v=cut r.a 4 at ev
  have tv := cross_order xt xv rs (by rintro rfl;omega)
  have := marks_order (w:=w) tv
  have := xv.2.1
  omega

theorem mark_pair (a : Layout w) (floor : 377≤n) {i j} (gi : i∈grid w) (gj : j∈grid w)
    (ij : i<j) (lo : a.cuts.raw≤start w i) (hi : start w j+w.mark.length≤a.cuts.rawEnd) :
    ¬(ctxR s.val).IsFrac (seg a.cuts.X (rawPos a (start w i)) (rawPos a (start w j+w.mark.length))) := by
  let I : Span := ⟨start w i,start w j+w.mark.length⟩
  have ord := marks_order (w:=w) ij
  have sub : ({i,j} : Finset ℕ) ⊆ I.marks w := by
    intro h hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with h1|h1 <;> subst h
    · exact Finset.mem_filter.mpr ⟨gi,le_rfl,by change start w i+w.mark.length≤_;dsimp [I];omega⟩
    · exact Finset.mem_filter.mpr ⟨gj,by change start w i≤start w j;omega,le_rfl⟩
  have num := Finset.card_le_card sub
  simp [ij.ne] at num
  exact housed_nonfraction a floor num lo hi

def ScanBand {g : ProductCuts w} {A B : Wd m} (c : Ordinary g A B) : Prop :=
  ∃ K V E T, K ≤ V ∧ V ≤ E ∧ E ≤ T ∧ T ≤ g.X.length ∧ K ≤ c.d ∧ c.d ≤ V ∧
    E ≤ c.p ∧ c.p ≤ T ∧ S47.Short (ctxR s.val) 12 (seg g.X K T) ∧
    ¬(ctxR s.val).IsFrac (seg g.X K E) ∧ ¬(ctxR s.val).IsFrac (seg g.X V T)

theorem F_frame (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.F) (one : r.b.arms=1) (sides : r.b.sides=2) (per : r.b.periodic=1) :
    ∃ c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B, c.Positioned ∧
      r.a.p=⟨r.a.cuts.left,c.D₃,c.P₀,c.E₃,[],r.a.cuts.right⟩ ∧ ScanBand c := by
  obtain ⟨c,sp,⟨v,hv⟩⟩ := F_below r floor full kind one sides per
  obtain ⟨i,t,si,st,iv,vt,left,right⟩ := unstripped_borders r full sides hv
  obtain ⟨gv,vl,vr⟩ := Finset.mem_filter.mp hv
  have ord := marks_order (w:=w) iv
  have ord' := marks_order (w:=w) vt
  have mw := mark_positive (w:=w)
  have ⟨pq,qX,_,_⟩ := raw_coordinates r.a.cuts
  have R : r.a.cuts.rawEnd=r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp) := rfl
  have fit : start w v+w.mark.length≤stop w := (Finset.mem_filter.mp gv).2
  have vl' : parentStart r.a 2≤rawPos r.a (start w v) := by
    change visible w (project r.a.cuts (parentStart r.a 2))≤start w v at vl
    have h := (housed_parent r.a ⟨v,hv⟩).1
    unfold visible project at vl;unfold rawPos;omega
  have vr' : rawPos r.a (start w v+w.mark.length)≤parentStart r.a 3 := by
    change start w v+w.mark.length≤visible w (project r.a.cuts (parentStart r.a 3)) at vr
    have z : w.q≤start w v := by unfold start;omega
    unfold visible project at vr;unfold rawPos;omega
  have l0 : parentStart r.a 2=r.a.cuts.left.length+c.D₃.length := by simp [parentStart,sp,Spelling.words]
  have r0 : parentStart r.a 3=r.a.cuts.left.length+c.D₃.length+c.P₀.length := by
    simp [parentStart,sp,Spelling.words,Nat.add_assoc]
  have de := congrArg List.length (P719.decomp c.D₃ c.D₁ c.D₂)
  simp only [List.length_append] at de
  have d : c.d<=parentStart r.a 2 := by rw [l0]; dsimp [Ordinary.d,Ordinary.l,Ordinary.armL,Ordinary.sideL];simp;omega
  have p : parentStart r.a 3≤c.p := by
    rw [r0];dsimp [Ordinary.p,Ordinary.d,Ordinary.l,Ordinary.armL,Ordinary.sideL,Ordinary.center];simp;omega
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hb := c.below_complement
  have frac : FracPower (winv (ctxR s.val).inv c.b) c.center := S47.frac_sub
    (show FracPower (winv (ctxR s.val).inv c.b) c.v from ⟨n,(show c.v <+: _ from ⟨_,hb.append_winv⟩).isInfix⟩) c.center_bare
  have hc := ax.root_inv _ c.selected.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have block {u z : ℕ} (uz : u<z) (gu : u∈grid w) (gz : z∈grid w) (x : r.a.cuts.raw≤start w u)
      (e : start w z+w.mark.length≤r.a.cuts.rawEnd) (l : c.d≤rawPos r.a (start w u))
      (h : rawPos r.a (start w z+w.mark.length)≤c.p) : False :=
    mark_pair r.a floor gu gz uz x e ⟨_,hc,S47.frac_sub frac (c.center_eq ▸ seg_sub _ l h)⟩
  have x : rawPos r.a (start w i)<c.d := by
    by_contra! bad
    exact block iv si.1 gv left (by omega) bad (vr'.trans p)
  have e : c.p<rawPos r.a (start w t+w.mark.length) := by
    by_contra! bad
    exact block vt gv st.1 (by omega) right (d.trans vl') bad
  have sr := clipped_stream r floor left (by omega) right (by unfold start;omega) (Finset.mem_filter.mp st.1).2
  have read := raw_read r.a (by omega : r.a.cuts.raw≤start w v) (Nat.le_add_right ..)
    (by omega : start w v+w.mark.length≤r.a.cuts.rawEnd)
  rw [r.reads _ gv] at read
  refine ⟨c,⟨?_,?_⟩,sp,?_⟩
  · rw [←read,←c.center_eq]; exact seg_sub _ (d.trans vl') (vr'.trans p)
  · rw [←c.center_eq]; exact sr.infix (seg_sub _ x.le e.le)

  · refine ⟨rawPos r.a (start w i),rawPos r.a (start w v),rawPos r.a (start w v+w.mark.length),
      rawPos r.a (start w t+w.mark.length),?_,?_,?_,?_,x.le,d.trans vl',vr'.trans p,e.le,sr,
      mark_pair r.a floor si.1 gv iv left (by omega),mark_pair r.a floor gv st.1 vt (by omega) right⟩
    all_goals unfold rawPos;omega

theorem F_positioned (r : RealizedRow w true) (floor : 377≤n) (full : Full r.b)
    (kind : r.kind=.F) (one : r.b.arms=1) (sides : r.b.sides=2) (per : r.b.periodic=1) :
    ∃ c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B, c.Positioned ∧
      r.a.p=⟨r.a.cuts.left,c.D₃,c.P₀,c.E₃,[],r.a.cuts.right⟩ := by
  obtain ⟨c,pos,sp,_⟩ := F_frame r floor full kind one sides per
  exact ⟨c,pos,sp⟩

end

end BurnsideOdd.TenRows.EqualityRows
