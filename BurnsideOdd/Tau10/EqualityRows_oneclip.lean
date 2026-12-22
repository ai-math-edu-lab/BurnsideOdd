import BurnsideOdd.Tau10.EqualityRows_four_scans

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankCtx RankR WindowBranches S71 S71c S71d GapMid S47h RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem lone_clip (r : RealizedRow w true) (arms : r.b.arms=1) (num : r.b.marks=2)
    {d : Bool} (cl : r.a.clipped d) : net r.trims d=2 := by
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  have ar := ct.2.2.1
  have mk := ct.2.2.2.2.2
  have pos : w.q<stop w := by have := w.pre.2.1.1.length_pos;unfold stop;omega
  have live : (r.a.arm d).lo<(r.a.arm d).hi := by
    cases d
    · change r.a.cuts.raw<w.q ∧ w.q<r.a.bd 1 at cl
      change visible w (r.a.bd 0)<visible w (r.a.bd 1)
      rw [bd0];unfold visible;omega
    · change r.a.bd 5<stop w ∧ stop w<r.a.cuts.rawEnd at cl
      change visible w (r.a.bd 5)<visible w (r.a.bd 6)
      rw [bd6];unfold visible;omega
  have off : ¬(r.a.arm (!d)).lo<(r.a.arm (!d)).hi := by
    intro h
    cases d <;> simp only [Bool.not_true,Bool.not_false] at h <;> simp [Span.live,bit,live,h,arms] at ar
  have zero : net r.trims (!d)=0 := by
    have emp : ((r.a.arm (!d)).marks w)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have b := (Finset.mem_filter.mp hi).2
      change (r.a.arm (!d)).lo ≤ start w i ∧ start w i+w.mark.length≤(r.a.arm (!d)).hi at b
      have := mark_positive (w:=w)
      omega
    simp [net,emp]
  cases d <;> simp at zero ⊢ <;> omega

theorem F_donor {p} (r : RealizedRow w p) {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B}
    (sp : r.a.p=⟨r.a.cuts.left,c.D₃,c.P₀,c.E₃,[],r.a.cuts.right⟩)
    {v : ℕ} (hv : v∈(r.a.slot 2).marks w) (lo : r.a.cuts.raw≤start w v)
    (en : start w v+w.mark.length≤r.a.cuts.rawEnd) :
    c.d≤rawPos r.a (start w v) ∧ rawPos r.a (start w v+w.mark.length)≤c.p := by
  obtain ⟨gv,vl,vr⟩ := Finset.mem_filter.mp hv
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
  exact ⟨d.trans vl',vr'.trans p⟩

theorem arm_mark_gap {p} (r : RealizedRow w p) (full : Full r.b) (sides : r.b.sides=2)
    {v} (hv : v∈(r.a.slot 2).marks w) (nil : r.a.p.forward=[]) (d : Bool) (cl : r.a.clipped d) :
    if d then ∃ j, Cross w (r.a.arm true).lo j ∧ v+2≤j
    else ∃ j, Cross w (r.a.arm false).hi j ∧ j+2≤v := by
  have ⟨ls,rs⟩ := sides_live r sides
  obtain ⟨gv,vl,vr⟩ := Finset.mem_filter.mp hv
  change cut r.a 2≤start w v at vl
  change start w v+w.mark.length≤cut r.a 3 at vr
  have mw := mark_positive (w:=w)
  have ⟨i,t,si,st,iv,vt,_,_⟩ := unstripped_borders r full sides hv
  have cap : cut r.a 4≤stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  have mid : cut r.a 2<cut r.a 3 := by omega
  have mono {a b : ℕ} (h : a≤b) : start w a≤start w b := by
    have := Nat.mul_le_mul_right w.V.length h;unfold start;omega
  cases d
  · obtain ⟨j,ej,sj⟩ := arm_cut_left r full (by omega)
    obtain ⟨i',ei,cross⟩ := cut_cross r full 1 (by decide) ls (by change cut r.a 2<stop w;omega)
    change chosenCut r.a i'=cut r.a 2 at ei
    have ji := cross_order sj cross ls (by rintro rfl;omega)
    have b : start w i'<cut r.a 2 := cross.2.1
    have : i'<v := by by_contra! h;have := mono h;omega
    exact ⟨j,sj,by omega⟩
  · change r.a.bd 5<stop w ∧ stop w<r.a.cuts.rawEnd at cl
    have eq : cut r.a 4=cut r.a 5 := by simp [cut,Layout.bd,Spelling.words,nil]
    have q : w.q<stop w := by have := w.pre.2.1.1.length_pos;unfold stop;omega
    have last : cut r.a 4<stop w := by rw [eq];unfold cut visible;omega
    obtain ⟨j,ej,sj⟩ := cut_cross r full 3 (by decide) rs last
    obtain ⟨u,eu,cu⟩ := cut_cross r full 2 (by decide) mid (by change cut r.a 3<stop w;omega)
    change chosenCut r.a j=cut r.a 4 at ej
    change chosenCut r.a u=cut r.a 3 at eu
    have uj := cross_order cu sj rs (by rintro rfl;omega)
    have b : cut r.a 3<start w u+w.mark.length := cu.2.2
    have : v<u := by by_contra! h;have := mono h;omega
    change ∃ j, Cross w (cut r.a 5) j ∧ v+2≤j
    exact ⟨j,eq ▸ sj,by omega⟩

end

end BurnsideOdd.TenRows.EqualityRows
