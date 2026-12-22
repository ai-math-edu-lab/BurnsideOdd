import BurnsideOdd.Tau10.EqualityRows_barriers

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71c S71d GapMid Sp12E RunCls

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

structure FactorBarrier (a : Layout w) (d : Bool) : Prop where
  barrier : ∃ j, (survivor a d).length ≤ j ∧
    S47.Short (ctxR s.val) 20 (seg (a.operand d) (survivor a d).length j) ∧
    ∀ b v c, b < (survivor a d).length → OccAt (ctxR s.val) 53 (a.operand d) b v →
      c ∈ (ctxR s.val).Root → FracPower c v → b+v.length < j+11*c.length

private theorem original_blocker {a : Layout w} {d : Bool} {P x t u S z loss : Wd m}
    (ax : (ctxR s.val).Axioms) (W : a.operand d=P++x++t) (lost : P=survivor a d++loss)
    (short : S47.Short (ctxR s.val) 20 loss) (maximal : (ctxR s.val).MaxOcc P u S)
    (root : z ∈ (ctxR s.val).Root) (frac : FracPower z u) (starts : x <+: u)
    (reserve : 11*z.length ≤ x.length) : FactorBarrier a d := by
  have size := congrArg List.length lost
  simp only [List.length_append] at size
  have read := GapMid.seg_eq (show a.operand d=survivor a d++loss++(x++t) by
    rw [W,lost];simp only [List.append_assoc])
  rw [←size] at read
  refine ⟨P.length,by omega,read ▸ short,?_⟩
  intro b v c before occ hc fc
  exact RankPlacement.prefix_blocker s.val ax W maximal root frac starts reserve occ hc fc (by omega)

theorem factor_of_losses (r : RealizedRow w true) (floor : 377≤n) (d : Bool)
    (h : PrepInput r.a.cuts r.a.ops) {pre loss : Wd m}
    (left : h.P=r.a.p.near++pre) (right : h.S=loss++r.a.p.far)
    (ls : d=false → S47.Short (ctxR s.val) 20 pre) (rs : d=true → S47.Short (ctxR s.val) 20 loss)
    (hx : 11*h.a.length≤h.x.length) (hy : 11*h.a.length≤h.y.length) : FactorBarrier r.a d := by
  obtain ⟨_,_,_,_,_,leftA,rightB,_,_,leftSpell,rightSpell,_,_,rt,frac,mx,spell,_⟩ := h.seam
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  cases d
  · obtain ⟨t,tA⟩ := leftA
    apply original_blocker (P:=h.P) (x:=h.x) (t:=h.t++t) (u:=h.u) (z:=h.a) ax _ left
      (ls rfl) mx rt frac _ hx
    · change r.a.ops.A=_
      rw [←tA,leftSpell];simp only [List.append_assoc]
    · exact ⟨_,by simpa only [List.append_assoc] using spell.symm⟩
  · obtain ⟨t,tB⟩ := rightB
    let inv := winv (ctxR s.val).inv
    apply original_blocker (P:=inv h.S) (x:=inv h.y) (t:=inv h.z++inv t) (loss:=inv loss)
      ax _ _ (LayLarge.short_winv s.val ax (rs rfl)) (ax.maxOcc_winv mx)
      (ax.root_inv _ rt) (fracPower_winv _ frac) _ _
    · change FreeGroup.invRev r.a.ops.B=_
      simp only [inv,ctxR_winv,←tB,rightSpell,FreeGroup.invRev_append,List.append_assoc]
    · simp only [inv,ctxR_winv,right,FreeGroup.invRev_append,survivor,ite_true]
    · exact ⟨inv h.core++inv h.x,by simp [inv,spell,winv_append,List.append_assoc]⟩
    · simpa only [inv,winv_length] using hy

theorem type3_factor (r : RealizedRow w true) (floor : 377≤n) (kind : r.kind=.F)
    (side : r.b.sides=2) (per : r.b.periodic=0) (d : Bool) : FactorBarrier r.a d := by
  obtain ⟨h,pre,D,E,ρ,loss,_,_,left,right,ls,rs,hx,hy⟩ := two_sides_no_period r floor kind side per
  exact factor_of_losses r floor d h left right (fun _ => ls.mono (by decide)) (fun _ => rs) hx hy

open private entrant_false from BurnsideOdd.Tau10.EqualityRows_barriers in
theorem fixed_entrant_false {a : Layout w} {d : Bool} (view : ArmView a d)
    (bar : FactorBarrier a d) {P u S : Wd m} (h : (ctxR s.val).LongOcc 53 (a.operand d) P u S)
    (touch : P.length < (survivor a d).length ∧ (survivor a d).length ≤ P.length+u.length) : False := by
  obtain ⟨lz,la⟩ := shared_arm a d
  have same := Sp12U.common_seg (b:=a.armOrigin d) lz la (le_refl (survivor a d).length)
  have occ : OccAt (ctxR s.val) 53 (a.operand d) P.length u := ⟨P,S,h,rfl⟩
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have start : a.armOrigin d ≤ P.length := by
    by_contra! before
    apply view.covered
    rw [same]
    exact ⟨c,hc,Sp12U.occ_segment occ fc before.le touch.2 (by have := view.endAt;omega)⟩
  have tight := view.stream.infix (seg_sub _ (le_refl (a.armOrigin d)) view.before)
  rw [same] at tight
  obtain ⟨j,le,small,bound⟩ := bar.barrier
  exact entrant_false occ hc fc big start touch.1 le tight small (bound _ _ _ touch.1 occ hc fc)

theorem clip_two_sides (floor : 377≤n) : PLeaf10 m n (.F,1,1,1,2,0,4) := by
  intro k s w r key
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,flanks,clips,one,side,per,four⟩ := key
  have full := full_of_group r (Or.inl (by simp [ledger,Budget.tuple,kind,clips,one,side,per,four,flanks]))
  obtain ⟨d,clip,other,many,witness⟩ := inner_witness r one clips four
  have view := clipped_view r floor full side clip other many
  obtain ⟨factor,P,u,S,high,touch,_,_⟩ := witness
  simp only [ite_true,view.endAt] at touch
  cases factor
  · exact raw_entrant_false r floor full other view high touch
  · exact fixed_entrant_false view (type3_factor r floor kind side per d) high touch

end

end BurnsideOdd.TenRows.EqualityRows
