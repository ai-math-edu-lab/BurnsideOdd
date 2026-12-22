import BurnsideOdd.Tau10.EqualityRows_facing_edit
import BurnsideOdd.Tau10.UnpreparedAndEmpty_grid

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty.Anchor

open Classical EqualityRows RankR RankCtx Ind S71 S71b S71c S71d GapMid RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem raw_mark {p : Bool} (r : RealizedRow w p) {i : ℕ} (ig : i∈grid w)
    (lo : r.a.cuts.raw≤start w i) (hi : start w i+w.mark.length≤r.a.cuts.rawEnd) :
    let j := r.a.cuts.pp+(start w i-r.a.cuts.raw)
    seg r.a.cuts.X j (j+w.mark.length)=w.mark := by
  let g := r.a.cuts
  let j := g.pp+(start w i-g.raw)
  change start w i+w.mark.length ≤ g.raw+(g.qq-g.pp) at hi
  have st := r.a.cuts.win.1.2.2.2.1.2.1.1
  have pq : g.pp≤g.qq := st.2.2.1
  have left : g.raw≤start w i := lo
  have tr := MiddlePhase.transport st (a:=j) (b:=j+w.mark.length) (by change g.pp≤j; dsimp [j]; omega)
    (by omega) (by change j+w.mark.length≤g.qq; dsimp [j]; omega)
  change seg (output w) (g.raw+(j-g.pp)) (g.raw+(j+w.mark.length-g.pp))=seg g.X j (j+w.mark.length) at tr
  change seg g.X j (j+w.mark.length)=w.mark
  rw [←tr, show g.raw+(j-g.pp)=start w i by dsimp [j]; omega,
    show g.raw+(j+w.mark.length-g.pp)=start w i+w.mark.length by dsimp [j]; omega]
  exact r.reads i ig

theorem full_left_flank {p : Bool} (r : RealizedRow w p) (ends : r.b.flanks+r.b.clips=2)
    (anch : ¬r.a.clipped false) : (r.a.flank false).lo<(r.a.flank false).hi := by
  have ct := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at ct
  obtain ⟨f,c,_⟩ := ct
  have cap : (r.a.flank true).live+bit (r.a.clipped true)≤1 := by
    by_cases cl : r.a.clipped true
    · simp [bit,cl,(RowConstruction.clip_absent r.a true cl).1]
    · simp only [bit,if_neg cl,Nat.add_zero];unfold Span.live bit;split <;> omega
  by_contra no
  simp [Span.live,bit,no] at f
  simp only [bit,if_neg anch,Nat.zero_add] at c
  unfold Span.live bit at cap
  split_ifs at f c cap <;> omega

theorem left_restores {p : Bool} (r : RealizedRow w p) (full : Full r.b) (ends : r.b.flanks+r.b.clips=2)
    (anch : ¬r.a.clipped false) (arm : cut r.a 0<cut r.a 1) {i : ℕ}
    (ei : chosenCut r.a i=cut r.a 1) (xi : Cross w (cut r.a 1) i)
    (hi : start w i+w.mark.length≤r.a.cuts.rawEnd) :
    let g := r.a.cuts
    g.raw≤start w i ∧ w.mark <:+: (r.a.edits.block (r.a.edits.gap-1)).E ++ seg g.X g.pp (rawPos r.a (start w i)) := by
  let g := r.a.cuts
  have arm' := arm
  rw [cut,(RowConstruction.bd_ends r.a).1] at arm'
  change visible w g.raw<cut r.a 1 at arm'
  have cap : cut r.a 1≤stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  have lim : visible w g.raw<stop w := arm'.trans_le cap
  have fc := (facing_equality r full).1 false
  have live : (facing r.a false).lo<(facing r.a false).hi := by
    by_contra no
    simp [Span.live,bit,anch,no] at fc
  change visible w g.s₀<visible w g.raw at live
  have get (I : Span) (mem : I∈r.a.pieces) (p : I.lo<I.hi) (e : I.hi<stop w) :
      ∃ j, chosenCut r.a j=I.hi ∧ Cross w I.hi j := by
    obtain ⟨j,⟨hj,z⟩,_⟩ := boundary_label r full (List.mem_filter.mpr ⟨mem,decide_eq_true p⟩) e
    have spec := chosen_spec r.a hj
    exact ⟨j,z,(Finset.mem_filter.mp hj).1,z ▸ spec.2.1,z ▸ spec.2.2.1⟩
  obtain ⟨j,ej,xj⟩ := get (facing r.a false) (by simp [Layout.pieces,facing]) live lim
  obtain ⟨h,eh,xh⟩ := get (r.a.flank false) (by simp [Layout.pieces]) (full_left_flank r ends anch) (live.trans lim)
  change chosenCut r.a j=visible w g.raw at ej
  change Cross w (visible w g.raw) j at xj
  change chosenCut r.a h=visible w g.s₀ at eh
  change Cross w (visible w g.s₀) h at xh
  have hj := cross_order xh xj live (by rintro rfl;omega)
  have ji := cross_order xj xi arm' (by rintro rfl;omega)
  have unclip {x t : ℕ} (z : Cross w (visible w x) t) : visible w x=x := by
    have lo : w.q≤start w t := by unfold start;omega
    have hi := (Finset.mem_filter.mp z.1).2
    obtain ⟨_,l,e⟩ := z
    unfold visible at l e ⊢;omega
  have jl := xj.2.1; have jr := xj.2.2; have hr := xh.2.2
  rw [unclip xj] at jl jr
  rw [unclip xh] at hr
  have l := marks_order (w:=w) hj
  have e := marks_order (w:=w) ji
  have ri : g.raw≤start w i := by omega
  have mw := mark_positive (w:=w)
  have re : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  have hi' : start w i+w.mark.length≤g.rawEnd := hi
  have side := (SlackRows.whole_facing_side r.a (by change g.pp<g.qq;omega) ((live_edits r full).1 anch).1).2
  obtain ⟨_,st,_⟩ := g.win.1.2.2.2.1
  obtain ⟨ord,bound,_,_,eq,_⟩ := st.1
  rw [List.append_assoc] at eq
  have rawside := (seg_split _ _ _ ord bound eq).1
  change seg (output w) g.s₀ g.raw=g.sL at rawside
  have rd := RowConstruction.raw_read r.a (le_refl g.raw) ri (by omega : start w i≤g.rawEnd)
  change seg (output w) g.raw (start w i)=seg g.X (g.pp+(g.raw-g.raw)) (rawPos r.a (start w i)) at rd
  simp only [Nat.sub_self,Nat.add_zero] at rd
  refine ⟨ri,?_⟩
  change w.mark <:+: _ ++ seg g.X g.pp _
  rw [←side,←rd,←rawside,←r.reads j xj.1]
  have endW := (WindowStream.pre_window s.val w.pre).2
  change stop w≤(output w).length at endW
  have := (Finset.mem_filter.mp xi.1).2
  rw [seg_append _ (by omega : g.s₀≤g.raw) ri (by omega)]
  exact seg_sub _ (by omega) e

theorem left_singleton_at {p : Bool} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b)
    (ends : r.b.flanks+r.b.clips=2) (anch : ¬r.a.clipped false) (arm : cut r.a 0<cut r.a 1)
    {i : ℕ} (ei : chosenCut r.a i=cut r.a 1) (xi : Cross w (cut r.a 1) i)
    (hi : start w i+w.mark.length≤r.a.cuts.rawEnd) :
    let H := GapMid.pw (w.a₀++w.a₁) 10
    ∃ P u a v N T M B hat V, Turned s.val (tieCR s.val) r.a.cuts.X P u (N++H++T) ∧
      a∈(ctxR s.val).Root ∧ (ctxR s.val).IsCompl a u v ∧
      (ctxR s.val).can (P++v++(N++H++T))=M++H++T ∧
      (ctxR s.val).HatOcc P u (N++H++T) B hat V ∧ M++H++T=B++hat++V ∧ B.length+hat.length<M.length ∧
      (P++u++N).length=rawPos r.a (start w i) ∧ P.length+u.length≤r.a.cuts.pp ∧
      S47.Short (ctxR s.val) 10 (seg r.a.cuts.X (P.length+u.length) r.a.cuts.pp) := by
  let g := r.a.cuts
  let H := GapMid.pw (w.a₀++w.a₁) 10
  let t := rawPos r.a (start w i)
  let K := seg g.X g.pp t
  let Z := g.X.drop (t+H.length)
  obtain ⟨ri,rest⟩ := left_restores r full ends anch arm ei xi hi
  have geo := raw_coordinates g
  have rend : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  change g.raw≤start w i at ri
  change start w i+w.mark.length≤g.rawEnd at hi
  have fit : t+w.mark.length≤g.X.length := by dsimp [t,rawPos,g] at *; omega
  have near : g.pp≤t := Nat.le_add_right ..
  have mw : w.mark=H++w.a₀ := by change GapMid.pw _ w.mm++_=_;rw [r.ten]
  have rd := raw_mark r xi.1 ri hi
  change seg g.X t (t+w.mark.length)=w.mark at rd
  have pow := (seg_split g.X H w.a₀ (by omega : t≤t+w.mark.length) fit (rd.trans mw)).1
  have tail : g.X.drop g.pp=K++H++Z := by
    change g.X.drop g.pp=seg g.X g.pp t++H++g.X.drop (t+H.length)
    have e := S71d.seg_drop g.X (Nat.le_add_right t H.length)
    rw [pow] at e
    rw [List.append_assoc,e,S71d.seg_drop _ near]
  let hist := r.a.edits
  have pos : 0<hist.gap := ((live_edits r full).1 anch).2
  have bd : hist.gap≤(labels g).length := hist.bound
  have ix : hist.gap-1<(labels g).length := by omega
  have mem : (labels g).getD (hist.gap-1) 0∈labels g := by rw [CanAlt.getD_lt _ ix];exact List.getElem_mem ix
  have hyp := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (scanX g)
  have prot := (show H <+: w.mark from mw ▸ List.prefix_append _ _).isInfix.trans rest
  obtain ⟨P,u,S,a,v,E,M,B,hat,V,tr,_,ha,comp,ss,sum,single,des,sp,edge,side⟩ :=
    SlackRows.block_singleton (s:=s) floor hyp mem (hist.ok _ ix) (hist.before pos).2.2.symm w.pre.2.2.1.1 tail prot
  let N := E++K
  have eq : S=N++H++Z := by rw [ss,tail];simp only [N,List.append_assoc]
  have len : K.length=t-g.pp := GapMid.length_seg _ near (by omega)
  have input : g.X=(P++u)++E++g.X.drop g.pp := by simpa only [ss,List.append_assoc] using tr.1.1
  have inputSeg : seg g.X (P.length+u.length) g.pp=E := by simpa only [List.length_append,sum] using GapMid.seg_eq input
  refine ⟨P,u,a,v,N,Z,M,B,hat,V,eq ▸ tr,ha,comp,eq ▸ single,eq ▸ des,sp,edge,?_,by omega,?_⟩
  · simp only [N,List.length_append];change P.length+u.length+E.length=g.pp at sum;omega
  · rw [inputSeg];exact S47.side_short (hyps s.val (by omega) (by decide) (by omega)).1 side

end BurnsideOdd.TenRows.UnpreparedAndEmpty.Anchor
