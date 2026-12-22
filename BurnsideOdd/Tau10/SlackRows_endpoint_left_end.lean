import BurnsideOdd.Tau10.SlackRows_endpoint_comparison

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71c S71d GapMid EqualityRows RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem left_guard_at (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) (anch : ¬r.a.clipped false) (nd : (flankCuts r.a false).Nodup)
    (all : ∀ z∈flankCuts r.a false, ∃ j∈grid w, r.a.firstSplit j=some z ∧ Cross w z j)
    {i : ℕ} (hit : r.a.firstSplit i=some (visible w (r.a.bd 1))) (gi : i∈grid w)
    (hi : start w i+w.mark.length≤r.a.cuts.rawEnd) :
    let H := GapMid.pw (w.a₀++w.a₁) 10
    GuardAt s r.a.cuts.X r.a.cuts.pp (rawPos r.a (start w i)+H.length) := by
  let a := r.a
  let g := a.cuts
  obtain ⟨l,lg,ls,cl⟩ := all (visible w g.s₀) (by simp [a,g,flankCuts,anch])
  obtain ⟨j,jg,js,cj⟩ := all (visible w g.raw) (by simp [a,g,flankCuts,anch])
  obtain ⟨_,jl,jr⟩ := cj
  simp only [flankCuts,Bool.false_eq_true,ite_false,ite_eq_right (by intro h;exact (anch h).elim),List.cons_append,
    List.nil_append,List.nodup_cons,List.mem_cons,not_or] at nd
  have arms := both_arms r key
  rw [(RowConstruction.bd_ends a).1] at arms
  have rawSz : g.raw=g.s₀+g.sL.length := rfl
  have mono : Monotone (visible w) := fun x y h => max_le_max_left _ (min_le_min_right _ h)
  have diff : visible w g.s₀<visible w g.raw := lt_of_le_of_ne (mono (by omega)) nd.1.1
  have one := split_order ls js diff
  have two := split_order js hit arms.1
  have gridlim (t : ℕ) (mem : t∈grid w) : w.q≤start w t ∧ start w t+w.mark.length≤stop w :=
    ⟨by unfold start;omega,(Finset.mem_filter.mp mem).2⟩
  have gj := gridlim j jg
  have gl := gridlim l lg
  have ls' : start w l<visible w g.s₀ ∧ visible w g.s₀<start w l+w.mark.length := by
    simpa using List.find?_some (show (a.ordered.map Span.hi).find? _=some _ from ls)
  have raw' : visible w g.raw=g.raw := by unfold visible at jl jr ⊢;omega
  have s₀ : visible w g.s₀=g.s₀ := by unfold visible at ls' ⊢;omega
  rw [raw'] at jl jr
  rw [s₀] at ls'
  have startJ := ls'.2.le.trans one.2
  have nz : g.sL≠[] := by intro nil;rw [nil] at rawSz; simp at rawSz;omega
  have b := interior_visible r key
  have rawLen : g.pp<g.qq := b.1.trans ((Nat.le_add_right ..).trans_lt b.2.1)
  have side := (whole_facing_side a rawLen nz).2
  have iUpper : start w i≤g.rawEnd := (Nat.le_add_right ..).trans hi
  obtain ⟨_,st,_⟩ := g.win.1.2.2.2.1
  obtain ⟨ord,bound,pq,last,eq,_⟩ := st.1
  rw [List.append_assoc] at eq
  have rawside := (seg_split _ _ _ ord bound eq).1
  change seg (output w) g.s₀ g.raw=g.sL at rawside
  have rawi : g.raw≤start w i := jr.le.trans two.2
  have rd' := RowConstruction.raw_read a (le_refl g.raw) rawi iUpper
  change seg (output w) g.raw (start w i)=seg g.X (g.pp+(g.raw-g.raw)) (EqualityRows.rawPos a (start w i)) at rd'
  simp only [Nat.sub_self,Nat.add_zero] at rd'
  have rest : w.mark <:+: (a.edits.block (a.edits.gap-1)).E ++ seg g.X g.pp (rawPos a (start w i)) := by
    rw [←side,←rd',←rawside,←r.reads j jg]
    have lastI := (Finset.mem_filter.mp gi).2
    have endW := (WindowStream.pre_window s.val w.pre).2
    change stop w≤(output w).length at endW
    rw [GapMid.seg_append _ (by omega : g.s₀≤g.raw) rawi (by omega)]
    exact seg_sub _ startJ two.2
  let H := GapMid.pw (w.a₀++w.a₁) 10
  let t := rawPos r.a (start w i)
  let K := seg g.X g.pp t
  let Z := g.X.drop (t+H.length)
  have geo := raw_coordinates g
  have rend : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  change g.raw≤start w i at rawi
  change start w i+w.mark.length≤g.rawEnd at hi
  have fit : t+w.mark.length≤g.X.length := by
    change g.pp+(start w i-g.raw)+w.mark.length≤g.X.length
    have bq : g.qq≤g.X.length := geo.2.1
    omega
  have near : g.pp≤t := Nat.le_add_right ..
  have mw : w.mark=H++w.a₀ := by change GapMid.pw _ w.mm++_=_;rw [r.ten]
  have rd := SlackRows.raw_mark r gi rawi hi
  change seg g.X t (t+w.mark.length)=w.mark at rd
  have pow := (seg_split g.X H w.a₀ (by omega : t≤t+w.mark.length) fit (rd.trans mw)).1
  have tail : g.X.drop g.pp=K++H++Z := by
    change g.X.drop g.pp=seg g.X g.pp t++H++g.X.drop (t+H.length)
    have e := S71d.seg_drop g.X (Nat.le_add_right t H.length)
    rw [pow] at e
    rw [List.append_assoc,e,S71d.seg_drop _ near]
  let hist := r.a.edits
  have pos : 0<hist.gap := (whole_facing_side a rawLen nz).1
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
  refine ⟨P,u,a,v,N,w.a₀++w.a₁,Z,M,B,hat,V,w.pre.2.2.1.1,ha,comp,eq ▸ tr,eq ▸ single,eq ▸ des,sp,edge,?_,by omega,?_⟩
  · change P.length+u.length+E.length=g.pp at sum
    change ((P++u++(E++K))++H).length=t+H.length
    simp only [List.length_append];omega
  · rw [inputSeg];exact S47.side_short (hyps s.val (by omega) (by decide) (by omega)).1 side

end BurnsideOdd.TenRows.SlackRows
