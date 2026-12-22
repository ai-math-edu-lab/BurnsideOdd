import BurnsideOdd.Tau10.SlackRows_housed_borders

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind GapMid S71d EqualityRows WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem right_restored (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (anch : ¬r.a.clipped true) (nd : (flankCuts r.a true).Nodup)
    (all : ∀ c∈flankCuts r.a true, ∃ i∈grid w, r.a.firstSplit i=some c ∧ EqualityRows.Cross w c i) :
    ∃ i j, i∈grid w ∧ j∈grid w ∧ r.a.firstSplit i=some (visible w (r.a.bd 5)) ∧
      start w i+w.mark.length≤start w j ∧ start w j<r.a.cuts.rawEnd ∧
      r.a.cuts.rawEnd<start w j+w.mark.length ∧ start w j+w.mark.length≤r.a.cuts.s₃ ∧
      r.a.edits.gap<(labels r.a.cuts).length ∧ r.a.cuts.sR=(r.a.edits.block r.a.edits.gap).D ∧
      inverseWord s w.mark <:+: inverseWord s (r.a.edits.block r.a.edits.gap).D ++
        inverseWord s (seg r.a.cuts.X (rawPos r.a (start w i+w.mark.length)) r.a.cuts.qq) := by
  let a := r.a
  let g := a.cuts
  obtain ⟨i,gi,si,ci⟩ := all (visible w (a.bd 5)) (by simp [a,flankCuts,anch])
  obtain ⟨j,gj,sj,cj⟩ := all (visible w g.rawEnd) (by simp [a,g,flankCuts,anch])
  obtain ⟨l,gl,sl,cl⟩ := all (visible w g.s₃) (by simp [a,g,flankCuts,anch])
  have arm := both_arms r key
  obtain ⟨e0,e6⟩ := RowConstruction.bd_ends a
  change visible w (a.bd 0)<visible w (a.bd 1) ∧ visible w (a.bd 5)<visible w (a.bd 6) at arm
  rw [e0,e6] at arm
  have ends := (RowConstruction.copy_cuts g).2
  have ne : visible w g.rawEnd≠visible w g.s₃ := by
    simp only [flankCuts,ite_true,ite_eq_right (by intro h;exact (anch h).elim),List.cons_append,List.nil_append,List.nodup_cons,
      List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    exact nd.2.2.1
  have later : visible w g.rawEnd<visible w g.s₃ := lt_of_le_of_ne
    (max_le_max_left _ (min_le_min_right _ (by omega : g.rawEnd≤g.s₃))) ne
  have ij := (split_order si sj arm.2).2
  have jl := (split_order sj sl later).2
  have vis (x t : ℕ) (gt : t∈grid w) (lo : start w t<visible w x) (hi : visible w x<start w t+w.mark.length) :
      visible w x=x := by
    have endT := (Finset.mem_filter.mp gt).2
    have beginT : w.q≤start w t := by unfold start;omega
    unfold visible at lo hi ⊢;omega
  have eqE := vis _ _ gj cj.2.1 cj.2.2
  have eqS := vis _ _ gl cl.2.1 cl.2.2
  have jlo := cj.2.1;have jhi := cj.2.2;rw [eqE] at jlo jhi
  have llo := cl.2.1;rw [eqS] at llo
  have nz : g.sR≠[] := by intro z;rw [z,List.length_nil,Nat.add_zero] at ends;exact ne (congrArg (visible w) ends)
  have active : a.edits.gap<(labels g).length := by
    have bound := a.edits.bound
    exact lt_of_le_of_ne bound (fun e => nz (a.edits.ending e).1)
  have side := (a.edits.afterGap active).2.1
  have vstart : g.raw≤visible w (a.bd 5) := by
    have le := RowConstruction.bd_mono a (by decide : 1≤5)
    have le' := max_le_max_left w.q (min_le_min_right (stop w) le)
    have h := arm.1
    change visible w g.raw<visible w (a.bd 1) at h
    have rg : g.raw≤visible w g.raw := by unfold visible at h ⊢;omega
    exact rg.trans (h.le.trans le')
  have begin := ci.2.2
  have rawi : g.raw≤start w i+w.mark.length := vstart.trans begin.le
  have pq := (raw_coordinates g).1
  have rd := RowConstruction.raw_read a rawi (by omega : start w i+w.mark.length≤g.rawEnd) le_rfl
  have rawE : rawPos a g.rawEnd=g.qq := by
    change g.pp+(g.raw+(g.qq-g.pp)-g.raw)=g.qq;omega
  change seg (output w) (start w i+w.mark.length) g.rawEnd=seg g.X (rawPos a (start w i+w.mark.length)) (rawPos a g.rawEnd) at rd
  rw [rawE] at rd
  obtain ⟨_,st,_⟩ := g.win.1.2.2.2.1
  obtain ⟨ord,bound,pq',last,eq,_⟩ := st.1
  rw [List.append_assoc] at eq
  obtain ⟨_,two⟩ := seg_split _ _ _ ord bound eq
  obtain ⟨_,out⟩ := seg_split _ _ _ (by unfold ProductCuts.rawEnd ProductCuts.raw at ends;omega) bound two
  change seg (output w) (g.raw+(seg g.X g.pp g.qq).length) g.s₃=g.sR at out
  rw [GapMid.length_seg _ pq' last] at out
  have text : w.mark <:+: seg g.X (rawPos a (start w i+w.mark.length)) g.qq ++ (a.edits.block a.edits.gap).D := by
    rw [←side,←rd,←out]
    change w.mark <:+: seg (output w) (start w i+w.mark.length) g.rawEnd ++ seg (output w) g.rawEnd g.s₃
    rw [seg_append _ (by omega) (by omega) bound]
    exact Eq.mp (congrArg (fun word => word <:+: seg (output w) (start w i+w.mark.length) g.s₃) (r.reads j gj))
      (seg_sub _ ij (jl.trans llo.le))
  refine ⟨i,j,gi,gj,si,ij,jlo,jhi,jl.trans llo.le,active,side,?_⟩
  simpa only [inverseWord,winv_append] using S47.winv_infix (ctxR s.val).inv text

theorem vacant_right_cuts (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (vac : r.a.middleHousing=0) (mid : r.a.p.ordinary≠[]) :
    (flankCuts r.a true).Nodup ∧ ∀ c∈flankCuts r.a true, ∃ i∈grid w, r.a.firstSplit i=some c ∧ EqualityRows.Cross w c i := by
  have parts : nominal r.a=flankCuts r.a false++flankCuts r.a true := by
    simp [nominal,flankCuts,innerCuts,mid,List.append_assoc]
  obtain ⟨nd,all⟩ := vacant_cuts r key vac
  rw [parts] at nd all
  refine ⟨(List.pairwise_append.mp nd).2.1,?_⟩
  intro c hc
  obtain ⟨i,gi,hi,lo,up⟩ := all c (List.mem_append_right _ hc)
  exact ⟨i,gi,hi,gi,lo,up⟩

theorem prior_suffix (a : Layout w) :
    a.cuts.X.drop a.cuts.pp <:+ ((TState.ofWord (ctxR s.val) 53 a.cuts.X).run (ctxR s.val) ((labels a.cuts).take a.edits.gap)).word := by
  by_cases zero : a.edits.gap=0
  · rw [zero,List.take_zero];simpa [TState.run,TState.ofWord_word] using List.drop_suffix a.cuts.pp a.cuts.X
  let i := a.edits.gap-1
  have eq : i+1=a.edits.gap := by dsimp [i];omega
  have bd := a.edits.bound
  have ix : i<(labels a.cuts).length := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,L,_,_,_,e₂,R,_,_,_,_,ty,post,tail,_⟩ :=
    a.edits.facingTurn i ix (Or.inl eq)
  have endEq : R=a.cuts.X.drop a.cuts.pp := List.append_cancel_left (ty.hR.symm.trans (tail eq))
  rw [eq,endEq] at post
  exact ⟨_,post.symm⟩

theorem next_facing_data (a : Layout w) (ix : a.edits.gap<(labels a.cuts).length) :
    let C := ctxR s.val
    let st := TState.ofWord C 53 a.cuts.X
    let σ := labels a.cuts
    let i := a.edits.gap
    let b := a.edits.block i
    ∃ P₀ x₀ P x core y S root₀ root₁ root v L d₁ d₂ e₁ e₂ R,
      st.Occ C (σ.getD i 0) P₀ x₀ core y S root₀ ∧
      (st.run C (σ.take i)).Occ C (σ.getD i 0) P x core y S root₁ ∧
      root∈C.Root ∧ C.IsCompl root (x++core++y) v ∧
      C.Type2 P S v L d₁ d₂ b.D b.v e₁ e₂ b.E R ∧
      a.cuts.X.drop a.cuts.pp <:+ P++(x++core++y)++S ∧
      (a.cuts.pp<P₀.length → d₁=seg a.cuts.X a.cuts.qq P₀.length) := by
  obtain ⟨P₀,x₀,P,x,core,y,S,b₀,b₁,root,v,L,d₁,d₂,e₁,e₂,R,oc,oc',hr,cp,ty,_,_,side⟩ :=
    a.edits.facingTurn _ ix (Or.inr rfl)
  exact ⟨P₀,x₀,P,x,core,y,S,b₀,b₁,root,v,L,d₁,d₂,e₁,e₂,R,oc,oc',hr,cp,ty,
    TState.occ_word oc' ▸ prior_suffix a,side rfl⟩

end BurnsideOdd.TenRows.SlackRows
