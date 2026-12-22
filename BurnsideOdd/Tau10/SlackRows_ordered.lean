import BurnsideOdd.Tau10.SlackRows_right_facing
import BurnsideOdd.Tau10.SlackRows_anchor

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71 S71b S71c S71d GapMid EqualityRows CanAlt RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem previous_site (a : Layout w) (floor : 377≤n) (nz : 0<a.edits.gap) :
    ∃ u, OccAt (ctxR s.val) 53 a.cuts.X ((labels a.cuts).getD (a.edits.gap-1) 0) u ∧
      let e := (labels a.cuts).getD (a.edits.gap-1) 0 + u.length
      e≤a.cuts.pp ∧ S47.Short (ctxR s.val) 10 (seg a.cuts.X e a.cuts.pp) := by
  let i := a.edits.gap-1
  let g := a.cuts
  have bd := a.edits.bound
  have ix : i<(labels g).length := by dsimp [i,g];omega
  have eq : i+1=a.edits.gap := by dsimp [i];omega
  have mem : (labels g).getD i 0 ∈ labels g := by rw [CanAlt.getD_lt _ ix];exact List.getElem_mem ix
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have hx := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (scanX g)
  obtain ⟨P₀,x₀,P,x,K,y,S,b₀,b₁,d,v,L,d₁,d₂,e₁,e₂,R,oc,_,_,_,ty,_,tail,_⟩ :=
    a.edits.facingTurn i ix (Or.inl eq)
  obtain ⟨tr,lbl⟩ := GapMid.turned_of_occ s.val (tieCR s.val) ax hx mem oc
  let u := x₀++K++y
  have pp := (raw_coordinates g).1.trans (raw_coordinates g).2.1
  have word : g.X=(P₀++u)++e₂++g.X.drop g.pp := by
    simpa only [tail eq,List.append_assoc,u] using tr.1.1
  have len := congrArg List.length word
  simp only [List.length_append,List.length_drop] at len
  have side : seg g.X (P₀.length+u.length) g.pp=e₂ := by
    simpa only [List.length_append,show P₀.length+u.length+e₂.length=g.pp by omega] using GapMid.seg_eq word
  refine ⟨u,⟨P₀,S,tr.1,lbl⟩,?_⟩
  change (labels g).getD i 0+u.length≤g.pp ∧ _
  rw [←lbl]
  exact ⟨by omega,side ▸ S47.side_short ax (Blk.side_E₂ ty)⟩

theorem next_at_visible (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) (left : ¬r.a.clipped false) (right : ¬r.a.clipped true)
    (ix : r.a.edits.gap<(labels r.a.cuts).length) :
    r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0 := by
  let a := r.a
  let g := a.cuts
  let σ := labels g
  let i := a.edits.gap
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) (scanX g)
  have src := r.source
  rw [(parameters r key).1] at src
  have old := RowConstruction.original_p _ src.2.2.2
  obtain ⟨al,ar⟩ := both_arms r key
  obtain ⟨R,v,S,on,qr,shR⟩ := RowConstruction.guards a floor old true ar
  have pl : g.pp<g.left.length := RowConstruction.original_positive a old false al
  have iv := interior_visible r key
  have pq : g.pp<g.qq := iv.1.trans ((Nat.le_add_right ..).trans_lt iv.2.1)
  have nz : 0 < i := by
    by_contra! h
    have z : a.edits.gap=0 := by change i=0;omega
    have h1 := (a.edits.beginning z).2.2
    have h2 := (a.edits.afterGap ix).1
    simp only [z,ite_true]  at h2
    change g.qq=a.edits.initial at h2
    change g.pp=min a.edits.initial g.left.length at h1
    omega
  obtain ⟨u,ou,ep,shL⟩ := previous_site a floor nz
  let l := σ.getD (i-1) 0
  let t := σ.getD i 0
  change OccAt _ _ g.X l u at ou
  change l+u.length≤g.pp at ep
  change S47.Short _ 10 (seg g.X (l+u.length) g.pp) at shL
  change g.qq≤R.length at qr
  have rawEnd : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  change ¬(g.raw<w.q ∧ w.q<a.bd 1) at left
  change ¬(a.bd 5<stop w ∧ stop w<g.rawEnd) at right
  change visible w (a.bd 0)<visible w (a.bd 1) at al
  change visible w (a.bd 5)<visible w (a.bd 6) at ar
  have beginW : w.q≤g.raw := by unfold visible at al;omega
  have endW : g.rawEnd≤stop w := by unfold visible at ar;omega
  have stream := clipped_stream r floor (b:=g.raw) (e:=g.rawEnd) le_rfl (by omega) le_rfl beginW endW
  change S47.Short _ 12 (seg g.X (g.pp+(g.raw-g.raw)) (g.pp+(g.rawEnd-g.raw))) at stream
  simp only [Nat.sub_self,Nat.add_zero,show g.pp+(g.rawEnd-g.raw)=g.qq by omega] at stream
  have bound := (show OccAt _ 53 g.X R.length v from ⟨R,S,on.1,rfl⟩).end_le
  have sh : S47.Short (ctxR s.val) 32 (seg g.X (l+u.length) R.length) := by
    rw [←seg_append g.X (ep.trans pq.le) qr (by omega),←seg_append g.X ep pq.le (by omega)]
    exact (shL.append stream).append shR
  have sorted : σ.Pairwise (· < ·) := canCfgW_sorted ax H _ _ _
  have inc {j k : ℕ} (hk : k<σ.length) (lt : j<k) : σ.getD j 0<σ.getD k 0 := by
    have hj : j<σ.length := lt.trans hk
    rw [CanAlt.getD_lt _ hj,CanAlt.getD_lt _ hk]
    exact List.pairwise_iff_getElem.mp sorted _ _ hj hk lt
  have mem : R.length∈σ := on.2
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mem
  have eql : σ.getD j 0=R.length := (CanAlt.getD_lt _ hj).trans ej
  have li : l<t := inc ix (by omega)
  have ij : i≤j := by
    by_contra! h
    by_cases eq : j=i-1
    · have eq' : l=R.length := by simpa only [l,eq] using eql
      omega
    · have := inc (k:=i-1) (by change i<(labels r.a.cuts).length at ix;change _<(labels r.a.cuts).length;omega) (show j < i-1 by omega)
      change σ.getD j 0<l at this
      omega
  change g.qq≤t
  rcases eq_or_lt_of_le ij with e|lt
  · exact (show t=R.length from by simpa only [t,e] using eql) ▸ qr
  have tr : t<R.length := eql ▸ inc hj lt
  have memI : t∈σ := by dsimp [t];rw [CanAlt.getD_lt _ ix];exact List.getElem_mem ix
  obtain ⟨P,x,_,_,K,y,V,_,_,_,_,_,_,_,_,_,_,oc,_⟩ := a.edits.facingTurn i ix (Or.inr rfl)
  obtain ⟨sel,lbl⟩ := GapMid.turned_of_occ s.val (tieCR s.val) ax H memI oc
  have oi : OccAt _ 53 g.X t (x++K++y) := ⟨P,V,sel.1,lbl⟩
  obtain ⟨c,hc,fc,big⟩ := oi.root
  have cross := intervening_high ax ou oi ⟨R,S,on.1,rfl⟩ li tr (by omega)
    (by simpa only [seg,List.drop_take,S71b.win] using sh) hc fc big
  have inside := win_sub g.X (i:=t) (l:=(x++K++y).length) (j:=g.pp) (m:=g.qq-g.pp)
    (by omega) (by omega) oi.end_le
  rw [oi.win] at inside
  exact False.elim (RowConstruction.copy_not_frac a floor ⟨c,hc,S47.frac_sub fc (by simpa only [seg,List.drop_take,S71b.win] using inside)⟩)

end BurnsideOdd.TenRows.SlackRows
