import BurnsideOdd.Tau10.EqualityRows_specified
import BurnsideOdd.Tau10.EqualityRows_anchor

namespace BurnsideOdd.TenRows.EqualityRows

open WindowBranches RankR RankCtx Ind Final GapMid Sp12C S71 S71c S71d S47h RunCls

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  {g : ProductCuts w} {A B : Wd m}

open private outward_guard from BurnsideOdd.Tau10.EqualityRows_anchor in
theorem anchor_outer_limit {p} (r : RealizedRow w p) (floor : 377≤n) (full : Full r.b) {d : Bool}
    (nc : ¬r.a.clipped d) {E : ℕ} (wf : E≤(r.a.rawWord d).length)
    (stream : S47.Short (ctxR s.val) 12 (seg (r.a.rawWord d) (nearEdge r.a d) E))
    {i v} (occ : OccAt (ctxR s.val) 53 (r.a.rawWord d) i v) (hi : i<nearEdge r.a d)
    (he : i+v.length≤E) : i+v.length≤nearEdge r.a d := by
  by_contra! enters
  obtain ⟨P,u,S,on,pre,side⟩ := outward_guard r floor full nc
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have guard : OccAt (ctxR s.val) 53 (r.a.rawWord d) P.length u := ⟨P,S,on.1,rfl⟩
  rcases lt_trichotomy i P.length with bef|eq|aft
  · have := occ.lt_end ax (by change 11≤53;decide) guard bef;omega
  · subst i;rw [occ.unique guard] at enters;omega
  · have sh := side.append stream
    rw [GapMid.seg_append _ pre (by omega) wf,L718.seg_eq_win] at sh
    obtain ⟨f,hf,frac,big⟩ := occ.root
    have price := WindowPrefix.guard_entry_bound10 s.val ax guard occ aft hf frac sh he wf
    change v.length < (11+(10+12))*f.length at price
    omega

open private bd0 bd6 from BurnsideOdd.Tau10.EqualityRows_edges in
theorem anchor_mark_location {p} (r : RealizedRow w p) {c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B}
    (on : Ordinary.OnRow r.a c) {j} (pa : PosAt c j) (d : Bool) (nc : ¬r.a.clipped d)
    (occupied : ((r.a.arm d).marks w).Nonempty) :
    if d then start w (j+5)+w.mark.length≤r.a.cuts.rawEnd ∧ r.a.cuts.rawEnd≤stop w
    else 1≤j ∧ w.q≤r.a.cuts.raw ∧ r.a.cuts.raw≤start w (j-1) := by
  have ⟨b1,b5⟩ := cut_arms r on pa
  have ⟨_,_,bj,ej,le,_,_,_,_,re⟩ := pa
  have wm := mark_positive (w:=w)
  have early := marks_order (w:=w) (show j<j+4 by omega)
  change start w (j+4)+w.mark.length ≤ stop w at ej
  obtain ⟨h,mh⟩ := occupied
  obtain ⟨_,lo,hi⟩ := Finset.mem_filter.mp mh
  have mono {a b : ℕ} (ab : a≤b) : start w a≤start w b := by
    have := Nat.mul_le_mul_right w.V.length ab
    unfold start;omega
  cases d
  · change 1≤j ∧ _ ∧ _
    change ¬(r.a.cuts.raw < w.q ∧ w.q<r.a.bd 1) at nc
    change visible w (r.a.bd 0)≤start w h at lo
    change start w h+w.mark.length≤visible w (r.a.bd 1) at hi
    rw [b1] at hi nc
    rw [bd0] at lo
    unfold visible at lo hi
    have edge : w.q≤r.a.cuts.raw := by omega
    have hj : h<j := by by_contra! bad;have := mono bad;omega
    have := mono (show h≤j-1 by omega)
    have lim := (Finset.mem_filter.mp (Finset.mem_filter.mp mh).1).2
    change start w h+w.mark.length≤stop w at lim
    exact ⟨by omega,edge,by omega⟩
  · change _≤r.a.cuts.rawEnd ∧ r.a.cuts.rawEnd≤stop w
    change ¬(r.a.bd 5<stop w ∧ stop w<r.a.cuts.rawEnd) at nc
    change visible w (r.a.bd 5)≤start w h at lo
    change start w h+w.mark.length≤visible w (r.a.bd 6) at hi
    rw [b5] at lo nc
    rw [bd6] at hi
    unfold visible at lo hi
    have edge : r.a.cuts.rawEnd≤stop w := by omega
    have hj : j+4<h := by by_contra! bad;have := mono bad;omega
    have := mono (show j+5≤h by omega)
    exact ⟨by omega,edge⟩

end BurnsideOdd.TenRows.EqualityRows
