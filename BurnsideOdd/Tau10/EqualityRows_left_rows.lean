import BurnsideOdd.Tau10.EqualityRows_left_comparison

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind GapMid RunCls S71d WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem label_unique {z i j} (a : Cross w z i) (b : Cross w z j) : i=j := by
  obtain ⟨_,il,ir⟩ := a
  obtain ⟨_,jl,jr⟩ := b
  rcases lt_trichotomy i j with lt|eq|gt
  · have := marks_order (w:=w) lt;omega
  · exact eq
  · have := marks_order (w:=w) gt;omega

private theorem left_three (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (ends : r.b.flanks+r.b.clips=2) (anch : ¬r.a.clipped false) (arm : cut r.a 0<cut r.a 1)
    (c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (pos : c.Positioned) {a i v t : ℕ}
    (ea : chosenCut r.a a=cut r.a 1) (xa : Cross w (cut r.a 1) a)
    (gi : i∈grid w) (gv : v∈grid w) (gt : t∈grid w) (ai : a < i) (iv : i<v) (vt : v<t)
    (left : r.a.cuts.raw≤start w i) (right : start w t+w.mark.length≤r.a.cuts.rawEnd)
    (dl : c.d≤rawPos r.a (start w v)) (pr : rawPos r.a (start w v+w.mark.length)≤c.p)
    {loss : Wd m} (lost : c.P=r.a.p.near++loss) (short : S47.Short (ctxR s.val) 10 loss) : False := by
  have av := marks_order (w:=w) ai
  have iV := marks_order (w:=w) iv
  have vT := marks_order (w:=w) vt
  have mw := mark_positive (w:=w)
  have inside := (Finset.mem_filter.mp gv).2
  have right' : r.a.cuts.raw+(r.a.cuts.qq-r.a.cuts.pp)=r.a.cuts.rawEnd := rfl
  have co := raw_coordinates r.a.cuts
  have s0 : w.q≤start w i := by unfold start;omega
  have sr := clipped_stream r floor left (by omega) right s0 (Finset.mem_filter.mp gt).2
  apply left_comparison r odd floor full ends anch arm c pos ea xa (by omega)
    (Nat.add_le_add_left (Nat.sub_le_sub_right av _) _) dl pr sr
    (mark_pair r.a floor gi gv iv left (by omega)) (mark_pair r.a floor gv gt vt (by omega) right) _ lost short
  unfold rawPos at dl
  unfold rawCut
  constructor <;> omega

theorem equality_left_P (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (ends : r.b.flanks+r.b.clips=2) (kind : r.kind=.P) (sides : 0<r.b.sides) (per : r.b.periodic=1)
    (anch : ¬r.a.clipped false) (live : cut r.a 1<cut r.a 2) : False := by
  obtain ⟨c,on,pos⟩ := equality_ordinary r odd floor full kind sides per
  have nil : r.a.p.forward=[] := by change r.a.p=_ at on;rw [on]
  obtain ⟨v,hv⟩ := periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [Spelling.words,nil])
  obtain ⟨a,i,t,b,xa,xi,xt,_,ai,iv,vt,tb,sep,_,rawL,rawR⟩ := incident_marks r full kind hv nil
  have lm := RowConstruction.start_mono w ai
  have rm := RowConstruction.start_mono w tb
  have ⟨_,dl,pr⟩ := incident_frame r floor kind on xi xt hv iv vt (by omega) (by omega)
  have bound : cut r.a 2≤stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  obtain ⟨a',ea,xa'⟩ := arm_cut_left r full (live.trans_le bound)
  obtain rfl := label_unique xa xa'
  obtain ⟨tail,eq⟩ := P719.lcp_prefix_right c.D₃ c.D₁
  apply left_three r odd floor full ends anch (p_live r kind false) c pos ea xa xi.1
    (Finset.mem_filter.mp hv).1 xt.1 (sep live) iv vt (by omega) (by omega) dl pr (loss:=tail)
  · change r.a.p=_ at on
    rw [on,c.two.hL,←eq];simp only [Ordinary.armL,List.append_assoc]
  · exact (S47.side_short (hyps s.val (by omega) (by decide) (by omega)).1 (Blk.side_D₁ c.two)).infix
      (eq ▸ (List.suffix_append _ _).isInfix)

theorem equality_left_F (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (key : (r.kind,Budget.tuple r.b)=(.F,2,0,1,2,1,0)) (arm : cut r.a 0<cut r.a 1) : False := by
  have full := full_of_group r (Or.inr (Or.inr (by simp [ledger,key])))
  simp only [Budget.tuple,Prod.mk.injEq] at key
  obtain ⟨kind,fl,cl,ar,side,per,_⟩ := key
  obtain ⟨c,pos,sp⟩ := F_positioned r floor full kind ar side per
  obtain ⟨v,hv⟩ := periodic_housed r full per 2 4 (Or.inl ⟨rfl,rfl⟩) (by simp [sp,Spelling.words])
  obtain ⟨i,t,xi,xt,iv,vt,rawL,rawR⟩ := unstripped_borders r full side hv
  have ls := (sides_live r side).1
  have bound : cut r.a 2≤stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  obtain ⟨a,ea,xa⟩ := arm_cut_left r full (ls.trans_le bound)
  have high := (Finset.mem_filter.mp hv).2
  change cut r.a 2≤start w v ∧ start w v+w.mark.length≤cut r.a 3 at high
  have mw := mark_positive (w:=w)
  have lim : cut r.a 3≤stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  obtain ⟨i',ei,xi'⟩ := cut_cross r full 1 (by decide) ls (by change cut r.a 2<_;omega)
  change chosenCut r.a i'=cut r.a 2 at ei
  obtain rfl := label_unique xi xi'
  have ai := cross_order xa xi ls (by rintro rfl;omega)
  have l := marks_order (w:=w) iv
  have h := marks_order (w:=w) vt
  obtain ⟨dl,pr⟩ := F_donor r sp hv (by omega) (by omega)
  have ct := congrArg (fun u : Tuple => u.2.1) r.counts
  change r.b.clips=bit (r.a.clipped false)+bit (r.a.clipped true) at ct
  have anch : ¬r.a.clipped false := by intro hc;simp [bit,hc,cl] at ct;omega
  apply left_three r odd floor full (by omega) anch arm c pos ea xa xi.1 (Finset.mem_filter.mp hv).1 xt.1
    ai iv vt rawL rawR dl pr (loss:=c.D₁)
  · simpa [sp] using c.two.hL
  · exact S47.side_short (hyps s.val (by omega) (by decide) (by omega)).1 (Blk.side_D₁ c.two)

end BurnsideOdd.TenRows.EqualityRows
