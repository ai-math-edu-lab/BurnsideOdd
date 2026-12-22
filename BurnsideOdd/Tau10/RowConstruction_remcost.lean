import BurnsideOdd.Tau10.RowConstruction_outguard

namespace BurnsideOdd.TenRows.RowConstruction

open Classical RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s} (a : Layout w)

def HardF : Prop := (flanks a+clips a=2 ∧ 0<periodic a ∧ 0<sides a) ∨ (sides a=2 ∧ periodic a=1)

theorem paid_ends (paid : flanks a+clips a=2) (r : Bool) : a.clipped r ∨ (a.flank r).lo<(a.flank r).hi := by
  have bound (i : Bool) : (a.flank i).live+bit (a.clipped i)≤1 := by
    by_cases cl : a.clipped i
    · simp [bit,cl,(clip_absent a i cl).1]
    · simp only [bit,ite_eq_right cl,Nat.add_zero,Span.live];split <;> omega
  have l := bound false;have h := bound true
  unfold flanks clips at paid
  by_contra! absent
  have nil : bit (a.clipped r)=0 := ite_eq_right absent.1
  have zero : (a.flank r).live=0 := ite_eq_right (by omega)
  change bit (a.clipped r)=0 at nil
  cases r <;> omega

theorem clip_live (r : Bool) (cl : a.clipped r) : (a.arm r).lo<(a.arm r).hi := by
  obtain ⟨b0,b6⟩ := bd_ends a
  have limit : w.q<stop w := by have := w.pre.2.1.1.length_pos;unfold stop;omega
  cases r <;> simp only [Layout.clipped,Bool.false_eq_true,ite_true,ite_false] at cl <;>
    simp only [Layout.arm,Layout.slot,Layout.span,Bool.false_eq_true,ite_true,ite_false,
      show 0+1=1 by decide,show 5+1=6 by decide,b0,b6,visible] <;> omega

theorem hard_slot_price (floor : 377≤n) (tight : Tight s.val w.V) (hard : HardF a)
    (live : (a.slot 2).lo<(a.slot 2).hi) {b : Wd m}
    (hb : b ∈ (ctxR s.val).Root) (fr : FracPower b a.p.ordinary) :
    a.p.ordinary.length<33*b.length := by
  let f := inputCut a 2
  let e := inputCut a 3
  have fore : e=f+a.p.ordinary.length := by simp [f,e,inputCut,Spelling.words,Nat.add_assoc]
  have eq : seg a.cuts.X f e=a.p.ordinary := by
    let U := a.p.near++a.p.side₁
    have spell : a.cuts.X=U++a.p.ordinary++(a.p.side₂++a.p.forward++a.p.far) := by
      simpa [U,Spelling.words,List.append_assoc] using a.spell
    have sz : f=U.length := by simp [f,inputCut,Spelling.words,U]
    rw [fore,sz];exact GapMid.seg_eq spell
  have fr' : FracPower b (seg a.cuts.X f e) := by rw [eq];exact fr
  have hi : e≤a.cuts.X.length := by
    have q := slot_order a (show 3≤6 by decide)
    change e≤ inputCut a 6 at q
    simpa only [inputCut,Spelling.words,List.take_succ_cons,List.take_zero,List.take_nil,List.flatten_cons,
      List.flatten_nil,List.append_nil] using (q.trans_eq (show inputCut a 6=a.cuts.X.length by rw [a.spell];rfl))
  obtain ⟨pq,ord,qe,sh⟩ := input_band a floor tight
  obtain ⟨l,r⟩ := slot_open a live
  change lowCut a<e at l;change f<upCut a at r
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have bp := (ax.root_primitive b hb).length_pos
  have vis : min e (upCut a)-max f (lowCut a)<12*b.length := by
    let u := max f (lowCut a)
    let v := min e (upCut a)
    have sv : seg a.cuts.X u v <:+: seg a.cuts.X (lowCut a) (upCut a) := seg_sub _ (le_max_right ..) (Nat.min_le_right ..)
    have fv := S47.frac_sub fr' (seg_sub a.cuts.X (le_max_left f (lowCut a)) (Nat.min_le_left e (upCut a)))
    have s := sh b hb _ sv fv
    rwa [S71d.length_seg _ (show v≤a.cuts.X.length from (Nat.min_le_left ..).trans hi)] at s
  have hard' := hard
  have sidePos : 0<sides a := by rcases hard with h|h <;> omega
  have leftFull : (a.slot 1).lo<(a.slot 1).hi → lowCut a≤f := fun h => (slot_open a h).1.le
  have rightFull : (a.slot 3).lo<(a.slot 3).hi → e≤upCut a := fun h => (slot_open a h).2.le
  have ends : lowCut a≤f ∨ e≤upCut a := by
    by_cases sl : (a.slot 1).lo<(a.slot 1).hi
    · exact Or.inl (leftFull sl)
    · apply Or.inr;apply rightFull;unfold sides Span.live bit at sidePos;split_ifs at sidePos <;> omega
  have paidL (miss : f<lowCut a) : w.q<a.cuts.raw := by
    have dead : ¬(a.slot 1).lo<(a.slot 1).hi := fun h => miss.not_ge (leftFull h)
    have paid : flanks a+clips a=2 := by
      rcases hard' with h|h
      · exact h.1
      · unfold sides Span.live bit at h;split_ifs at h <;> omega
    rcases paid_ends a paid false with cl|fl
    · have h := (slot_open a (i:=0) (clip_live a false cl)).1
      change lowCut a < inputCut a 1 at h
      have := slot_order a (show 1≤2 by decide);change _≤f at this;omega
    · change visible w w.q<visible w a.cuts.s₀ at fl
      unfold visible at fl;unfold ProductCuts.raw;omega
  have paidR (miss : upCut a<e) : a.cuts.rawEnd<stop w := by
    have dead : ¬(a.slot 3).lo<(a.slot 3).hi := fun h => miss.not_ge (rightFull h)
    have paid : flanks a+clips a=2 := by
      rcases hard' with h|h
      · exact h.1
      · unfold sides Span.live bit at h;split_ifs at h <;> omega
    rcases paid_ends a paid true with cl|fl
    · have h := (slot_open a (i:=5) (clip_live a true cl)).2
      have := slot_order a (show 3≤5 by decide);change e≤_ at this;omega
    · change visible w a.cuts.s₃<visible w (stop w) at fl
      have := a.endSide;unfold visible at fl;omega
  by_cases left : f<lowCut a
  · have outside := paidL left
    have cut : lowCut a=a.cuts.pp := by simp only [lowCut,windowRaw];omega
    rw [cut] at l left vis ends
    obtain ⟨P,v,S,gd,le,sd⟩ := left_outguard a floor outside
    have lost := head_short10 ax hb left.le l hi fr' gd le sd
    omega
  by_cases right : upCut a<e
  · have outside := paidR right
    have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
    have cut : upCut a=a.cuts.qq := by simp only [upCut,windowRaw,ProductCuts.rawEnd];unfold ProductCuts.rawEnd at outside;omega
    rw [cut] at r right vis ends
    obtain ⟨P,v,S,gd,le,sd⟩ := right_outguard a floor outside
    have lost := tail_short10 ax hb r right.le hi fr' gd le sd
    omega
  omega

end BurnsideOdd.TenRows.RowConstruction
