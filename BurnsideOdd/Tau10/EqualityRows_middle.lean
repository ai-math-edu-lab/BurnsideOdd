import BurnsideOdd.Tau10.EqualityRows_edges

namespace BurnsideOdd.TenRows.EqualityRows

open Classical WindowBranches RankR Ind S71 S71b S71d GapMid RunCls S47h Sp12E

noncomputable section

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem pattern_read (i K : ℕ) (fit : start w (i+K)+w.mark.length ≤ stop w) :
    seg (output w) (start w i) (start w (i+K)+w.mark.length) = Pat (w.V.rotate w.kr) w.mark K := by
  let Y := w.V.rotate w.kr
  have rot : Y = w.mark++w.G := w.pre.2.2.1.2.2.2.1
  have pre : ([] : Wd m) ++ Pat Y w.mark K <+: GapMid.pw Y (K+1) := by
    simp only [List.nil_append,Pat,GapMid.pw_succ']
    exact (List.prefix_append_right_inj _).mpr (rot ▸ List.prefix_append _ _)
  have pos := w.pre.2.1.1.length_pos
  have pow := (MiddlePhase.from_pre w.pre).2.2.1
  have len : (Pat Y w.mark K).length = K*w.V.length+w.mark.length := by simp [Y,length_pat]
  have off : start w (i+K)+w.mark.length=start w i+(Pat Y w.mark K).length := by
    rw [len]; simp [start,Nat.add_mul]; omega
  have read := S71b.win_eq (pre:=[]) (i:=w.kr%w.V.length + i*w.V.length) pos pow
    (show w.V.rotate w.kr=Y from rfl) (by unfold start stop at fit; rw [Nat.add_mul] at fit; omega)
    (by simp [Nat.add_mul_mod_self_right]) pre
  rw [off,L718.seg_eq_win,Nat.add_sub_cancel_left]
  simpa only [start,Nat.add_assoc] using read

theorem parent_read (a : Layout w) {x y b e : ℕ}
    (inside : w.q ≤ b ∧ e ≤ stop w ∧ b < e)
    (low : visible w (project a.cuts x) ≤ b)
    (high : e ≤ visible w (project a.cuts y)) :
    seg (output w) b e <:+: seg a.cuts.X x y := by
  let g := a.cuts
  have st := g.win.1.2.2.2.1.2.1.1
  let u := g.pp+(b-g.raw)
  let v := g.pp+(e-g.raw)
  change visible w (project g x) ≤ b at low
  change e ≤ visible w (project g y) at high
  unfold visible project at low high
  have p := st.2.2.1
  have h₁ : g.raw ≤ b := by omega
  have h₂ : e ≤ g.raw+(g.qq-g.pp) := by omega
  have pv : v ≤ g.qq := by dsimp [v]; omega
  have ux : x ≤ u := by dsimp [u]; omega
  have vy : v ≤ y := by dsimp [v]; omega
  have h := MiddlePhase.transport st (a:=u) (b:=v) (by dsimp [u];omega) (by dsimp [u,v];omega) pv
  change seg (output w) (g.raw+(u-g.pp)) (g.raw+(v-g.pp)) = seg g.X u v at h
  have one : g.raw+(u-g.pp)=b := by dsimp [u];omega
  have two : g.raw+(v-g.pp)=e := by dsimp [v];omega
  rw [one,two] at h
  rw [h]; exact seg_sub _ ux vy

theorem slot_nil (a : Layout w) {i : ℕ} (h : a.p.words[i]? = some []) : (a.slot i).live=0 := by
  have eq : (a.p.words.take (i+1)).flatten = (a.p.words.take i).flatten := by
    simp [List.take_add_one,h]
  simp [Layout.slot,Layout.span,Layout.bd,eq,Span.live,bit]

private theorem lt_live {I : Span} (one : I.live=1) : I.lo<I.hi := by
  by_contra! h
  simp [Span.live,bit,not_lt_of_ge h] at one

theorem active_middle {p} (r : RealizedRow w p) (arms : r.b.arms=2) (sides : r.b.sides=2) :
    (r.a.slot 0).lo < (r.a.slot 0).hi ∧ (r.a.slot 1).lo < (r.a.slot 1).hi ∧
    (r.a.slot 3).lo < (r.a.slot 3).hi ∧ (r.a.slot 5).lo < (r.a.slot 5).hi := by
  have c := r.counts
  simp only [Budget.tuple,Prod.mk.injEq] at c
  have cap (i : ℕ) : (r.a.slot i).live≤1 := by unfold Span.live bit; split <;> decide
  have armsEq : r.b.arms = (r.a.slot 0).live+(r.a.slot 5).live := c.2.2.1
  have := cap 0; have := cap 1; have := cap 3; have := cap 5
  exact ⟨lt_live (by omega),lt_live (by omega),lt_live (by omega),lt_live (by omega)⟩

private theorem label_at {p} (r : RealizedRow w p) (full : Full r.b)
    (I : Span) (mem : I ∈ r.a.pieces) (live : I.lo<I.hi) (bound : I.hi<stop w) :
    ∃ i, chosenCut r.a i=I.hi ∧ start w i<I.hi ∧ I.hi<start w i+w.mark.length := by
  obtain ⟨i,⟨h,eq⟩,_⟩ := boundary_label r full (List.mem_filter.mpr ⟨mem,decide_eq_true live⟩) bound
  have sp := chosen_spec r.a h
  exact ⟨i,eq,eq ▸ sp.2.1,eq ▸ sp.2.2.1⟩

theorem forward_pattern {p} (r : RealizedRow w p) (full : Full r.b)
    (arms : r.b.arms=2) (sides : r.b.sides=2) (periodic : r.b.periodic=1)
    {d e ρ : Wd m} (spell : r.a.p=⟨r.a.cuts.left,d,[],e,ρ,r.a.cuts.right⟩)
    (mid : r.a.cuts.middle=d++e++ρ) :
    Pat (w.V.rotate w.kr) w.mark 2 <:+: r.a.cuts.middle := by
  let a := r.a
  let z := fun i => visible w (a.bd i)
  have ⟨h0,h1,h3,h5⟩ := active_middle r arms sides
  change z 0 < z 1 at h0
  change z 1 < z 2 at h1
  change z 3 < z 4 at h3
  change z 5 < z 6 at h5
  have eq : z 2=z 3 := by simp [z,a,Layout.bd,spell,Spelling.words]
  have lim (i : ℕ) : z i ≤ stop w := max_le (Nat.le_add_right ..) (min_le_right ..)
  have lbound (i : ℕ) : w.q ≤ z i := le_max_left ..
  have house := (saturated r full).2.1.trans periodic
  have empty : (a.slot 2).marks w = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have b := (Finset.mem_filter.mp hi).2
    change z 2≤start w i ∧ start w i+w.mark.length≤z 3 at b
    have := mark_positive (w:=w)
    omega
  change (((a.slot 2).marks w) ∪ ((a.slot 4).marks w)).card=1 at house
  rw [empty,Finset.empty_union] at house
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0<((a.slot 4).marks w).card by omega)
  have b := (Finset.mem_filter.mp hj).2
  change z 4≤start w j ∧ start w j+w.mark.length≤z 5 at b
  have mark := mark_positive (w:=w)
  have lm (i : ℕ) (hi : i<6) : a.slot i ∈ r.a.pieces := by
    unfold Layout.pieces
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi)))
  obtain ⟨t,et,st,tt⟩ := label_at r full (a.slot 0) (lm 0 (by decide)) h0 (by change z 1 < _; have := lim 6; omega)
  obtain ⟨u,eu,su,tu⟩ := label_at r full (a.slot 1) (lm 1 (by decide)) h1 (by change z 2 < _; have := lim 6; omega)
  obtain ⟨v,ev,sv,tv⟩ := label_at r full (a.slot 3) (lm 3 (by decide)) h3 (by change z 4 < _; have := lim 6; omega)
  change chosenCut _ t=z 1 at et
  change chosenCut _ u=z 2 at eu
  change chosenCut _ v=z 4 at ev
  change _ < z 1 at st
  change z 1 < _ at tt
  change _ < z 2 at su
  change z 2 < _ at tu
  change _ < z 4 at sv
  change z 4 < _ at tv
  have tu' : t<u := by
    by_contra! ge
    rcases ge.eq_or_lt with E|lt
    · subst E; omega
    · have := marks_order (w:=w) lt; omega
  have uv' : u<v := by
    by_contra! ge
    rcases ge.eq_or_lt with E|lt
    · subst E; omega
    · have := marks_order (w:=w) lt; omega
  have vj : v<j := by
    by_contra! ge
    rcases ge.eq_or_lt with E|lt
    · subst E; omega
    · have := marks_order (w:=w) lt; omega
  have low : z 1 ≤ start w (t+1) := by have := marks_order (w:=w) (show t < t+1 by omega); omega
  have high : start w (t+1+2)+w.mark.length ≤ z 5 := by
    have le := Nat.mul_le_mul_right w.V.length (show t+1+2 ≤ j by omega)
    unfold start at b ⊢; omega
  have pp := pattern_read (w:=w) (t+1) 2 (high.trans (lim 5))
  let x := (a.p.words.take 1).flatten.length
  let y := (a.p.words.take 5).flatten.length
  have ord := marks_order (w:=w) (show t+1 < t+1+2 by omega)
  have sub := parent_read a (x:=x) (y:=y)
    ⟨(lbound 1).trans low,high.trans (lim 5),by omega⟩ low high
  rw [pp] at sub
  have orig : a.cuts.X = a.cuts.left ++ a.cuts.middle ++ a.cuts.right :=
    a.cuts.win.1.2.2.2.1.1.2.2.2.2.2.1.1
  have bound : x=a.cuts.left.length := by simp [x,a,spell,Spelling.words]
  have end' : y=a.cuts.left.length+a.cuts.middle.length := by
    simp [y,a,spell,mid,Spelling.words,List.append_assoc]
  rwa [bound,end',GapMid.seg_eq orig] at sub

end

end BurnsideOdd.TenRows.EqualityRows
