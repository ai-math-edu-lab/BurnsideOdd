import BurnsideOdd.Tau10.EqualityRows_right_comparison

namespace BurnsideOdd.TenRows.EqualityRows

open RankR RankCtx Ind S71d GapMid WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem right_three (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n) (full : Full r.b)
    (ends : r.b.flanks+r.b.clips=2) (anch : ¬r.a.clipped true) (arm : cut r.a 5<cut r.a 6)
    (located : r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0)
    (c : Ordinary r.a.cuts r.a.ops.A r.a.ops.B) (pos : c.Positioned) {i v t a : ℕ}
    (ea : chosenCut r.a a=cut r.a 5) (xa : Cross w (cut r.a 5) a)
    (gi : i∈grid w) (gv : v∈grid w) (gt : t∈grid w) (iv : i<v) (vt : v<t) (ta : t<a)
    (left : r.a.cuts.raw≤start w i)
    (dl : c.d≤rawPos r.a (start w v)) (pr : rawPos r.a (start w v+w.mark.length)≤c.p)
    {loss : Wd m} (lost : c.S=loss++r.a.p.far) (short : S47.Short (ctxR s.val) 10 loss) : False := by
  let g := r.a.cuts
  let rev := inverseWord s
  let K := rawPos r.a (start w i)
  let V := rawPos r.a (start w v)
  let E := rawPos r.a (start w v+w.mark.length)
  let T := rawPos r.a (start w t+w.mark.length)
  have bounds := raw_coordinates g
  have re : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
  have vi := marks_order (w:=w) iv
  have tv := marks_order (w:=w) vt
  have at' := marks_order (w:=w) ta
  have aL : g.raw≤start w a := left.trans ((RowConstruction.start_mono w iv.le).trans ((RowConstruction.start_mono w vt.le).trans (RowConstruction.start_mono w ta.le)))
  have bound := (right_restores r full ends anch arm ea xa aL).1
  change start w a+w.mark.length≤g.rawEnd at bound
  have hi : start w t+w.mark.length≤g.rawEnd := by omega
  have gs := right_singleton_at r floor full ends anch arm ea xa aL located
  have mw := mark_positive (w:=w)
  have s0 : w.q≤start w i := by unfold start;omega
  have vx : w.q≤start w v := by unfold start;omega
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have tight := r.hypotheses.1
  obtain ⟨_,⟨f⟩⟩ := c.both_factor_turns odd floor tight pos
  have band := clipped_stream r floor left (by omega) hi s0 (Finset.mem_filter.mp gt).2
  have lb := mark_pair r.a floor gi gv iv left (by omega : start w v+w.mark.length≤g.rawEnd)
  have rb := mark_pair r.a floor gv gt vt (by omega : r.a.cuts.raw≤start w v) hi
  have tX : T≤g.X.length := by dsimp [T,rawPos];change g.pp+(_-g.raw)≤_;omega
  obtain ⟨L,q,Q,b,after,cap,lp,word,mx,hb,fr,big,inv⟩ := right_band_inverse c odd floor tight pos f
    (K:=K) (T:=T) (V:=V) (E:=E) (by dsimp [K,V,rawPos];omega) (by dsimp [E,T,rawPos];omega) tX dl pr
    band lb rb (by dsimp [V,E,rawPos];omega)
  have fit : g.X.length-rawPos r.a (start w a)≤L.length :=
    (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.sub_le_sub_right at' _) _) _).trans after.le
  have c6 : cut r.a 6=visible w g.rawEnd := by rw [cut,(RowConstruction.bd_ends r.a).2]
  have b5 : r.a.bd 5=project g (g.X.length-r.a.p.far.length) := by
    simp only [Layout.bd,g,r.a.spell,Spelling.words];simp;congr 1 <;> omega
  have c5 : cut r.a 5=visible w (project g (g.X.length-r.a.p.far.length)) := congrArg (visible w) b5
  have active := arm
  rw [c5,c6] at active
  have xlo := xa.2.1
  rw [c5] at xlo
  obtain ⟨_,ef⟩ := r.a.sharedR
  have farX : r.a.p.far.length≤g.X.length := by
    have hh := (RowConstruction.arm_prefixes r.a true).1.length_le
    simpa [RowConstruction.armPrefix,Layout.rawWord,g] using hh
  have cut : g.X.length-g.qq<r.a.p.far.length := by unfold visible project at active;omega
  have wa : w.q≤start w a := by unfold start;omega
  have fitArm : r.a.p.far.length≤L.length := by
    change g.X.length-(g.pp+(start w a-g.raw))≤_ at fit
    unfold visible project at xlo;omega
  have live := (facing_equality r full).1 true
  have fl : (facing r.a true).lo<(facing r.a true).hi := by by_contra no;simp [Span.live,bit,anch,no] at live
  change visible w g.rawEnd<visible w g.s₃ at fl
  have qqStop : g.rawEnd≤stop w := by unfold visible at fl;omega
  have order : g.X.length-L.length≤g.qq := by omega
  have pr' : g.pp+(start w v+w.mark.length-g.raw)≤c.p := pr
  have revLen : L.length≤g.X.length := by have h := lp.length_le;simpa only [inverseWord,winv_length] using h
  have stream := (stream_facts (g:=g) floor tight (a:=g.X.length-L.length) (b:=g.qq)
    (by change L.length≤g.X.length-c.p at cap;omega) order le_rfl
    (by change w.q≤g.raw+(_-g.pp);change L.length≤g.X.length-c.p at cap;omega)
    (by change g.raw+(g.qq-g.pp)≤stop w;omega)).1
  have mirror : seg (rev g.X) (g.X.length-g.qq) L.length=rev (seg g.X (g.X.length-L.length) g.qq) := by
    rw [seg_winv _ _ (by omega) revLen,Nat.sub_sub_self bounds.2.1]
  have seed : 53*c.b.length≤c.y.length := by
    obtain ⟨vv,core,_,_⟩ := c.seam_lengths floor tight pos
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,spell,_,_,capx,_⟩ := c.selected
    have sum := c.below_complement.length
    change c.u.length+c.v.length=n*c.b.length at sum
    have x := congrArg List.length spell
    simp only [List.length_append] at x
    change (c.x.length:ℚ)≤((n:ℚ)/2+3*10+1)*c.b.length at capx
    have nv : (377:ℚ)*c.b.length≤(n:ℚ)*c.b.length := by exact_mod_cast Nat.mul_le_mul_right c.b.length floor
    have all : (n:ℚ)*c.b.length≤c.x.length+c.y.length+72*(c.b.length:ℚ) := by
      exact_mod_cast (show n*c.b.length≤c.x.length+c.y.length+72*c.b.length by omega)
    exact_mod_cast (show 53*(c.b.length:ℚ)≤c.y.length by linarith)
  apply right_comparison r odd floor anch arm gs f
    (by simpa only [Ordinary.reflectedRoot,inverseWord,winv_length,List.length_rotate] using seed)
    (loss:=rev loss) (by rw [lost];exact winv_append ..) (LayoutOrdinary.short_winv ax short)
    cut fit fitArm _ lp word mx hb fr big inv
  rw [mirror];exact LayoutOrdinary.short_winv ax stream

end BurnsideOdd.TenRows.EqualityRows
