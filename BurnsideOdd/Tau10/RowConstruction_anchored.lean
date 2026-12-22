import BurnsideOdd.Tau10.RowConstruction_four

namespace BurnsideOdd.TenRows.RowConstruction

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E Loc4 WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}
  (a : Layout w)

theorem raw_ends (a : Layout w) : a.p.near <+: a.cuts.X ∧ a.p.far <:+ a.cuts.X := by
  have eq := a.spell
  simp only [Spelling.words,List.flatten_cons,List.flatten_nil,List.append_nil] at eq
  exact ⟨⟨_,eq.symm⟩,⟨a.p.near++a.p.side₁++a.p.ordinary++a.p.side₂++a.p.forward,
    by simpa only [List.append_assoc] using eq.symm⟩⟩

theorem inverse_fixed (odd : n%2=1) (floor : 377 ≤ n) :
    FreeGroup.invRev a.ops.B ∈ (rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
  obtain ⟨B,e⟩ := a.ops.fixedB
  refine ⟨FreeGroup.invRev B,?_⟩
  rw [← e]
  exact R557.Floor.N37.W.N37.S.Final.comp_ih7 s.val (s.val.dec (k+1)) (by decide) (by omega) odd s.property.1 B

theorem flip_sub {x y : Wd m} (h : x <:+ y) : FreeGroup.invRev x <+: FreeGroup.invRev y := by
  obtain ⟨P,e⟩ := h; rw [← e,FreeGroup.invRev_append]; exact List.prefix_append _ _

theorem flip_run (floor : 377 ≤ n) (K : ℕ) :
    FreeGroup.invRev (Pat (w.V.rotate w.kr) w.mark K) =
      Pat (FreeGroup.invRev (w.G++w.mark)) (FreeGroup.invRev w.mark) K := by
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have e := winv_pat (ctxR s.val).inv ax.inv_inv w.mark w.G K
  rw [← (pattern (w:=w) floor).eq] at e
  simpa only [ctxR_winv,FreeGroup.invRev_invRev] using (congrArg FreeGroup.invRev e).symm

theorem anchored_cap (odd : n%2=1) (floor : 377 ≤ n) (tight : Tight s.val w.V)
    (old : Original a) (r : Bool) (anch : ¬ a.clipped r) : ((a.arm r).marks w).card ≤ 2 := by
  by_contra! many
  obtain ⟨j,last,near,far,mid⟩ := four_at_arm a floor r many
  have live : (a.arm r).lo < (a.arm r).hi := by
    have := (Finset.mem_filter.mp mid).2; have := mark_pos w; omega
  have gd := guards a floor old r live
  have room := reader_mark_bound a r mid
  let Y := w.V.rotate w.kr
  let X := a.cuts.X
  let v := w.V.length
  let x := start w j
  let y := start w (j+3)+w.mark.length
  let p := a.cuts.pp+(x-a.cuts.raw)
  let e := a.cuts.pp+(y-a.cuts.raw)
  have step (i K : ℕ) : start w (i+K) = start w i+K*v := by
    simp only [start,v,Nat.add_mul,Nat.add_assoc]
  have yl : Y.length=v := List.length_rotate ..
  have xy : x ≤ y := (start_mono w (show j ≤ j+3 by omega)).trans (Nat.le_add_right ..)
  have xylen : y=x+(Pat Y w.mark 3).length := by
    unfold x y; rw [step,length_pat,yl]; omega
  have pe : e=p+(Pat Y w.mark 3).length := by dsimp [e,p,x,y] at *; omega
  have ppr : a.cuts.pp ≤ p := Nat.le_add_right ..
  have pq := a.cuts.win.1.2.2.2.1.2.1.1.2.2.1
  have eqq : e ≤ a.cuts.qq := by dsimp [e,y]; unfold ProductCuts.rawEnd at far; omega
  obtain ⟨fw,st,_⟩ := a.cuts.win.1.2.2.2.1
  have qe := st.1.2.2.2.1
  have len : a.cuts.pp+(a.cuts.rawEnd-a.cuts.raw)=a.cuts.qq := by
    have := st.1.2.2.1; unfold ProductCuts.rawEnd; omega
  have raw : seg X p e = Pat Y w.mark 3 :=
    (raw_read a near xy far).symm.trans (grid_run j 3 last)
  have scan : X ∈ S47.SCan (ctxR s.val) ((n:ℚ)-115) := fw.2.2.2.2.1
  have D := pattern (w:=w) floor
  obtain ⟨lz,rz⟩ := raw_ends a
  obtain ⟨b0,b6⟩ := bd_ends a
  have maxy := (Finset.mem_filter.mp last).2
  cases r
  · obtain ⟨P,u,S,tr,bf,sd⟩ := gd
    have win : w.q ≤ a.cuts.raw := by
      change ¬ (a.cuts.raw < w.q ∧ w.q < a.bd 1) at anch
      change visible w (a.bd 0) < visible w (a.bd 1) at live
      rw [b0] at live; unfold visible at live; omega
    have short := visible_short floor tight win maxy
    rw [raw_read a le_rfl (near.trans xy) far] at short
    simp only [Nat.sub_self,Nat.add_zero] at short
    change S47.Short (ctxR s.val) 12 (seg X a.cuts.pp e) at short
    apply WindowPrefix.oriented_three10 s.val s.property.1 odd floor D (p:=p) (far:=e) (pe ▸ raw)
      lz a.sharedL _ ppr pe.ge (eqq.trans qe) scan a.ops.fixedA tr bf sd short
    change a.cuts.pp+(start w (j+2)-a.cuts.raw)+w.mark.length ≤ a.p.near.length at room
    rw [step] at room
    rw [length_pat,yl]; dsimp [p,x]; omega
  · obtain ⟨P,u,S,tr,bf,sd⟩ := gd
    have win : a.cuts.rawEnd ≤ stop w := by
      change ¬ (a.bd 5 < stop w ∧ stop w < a.cuts.rawEnd) at anch
      change visible w (a.bd 5) < visible w (a.bd 6) at live
      rw [b6] at live; unfold visible at live; omega
    have short := visible_short floor tight (show w.q ≤ x by unfold x start; omega) win
    rw [raw_read a near (xy.trans far) le_rfl,len] at short
    change S47.Short (ctxR s.val) 12 (seg X p a.cuts.qq) at short
    have ax := (hyps s.val (by omega) (by decide) (by omega)).1
    have H := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
    let inv := FreeGroup.invRev (α:=Fin m)
    have turn : Turned s.val (tieCR s.val) (inv X) (inv S) (inv u) (inv P) := by
      have q := longOcc_winv ax tr.1
      rw [ctxR_winv,ctxR_winv,ctxR_winv,ctxR_winv] at q
      refine ⟨q,?_⟩
      change (FreeGroup.invRev S).length ∈ _
      rw [FreeGroup.invRev_length]
      simpa only [ctxR_winv] using (GapMid.turned_winv s.val (by decide) (by omega) H tr.1).mp tr.2
    have sc := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) scan
    have D' := patD_inv s.val ax D
    simp only [ctxR_winv] at sc D'
    have ed := congrArg List.length tr.1.1
    simp only [List.length_append] at ed
    change X.length=P.length+u.length+S.length at ed
    have ps : P.length ≤ X.length := by omega
    have flipsize (K : ℕ) : (Pat (inv (w.G++w.mark)) (inv w.mark) K).length=K*v+w.mark.length := by
      have eq := congrArg List.length (flip_run (w:=w) floor K)
      simpa only [inv,v,FreeGroup.invRev_length,length_pat,List.length_rotate] using eq.symm
    have fe : X.length-e + (Pat (inv (w.G++w.mark)) (inv w.mark) 3).length=X.length-p := by
      rw [flipsize]; rw [length_pat,yl] at pe; dsimp [X] at *; omega
    have sp : seg (inv X) (X.length-e) (X.length-p) = Pat (inv (w.G++w.mark)) (inv w.mark) 3 := by
      rw [flipped_seg (s:=s) X (by omega) (eqq.trans qe),raw,flip_run floor]
    have endS : (inv S).length+(inv u).length=X.length-P.length := by
      simp only [inv,FreeGroup.invRev_length]; omega
    have third : X.length-e+(Pat (inv (w.G++w.mark)) (inv w.mark) 2).length ≤ (inv a.p.far).length := by
      change X.length-(a.cuts.pp+(start w (j+1)-a.cuts.raw)) ≤ a.p.far.length at room
      rw [step] at room
      rw [flipsize]; simp only [inv,FreeGroup.invRev_length]
      rw [length_pat,yl] at pe; dsimp only [p,x] at *; omega
    have frSide : S47.Short (ctxR s.val) 10 (seg (inv X) ((inv S).length+(inv u).length) (X.length-a.cuts.qq)) := by
      rw [endS,flipped_seg (s:=s) X bf ps]
      simpa only [ctxR_winv] using LayLarge.short_winv s.val ax sd
    have frBand : S47.Short (ctxR s.val) 12 (seg (inv X) (X.length-a.cuts.qq) (X.length-p)) := by
      rw [flipped_seg (s:=s) X (by omega) qe]
      simpa only [ctxR_winv] using LayLarge.short_winv s.val ax short
    exact WindowPrefix.oriented_three10 s.val s.property.1 odd floor D' (fe.symm ▸ sp)
      (flip_sub rz) (flip_sub a.sharedR) third (raw:=X.length-a.cuts.qq) (far:=X.length-p)
      (by omega) (by rw [fe]) (show X.length-p ≤ (inv X).length by simp only [inv,FreeGroup.invRev_length]; omega)
      sc (inverse_fixed a odd floor) turn (show (inv S).length+(inv u).length ≤ _ by rw [endS]; omega) frSide frBand

end BurnsideOdd.TenRows.RowConstruction
