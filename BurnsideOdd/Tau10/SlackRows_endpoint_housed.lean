import BurnsideOdd.Tau10.SlackRows_endpoint_left_end
import BurnsideOdd.Tau10.SlackRows_endpoint_right_end

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71c S71d GapMid EqualityRows RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

private theorem seeds_at {g : ProductCuts w} {A B : Wd m} (c : EqualityRows.Ordinary g A B)
    (floor : 377≤n) (cap : c.v.length<32*c.b.length) : 53*c.b.length≤c.x.length ∧ 53*c.b.length≤c.y.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hb,fu,_,spell,core,_,lx,ly,_⟩ := c.selected
  have cost := core _ hb _ (List.infix_refl _) (S47.frac_sub fu ⟨c.x,c.y,spell.symm⟩)
  change c.Q.length<40*c.b.length at cost
  change (c.y.length:ℚ)≤((n:ℚ)/2+3*10+1)*c.b.length at ly
  change (c.x.length:ℚ)≤((n:ℚ)/2+3*10+1)*c.b.length at lx
  have sum := c.below_complement.length
  change c.u.length+c.v.length=n*c.b.length at sum
  have sz := congrArg List.length spell
  simp only [List.length_append] at sz
  have fl : (377:ℚ)*c.b.length≤(n:ℚ)*c.b.length := by exact_mod_cast Nat.mul_le_mul_right c.b.length floor
  have q : (n:ℚ)*c.b.length≤c.x.length+c.y.length+72*(c.b.length:ℚ) := by
    exact_mod_cast (show n*c.b.length≤c.x.length+c.y.length+72*c.b.length by omega)
  constructor
  · exact_mod_cast (by linarith : (53:ℚ)*c.b.length≤c.x.length)
  · exact_mod_cast (by linarith : (53:ℚ)*c.b.length≤c.y.length)

private theorem three_marks (r : RealizedRow w true) (floor : 377≤n) {i v t : ℕ}
    (gi : i∈grid w) (gv : v∈grid w) (gt : t∈grid w) (iv : i<v) (vt : v<t)
    (lo : r.a.cuts.raw≤start w i) (hi : start w t+w.mark.length≤r.a.cuts.rawEnd) :
    let p := rawPos r.a
    S47.Short (ctxR s.val) 12 (seg r.a.cuts.X (p (start w i)) (p (start w t+w.mark.length))) ∧
    ¬(ctxR s.val).IsFrac (seg r.a.cuts.X (p (start w i)) (p (start w v+w.mark.length))) ∧
    ¬(ctxR s.val).IsFrac (seg r.a.cuts.X (p (start w v)) (p (start w t+w.mark.length))) := by
  have a := marks_order (w:=w) iv
  have b := marks_order (w:=w) vt
  exact ⟨clipped_stream r floor lo (by omega) hi (by unfold start;omega) (Finset.mem_filter.mp gt).2,
    mark_pair _ floor gi gv iv lo (by omega),mark_pair _ floor gv gt vt (by omega) hi⟩

open private grid_down from BurnsideOdd.Tau10.SlackRows_extension_band in
theorem housed_excluded (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (used : r.a.middleHousing=1) (loc : ¬r.a.clipped true → NextBound r.a) : False := by
  obtain ⟨h,ord⟩ := only_ordinary r key odd floor
  obtain ⟨c,on,ne,cap,fl,fr,_,_⟩ := ordinary_faces r key odd floor h ord
  obtain ⟨v,hv,pos,_,rawV,endV,vl,vr⟩ := housed_band r key floor used on ne
  have gv := (Finset.mem_filter.mp hv).1
  have sp : r.a.p=⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ := on
  have nil : r.a.p.forward=[] := by rw [sp]
  obtain ⟨l,t,gl,gt,lv,vt,rawL,endT,_,_⟩ := housed_borders r key (by simpa only [sp] using ne) nil hv
  obtain ⟨o,anch,nd,all⟩ := housed_anchor_end r key odd floor used h ord
  have step := incident_gap_at r key nil hv o all
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  let g := r.a.cuts
  let p := rawPos r.a
  have mono {i j : ℕ} (ij : i≤j) : p i≤p j := Nat.add_le_add_left (Nat.sub_le_sub_right ij _) _
  obtain ⟨arL,arR⟩ := both_arms r key
  rw [(RowConstruction.bd_ends r.a).1] at arL
  rw [(RowConstruction.bd_ends r.a).2] at arR
  have leRaw : g.raw≤visible w g.raw := by change visible w g.raw<_ at arL;unfold visible at arL ⊢;omega
  have endRaw : visible w g.rawEnd≤g.rawEnd := by change _<visible w g.rawEnd at arR;unfold visible at arR ⊢;omega
  obtain ⟨seedL,seedR⟩ := seeds_at c floor cap
  cases o
  · obtain ⟨j,cj,jv⟩ := step
    obtain ⟨j',gj,sj,cj'⟩ := all (visible w (r.a.bd 1)) (by simp [flankCuts])
    obtain rfl := same_cross cj cj'
    obtain ⟨z,_,sz,cz⟩ := all (visible w g.raw) (by simp [flankCuts,g,anch])
    have zj := (split_order sz sj arL).2
    have lowJ : g.raw≤start w j := leRaw.trans (cz.2.2.le.trans zj)
    have jb := marks_order (w:=w) (show j < j+1 by omega)
    have bv := marks_order (w:=w) (show j+1 < v by omega)
    have endJ : start w j+w.mark.length≤g.rawEnd := by change _≤g.rawEnd at endV;omega
    have guard := left_guard_at r key floor anch nd all sj gj endJ
    obtain ⟨band,lb,rb⟩ := three_marks r floor (grid_down (by omega : j+1≤v) gv) gv gt
      (by omega) vt (lowJ.trans (by omega)) endT
    obtain ⟨L,q,Q,b,after,up,lp,word,mx,hb,frac,big,inv⟩ := left_band_inverse c odd floor r.hypotheses.1 pos fl vl vr band lb rb
    have endH : (GapMid.pw (w.a₀++w.a₁) 10).length≤w.mark.length := by
      change _≤(GapMid.pw _ w.mm++w.a₀).length;rw [r.ten,List.length_append];omega
    have after' : p (start w j+w.mark.length)≤L.length := (mono jb).trans after.le
    have e1 : r.a.bd 1=project g c.l := by simp [Layout.bd,Spelling.words,sp,g,EqualityRows.Ordinary.l]
    have cr := cj.2.2
    change visible w (r.a.bd 1)<_ at cr
    rw [e1] at cr
    have eJ := (Finset.mem_filter.mp gj).2
    have jl : w.q≤start w j := by unfold start;omega
    have top : start w j+w.mark.length≤g.raw+(g.qq-g.pp) := endJ
    have arm : c.l≤L.length := by
      change g.pp+(start w j+w.mark.length-g.raw)≤L.length at after'
      unfold visible project at cr;omega
    have vis := interior_visible r key
    simp only [sp] at vis
    change g.pp<c.l ∧ c.l+_ < g.qq ∧ _ ∧ g.raw+(_-g.pp)<stop w at vis
    have eq : c.l+(interior (⟨c.armL,c.sideL,c.center,c.sideR,[],c.armR⟩ : Spelling m)).length=c.e := by
      simp [interior,EqualityRows.Ordinary.e,EqualityRows.Ordinary.p,EqualityRows.Ordinary.d,Nat.add_assoc]
    rw [eq] at vis
    obtain ⟨_,dp,pe,_⟩ := c.recut_lengths
    change ¬(g.raw<w.q ∧ w.q<r.a.bd 1) at anch
    have startRaw : w.q≤g.raw := by unfold visible at arL;omega
    have stream := (stream_facts (g:=g) floor r.hypotheses.1 (a:=g.pp) (b:=L.length) le_rfl
      (by omega) (by omega) (by simpa [rawCut] using startRaw) (by change g.raw+(L.length-g.pp)≤stop w;omega)).1
    obtain ⟨loss,dl⟩ := P719.lcp_prefix_right c.D₃ c.D₁
    have cut : RowConstruction.outsideCut r.a false<(RowConstruction.armPrefix r.a false).length := by simpa only [RowConstruction.outsideCut,RowConstruction.armPrefix,sp,ite_false,Bool.false_eq_true,g,EqualityRows.Ordinary.l] using vis.1
    apply incident_comparison r key odd floor false anch rfl rfl guard fl seedL (loss:=loss)
      (by rw [c.two.hL,←dl];simp [RowConstruction.armPrefix,sp,EqualityRows.Ordinary.armL,List.append_assoc])
      ((S47.side_short ax (Blk.side_D₁ c.two)).infix (dl ▸ (List.suffix_append _ _).isInfix)) cut _
      (by simpa only [RowConstruction.armPrefix,sp,ite_false,Bool.false_eq_true] using arm) stream lp word mx hb frac big inv
    change g.pp+(start w j-g.raw)+(GapMid.pw _ 10).length≤L.length
    change g.pp+(start w j+w.mark.length-g.raw)≤L.length at after';omega
  · obtain ⟨j,cj,vj⟩ := step
    let i := j-1
    have vi : v < i := by dsimp [i];omega
    have ij : i < j := by dsimp [i];omega
    have b := marks_order (w:=w) ij
    have first := marks_order (w:=w) vi
    have gj := cj.1
    have lowJ : g.raw≤start w j := by change g.raw≤start w v at rawV;omega
    have before : start w j<g.rawEnd := cj.2.1.trans_le (arR.le.trans endRaw)
    have high : start w i+w.mark.length≤g.rawEnd := b.trans before.le
    obtain ⟨band,lb,rb⟩ := three_marks r floor gl gv (grid_down ij.le gj) lv vi rawL high
    have pq := raw_coordinates g
    have rend : g.rawEnd=g.raw+(g.qq-g.pp) := rfl
    have capT : p (start w i+w.mark.length)≤g.X.length := by
      change g.pp+(_-g.raw)≤g.X.length;omega
    obtain ⟨L,q,Q,b',after,up,lp,word,mx,hb,frac,big,inv⟩ := right_band_inverse c odd floor r.hypotheses.1 pos fr
      (mono (RowConstruction.start_mono _ lv.le)) (mono (Nat.add_le_add_right (RowConstruction.start_mono _ vi.le) _)) capT vl vr band lb rb
      (mono (Nat.le_add_right ..))
    exact right_end r key odd floor anch (loc anch) nd all c on fr cj lowJ seedR
      ((Nat.sub_le_sub_left (mono b) _).trans after.le) up lp word mx hb frac big inv

end BurnsideOdd.TenRows.SlackRows
