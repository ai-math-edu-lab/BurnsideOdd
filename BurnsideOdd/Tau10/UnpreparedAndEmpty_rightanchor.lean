import BurnsideOdd.Tau10.UnpreparedAndEmpty_leftanchor
import BurnsideOdd.Tau10.SlackRows_endpoint_right

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty.Anchor

open Classical EqualityRows RankR RankCtx Ind S71 S71b S71c S71d GapMid RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem right_restores {p : Bool} (r : RealizedRow w p) (full : Full r.b) (ends : r.b.flanks+r.b.clips=2)
    (anch : ¬r.a.clipped true) (arm : cut r.a 5<cut r.a 6) {i : ℕ}
    (ei : chosenCut r.a i=cut r.a 5) (xi : Cross w (cut r.a 5) i) (raw : r.a.cuts.raw≤start w i) :
    let g := r.a.cuts
    start w i+w.mark.length≤g.rawEnd ∧ w.mark <:+:
      seg g.X (rawPos r.a (start w i+w.mark.length)) g.qq ++ g.sR := by
  let g := r.a.cuts
  have flank : (r.a.flank true).lo<(r.a.flank true).hi := by
    have ct := r.counts
    simp only [Budget.tuple,Prod.mk.injEq] at ct
    obtain ⟨f,c,_⟩ := ct
    have cap : (r.a.flank false).live+bit (r.a.clipped false)≤1 := by
      by_cases cl : r.a.clipped false
      · simp [bit,cl,(RowConstruction.clip_absent r.a false cl).1]
      · simp only [bit,if_neg cl,Nat.add_zero];unfold Span.live bit;split <;> omega
    by_contra no
    simp [Span.live,bit,no] at f
    simp only [bit,if_neg anch,Nat.add_zero] at c
    unfold Span.live bit at cap
    split_ifs at f c cap <;> omega
  have fc := (facing_equality r full).1 true
  have live : (facing r.a true).lo<(facing r.a true).hi := by
    by_contra no; simp [Span.live,bit,anch,no] at fc
  change visible w g.rawEnd<visible w g.s₃ at live
  have sw : visible w (stop w)=stop w := by simp [visible,stop]
  change visible w g.s₃<visible w (stop w) at flank
  rw [sw] at flank
  have c6 : cut r.a 6=visible w g.rawEnd := by rw [cut,(RowConstruction.bd_ends r.a).2]
  obtain ⟨j,ej,xj⟩ := cut_cross r full 5 (by decide) arm (by change cut r.a 6<_;omega)
  change chosenCut r.a j=cut r.a 6 at ej
  change Cross w (cut r.a 6) j at xj
  have mem : facing r.a true∈r.a.pieces := by simp [Layout.pieces,facing]
  obtain ⟨l,⟨hl,el⟩,_⟩ := boundary_label r full (List.mem_filter.mpr ⟨mem,decide_eq_true live⟩) flank
  change chosenCut r.a l=visible w g.s₃ at el
  have ij := cross_order xi xj arm (by rintro rfl;omega)
  rw [c6] at ej xj
  have spec := chosen_spec r.a hl
  have xl : Cross w (visible w g.s₃) l := ⟨(Finset.mem_filter.mp hl).1,el ▸ spec.2.1,el ▸ spec.2.2.1⟩
  have jl := cross_order xj xl live (by rintro rfl;omega)
  have hlb := marks_order (w:=w) ij
  have hrb := marks_order (w:=w) jl
  have cx : start w j<g.rawEnd := by
    have := xj.2.1;have : w.q≤start w j := by unfold start;omega
    unfold visible at *;omega
  have sx : start w l<g.s₃ := by
    have := xl.2.1;have : w.q≤start w l := by unfold start;omega
    unfold visible at *;omega
  have pq := (raw_coordinates g).1
  have rawi : g.raw≤start w i+w.mark.length := raw.trans (Nat.le_add_right ..)
  have rd := RowConstruction.raw_read r.a rawi (by omega : start w i+w.mark.length≤g.rawEnd) le_rfl
  change seg (output w) (start w i+w.mark.length) g.rawEnd=seg g.X (rawPos r.a (start w i+w.mark.length)) (rawPos r.a g.rawEnd) at rd
  have rawE : rawPos r.a g.rawEnd=g.qq := by change g.pp+(g.raw+(g.qq-g.pp)-g.raw)=_;omega
  rw [rawE] at rd
  obtain ⟨_,st,_⟩ := g.win.1.2.2.2.1
  obtain ⟨ord,bound,pq',last,eq,_⟩ := st.1
  rw [List.append_assoc] at eq
  obtain ⟨_,two⟩ := seg_split _ _ _ ord bound eq
  obtain ⟨_,out⟩ := seg_split _ _ _ (by have := (RowConstruction.copy_cuts g).2;unfold ProductCuts.rawEnd ProductCuts.raw at *;omega) bound two
  change seg (output w) (g.raw+(seg g.X g.pp g.qq).length) g.s₃=g.sR at out
  rw [GapMid.length_seg _ pq' last] at out
  refine ⟨hlb.trans cx.le,?_⟩
  rw [←rd,←out]
  change w.mark <:+: seg (output w) (start w i+w.mark.length) g.rawEnd ++ seg (output w) g.rawEnd g.s₃
  rw [seg_append _ (by omega) (by have := (RowConstruction.copy_cuts g).2;omega) bound]
  conv_lhs => rw [←r.reads j xj.1]
  exact seg_sub (output w) hlb (hrb.trans sx.le)

theorem right_singleton_at {p : Bool} (r : RealizedRow w p) (floor : 377≤n) {i : ℕ}
    (gi : i∈grid w) (low : r.a.cuts.raw≤start w i) (high : start w i+w.mark.length≤r.a.cuts.rawEnd)
    (ix : r.a.edits.gap<(labels r.a.cuts).length) (located : r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0)
    (restore : inverseWord s w.mark <:+: inverseWord s r.a.cuts.sR ++
      inverseWord s (seg r.a.cuts.X (rawPos r.a (start w i+w.mark.length)) r.a.cuts.qq)) :
    SlackRows.GuardAt s (inverseWord s r.a.cuts.X) (r.a.cuts.X.length-r.a.cuts.qq)
      (r.a.cuts.X.length-rawPos r.a (start w i)) := by
  let g := r.a.cuts
  let inv := inverseWord s
  let t := rawPos r.a (start w i)
  let h := w.a₀++w.a₁
  let H := GapMid.pw (inv h) 10
  let ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have mw : w.mark=GapMid.pw h 10++w.a₀ := by change GapMid.pw _ w.mm++_=_;rw [r.ten]
  have im : inv w.mark=inv w.a₀++H := by rw [mw];simp only [inv,inverseWord,winv_append,GapMid.winv_pw,H]
  have ps : g.pp≤t := Nat.le_add_right ..
  have te : t+w.mark.length=rawPos r.a (start w i+w.mark.length) := by dsimp [t,rawPos];omega
  have eQ : t+w.mark.length≤g.qq := by
    change start w i+w.mark.length≤g.raw+(g.qq-g.pp) at high
    have := (raw_coordinates g).1
    change g.pp+(start w i-g.raw)+w.mark.length≤g.qq
    change g.raw≤start w i at low;omega
  have pq : g.pp<g.qq := by have := mark_positive (w:=w);omega
  obtain ⟨P,u,S,v,c,A,L,d₁,d₂,d₃,rem,e₁,e₂,R,tr,_,qp,hc,cp,ref,side⟩ :=
    EqualityRows.next_reference r.a floor ix pq located
  change g.qq≤P.length at qp
  change Turned s.val (tieCR s.val) (inv g.X) (inv S) (inv u) (inv P) at tr
  have iwa (x y : Wd m) : inv (x++y)=inv y++inv x := winv_append ..
  have Xeq : g.X=P++u++S := by
    have e := congrArg inv tr.1.1
    simpa only [inv,inverseWord,winv_append,winv_winv ax.inv_inv,List.append_assoc] using e
  have sz := congrArg List.length Xeq
  simp only [List.length_append] at sz
  have pX : P.length≤g.X.length := by omega
  let F := seg g.X g.pp t
  let K₀ := seg g.X (t+w.mark.length) g.qq
  let E₀ := seg g.X g.qq P.length
  let E := inv E₀
  let K := inv K₀++inv w.a₀
  let N := E++K
  let Z := inv (g.X.take g.pp++F)
  have rd := raw_mark r gi low high
  change seg g.X t (t+w.mark.length)=w.mark at rd
  have spell : seg g.X g.pp P.length=((F++w.mark)++K₀)++E₀ := by
    dsimp only [F,K₀,E₀]
    rw [←seg_append g.X (ps.trans (by omega)) qp pX,←seg_append g.X (ps.trans (Nat.le_add_right ..)) eQ (qp.trans pX),←seg_append g.X ps (Nat.le_add_right ..) (eQ.trans (qp.trans pX)),rd]
  have peq : P=g.X.take g.pp++seg g.X g.pp P.length := by rw [take_seg _ (ps.trans (by omega)),Xeq,List.append_assoc,List.take_left]
  have ipw : inv (GapMid.pw (w.a₀++w.a₁) 10)=H := GapMid.winv_pw ..
  have raw : inv P=N++H++Z := by
    conv_lhs => rw [peq,spell]
    simp only [iwa,N,E,K,Z,r.ten,ipw,List.append_assoc]
  have refword : inv (seg g.X g.pp P.length)++A=N++H++(inv F++A) := by
    rw [spell];simp only [iwa,N,E,K,r.ten,ipw,List.append_assoc]
  have hd := ax.root_inv _ w.pre.2.2.1.1
  have sc := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX g)
  change (ctxR s.val).Type2 (inv S) (inv (seg g.X g.pp P.length)++A) v L d₁ d₂ d₃ rem e₁ e₂ (inv g.sR) R at ref
  rw [refword,side] at ref
  have rest : H <:+: inv g.sR++K := by
    change inv w.mark <:+: inv g.sR++inv (seg g.X (rawPos r.a (start w i+w.mark.length)) g.qq) at restore
    rw [←te,im] at restore
    exact ((List.suffix_append _ _).isInfix.trans restore).trans
      (show inv g.sR++inv K₀ <+: inv g.sR++K from ⟨inv w.a₀,by simp only [K,List.append_assoc]⟩).isInfix
  obtain ⟨a,b,M,B,hat,V,ha,comp,can,des,split,edge⟩ :=
    SlackRows.reference_singleton floor sc (raw ▸ tr) hd hc cp ref rest
  have eLen : E.length=P.length-g.qq := (winv_length ..).trans (GapMid.length_seg _ qp pX)
  have fLen : F.length=t-g.pp := GapMid.length_seg _ ps (by omega)
  have zLen : Z.length=t := by
    change (inv (g.X.take g.pp++F)).length=t
    rw [show (inv (g.X.take g.pp++F)).length=(g.X.take g.pp++F).length from winv_length ..,
      List.length_append,List.length_take,Nat.min_eq_left (by omega),fLen];omega
  have trH : Turned s.val (tieCR s.val) (inv g.X) (inv S) (inv u) (N++H++Z) := raw ▸ tr
  have wl := congrArg List.length trH.1.1
  have loc : (inv S).length+(inv u).length+E.length=g.X.length-g.qq := by
    rw [show (inv S).length=S.length from winv_length ..,show (inv u).length=u.length from winv_length ..,eLen];omega
  refine ⟨inv S,inv u,a,b,N,inv h,Z,M,B,hat,V,hd,ha,comp,raw ▸ tr,can,des,split,edge,?_,(by change _≤g.X.length-g.qq;omega),?_⟩
  · change (inv g.X).length=(inv S++inv u++(N++H++Z)).length at wl
    rw [show (inv g.X).length=g.X.length from winv_length ..] at wl
    simp only [List.length_append] at wl ⊢;change (inv S).length+(inv u).length+N.length+H.length=g.X.length-t;omega
  · have txt : inv g.X=(inv S++inv u)++E++(K++H++Z) := by
      simpa only [raw,N,List.append_assoc] using tr.1.1
    have input := GapMid.seg_eq txt
    simp only [List.length_append,loc] at input
    rw [input];exact S47.side_short ax (Blk.side_E₂ ref)

end BurnsideOdd.TenRows.UnpreparedAndEmpty.Anchor
