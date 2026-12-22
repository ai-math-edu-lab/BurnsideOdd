import BurnsideOdd.Tau10.SlackRows_endpoint_singleton
import BurnsideOdd.Tau10.SlackRows_ordered

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71c S71d GapMid EqualityRows RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

def GuardAt (s : Final5.Stage3 m n 10 (k+1)) (X : Wd m) (cut endH : ℕ) : Prop :=
  ∃ P u a v N d Z M B hat V, d∈(ctxR s.val).Root ∧ a∈(ctxR s.val).Root ∧
    (ctxR s.val).IsCompl a u v ∧
    Turned s.val (tieCR s.val) X P u (N++GapMid.pw d 10++Z) ∧
    (ctxR s.val).can (P++v++(N++GapMid.pw d 10++Z))=M++GapMid.pw d 10++Z ∧
    (ctxR s.val).HatOcc P u (N++GapMid.pw d 10++Z) B hat V ∧
    M++GapMid.pw d 10++Z=B++hat++V ∧ B.length+hat.length<M.length ∧
    ((P++u++N)++GapMid.pw d 10).length=endH ∧ P.length+u.length≤cut ∧
    S47.Short (ctxR s.val) 10 (seg X (P.length+u.length) cut)

theorem right_singleton_at (r : RealizedRow w true) (floor : 377≤n) {i : ℕ}
    (gi : i∈grid w) (low : r.a.cuts.raw≤start w i) (high : start w i+w.mark.length≤r.a.cuts.rawEnd)
    (ix : r.a.edits.gap<(labels r.a.cuts).length) (located : r.a.cuts.qq≤(labels r.a.cuts).getD r.a.edits.gap 0)
    (restore : inverseWord s w.mark <:+: inverseWord s r.a.cuts.sR ++
      inverseWord s (seg r.a.cuts.X (rawPos r.a (start w i+w.mark.length)) r.a.cuts.qq)) :
    GuardAt s (inverseWord s r.a.cuts.X) (r.a.cuts.X.length-r.a.cuts.qq)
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
    reference_singleton floor sc (raw ▸ tr) hd hc cp ref rest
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

end BurnsideOdd.TenRows.SlackRows
