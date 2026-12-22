import BurnsideOdd.Tau10.SlackRows_singleton

namespace BurnsideOdd.TenRows.SlackRows

open Classical RankCtx RankR Ind S71d GapMid RunCls CanAlt WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem anchor_input_index (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (floor : 377≤n) (vac : r.a.middleHousing=0) (anch : ¬r.a.clipped false) :
    let d := w.a₀++w.a₁
    let H := GapMid.pw d 10
    ∃ P u a v N T M B hat V, Turned s.val (tieCR s.val) r.a.cuts.X P u (N++H++T) ∧
      a∈(ctxR s.val).Root ∧ (ctxR s.val).IsCompl a u v ∧ P++u <+: r.a.ops.A ∧
      (P++u++N)++H <+: r.a.p.near++r.a.p.side₁ ∧
      (ctxR s.val).can (P++v++(N++H++T))=M++H++T ∧
      (ctxR s.val).HatOcc P u (N++H++T) B hat V ∧
      M++H++T=B++hat++V ∧ B.length+hat.length<M.length ∧
      P.length+u.length≤r.a.cuts.pp ∧ S47.Short (ctxR s.val) 10 (seg r.a.cuts.X (P.length+u.length) r.a.cuts.pp) ∧
      ∃ i, r.a.firstSplit i=some (visible w (r.a.bd 1)) ∧
        ((P++u++N)++H).length≤EqualityRows.rawPos r.a (start w i+w.mark.length) := by
  let d := w.a₀++w.a₁
  let H := GapMid.pw d 10
  let a := r.a
  let g := a.cuts
  obtain ⟨j,i,jg,ig,left,jl,jr,gap,ins,rest⟩ := restored_mark r key floor vac anch
  obtain ⟨i',_,spl,spell,fit⟩ := first_protected r key floor vac
  have coord {h} (eq : a.firstSplit h=some (visible w (a.bd 1))) :
      start w h<visible w (a.bd 1) ∧ visible w (a.bd 1)<start w h+w.mark.length := by
    simpa using List.find?_some (show (a.ordered.map Span.hi).find? _=some _ from eq)
  have one := coord ins
  have two := coord spl
  have id : i=i' := by
    rcases lt_trichotomy i i' with l|q|g
    · have := EqualityRows.marks_order (w:=w) l;omega
    · exact q
    · have := EqualityRows.marks_order (w:=w) g;omega
  subst i'
  let t := EqualityRows.rawPos a (start w i)
  let K := seg g.X g.pp t
  let Z := g.X.drop (t+H.length)
  have wm : w.mark=H++w.a₀ := by change GapMid.pw d w.mm++w.a₀=_;rw [r.ten]
  have hl := (show H <+: w.mark from wm ▸ List.prefix_append _ _).length_le
  change seg g.X t (t+w.mark.length)=w.mark at spell
  change t+w.mark.length ≤ (a.p.near++a.p.side₁).length at fit
  have bX : a.p.near++a.p.side₁ <+: g.X := by
    exact ⟨_,by simpa [Spelling.words,List.append_assoc,g] using a.spell.symm⟩
  have len := bX.length_le
  have pow := (seg_split g.X H w.a₀ (by omega) (by omega : t+w.mark.length≤g.X.length) (spell.trans wm)).1
  have near : g.pp≤t := Nat.le_add_right ..
  have tail : g.X.drop g.pp=K++H++Z := by
    change g.X.drop g.pp=seg g.X g.pp t++H++g.X.drop (t+H.length)
    have after := S71d.seg_drop g.X (Nat.le_add_right t H.length)
    rw [pow] at after
    rw [List.append_assoc,after,S71d.seg_drop _ near]
  let hist := a.edits
  let b := hist.block (hist.gap-1)
  have rawLen : g.pp<g.qq := (interior_visible r key).1.trans ((Nat.le_add_right ..).trans_lt (interior_visible r key).2.1)
  have nz : g.sL≠[] := by intro nil;have e : g.raw=g.s₀+g.sL.length := rfl;rw [nil,List.length_nil,Nat.add_zero] at e;change g.s₀≤_ at left;change _<g.raw at jl;omega
  have nzg := (whole_facing_side a rawLen nz).1
  have ix : hist.gap-1<(labels g).length := by have b : hist.gap≤(labels g).length := hist.bound;change 0<hist.gap at nzg;omega
  let lbl := (labels g).getD (hist.gap-1) 0
  have mem : lbl∈labels g := by dsimp only [lbl];rw [CanAlt.getD_lt _ ix];exact List.getElem_mem ix
  have scan : g.X∈S47.SCan (ctxR s.val) ((n:ℚ)-115) := g.win.1.2.2.2.1.1.2.2.2.2.1
  have hyp := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  have protect : H <:+: b.E++K := (show H <+: w.mark from wm ▸ List.prefix_append _ _).isInfix.trans rest
  obtain ⟨P,u,S,c,v,E,M,B,hat,V,tr,_,hc,comp,eq,sum,single,ht,word,endB,side⟩ :=
    block_singleton (s:=s) floor hyp mem (hist.ok _ ix) (hist.before nzg).2.2.symm w.pre.2.2.1.1 tail protect
  let N := E++K
  have sr : S=N++H++Z := by rw [eq,tail];simp only [N,List.append_assoc]
  have ax := (RowConstruction.raw_ends a).1
  have uX : P++u <+: g.X := ⟨S,tr.1.1.symm⟩
  have xn : (P++u++N)++H <+: g.X := ⟨Z,by simpa only [sr,List.append_assoc] using tr.1.1.symm⟩
  have kl : K.length=t-g.pp := GapMid.length_seg _ near (by omega)
  have el : (P++u++N++H).length=t+H.length := by simp only [N,List.length_append,kl];change P.length+u.length+E.length=g.pp at sum;omega
  have pl : g.pp<a.p.near.length := (interior_visible r key).1
  refine ⟨P,u,c,v,N,Z,M,B,hat,V,sr ▸ tr,hc,comp,
    (List.prefix_of_prefix_length_le uX ax (by rw [List.length_append];change P.length+u.length+E.length=g.pp at sum;omega)).trans a.sharedL,
    List.prefix_of_prefix_length_le xn bX (by rw [el];change t+H.length≤(a.p.near++a.p.side₁).length;omega),sr ▸ single,sr ▸ ht,word,endB,(by change P.length+u.length≤g.pp;change P.length+u.length+E.length=g.pp at sum;omega),?_,i,ins,?_⟩
  · have eqS : seg g.X (P.length+u.length) g.pp=E := by
      have txt : g.X=(P++u)++E++g.X.drop g.pp := by simpa only [eq,List.append_assoc] using tr.1.1
      simpa only [List.length_append,sum] using GapMid.seg_eq txt
    rw [eqS]
    exact S47.side_short (hyps s.val (by omega) (by decide) (by omega)).1 side
  · rw [el]
    change g.pp+(start w i-g.raw)+H.length≤g.pp+(start w i+w.mark.length-g.raw)
    change g.raw<start w j+w.mark.length at jr
    omega

end BurnsideOdd.TenRows.SlackRows
