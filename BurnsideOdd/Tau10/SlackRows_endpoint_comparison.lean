import BurnsideOdd.Tau10.SlackRows_endpoint_right
import BurnsideOdd.Tau10.SlackRows_ordinary_anchor

namespace BurnsideOdd.TenRows.SlackRows

open RankCtx RankR Ind S71c S71d GapMid EqualityRows RunCls WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem incident_comparison (r : RealizedRow w true) (key : (r.kind,Budget.tuple r.b)∈ledger .p8Slack)
    (odd : n%2=1) (floor : 377≤n) (o : Bool) (anch : ¬r.a.clipped o)
    {raw fixedWord : Wd m} (eqX : raw=r.a.rawWord o) (eqF : fixedWord=r.a.operand o)
    {h : ℕ} (site : GuardAt s raw (RowConstruction.outsideCut r.a o) h)
    {P₀ x b loss L q Q a : Wd m} (f : FactorTurn s fixedWord P₀ x b)
    (seed : 53*b.length≤x.length) (lost : P₀=RowConstruction.armPrefix r.a o++loss)
    (short : S47.Short (ctxR s.val) 10 loss)
    (cut : RowConstruction.outsideCut r.a o < (RowConstruction.armPrefix r.a o).length)
    (fit : h≤L.length) (arm : (RowConstruction.armPrefix r.a o).length≤L.length)
    (band : S47.Short (ctxR s.val) 12 (seg raw (RowConstruction.outsideCut r.a o) L.length))
    (lp : L <+: raw) (word : f.W=L++q++Q) (mx : (ctxR s.val).MaxOcc L q Q)
    (ha : a∈(ctxR s.val).Root) (fr : FracPower a q) (big : 53*a.length≤q.length)
    (inv : SiteInverse s L q Q fixedWord) : False := by
  subst raw;subst fixedWord
  let X := r.a.rawWord o
  let F := r.a.operand o
  let Co := RowConstruction.armPrefix r.a o
  let t := RowConstruction.outsideCut r.a o
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have scan : X∈S47.SCan (ctxR s.val) ((n:ℚ)-115) := by
    cases o
    · exact scanX _
    · simpa only [X,Layout.rawWord,ite_true,ctxR_winv] using GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX r.a.cuts)
  have fixed : F∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can := by
    cases o
    · exact r.a.ops.fixedA
    · exact RowConstruction.inverse_fixed _ odd floor
  obtain ⟨P,u,c,v,N,d,Z,M,B,hat,V,hd,hc,comp,tr,one,des,spell,edge,place,bf,side⟩ := site
  obtain ⟨nx,na⟩ := RowConstruction.arm_prefixes r.a o
  obtain ⟨J,_,j,j',guard,_,j'',shared⟩ := ordinary_shared odd floor fixed scan (factor_W_can f floor) hd hc comp
    tr one des spell edge nx na (bf.trans_lt cut) lp word mx (place.le.trans fit) inv
  have lw : L <+: f.W := word ▸ (List.prefix_append _ _).trans (List.prefix_append _ _)
  have cw := (List.prefix_of_prefix_length_le nx lp arm).trans lw
  obtain ⟨S',we,wm⟩ := L510.maxOcc_prefix_transfer nx cw tr.1.1 tr.1.2.1 (bf.trans_lt cut)
  have iso : ∀ j, succOf P.length (TState.ofWord (ctxR s.val) 53 X).labels=some j →
      ¬(TState.ofWord (ctxR s.val) 53 X).EssNonIso (ctxR s.val) P.length j := by
    obtain ⟨p,far,sp,rp,four,bound,bnd⟩ := RowConstruction.four_frame r.a floor r.hypotheses.1 o anch (p_live r (parameters r key).1 o)
    obtain ⟨g,root,D⟩ : ∃ g root, Loc4.PatD (ctxR s.val) (RowConstruction.turnedLap (w:=w) o) (RowConstruction.turnedMark (w:=w) o) g root := by
      cases o
      · exact ⟨_,_,RowConstruction.pattern floor⟩
      · have hh := Loc4.patD_inv s.val ax (RowConstruction.pattern (w:=w) floor);simp only [ctxR_winv] at hh;exact ⟨_,_,hh⟩
    have ts : (X.take p).length=p := by rw [List.length_take];change far≤X.length at bound;omega
    have eq := L718.eq_of_seg sp (four.trans bound)
    have Hx := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
    apply RowConstruction.iso_raw10 s.val floor D eq Hx tr.1 (by change _≤(X.take p).length;rw [ts];exact bf.trans rp)
    rw [List.length_append,show (r.a.rawWord o |>.take p).length=p from ts,
      ←seg_append _ bf (rp.trans (Nat.le_add_right ..)) (four.trans bound)]
    exact side.append (bnd.infix (seg_sub _ le_rfl four))
  have ca : Co.length≤P₀.length := lost ▸ (List.prefix_append _ _).length_le
  have len := congrArg List.length f.above
  simp only [List.length_append] at len
  have fa : F=Co++loss++((x++f.t)++f.S) := f.above.trans (by simpa only [Co,List.append_assoc] using congrArg (fun z => z++((x++f.t)++f.S)) lost)
  have lossEq : seg F Co.length P₀.length=loss := by rw [lost,List.length_append];exact GapMid.seg_eq fa
  have raw : S47.Short (ctxR s.val) 22 (seg X (P.length+u.length) L.length) := by
    rw [←seg_append _ bf (cut.le.trans arm) lp.length_le];exact side.append band
  have gapW := (Sp12U.common_seg (b:=P.length+u.length) lp lw le_rfl) ▸ raw
  have gapF : S47.Short (ctxR s.val) 22 (seg F (P.length+u.length) Co.length) :=
    (Sp12U.common_seg (b:=P.length+u.length) nx na le_rfl) ▸ raw.infix (seg_sub _ le_rfl arm)
  apply anchor_contradiction odd floor scan fixed tr guard shared iso f.turn f.negative
    ⟨f.above,f.turn.max,_,f.turn.root,f.negative.fracPower,by simp only [List.length_append];omega⟩
    ⟨P,S',⟨we,wm,tr.1.2.2⟩,rfl⟩ ⟨L,Q,⟨word,mx,a,ha,fr,big⟩,rfl⟩
    (bf.trans (cut.le.trans ca)) (bf.trans (cut.le.trans arm)) _ (gapW.mono (by decide))
  rw [←seg_append _ (bf.trans cut.le) ca (show P₀.length≤F.length by change _≤(r.a.operand o).length;omega),lossEq]
  exact gapF.append short

end BurnsideOdd.TenRows.SlackRows
