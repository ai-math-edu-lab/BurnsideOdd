import BurnsideOdd.Tau10.EqualityRows_right_singleton

namespace BurnsideOdd.TenRows.EqualityRows

open RankR RankCtx Ind S71c S71d GapMid Sp12U WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem right_comparison (r : RealizedRow w true) (odd : n%2=1) (floor : 377≤n)
    (anch : ¬r.a.clipped true) (arm : cut r.a 5<cut r.a 6)
    {h : ℕ} (site : SlackRows.GuardAt s (inverseWord s r.a.cuts.X) (r.a.cuts.X.length-r.a.cuts.qq) h)
    {P₀ x b loss L q Q root : Wd m} (f : FactorTurn s (inverseWord s r.a.ops.B) P₀ x b)
    (seed : 53*b.length≤x.length) (lost : P₀=inverseWord s r.a.p.far++loss)
    (short : S47.Short (ctxR s.val) 10 loss)
    (cut : r.a.cuts.X.length-r.a.cuts.qq<r.a.p.far.length)
    (fit : h≤L.length) (armFit : r.a.p.far.length≤L.length)
    (band : S47.Short (ctxR s.val) 12 (seg (inverseWord s r.a.cuts.X) (r.a.cuts.X.length-r.a.cuts.qq) L.length))
    (lp : L <+: inverseWord s r.a.cuts.X) (word : f.W=L++q++Q) (mx : (ctxR s.val).MaxOcc L q Q)
    (rootM : root∈(ctxR s.val).Root) (fr : FracPower root q) (big : 53*root.length≤q.length)
    (inv : SlackRows.SiteInverse s L q Q (inverseWord s r.a.ops.B)) : False := by
  let g := r.a.cuts
  let X := inverseWord s g.X
  let F := inverseWord s r.a.ops.B
  let Co := inverseWord s r.a.p.far
  let t := g.X.length-g.qq
  have coLen : Co.length=r.a.p.far.length := winv_length ..
  have inCo : t<Co.length := coLen ▸ cut
  have inL : Co.length≤L.length := coLen ▸ armFit
  have nx : Co <+: X := by simpa only [Co,X,g,inverseWord,RowConstruction.armPrefix,Layout.rawWord,ite_true,ctxR_winv] using (RowConstruction.arm_prefixes r.a true).1
  have nf : Co <+: F := by simpa only [Co,F,inverseWord,RowConstruction.armPrefix,Layout.operand,ite_true,ctxR_winv] using (RowConstruction.arm_prefixes r.a true).2
  obtain ⟨P,u,a,v,N,d,Z,M,B,hat,V,hd,ha,comp,tr,one,des,spell,edge,place,bf,side⟩ := site
  have scan := GapMid.scan_winv_ctxR s.val (by omega) (by decide) (by omega) (scanX g)
  have fixed := ordinary_inverse_can odd floor r.a.ops.fixedB
  obtain ⟨J,_,A₀,A₁,guard,_,A₂,shared⟩ := ordinary_shared odd floor fixed scan (factor_W_can f floor)
    hd ha comp tr one des spell edge nx nf (bf.trans_lt inCo) lp word mx (place.le.trans fit) inv
  have lw : L <+: f.W := word ▸ (List.prefix_append _ _).trans (List.prefix_append _ _)
  have cw := (List.prefix_of_prefix_length_le nx lp inL).trans lw
  obtain ⟨S',wEq,maxW⟩ := L510.maxOcc_prefix_transfer nx cw tr.1.1 tr.1.2.1 (bf.trans_lt inCo)
  have iso : ∀ j, succOf P.length (TState.ofWord (ctxR s.val) 53 X).labels=some j →
      ¬(TState.ofWord (ctxR s.val) 53 X).EssNonIso (ctxR s.val) P.length j := by
    obtain ⟨p,far,sp,low,high,bound,sh⟩ := RowConstruction.four_frame r.a floor r.hypotheses.1 true anch arm
    let M' := Pat (RowConstruction.turnedLap (w:=w) true) (RowConstruction.turnedMark (w:=w) true) 3
    change t≤p at low
    change p+M'.length≤far at high
    have xr : r.a.rawWord true=X := (ctxR_winv s.val g.X).symm
    rw [xr] at sp bound sh
    have ts : (X.take p).length=p := by rw [List.length_take];change far≤X.length at bound;omega
    have pat := Loc4.patD_inv s.val (hyps s.val (by omega) (by decide) (by omega)).1 (RowConstruction.pattern (w:=w) floor)
    simp only [ctxR_winv] at pat
    have hx := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
    apply RowConstruction.iso_raw10 s.val floor pat (L718.eq_of_seg sp (high.trans bound)) hx tr.1
      (by change _≤(X.take p).length;rw [ts];exact bf.trans low)
    rw [List.length_append]
    change S47.Short _ 22 (seg X _ ((X.take p).length+M'.length))
    rw [ts,←seg_append X bf (low.trans (Nat.le_add_right ..)) (high.trans bound)]
    exact side.append (sh.infix (seg_sub _ le_rfl high))
  have total : S47.Short (ctxR s.val) 22 (seg X (P.length+u.length) L.length) := by
    rw [←seg_append X bf (inCo.le.trans inL) lp.length_le];exact side.append band
  have gapW := (Sp12U.common_seg (b:=P.length+u.length) lp lw le_rfl) ▸ total
  have gapF : S47.Short (ctxR s.val) 22 (seg F (P.length+u.length) Co.length) :=
    (Sp12U.common_seg (b:=P.length+u.length) nx nf le_rfl) ▸ total.infix (seg_sub _ le_rfl inL)
  have ff : F=Co++loss++((x++f.t)++f.S) := f.above.trans (by simpa only [List.append_assoc] using congrArg (fun p => p++((x++f.t)++f.S)) lost)
  have lossEq : seg F Co.length P₀.length=loss := by rw [lost,List.length_append];exact GapMid.seg_eq ff
  have cap : Co.length≤P₀.length := lost ▸ (List.prefix_append _ _).length_le
  have endF : P₀.length≤F.length := by rw [show F=P₀++(x++f.t)++f.S from f.above];simp
  apply SlackRows.anchor_contradiction odd floor scan fixed tr guard shared iso f.turn f.negative
    ⟨f.above,f.turn.max,_,f.turn.root,f.negative.fracPower,by simp only [List.length_append];omega⟩
    ⟨P,S',⟨wEq,maxW,tr.1.2.2⟩,rfl⟩ ⟨L,Q,⟨word,mx,root,rootM,fr,big⟩,rfl⟩
    (bf.trans (inCo.le.trans cap)) (bf.trans (inCo.le.trans inL)) _ (gapW.mono (by decide))
  rw [←seg_append F (bf.trans inCo.le) cap endF,lossEq];exact gapF.append short

end BurnsideOdd.TenRows.EqualityRows
