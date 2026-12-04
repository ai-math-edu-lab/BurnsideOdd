import BurnsideOdd.Sp12YDirection
import BurnsideOdd.Sp12YLong

namespace BurnsideOdd.Sp12Y
open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X
variable {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)}

private theorem inv_pre {α : Type*} (inv : α→α) {R W : List α} (h : R <:+ W) :
    winv inv R <+: winv inv W := by
  obtain ⟨P,rfl⟩ := h
  rw [winv_append];exact List.prefix_append _ _

private theorem invert_pass (ax : (ctxR T).Axioms) {Y : Wd m} (pass : Passes (ctxR T) Y) :
    Passes (ctxR T) (winv (ctxR T).inv Y) := by
  obtain ⟨a,ha,hit⟩ := pass.1
  constructor
  · exact ⟨_,ax.root_inv a ha,by simpa only [GapMid.pw,winv_pow] using S47.winv_infix (ctxR T).inv hit⟩
  · intro c hc fc
    have back := fracPower_winv (ctxR T).inv fc
    rw [winv_winv ax.inv_inv] at back
    exact pass.2 _ (ax.root_inv c hc) back

private theorem cap_inv (ax : (ctxR T).Axioms) {Y W : Wd m} {b : ℕ} :
    CellCap (winv (ctxR T).inv Y) (winv (ctxR T).inv W) b ↔ CellCap Y W b := by
  constructor <;> intro cap hit
  · exact cap (by simpa only [GapMid.pw,winv_pow] using S47.winv_infix (ctxR T).inv hit)
  · exact cap (by simpa only [GapMid.pw,winv_pow,winv_winv ax.inv_inv] using S47.winv_infix (ctxR T).inv hit)

theorem shortGrid (odd : n%2=1) (hn : 449≤n) : ShortGrid m n := by
  intro k s A B A' E B' V a₀ a₁ G pre suf X L M R kr mm h prod anc _ sh i pass
  let T := s.val
  let Y := V.rotate i
  let inv := (ctxR T).inv
  have spec := s.property.1
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have yp : 0<Y.length := by simpa [Y] using h.2.1.1.length_pos
  have live {W : Wd m} (hit : Y <:+: W) : W≠[] := by
    intro e;have := hit.length_le;rw [e,List.length_nil] at this;omega
  have short {W : Wd m} (sub : W <:+: GapMid.pw V 12) : S47.Short (ctxR T) 26 W :=
    sh W ⟨12,sub⟩
  obtain ⟨g⟩ := priced_row T (by omega) hn h anc
  let l := g.row.leftArm
  let r := g.row.rightArm
  obtain ⟨GL,HL,GR,HR,ls,rs,lg,rg,bridge⟩ := arm_positions h anc g
  change L=GL++l++HL at ls
  change R=HR++r++GR at rs
  have subl : l <:+: GapMid.pw V 12 := by
    rw [g.row.word]
    exact (List.suffix_append _ _).isInfix.trans (((List.prefix_append _ _).trans (by
      rw [List.append_assoc];exact List.prefix_append _ _)).trans (List.prefix_append _ _)).isInfix
  have subr : r <:+: GapMid.pw V 12 := by
    rw [g.row.word]; exact (List.suffix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix
  have lpre : GL++l <+: L := ⟨HL,ls.symm⟩
  have rsuf : r++GR <:+ R := ⟨HR,by rw [rs,List.append_assoc]⟩
  have pf : GL++l <+: X := lpre.trans ⟨M++R,by rw [anc.2.2.1,List.append_assoc]⟩
  have sf : r++GR <:+ X := rsuf.trans ⟨L++M,anc.2.2.1.symm⟩
  have revpre {W : Wd m} (ss : r++GR <:+ W) : winv inv GR++winv inv r <+: winv inv W := by
    simpa only [winv_append] using inv_pre inv ss
  obtain ⟨Al,Br,cal,cbr,_,_,_,left,right⟩ := comparison_inputs T hn prod anc
  have inv_can {B : Wd m} (cb : B∈(rankData T (tieCR T) (T.dec (k+1+1)) ).Can) :
      winv inv B∈(rankData T (tieCR T) (T.dec (k+1+1)) ).Can := by
    obtain ⟨W,rfl⟩ := cb
    rw [show inv=(ctxR T).inv from rfl,ctxR_winv]
    exact ⟨FreeGroup.invRev W,R557.Floor.N37.W.N37.S.Final.comp_ih7 T (T.dec (k+1+1)) (by decide) (by omega) odd spec W⟩
  obtain ⟨la,ra,_,_⟩ := g.placed
  obtain ⟨lc,rc⟩ := raw_four_bounds T spec odd hn sh pass prod anc g.stretch g.guard
  have lin : l <:+: seg L g.pp g.qq := by dsimp only [l];rw [la];exact seg_infix ..
  have rin : r <:+: seg R (g.pp-(L.length+M.length)) (g.qq-(L.length+M.length)) := by dsimp only [r];rw [ra];exact seg_infix ..
  have threeL : CellCap Y l 3 := fun hh => lc (hh.trans lin)
  have threeR : CellCap Y r 3 := fun hh => rc (hh.trans rin)
  have bridge' (hl : Y <:+: l) (hr : Y <:+: r) :
      L=GL++l ∧ R=r++GR ∧ S47.Short (ctxR T) 26 (l++M++r) := by
    obtain ⟨le,re,sub⟩ := bridge (live hl) (live hr)
    exact ⟨by simpa only [le,List.append_nil] using ls,by simpa only [re,List.nil_append] using rs,short sub⟩
  have midShort (shb : S47.Short (ctxR T) 26 (l++M++r)) : S47.Short (ctxR T) 26 M :=
    fun c hc w sub f => shb c hc w (sub.trans ((List.suffix_append l M).isInfix.trans (List.prefix_append _ r).isInfix)) f
  obtain ⟨bl,il⟩ := factor_bounds T (G:=GL) (base:=g.pp) (gain:=g.gL) (other:= Y <:+: r)
    spec odd hn pass (short subl) anc.1 pf g.leftFlag g.leftGain threeL
    (by intro hit;obtain ⟨ge,ll,pq,off⟩ := lg (live hit);exact ⟨outer_left T hn g.stretch ll pq,ge,off⟩)
    ⟨Al,cal,lpre.trans left⟩ (by
      intro hl hr gain
      obtain ⟨el,er,sb⟩ := bridge' hl hr
      have old : X=GL++l++M++r++GR := by rw [anc.2.2.1,el,er];simp only [List.append_assoc]
      refine ⟨opposite_entry T old sb pass hr,?_⟩
      rcases g.savings with zero | ⟨P,w,S,a,v,J,x,Q,y,d,cuts,lost,_⟩
      · omega
      obtain ⟨D,ep,side⟩ := lost (by omega)
      obtain ⟨C,can,B,_,_,_,_,full⟩ := seamInput_witnesses T hn prod d
      have incl : GL++l <+: C := lpre.trans ((show L <+: P from ⟨D,ep.symm⟩).trans ((List.prefix_append P x).trans full.left))
      refine ⟨C,can,incl,?_⟩
      intro b z lo hi oc
      have eq : L.drop GL.length=l := by rw [el,List.drop_left]
      exact seam_no_entry T hn full cuts (midShort sb) ep side (eq ▸ short subl) lo
        (by rw [el,List.length_append];exact hi) oc)
  have ipass := invert_pass ax pass
  have back {W : Wd m} (hit : winv inv Y <:+: winv inv W) : Y <:+: W := by
    simpa only [inv,winv_winv ax.inv_inv] using S47.winv_infix inv hit
  have invl (hit : Y <:+: l) := S47.winv_infix inv hit
  have sci := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) anc.1
  obtain ⟨br,ir⟩ := factor_bounds T (G:=winv inv GR) (base:=X.length-g.qq) (gain:=g.gR) (other:=Y <:+: l)
    spec odd hn ipass (LayLarge.short_winv T ax (short subr)) sci (revpre sf) g.rightFlag g.rightGain ((cap_inv ax).2 threeR)
    (by
      intro hh
      have hit := back hh
      obtain ⟨ge,ll,pq,off⟩ := rg (live hit)
      have inside : r <:+: seg X g.pp g.qq := by
        generalize ep : g.pp = p at pq rin ⊢
        generalize eq : g.qq = q at pq rin ⊢
        rw [anc.2.2.1,seg_concat (L++M) R pq.le,List.length_append]
        exact rin.trans List.infix_append_right
      exact ⟨outer_right T hn anc.1 g.guard ll pq pass (hit.trans inside),by simpa only [winv_length] using ge,
        fun e => by simpa only [winv_length] using off e⟩)
    ⟨winv inv Br,inv_can cbr,revpre (rsuf.trans right)⟩ (by
      intro hh hl gain
      have hr := back hh
      obtain ⟨el,er,sb⟩ := bridge' hl hr
      have old : winv inv X=winv inv GR++winv inv r++winv inv M++winv inv l++winv inv GL := by
        rw [anc.2.2.1,el,er];simp only [winv_append,List.append_assoc]
      have sr : S47.Short (ctxR T) 26 (winv inv r++winv inv M++winv inv l) := by
        simpa only [winv_append,List.append_assoc] using LayLarge.short_winv T ax sb
      refine ⟨opposite_entry T old sr ipass (invl hl),?_⟩
      rcases g.savings with zero | ⟨P,w,S,a,v,J,x,Q,y,d,cuts,_,lost⟩
      · omega
      obtain ⟨D,es,side⟩ := lost (by omega)
      obtain ⟨A,_,C,can,_,_,_,full⟩ := seamInput_witnesses T hn prod d
      have incl : r++GR <:+ C := rsuf.trans ((show R <:+ S from ⟨D,es.symm⟩).trans ((List.suffix_append y S).trans full.right))
      refine ⟨winv inv C,inv_can can,revpre incl,?_⟩
      intro b z lo hi oc
      have eq : (winv inv R).drop (winv inv GR).length=winv inv r := by rw [er,winv_append,List.drop_left]
      apply seam_no_entry_right T hn full cuts (midShort sb) es side (i:=(winv inv GR).length) _ lo _ oc
      · rw [eq]; exact LayLarge.short_winv T ax (short subr)
      · rw [er,List.length_append];simp only [winv_length] at hi;omega)
  refine ⟨g.row,⟨6+g.gL+g.gR,g.eL,g.eR,g.gL,g.gR,?_,g.leftFlag,g.rightFlag,g.leftGain,g.rightGain,
    g.price,le_rfl,bl,(cap_inv ax).1 br,?_⟩⟩
  · have := g.leftGain;have := g.rightGain;omega
  · intro hl hr
    exact ⟨il hl hr,(cap_inv ax).1 (ir (S47.winv_infix inv hr) hl)⟩

theorem thickProduct (odd : n%2=1) (hn : 449≤n) : ThickProduct m n 12 :=
  thickProduct_of_grids odd hn (longGrid odd hn) (shortGrid odd hn)

end BurnsideOdd.Sp12Y
