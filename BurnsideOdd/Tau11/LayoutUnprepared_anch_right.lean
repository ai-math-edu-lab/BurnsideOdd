import BurnsideOdd.Tau11.LayoutUnprepared_anch_left

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

section Facing
open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls
open L510 Thin Blk Align CanAlt Sp12U Sp12AO
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem right_facing' {X L M G : Wd m} {pp qq : ℕ} (hn : 413≤n)
    (H : (ctxR T).WordHyp 58 X) (edit : RightSp T (tieCR T) X L M pp qq)
    (pre : G <+: winv (ctxR T).inv X) (gl : G.length=X.length-qq)
    (live : L.length+M.length<qq) (pos : pp<qq)
    (notFrac : ∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg X pp qq)) :
    LayoutAnchors.Facing T (winv (ctxR T).inv X) G (winv (ctxR T).inv (seg X pp qq)) := by
  rcases edit with ⟨P,u,S,tr,side,whereP,sp⟩ | empty | early
  rotate_left
  · omega
  · omega
  have before : pp<P.length := by
    by_contra! le
    rcases whereP with le' | ⟨_,_,c,hc,per⟩
    · omega
    · exact notFrac c hc (S47.frac_sub per (seg_sub X le le_rfl))
  obtain ⟨after,sdb⟩ := side before
  obtain ⟨e,A,a,v,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R',ep,ha,hv,ty,same⟩ := sp before
  have eqD := same.resolve_right (by omega)
  let inv := (ctxR T).inv
  let D := seg X qq P.length
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have hx := tr.1.1
  have size := congrArg List.length hx
  simp only [List.length_append] at size
  have dl : D.length=P.length-qq := length_seg X after (by omega)
  have tr' : Turned T (tieCR T) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv T (by decide) (by omega) H tr.1).mp tr.2⟩
  have tail := GapMid.split3 X after (by omega : P.length≤X.length)
  have drop : X.drop P.length=u++S := by conv_lhs => rw [hx,List.append_assoc,List.drop_left]
  rw [drop] at tail
  have gf : winv inv S ++ winv inv u ++ winv inv D <+: winv inv X := ⟨winv inv (X.take qq),by
    conv_rhs => rw [tail]
    simp only [D,winv_append,List.append_assoc]⟩
  have arith (N a b c len cut : ℕ) (sz : N=a+b+c) (cut_le : cut≤a)
      (dlen : len=a-cut) : N-cut=c+b+len := by omega
  have eqSize := arith _ _ _ _ _ _ size after dl
  have gg : G=winv inv S++winv inv u++winv inv D :=
    (List.prefix_iff_eq_take.mp pre).trans (by
      rw [show G.length=(winv inv S++winv inv u++winv inv D).length by simpa only [List.length_append,winv_length,gl] using eqSize,←List.prefix_iff_eq_take.mp gf])
  obtain ⟨_,hM,b,hb,fb,big⟩ := tr.1
  have bl := ax.root_length_eq hb ha fb (RankCtx.IsCompl.fracPower hv) (by rw [ctxR_τ];omega)
  have bound := H.semi' P u S b hx hM hb fb big
  rw [ctxR_S,ctxR_τ] at bound
  refine ⟨_,_,_,_,tr',gg,LayLarge.short_winv T ax (FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sdb),?_⟩
  apply spell2_of_right ax (ctxR_can_winv T) (ctxR_tri_winv T) hx ha hv ty eqD (by omega) after
  · rw [ctxR_τ,bl];omega
  · rw [ctxR_S,ctxR_τ,bl];omega
  · rw [winv_length,dl]
  · rw [winv_length,winv_length,dl,GapMid.length_seg X pos.le (by omega)];omega

end Facing

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

namespace UWin
variable {m n r : ℕ} (d : UWin m n r)

def BlockL : Prop :=
  (¬ d.c<d.q ∧ d.pp < d.l₀.length) ∨ (d.c<d.q ∧ 2 ≤ d.nl)

theorem left_block (hn : 413≤n) (blk : d.BlockL) (pos : d.pp < d.qq)
    {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 d.X b v) (hb : b < d.near)
    (he : d.l₀.length < b+v.length) (hf : b+v.length ≤ d.far) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  rcases blk with ⟨anch,live⟩|⟨clip,two⟩
  · have nearpp : d.near = d.pp := by dsimp [near]; omega
    exact d.left_escape hn anch live pos oc (by omega) (by omega) hf
  · obtain ⟨t,other,room⟩ := d.left_place hn two
    have lo := other.near_le
    exact two_marks_excl d.T ax (d.patData hn) other.spell oc (by omega) (by omega)

theorem reflect_occ (hn : 413≤n) {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 (d.inv d.X) b v) :
    OccAt (ctxR d.T) 58 d.X (d.X.length-b-v.length) (d.inv v) ∧ b+v.length ≤ d.X.length := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  obtain ⟨P',S',lo',hP'⟩ := oc
  have lo2 := longOcc_winv ax lo'
  rw [winv_winv ax.inv_inv] at lo2
  have sz := congrArg List.length lo'.1
  simp only [List.length_append,winv_length] at sz
  refine ⟨⟨_,_,lo2,?_⟩, by omega⟩
  rw [winv_length]; omega

theorem anch_three_right (odd : n%2=1) (hn : 413≤n) {A₁ B₁ : Wd m} (sel : d.Selected A₁ B₁)
    (anch : ¬ d.ev<d.b) (three : 3 ≤ d.nr) (blk : d.BlockL) : False := by
  obtain ⟨ca,cb,hL,hE,hR⟩ := sel
  obtain ⟨ea,eb,ds,fs⟩ := selected_spell d.T hn ca cb hL hR
  obtain ⟨l0,m0,r0⟩ := d.anchor
  rw [← r0] at eb
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData hn
  obtain ⟨p,pl,after⟩ := d.right_place hn (K:=2) (by omega)
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have pq := d.stretch.1.2.2.1
  have farq : d.far = d.qq := by dsimp only [UWin.far,UWin.b,UWin.c,UWin.ev] at *; omega
  have lo := pl.near_le
  have en := pl.le_far
  have len := length_pat d.Y d.w 2
  have yp := D.ypos
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc
  have hZ := d.fw.2.2.2.2.2.1.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have D' := patD_inv d.T ax D
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [← D.eq] at h
    rw [← h];exact winv_winv ax.inv_inv _
  have sl (k : ℕ) : (Pat Y' w' k).length = (Pat d.Y d.w k).length := by rw [← flip, winv_length]
  have yl : Y'.length=d.Y.length := by rw [D.eq];simp only [Y',inv,winv_length,List.length_append];omega
  have wl : w'.length=d.w.length := winv_length ..
  have s' : seg (d.inv d.X) (d.X.length-(p+(Pat d.Y d.w 2).length))
      (d.X.length-(p+(Pat d.Y d.w 2).length)+(Pat Y' w' 2).length) = Pat Y' w' 2 := by
    rw [show d.X.length-(p+(Pat d.Y d.w 2).length)+(Pat Y' w' 2).length = d.X.length-p by
      rw [sl]; omega, d.flipped_seg (by omega) (by omega), pl.spell, flip]
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  have la : d.inv d.r₀ <+: d.inv B₁ := by
    change winv (ctxR d.T).inv d.r₀ <+: winv (ctxR d.T).inv B₁
    rw [eb]; exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have rl : (d.inv d.r₀).length = d.r₀.length := winv_length ..
  have xl : (d.inv d.X).length = d.X.length := winv_length ..
  have xl' : (winv (ctxR d.T).inv d.X).length = d.X.length := winv_length ..
  have rl' : (winv (ctxR d.T).inv d.r₀).length = d.r₀.length := winv_length ..
  have yl' : (winv (ctxR d.T).inv (d.gap++d.w)).length = d.Y.length := yl
  have wl' : (winv (ctxR d.T).inv d.w).length = d.w.length := wl
  have notFrac : ∀ c ∈ (ctxR d.T).Root, ¬ FracPower c (seg d.X d.pp d.qq) := fun c hc f =>
    not_fraction ax D (by norm_num : 1 ≤ 2) hc
      (by rw [← pl.spell]; exact S47.frac_sub f (seg_sub _ (by omega) (by omega)))
  have fac0 := right_facing' d.T hn H d.guards.2 (List.take_prefix (d.X.length-d.qq) (d.inv d.X))
    (by rw [List.length_take, winv_length]; omega) (by omega) (by omega) notFrac
  rw [show winv (ctxR d.T).inv (seg d.X d.pp d.qq) = seg (d.inv d.X) (d.X.length-d.qq) (d.X.length-d.pp)
    from (d.flipped_seg (by omega) qe).symm] at fac0
  have fac := facing_mono' d.T fac0
    (raw' := seg (d.inv d.X) (d.X.length-d.qq) (min (d.X.length-d.near) (d.inv d.r₀).length))
    (by rw [GapMid.length_seg _ (by omega) (by omega), GapMid.length_seg _ (by omega) (by omega)]; omega)
  have sh := LayLarge.short_winv d.T ax (d.raw_short hn (by omega))
  change S47.Short (ctxR d.T) 13 (d.inv _) at sh
  rw [← d.flipped_seg (by omega : d.near ≤ d.far) (fe.trans qe), farq] at sh
  apply anch_three_core d.T d.stage.property.1 odd hn
    (GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc)
    (inverse_can d.stage.property.1 odd hn cb) fac D' lz la s'
    (by omega) (by rw [sl]; omega) (min_le_right _ _) (min_le_left _ _) (by omega) sh
  intro b v oc h1 h2 h3
  obtain ⟨oX,ble⟩ := d.reflect_occ hn oc
  exact d.left_block hn blk (by omega) oX (by omega) (by rw [winv_length]; omega)
    (by rw [winv_length]; omega)

end UWin
end BurnsideOdd.CLUnprep
