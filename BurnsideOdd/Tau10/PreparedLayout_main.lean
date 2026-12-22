import BurnsideOdd.Tau10.PreparedLayout_row
import BurnsideOdd.Tau10.PreparedLayout_one
import BurnsideOdd.Tau10.LongPrepared_long

namespace BurnsideOdd.PreparedLayout

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

open WindowBranches

open Sp12X (seg_concat CellCap midSlice window_eq leftWing rightWing)

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem facing_mono {X G raw raw' : Wd m} (f : Facing T X G raw) (le : raw'.length ≤ raw.length) :
    Facing T X G raw' := by
  obtain ⟨P,u,S,D,tr,gg,ds,j,x₀,a₀,vv,L₀,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R,Sr,ha,hl,hvv,h2,ty,hE,c1,c2⟩ := f
  have h : D.length+raw'.length ≤ D.length+raw.length := by omega
  refine ⟨P,u,S,D,tr,gg,ds,j,x₀,a₀,vv,L₀,L',D₁,D₂,D₃,v',E₁,E₂,E₃,R,Sr,ha,hl,hvv,h2,ty,hE,by omega,?_⟩
  have := congrArg (List.take (D.length+raw'.length)) c2
  simpa only [List.take_take,Nat.min_eq_left h,Nat.min_eq_right h] using this

theorem invert_pass {Y : Wd m} (ax : (ctxR T).Axioms) (p : Passes (ctxR T) Y) :
    Passes (ctxR T) (winv (ctxR T).inv Y) := by
  obtain ⟨a,ha,sub⟩ := p.1
  constructor
  · refine ⟨_,ax.root_inv a ha,?_⟩
    have h := S47.winv_infix (ctxR T).inv sub
    simpa only [GapMid.pw,winv_pow] using h
  · intro c hc f
    have back := fracPower_winv (ctxR T).inv f
    rw [winv_winv ax.inv_inv] at back
    exact p.2 _ (ax.root_inv c hc) back

theorem can_winv (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n) {B : Wd m}
    (can : B ∈ (rankData T (tieCR T) (T.dec k)).Can) :
    winv (ctxR T).inv B ∈ (rankData T (tieCR T) (T.dec k)).Can := by
  obtain ⟨W,rfl⟩ := can
  rw [ctxR_winv]
  exact ⟨FreeGroup.invRev W,R557.Floor.N37.W.N37.S.Final.comp_ih7 T (T.dec k) (by decide) (by omega) odd spec W⟩

section Caps

variable {α : Type*}

theorem cap_zero {Y W : List α} (h : ¬ Y <:+: W) : CellCap Y W 0 := by
  simpa [CellCap,GapMid.pw] using h

theorem cap_mono {Y W : List α} {a b : ℕ} (h : CellCap Y W a) (le : a ≤ b) : CellCap Y W b :=
  fun hit => h ((TowerFull.pow_prefix_le (a:=Y) (by omega : a+1 ≤ b+1)).isInfix.trans hit)

theorem cap_sub {Y W W' : List α} {b : ℕ} (h : CellCap Y W b) (s : W' <:+: W) : CellCap Y W' b :=
  fun hit => h (hit.trans s)

theorem row_count_seam {C : RankCtx α} {V L R : List α} (g : GridRow C V L R) {i l r : ℕ}
    (p : Passes C (V.rotate i))
    (hl : CellCap (V.rotate i) g.leftArm l) (hr : CellCap (V.rotate i) g.rightArm r)
    (seam : ¬ V.rotate i <:+: g.between.flatten) :
    7 ≤ g.before.length + l + r + g.afterArm.length := by
  have free (t) (mem : t ∈ g.before ++ g.between ++ g.afterArm) := passing_not_in' p (g.other t mem)
  have left := cap_left g.before (fun t ht => free t (by simp [ht])) hl
  have middle := cap_append left (cap_zero seam)
  have both := cap_append middle hr
  have all := cap_right g.afterArm (fun t ht => free t (by simp [ht])) both
  rw [← g.word] at all
  unfold CellCap at all
  by_contra! small
  have bound : g.before.length+l+0+1+r+1+g.afterArm.length+1 ≤ 9 := by omega
  apply all
  exact (TowerFull.pow_prefix_le bound).isInfix.trans ⟨_,_,(GapMid.pw_rotate V i 9).symm⟩

theorem row_count_noR {C : RankCtx α} {V L R : List α} (g : GridRow C V L R) {i l : ℕ}
    (p : Passes C (V.rotate i)) (hl : CellCap (V.rotate i) g.leftArm l) (rn : g.rightArm = []) :
    10 ≤ g.before.length + l + g.between.length + g.afterArm.length + 1 := by
  have free (t) (mem : t ∈ g.before ++ g.between ++ g.afterArm) := passing_not_in' p (g.other t mem)
  have left := cap_left g.before (fun t ht => free t (by simp [ht])) hl
  have all := cap_right (g.between ++ g.afterArm) (fun t ht => free t (by simp [ht])) left
  have w : GapMid.pw V 10 = g.before.flatten ++ g.leftArm ++ (g.between ++ g.afterArm).flatten := by
    rw [g.word, rn, List.flatten_append]; simp only [List.append_nil, List.append_assoc]
  rw [← w] at all
  unfold CellCap at all
  by_contra! small
  have bound : g.before.length+l+(g.between ++ g.afterArm).length+1 ≤ 9 := by
    rw [List.length_append]; omega
  apply all
  exact (TowerFull.pow_prefix_le bound).isInfix.trans ⟨_,_,(GapMid.pw_rotate V i 9).symm⟩

theorem row_count_noL {C : RankCtx α} {V L R : List α} (g : GridRow C V L R) {i r : ℕ}
    (p : Passes C (V.rotate i)) (hr : CellCap (V.rotate i) g.rightArm r) (ln : g.leftArm = []) :
    10 ≤ g.before.length + g.between.length + r + g.afterArm.length + 1 := by
  have free (t) (mem : t ∈ g.before ++ g.between ++ g.afterArm) := passing_not_in' p (g.other t mem)
  have left := cap_left (g.before ++ g.between) (fun t ht => free t (by simp only [List.mem_append] at ht ⊢; tauto)) hr
  have all := cap_right g.afterArm (fun t ht => free t (by simp [ht])) left
  have w : GapMid.pw V 10 = (g.before ++ g.between).flatten ++ g.rightArm ++ g.afterArm.flatten := by
    rw [g.word, ln, List.flatten_append]; simp only [List.append_nil, List.append_assoc]
  rw [← w] at all
  unfold CellCap at all
  by_contra! small
  have bound : (g.before ++ g.between).length+r+g.afterArm.length+1 ≤ 9 := by
    rw [List.length_append]; omega
  apply all
  exact (TowerFull.pow_prefix_le bound).isInfix.trans ⟨_,_,(GapMid.pw_rotate V i 9).symm⟩

end Caps

theorem cap_winv (ax : (ctxR T).Axioms) {Y W : Wd m} {c : ℕ} (h : CellCap Y W c) :
    CellCap (winv (ctxR T).inv Y) (winv (ctxR T).inv W) c := by
  intro hit
  apply h
  have := S47.winv_infix (ctxR T).inv hit
  simpa only [GapMid.pw, winv_pow, winv_winv ax.inv_inv] using this

theorem rev_prefix {inv : Fin m × Bool → Fin m × Bool} {W W' : Wd m} (suf : W <:+ W') :
    winv inv W <+: winv inv W' := by
  obtain ⟨K,rfl⟩ := suf
  rw [winv_append]
  exact List.prefix_append _ _

theorem short_excluded {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm}
    (hk : 1 ≤ k) (hn : 377 ≤ n)
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 10 pre suf)
    (anchor : Anchor11 T A' E B' X L M R)
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1)
    (prod : ProdInst T (T.dec k) A' E B') (short : Short32 (ctxR T) V)
    (pass : ∃ i, Passes (ctxR T) (V.rotate i)) : False := by
  obtain ⟨i,ps⟩ := pass
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨g,lview,rview,shape⟩ := priced_row2 T hk hn h anchor
  obtain ⟨GL,HL,GR,HR,lsplit,rsplit,lpos,rpos,both⟩ := arm_positions h anchor g
  obtain ⟨la,ra,_,_⟩ := g.placed
  obtain ⟨_,_,_,qx,_⟩ := g.stretch.1
  obtain ⟨Acan,Bcan,hA,hB,_,_,_,lA,rB⟩ := comparison_inputs T hn prod anchor
  have scan := anchor.1
  have H : (ctxR T).WordHyp 53 X :=
    GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74 ≤n;linarith) scan
  have old : X = L++M++R := anchor.2.2.1
  have vp : 0 < V.length := h.2.1.1.length_pos
  have yp : 0 < (V.rotate i).length := by rw [List.length_rotate];exact vp
  have shortIn {W : Wd m} (sub : W <:+: GapMid.pw V 10) : S47.Short (ctxR T) 32 W := short W ⟨10,sub⟩
  have leftIn : g.row.leftArm <:+: GapMid.pw V 10 := by
    rw [g.row.word]
    exact ⟨g.row.before.flatten,g.row.between.flatten++g.row.rightArm++g.row.afterArm.flatten,
      by simp only [List.append_assoc]⟩
  have rightIn : g.row.rightArm <:+: GapMid.pw V 10 := by
    rw [g.row.word]
    exact ⟨g.row.before.flatten++g.row.leftArm++g.row.between.flatten,g.row.afterArm.flatten,
      by simp only [List.append_assoc]⟩
  have nonempty {W : Wd m} (hit : V.rotate i <:+: W) : W ≠ [] := by
    intro e
    rw [e] at hit
    have := hit.length_le
    rw [List.length_nil] at this
    omega
  have lx : L <+: X := ⟨M++R,by rw [← List.append_assoc];exact old.symm⟩
  have rx : R <:+ X := ⟨L++M,old.symm⟩
  have gwL : GL ++ g.row.leftArm <+: L := ⟨HL,lsplit.symm⟩
  have gx : GL <+: X := (List.prefix_append GL g.row.leftArm).trans (gwL.trans lx)
  have fL := g.leftFlag
  have fR := g.rightFlag

  have anchL (e0 : g.eL = 0) (yl : V.rotate i <:+: g.row.leftArm) {A₂ : Wd m}
      (h2 : A₂ ∈ (rankData T (tieCR T) (T.dec k)).Can) (aw : GL ++ g.row.leftArm <+: A₂)
      (safe : GapMid.pw (V.rotate i) 2 <:+: g.row.leftArm ∨ NoEntry T A₂ GL g.row.leftArm) :
      False := by
    obtain ⟨_,p2,p3,p4⟩ := lpos (nonempty yl)
    obtain ⟨raw',rp,fr,armP,cells⟩ := lview e0
    have gl : GL.length = g.pp := p4 e0
    have fac := facing_mono T (left_facing T hn H g.leftEdit gx gl p2 p3 qx) rp.length_le
    have rz : GL ++ raw' <+: X := by
      have e1 : GL = X.take g.pp := by rw [List.prefix_iff_eq_take.mp gx,gl]
      have tt : (X.take g.qq).take g.pp = X.take g.pp := by
        simp only [List.take_take,Nat.min_eq_left p3.le,Nat.min_eq_right p3.le]
      have e2 : GL ++ seg X g.pp g.qq = X.take g.qq := by
        rw [e1,seg,← tt,List.take_append_drop]
      have s1 : GL ++ raw' <+: GL ++ seg X g.pp g.qq := (List.prefix_append_right_inj GL).mpr rp
      exact s1.trans (by rw [e2];exact List.take_prefix _ _)
    exact facing_short T spec odd hn ps scan h2 fac rz (gwL.trans lx) aw armP.length_le
      (short raw' fr) (shortIn leftIn) (cells i ps) yl safe
  have armR : g.row.rightArm ++ GR <:+ R := ⟨HR,by rw [← List.append_assoc];exact rsplit.symm⟩

  have anchR (e0 : g.eR = 0) (yr : V.rotate i <:+: g.row.rightArm) {B₂ : Wd m}
      (h2 : B₂ ∈ (rankData T (tieCR T) (T.dec k)).Can) (bw : g.row.rightArm ++ GR <:+ B₂)
      (safe : GapMid.pw (V.rotate i) 2 <:+: g.row.rightArm ∨
        NoEntry T (winv (ctxR T).inv B₂) (winv (ctxR T).inv GR) (winv (ctxR T).inv g.row.rightArm)) :
      False := by
    obtain ⟨_,q2,q3,q4⟩ := rpos (nonempty yr)
    obtain ⟨raw',rs,fr,armS,cells⟩ := rview e0
    have grx : GR <:+ X := (show GR <:+ R from ⟨HR++g.row.rightArm,rsplit.symm⟩).trans rx
    have grl : GR.length = X.length-g.qq := q4 e0
    have gdrop : GR = X.drop g.qq := by
      apply (List.suffix_of_suffix_length_le grx (List.drop_suffix _ _)
        (by rw [List.length_drop];omega)).eq_of_length
      rw [List.length_drop];omega
    have cellIn : V.rotate i <:+: seg X g.pp g.qq := by
      have y3 : V.rotate i <:+: GapMid.pw (V.rotate i) 3 :=
        ⟨[],V.rotate i++V.rotate i,by simp [GapMid.pw,List.replicate_succ,List.append_assoc]⟩
      exact y3.trans (g.rawCells i ps)
    have fac := facing_mono T (raw' := winv (ctxR T).inv raw') (right_facing T hn H g.rightEdit (rev_prefix grx)
      (by rw [winv_length];exact grl) q2 q3 ps cellIn)
      (by rw [winv_length,winv_length];exact rs.length_le)
    have rz : winv (ctxR T).inv GR ++ winv (ctxR T).inv raw' <+: winv (ctxR T).inv X := by
      have a1 : raw' ++ GR <:+ seg X g.pp g.qq ++ GR := by
        obtain ⟨K,hK⟩ := rs
        exact ⟨K,by rw [← hK,List.append_assoc]⟩
      have a2 : seg X g.pp g.qq ++ GR <:+ X := by
        have tt : (X.take g.qq).take g.pp = X.take g.pp := by
          simp only [List.take_take,Nat.min_eq_left q3.le,Nat.min_eq_right q3.le]
        rw [gdrop,seg]
        exact ⟨X.take g.pp,by rw [← tt,← List.append_assoc,List.take_append_drop,List.take_append_drop]⟩
      have := rev_prefix (inv := (ctxR T).inv) (a1.trans a2)
      rwa [winv_append] at this
    have zw := rev_prefix (inv := (ctxR T).inv) (armR.trans rx)
    have aw := rev_prefix (inv := (ctxR T).inv) bw
    rw [winv_append] at zw aw
    have three : GapMid.pw (winv (ctxR T).inv (V.rotate i)) 3 <:+: winv (ctxR T).inv raw' := by
      have rev := S47.winv_infix (ctxR T).inv (cells i ps)
      simpa only [GapMid.pw,winv_pow] using rev
    have safe' : GapMid.pw (winv (ctxR T).inv (V.rotate i)) 2 <:+: winv (ctxR T).inv g.row.rightArm ∨
        NoEntry T (winv (ctxR T).inv B₂) (winv (ctxR T).inv GR) (winv (ctxR T).inv g.row.rightArm) := by
      rcases safe with two | ne
      · left
        have rev := S47.winv_infix (ctxR T).inv two
        simpa only [GapMid.pw,winv_pow] using rev
      · exact Or.inr ne
    exact facing_short T spec odd hn (invert_pass T ax ps)
      (GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan) (can_winv T spec odd hn h2)
      fac rz zw aw (by rw [winv_length,winv_length];exact armS.length_le)
      (LayLarge.short_winv T ax (short raw' fr)) (LayLarge.short_winv T ax (shortIn rightIn))
      three (S47.winv_infix (ctxR T).inv yr) safe'

  have capL : CellCap (V.rotate i) g.row.leftArm (1+2*g.eL) := by
    by_cases yl : V.rotate i <:+: g.row.leftArm
    swap
    · exact cap_mono (cap_zero yl) (by omega)
    by_cases e0 : g.eL = 0
    · intro two
      have two2 : GapMid.pw (V.rotate i) 2 <:+: g.row.leftArm := by rw [e0] at two;exact two
      exact anchL e0 yl hA (gwL.trans lA) (Or.inl two2)
    · have e1 : g.eL = 1 := by omega
      have c3 := (raw_four_bounds T spec odd hn short ps prod anchor g.stretch g.guard).1
      rw [e1]
      rw [la]
      exact cap_sub c3 (seg_infix _ _ _)
  have capR : CellCap (V.rotate i) g.row.rightArm (1+2*g.eR) := by
    by_cases yr : V.rotate i <:+: g.row.rightArm
    swap
    · exact cap_mono (cap_zero yr) (by omega)
    by_cases e0 : g.eR = 0
    · intro two
      have two2 : GapMid.pw (V.rotate i) 2 <:+: g.row.rightArm := by rw [e0] at two;exact two
      exact anchR e0 yr hB (armR.trans rB) (Or.inl two2)
    · have e1 : g.eR = 1 := by omega
      have c3 := (raw_four_bounds T spec odd hn short ps prod anchor g.stretch g.guard).2
      rw [e1]
      rw [ra]
      exact cap_sub c3 (seg_infix _ _ _)

  have capLp (gg : g.gL = 1) (yl : V.rotate i <:+: g.row.leftArm) (rne : g.row.rightArm ≠ [])
      (cell : V.rotate i <:+: M ∨ V.rotate i <:+: g.row.rightArm) :
      CellCap (V.rotate i) g.row.leftArm (2*g.eL) := by
    obtain ⟨hl0,hr0,mid⟩ := both (nonempty yl) rne
    obtain ⟨p1,p2,p3,_⟩ := lpos (nonempty yl)
    rcases g.savings with ⟨z,_⟩ | ⟨P,w,S,a,v,Y₁,x,Q,y,d,cuts,lossL,_⟩
    · omega
    obtain ⟨D,hP,sideD⟩ := lossL (by omega)
    obtain ⟨A₁,hA₁,B₁,_,_,_,_,d'⟩ := seamInput_witnesses T hn prod d
    have midShort : S47.Short (ctxR T) 32 M :=
      shortIn ((show M <:+: g.row.leftArm ++ M ++ g.row.rightArm from List.infix_append _ _ _).trans mid)
    have lsplit' : L = GL ++ g.row.leftArm := by
      have := lsplit
      rw [hl0,List.append_nil] at this
      exact this
    have noA : NoEntry T A₁ GL g.row.leftArm := by
      intro b u lo hi oc
      exact seam_no_entry T hn d' cuts midShort hP sideD (i:=GL.length)
        (by rw [lsplit',List.drop_left];exact shortIn leftIn) lo
        (by rw [lsplit',List.length_append];omega) oc
    have aw : GL ++ g.row.leftArm <+: A₁ := by
      have : L <+: A₁ := (show L <+: P from ⟨D,hP.symm⟩).trans ((List.prefix_append P x).trans d'.left)
      rw [lsplit'] at this
      exact this
    by_cases e0 : g.eL = 0
    · exact (anchL e0 yl hA₁ aw (Or.inr noA)).elim
    have e1 : g.eL = 1 := by omega
    have eqX : X = GL ++ g.row.leftArm ++ M ++ g.row.rightArm ++ GR := by
      calc X = L ++ M ++ R := old
        _ = (GL ++ g.row.leftArm ++ HL) ++ M ++ (HR ++ g.row.rightArm ++ GR) := by
          rw [← lsplit,← rsplit]
        _ = _ := by rw [hl0,hr0];simp only [List.append_nil,List.nil_append,List.append_assoc]
    have noX : NoEntry T X GL g.row.leftArm := by
      rcases cell with hM | hR'
      · have sh : S47.Short (ctxR T) 32 (g.row.leftArm ++ [] ++ M) :=
          shortIn ((show g.row.leftArm ++ [] ++ M <:+: g.row.leftArm ++ M ++ g.row.rightArm from by
            rw [List.append_nil]; exact (List.prefix_append _ _).isInfix).trans mid)
        exact opposite_entry T (M := []) (R := M) (Z := g.row.rightArm ++ GR)
          (eqX.trans (by simp only [List.append_nil, List.append_assoc])) sh ps hM
      · exact opposite_entry T eqX (shortIn mid) ps hR'
    have three : CellCap (V.rotate i) g.row.leftArm 3 := cap_sub (raw_four_bounds T spec odd hn short ps prod anchor g.stretch g.guard).1
      (by rw [la];exact seg_infix _ _ _)
    have res := factor_bounds T (e:=1) (gain:=1) (other:=True) spec odd hn ps (shortIn leftIn) scan
      (gwL.trans lx) le_rfl le_rfl three
      (fun _ => ⟨outer_left T hn g.stretch p2 p3,p1,by omega⟩) ⟨Acan,hA,gwL.trans lA⟩
      (fun _ _ _ => ⟨noX,A₁,hA₁,aw,noA⟩)
    rw [e1]
    exact res.2 yl trivial

  have capRp (gg : g.gR = 1) (yr : V.rotate i <:+: g.row.rightArm) (lne : g.row.leftArm ≠ [])
      (cell : V.rotate i <:+: M ∨ V.rotate i <:+: g.row.leftArm) :
      CellCap (V.rotate i) g.row.rightArm (2*g.eR) := by
    obtain ⟨hl0,hr0,mid⟩ := both lne (nonempty yr)
    obtain ⟨q1,q2,q3,_⟩ := rpos (nonempty yr)
    rcases g.savings with ⟨z,_⟩ | ⟨P,w,S,a,v,Y₁,x,Q,y,d,cuts,_,lossR⟩
    · omega
    obtain ⟨D,hS,sideD⟩ := lossR (by omega)
    obtain ⟨A₁,_,B₁,hB₁,_,_,_,d'⟩ := seamInput_witnesses T hn prod d
    have midShort : S47.Short (ctxR T) 32 M :=
      shortIn ((show M <:+: g.row.leftArm ++ M ++ g.row.rightArm from List.infix_append _ _ _).trans mid)
    have rsplit' : R = g.row.rightArm ++ GR := by
      have := rsplit
      rw [hr0,List.nil_append] at this
      exact this
    have rb : R <:+ B₁ := (show R <:+ S from ⟨D,hS.symm⟩).trans ((List.suffix_append y S).trans d'.right)
    have bw : g.row.rightArm ++ GR <:+ B₁ := armR.trans rb
    have noB : NoEntry T (winv (ctxR T).inv B₁) (winv (ctxR T).inv GR)
        (winv (ctxR T).inv g.row.rightArm) := by
      intro b u lo hi oc
      simp only [winv_length] at lo hi
      exact seam_no_entry_right T hn d' cuts midShort hS sideD (i := (winv (ctxR T).inv GR).length)
        (by rw [rsplit',winv_append,List.drop_left]; exact LayLarge.short_winv T ax (shortIn rightIn))
        (by rw [winv_length]; exact lo) (by rw [rsplit',List.length_append]; omega) oc
    by_cases e0 : g.eR = 0
    · exact (anchR e0 yr hB₁ bw (Or.inr noB)).elim
    have e1 : g.eR = 1 := by omega
    have eqX : X = GL ++ g.row.leftArm ++ M ++ g.row.rightArm ++ GR := by
      calc X = L ++ M ++ R := old
        _ = (GL ++ g.row.leftArm ++ HL) ++ M ++ (HR ++ g.row.rightArm ++ GR) := by
          rw [← lsplit,← rsplit]
        _ = _ := by rw [hl0,hr0];simp only [List.append_nil,List.nil_append,List.append_assoc]
    have eqXr : winv (ctxR T).inv X = winv (ctxR T).inv GR ++ winv (ctxR T).inv g.row.rightArm ++
        winv (ctxR T).inv M ++ winv (ctxR T).inv g.row.leftArm ++ winv (ctxR T).inv GL := by
      exact (congrArg (winv (ctxR T).inv) eqX).trans (by simp only [winv_append, List.append_assoc])
    have midR : S47.Short (ctxR T) 32 (winv (ctxR T).inv g.row.rightArm ++ winv (ctxR T).inv M ++
        winv (ctxR T).inv g.row.leftArm) := by
      have := LayLarge.short_winv T ax (shortIn mid)
      simpa only [winv_append, List.append_assoc] using this
    have noX : NoEntry T (winv (ctxR T).inv X) (winv (ctxR T).inv GR) (winv (ctxR T).inv g.row.rightArm) := by
      rcases cell with hM | hL'
      · have sh : S47.Short (ctxR T) 32 (winv (ctxR T).inv g.row.rightArm ++ [] ++ winv (ctxR T).inv M) :=
          fun c hc z hz f => midR c hc z (hz.trans (by
            rw [List.append_nil]; exact (List.prefix_append _ _).isInfix)) f
        exact opposite_entry T (M := []) (R := winv (ctxR T).inv M)
          (Z := winv (ctxR T).inv g.row.leftArm ++ winv (ctxR T).inv GL)
          (eqXr.trans (by simp only [List.append_nil, List.append_assoc])) sh (invert_pass T ax ps)
          (S47.winv_infix (ctxR T).inv hM)
      · exact opposite_entry T eqXr midR (invert_pass T ax ps) (S47.winv_infix (ctxR T).inv hL')
    have three0 : CellCap (V.rotate i) g.row.rightArm 3 :=
      cap_sub (raw_four_bounds T spec odd hn short ps prod anchor g.stretch g.guard).2
        (by rw [ra];exact seg_infix _ _ _)
    have cellIn : V.rotate i <:+: seg X g.pp g.qq := by
      have y3 : V.rotate i <:+: GapMid.pw (V.rotate i) 3 :=
        ⟨[],V.rotate i++V.rotate i,by simp [GapMid.pw,List.replicate_succ,List.append_assoc]⟩
      exact y3.trans (g.rawCells i ps)
    have zw := rev_prefix (inv := (ctxR T).inv) (armR.trans rx)
    have zb := rev_prefix (inv := (ctxR T).inv) (armR.trans rB)
    have zb1 := rev_prefix (inv := (ctxR T).inv) bw
    rw [winv_append] at zw zb zb1
    have res := factor_bounds T (e:=1) (gain:=1) (other:=True) spec odd hn (invert_pass T ax ps)
      (LayLarge.short_winv T ax (shortIn rightIn))
      (GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan) zw le_rfl le_rfl
      (cap_winv T ax three0)
      (fun _ => ⟨outer_right T hn scan g.guard q2 q3 ps cellIn, by rw [winv_length]; exact q1,
        fun h => absurd h (by omega)⟩)
      ⟨winv (ctxR T).inv Bcan, can_winv T spec odd hn hB, zb⟩
      (fun _ _ _ => ⟨noX, winv (ctxR T).inv B₁, can_winv T spec odd hn hB₁, zb1, noB⟩)
    have r2 := cap_winv T ax (res.2 (S47.winv_infix (ctxR T).inv yr) trivial)
    rw [winv_winv ax.inv_inv, winv_winv ax.inv_inv] at r2
    rw [e1]
    exact r2

  have price := g.price
  have gLb := g.leftGain
  have gRb := g.rightGain
  have fLb := g.leftFlag
  have fRb := g.rightFlag
  obtain ⟨sb, sa, sm, shL, shR⟩ := shape
  unfold GridRow.boundaries at price
  by_cases yl : V.rotate i <:+: g.row.leftArm <;> by_cases yr : V.rotate i <:+: g.row.rightArm
  ·
    have hl : CellCap (V.rotate i) g.row.leftArm (1+2*g.eL-g.gL) := by
      by_cases gl1 : g.gL = 1
      · exact cap_mono (capLp gl1 yl (nonempty yr) (Or.inr yr)) (by omega)
      · exact cap_mono capL (by omega)
    have hr : CellCap (V.rotate i) g.row.rightArm (1+2*g.eR-g.gR) := by
      by_cases gr1 : g.gR = 1
      · exact cap_mono (capRp gr1 yr (nonempty yl) (Or.inr yl)) (by omega)
      · exact cap_mono capR (by omega)
    have := row_count g.row ps hl hr
    unfold GridRow.boundaries at this
    omega
  ·
    have r0 := cap_zero yr
    by_cases rn : g.row.rightArm = []
    · have := row_count_noR g.row ps capL rn
      omega
    by_cases seam : V.rotate i <:+: g.row.between.flatten
    · obtain ⟨_,_,bm,_⟩ := shL (nonempty yl) (nonempty seam)
      by_cases gl1 : g.gL = 1
      · have := row_count g.row ps (capLp gl1 yl rn (Or.inl (seam.trans bm.isInfix))) r0
        unfold GridRow.boundaries at this
        omega
      · have := row_count g.row ps capL r0
        unfold GridRow.boundaries at this
        omega
    · have := row_count_seam g.row ps capL r0 seam
      omega
  ·
    have l0 := cap_zero yl
    by_cases ln : g.row.leftArm = []
    · have := row_count_noL g.row ps capR ln
      omega
    by_cases seam : V.rotate i <:+: g.row.between.flatten
    · obtain ⟨_,_,bm,_⟩ := shR (nonempty yr) (nonempty seam)
      by_cases gr1 : g.gR = 1
      · have := row_count g.row ps l0 (capRp gr1 yr ln (Or.inl (seam.trans bm.isInfix)))
        unfold GridRow.boundaries at this
        omega
      · have := row_count g.row ps l0 capR
        unfold GridRow.boundaries at this
        omega
    · have := row_count_seam g.row ps l0 capR seam
      omega
  · have := row_count g.row ps (cap_zero yl) (cap_zero yr)
    unfold GridRow.boundaries at this
    omega

theorem passing_short_impossible {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1+1)}
    (odd : n%2=1) (floor : 377≤n) (w : WindowBranches.Window s) (cuts : ProductCuts w)
    (short : Short32 (ctxR s.val) w.V) (pass : w.passing) : False := by
  have prod := cuts.win.1.2.1
  obtain ⟨X,L,M,R,anc⟩ := product_anchor s.val s.property.1 odd floor w.pre.1 prod
  exact short_excluded s.val (by omega) floor w.pre anc s.property.1 odd prod short pass

theorem passingExcluded10 {m n : ℕ} (odd : n % 2 = 1) (floor : 377 ≤ n) :
    WindowBranches.PassingExcluded m n := by
  intro k s w cuts pass
  by_cases sh : Short32 (ctxR s.val) w.V
  · exact passing_short_impossible odd floor w cuts sh pass
  · have long : LongExcluded m n := by
      have h : LongTarget := LongPrepared.longExcluded
      unfold LongTarget at h
      exact h odd floor
    exact long k s w cuts pass sh

end BurnsideOdd.PreparedLayout
