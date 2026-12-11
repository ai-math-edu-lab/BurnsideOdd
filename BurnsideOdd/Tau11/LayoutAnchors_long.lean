import BurnsideOdd.Tau11.LayoutAnchors_block

namespace BurnsideOdd.LayoutAnchors
open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls
open AssemblyGeometry
open Sp12X (seg_concat CellCap midSlice window_eq leftWing rightWing)
open Sp12Y (arc arc_frac arc_add arc_power)
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
theorem physical_left_pair {A' E B' Y X L M R C D F : Wd m} {s e pp qq : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n) (block : Protected T Y)
    (prod : ProdInst T (T.dec k) A' E B')
    (anc : Anchor11 T A' E B' X L M R) (st : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
    (live : pp < L.length) (raw : pp < qq) : ¬Y <:+: L.drop pp := by
  obtain ⟨A,_,hA,_,_,_,_,la,_⟩ := comparison_inputs T hn prod anc
  obtain ⟨P,u,S,I,tr,_,p,_⟩ := left_guard_cut T st live raw
  have lx : L <+: X := ⟨M++R,by rw [anc.2.2.1,List.append_assoc]⟩
  exact common_prefix_pair T spec odd hn block anc.1 hA tr lx la (by omega) live.le

theorem common_suffix_pair {X B Y R P u S : Wd m} {cut : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n)
    (block : Protected T Y)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-126))
    (can : B∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) X P u S) (rx : R <:+ X) (rb : R <:+ B)
    (afterGuard : S.length≤cut) (bound : cut≤R.length) :
    ¬Y <:+: R.take (R.length-cut) := by
  let inv := (ctxR T).inv
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have sc := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-126+81≤n;linarith) scan
  have tr : Turned T (tieCR T) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax turn.1,by rw [winv_length];exact (GapMid.turned_winv T (by decide) (by omega) H turn.1).mp turn.2⟩
  have ci : winv inv B∈(rankData T (tieCR T) (T.dec k)).Can := by
    obtain ⟨W,rfl⟩ := can
    rw [show inv=(ctxR T).inv from rfl,ctxR_winv]
    exact ⟨FreeGroup.invRev W,R557.Floor.N37.W.N37.S.Final.comp_ih7 T (T.dec k) (by decide) (by omega) odd spec W⟩
  have rp {W : Wd m} (suf : R <:+ W) : winv inv R <+: winv inv W := by
    obtain ⟨K,rfl⟩ := suf
    rw [winv_append]
    exact List.prefix_append _ _
  have cap := common_prefix_pair T (cut:=cut) spec odd hn (block_inv T ax block)
    sc ci tr (rp rx) (rp rb) (by simpa only [winv_length] using afterGuard) (by simpa only [winv_length] using bound)
  intro hit
  have rev := S47.winv_infix inv hit
  apply cap
  rw [S71c.winv_drop]
  simpa only [GapMid.pw,winv_pow] using rev

theorem raw_pair_bounds {A' E B' Y X L M R C D F : Wd m} {s e pp qq : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n)
    (block : Protected T (GapMid.pw Y 2)) (pass : Passes (ctxR T) Y)
    (prod : ProdInst T (T.dec k) A' E B') (anc : Anchor11 T A' E B' X L M R)
    (st : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
    (right : CoreWide.RightS T X L M pp qq) :
    CellCap Y (seg L pp qq) 1 ∧
    CellCap Y (seg R (pp-(L.length+M.length)) (qq-(L.length+M.length))) 1 := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have yp : 0<Y.length := by
    obtain ⟨c,hc,sub⟩ := pass.1
    have p := (ax.root_primitive c hc).length_pos
    have le := sub.length_le
    rw [length_pw] at le
    omega
  have positive : 0 < (GapMid.pw Y 2).length := by rw [length_pw];omega
  have first : Y <:+: GapMid.pw Y 2 := by
    simpa [GapMid.pw,List.append_assoc] using (List.prefix_append Y Y).isInfix
  have pq := st.1.2.2.1
  have qx := st.1.2.2.2.1
  let h := L.length+M.length
  have old : X=L++M++R := anc.2.2.1
  have lenX : X.length=h+R.length := by rw [old];simp only [h,List.length_append]
  constructor
  · intro hit
    change GapMid.pw Y 2 <:+: seg L pp qq at hit
    have len := hit.length_le
    simp only [seg,List.length_drop,List.length_take] at len
    have cap := physical_left_pair T spec odd hn block prod anc st (by omega) (by omega)
    apply cap
    have sub : seg L pp qq <:+: L.drop pp := by
      unfold seg
      rw [List.drop_take]
      exact (List.take_prefix ..).isInfix
    exact hit.trans sub
  · intro hit
    change GapMid.pw Y 2 <:+: seg R (pp-h) (qq-h) at hit
    have len := hit.length_le
    simp only [seg,List.length_drop,List.length_take] at len
    have rr : h<qq := by omega
    have ps : pp<qq := by omega
    have inside : seg R (pp-h) (qq-h) <:+: seg X pp qq := by
      rw [old,seg_concat (L++M) R pq,List.length_append]
      exact List.infix_append_right
    obtain ⟨P,u,S,turn,after,_⟩ := right_guard_cut T right rr ps pass (first.trans (hit.trans inside))
    obtain ⟨_,B,_,can,_,_,_,_,rb⟩ := comparison_inputs T hn prod anc
    have rx : R <:+ X := ⟨L++M,old.symm⟩
    have lens := congrArg List.length turn.1.1
    simp only [List.length_append] at lens
    have cap := common_suffix_pair T (cut:=X.length-qq) spec odd hn block anc.1 can turn rx rb
      (by omega) (by omega)
    apply cap
    have cut : R.length-(X.length-qq)=qq-h := by omega
    rw [cut]
    exact hit.trans (List.drop_suffix ..).isInfix

private theorem suffix_housed {α : Type*} {H K D A : List α}
    (hit : H++K <:+: D++A) (no : ¬ H <:+: D) : K <:+: A := by
  obtain ⟨p,t,eq⟩ := hit
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  have l : D.length ≤ p.length+H.length := by
    by_contra! lt
    apply no
    have sub := win_sub (D++A) (i:=0) (l:=D.length) (j:=p.length) (m:=H.length)
      (by omega) (by omega) (by simp)
    have left : D++A=p++H++(K++t) := by simpa only [List.append_assoc] using eq.symm
    rw [win_of_eq left] at sub
    simpa [win] using sub
  have right : D++A=(p++H)++K++t := by simpa only [List.append_assoc] using eq.symm
  have sub := win_sub (D++A) (i:=D.length) (l:=A.length) (j:=(p++H).length)
    (m:=K.length) (by simpa using l) (by simp only [List.length_append];omega) (by simp)
  rw [win_of_eq right] at sub
  simpa [win] using sub

theorem long_fragments {V a : Wd m} (hn : 413≤n) (vp : 0<V.length)
    (ha : a∈(ctxR T).Root) (h : Agreement V a)
    (sh : ∀ W, FracPower V W → S47.Short (ctxR T) 58 W) :
    let i := h.r+12*a.length
    let Y := V.rotate i
    Passes (ctxR T) Y ∧ Protected T (GapMid.pw Y 2) ∧
      ∃ c ∈ (ctxR T).Root, ∃ K, GapMid.pw Y 2=GapMid.pw c 11++K ∧ Protected T K ∧ 0<K.length := by
  let i := h.r+12*a.length
  let b := 11*a.length
  have hi := h.length_hi
  have lo := h.length_lo
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have ap := (ax.root_primitive a ha).length_pos
  have fit : b < 2*V.length := by dsimp [b];omega
  have prot (δ : ℕ) (le : δ≤b) : Protected T (arc V vp (i+δ) (2*V.length-δ)) := by
    obtain ⟨L,I,R,c,x,y,hc,w,p,l,r⟩ := agreement_tile hn vp ha h δ le
    exact ⟨L,I,R,c,x,y,hc,w,p,l,r,sh _ (arc_frac ..)⟩
  obtain ⟨pass,pow⟩ := agreement_cell hn vp ha h
  have full := prot 0 (Nat.zero_le _)
  simp only [Nat.add_zero,Nat.sub_zero,arc_power] at full
  refine ⟨pass,full,a.rotate (h.t+12*a.length),ax.root_rotate _ ha _,_,?_,prot b le_rfl,?_⟩
  · rw [← arc_power V vp,show 2*V.length=b+(2*V.length-b) by omega,arc_add]
    rw [show arc V vp i b=GapMid.pw (a.rotate (h.t+12*a.length)) 11 from pow]
    simp [i]
  · rw [Sp12Y.arc_length];omega

private theorem sidePS11 (ax : (ctxR T).Axioms) {S : Wd m} (h : P719a.SideBitC (ctxR T) S) :
    PS (ctxR T) S := by
  right
  intro a ha
  rcases h with rfl | ⟨d,hd,sub⟩
  · exact pw_nil_free (List.ne_nil_of_length_pos (ax.root_primitive a ha).length_pos) (by decide)
  · exact side_noPow T ax hd sub ha

theorem long_excluded {A B A' E B' V a₀ a₁ G pre suf X L M R : Wd m} {kr mm}
    (hk : 1 ≤ k) (hn : 413 ≤ n)
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 11 pre suf)
    (anchor : Anchor11 T A' E B' X L M R)
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1)
    (prod : ProdInst T (T.dec k) A' E B') (long : ¬Short35 (ctxR T) V) : False := by
  classical
  let C := Cw T (T.dec k) A' E B'
  let q := q0 T (T.dec k) A' E B' pre
  let t := q+11*V.length
  obtain ⟨win,len⟩ := pre_window T h
  obtain ⟨s,e,_,_,pp,qq,D,F,_,_,_,_,_,rf,_,lf,guards,st⟩ :=
    CoreWider.cWider_stretchBounds_holds T (tieCR T) (T.dec k) (CoreBroad.altLeftSides m n 11)
      (κ := (n:ℚ)-126) (by decide) (by omega) (by norm_num)
      A B A' E B' V a₀ a₁ G kr mm 11 pre suf X L M R h.1 h.2.1 h.2.2.1 h.2.2.2.1 (by decide)
      anchor.1 anchor.2.2.1 anchor.2.2.2.1 anchor.2.2.2.2.1 anchor.2.1
      (noRemHitW_of_noLong T (tieCR T) h.2.2.2.2)
  obtain ⟨se,ec,pq,_,spell,hd,hf,_⟩ := st.1
  obtain ⟨ws,gL,gR,middle,mps,gl,gr,mp,sav⟩ := middle_price T hk hn h.1 anchor
  let f₀ := seg C (min q s) s
  let f₁ := seg C e (max t e)
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have empty : PS (ctxR T) [] := sidePS11 T ax (Or.inl rfl)
  have ps₀ : PS (ctxR T) f₀ := by
    by_cases l : q<s
    · unfold f₀; rw [min_eq_left l.le]; exact Or.inl (lf l)
    · simpa [f₀,min_eq_right (by omega : s ≤ q),seg_empty C le_rfl] using empty
  have ps₁ : PS (ctxR T) f₁ := by
    by_cases l : e≤t
    · unfold f₁; rw [max_eq_left l]; exact Or.inl (rf l)
    · simpa [f₁,max_eq_right (by omega : t ≤ e),seg_empty C le_rfl] using empty
  let ms := cutSlots ws (pp-L.length) (qq-L.length)
  have mse : midSlice L M pp qq = ms.flatten := by
    rw [midSlice,middle,cutSlots_eq ws (Nat.sub_le_sub_right pq _)]
  have w := window_eq win (by omega) len se ec pq spell anchor.2.2.1
  rw [mse] at w
  let A₀ := seg L pp qq
  let B₀ := seg R (pp-(L.length+M.length)) (qq-(L.length+M.length))
  have word : GapMid.pw V 11 = seg ([f₀,D].flatten ++ A₀ ++ ms.flatten ++ B₀ ++ [F,f₁].flatten)
      (q-min q s) (t-min q s) := by
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,leftWing,rightWing,List.append_assoc] using w

  obtain ⟨a,ha,⟨agree⟩⟩ := maximal_agreement T hn h.2.1 long
  let i := agree.r+12*a.length
  let Y := V.rotate i
  obtain ⟨pass,whole,c,hc,K,split,partialBlock,kpos⟩ :=
    long_fragments T hn h.2.1.1.length_pos ha agree (stream_short T hn h)
  have rcap : CellCap Y B₀ 1 :=
    (raw_pair_bounds T spec odd hn whole pass prod anchor st guards).2
  have lcap : CellCap Y (D++A₀) 1 := by
    intro hit
    change GapMid.pw (V.rotate i) 2 <:+: D++A₀ at hit
    rw [split] at hit
    have free : ¬ GapMid.pw c 11 <:+: D := by
      rcases hd with rfl | ⟨S,side,sub⟩
      · exact pw_nil_free (List.ne_nil_of_length_pos (ax.root_primitive c hc).length_pos) (by decide)
      · exact side_noPow T ax side sub hc
    have housed := suffix_housed hit free
    have len := housed.length_le
    simp only [A₀,seg,List.length_drop,List.length_take] at len
    have never := physical_left_pair T spec odd hn partialBlock prod anchor st (by omega) (by omega)
    apply never
    apply housed.trans
    unfold A₀ seg
    rw [List.drop_take]
    exact (List.take_prefix ..).isInfix
  have no {W : Wd m} (ok : PS (ctxR T) W) : ¬ Y <:+: W := by
    intro sub
    rcases ok with ⟨b,hb,f⟩ | clear
    · exact pass.2 b hb (S47.frac_sub f sub)
    · obtain ⟨b,hb,inside⟩ := pass.1
      exact clear b hb (inside.trans sub)
  have left := cap_left [f₀] (fun w hw => no (by simpa using (List.mem_singleton.mp hw ▸ ps₀ : PS (ctxR T) w))) lcap
  have med := cap_right ms (fun w hw => no (cutSlots_good mps _ _ w hw)) left
  have both := cap_append med rcap
  have all := cap_right [F,f₁] (fun w hw => no (by
    rcases List.mem_cons.mp hw with rfl | hw
    · exact sidePS11 T ax hf
    · rwa [List.mem_singleton.mp hw])) both
  have price : ms.length ≤ 3 := by dsimp only [ms];rw [cutSlots_len];omega
  have powIn : GapMid.pw Y 10 <:+: GapMid.pw V 11 := ⟨_,_,(GapMid.pw_rotate V i 10).symm⟩
  have inside := powIn.trans (word ▸ seg_infix ..)
  apply all
  have preMid := TowerFull.pow_prefix_le (a:=Y) (show [f₀].length+1+ms.length+1+1+[F,f₁].length+1≤10 by simp;omega)
  exact preMid.isInfix.trans (by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using inside)

theorem passing_long_impossible {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
    (odd : n%2=1) (floor : 413≤n) (w : AssemblyGeometry.Window s) (cuts : ProductCuts w)
    (long : ¬ Short35 (ctxR s.val) w.V) : False := by
  have prod := cuts.win.1.2.1
  obtain ⟨X,L,M,R,anc⟩ := product_anchor s.val s.property.1 odd floor w.pre.1 prod
  exact long_excluded s.val (by omega) floor w.pre anc s.property.1 odd prod long

end BurnsideOdd.LayoutAnchors
