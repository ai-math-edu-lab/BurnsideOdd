import BurnsideOdd.Sp12YPhase
import BurnsideOdd.Sp12YRow
import BurnsideOdd.Sp12YCap

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

def ProtectedPair (Y : Wd m) : Prop :=
  ∃ (L I R c : Wd m) (x y : Fin m × Bool),
    c∈(ctxR T).Root ∧ GapMid.pw Y 2=L++[x]++I++[y]++R ∧
    [x]++I++[y]=GapMid.pw c 12 ++ GapMid.pw c 12 ∧
    (∀ b∈(ctxR T).Root, ¬FracPower b (L++[x])) ∧
    (∀ b∈(ctxR T).Root, ¬FracPower b ([y]++R)) ∧ S47.Short (ctxR T) 63 (GapMid.pw Y 2)

private theorem block_inv (ax : (ctxR T).Axioms) {Y : Wd m} (block : ProtectedPair T Y) :
    ProtectedPair T (winv (ctxR T).inv Y) := by
  let inv := (ctxR T).inv
  obtain ⟨L,I,R,c,x,y,hc,w,p,l,r,sh⟩ := block
  have sing (t : Fin m × Bool) : winv inv [t]=[inv t] := rfl
  have rev {W : Wd m} (no : ∀ b∈(ctxR T).Root, ¬FracPower b W) :
      ∀ b∈(ctxR T).Root, ¬FracPower b (winv inv W) := by
    intro b hb f
    have back := fracPower_winv inv f
    rw [winv_winv ax.inv_inv] at back
    exact no _ (ax.root_inv _ hb) back
  refine ⟨winv inv R,winv inv I,winv inv L,winv inv c,inv y,inv x,ax.root_inv _ hc,?_,?_,?_,?_,?_⟩
  · simpa only [GapMid.pw,winv_pow,winv_append,sing,List.append_assoc] using congrArg (winv inv) w
  · simpa only [GapMid.pw,winv_pow,winv_append,sing,List.append_assoc] using congrArg (winv inv) p
  · simpa only [winv_append,sing] using rev r
  · simpa only [winv_append,sing] using rev l
  · simpa only [GapMid.pw,winv_pow] using LayLarge.short_winv T ax sh

theorem common_prefix_pair {X A Y L P u S : Wd m} {cut : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (block : ProtectedPair T Y)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-137)) (can : A∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) X P u S) (lx : L <+: X) (la : L <+: A)
    (before : P.length≤cut) (bound : cut≤L.length) : CellCap Y (L.drop cut) 1 := by
  rintro ⟨p,t,eq⟩
  obtain ⟨D,I,F,c,x,y,hc,w,pow,near,far,sh⟩ := block
  let G := L.take cut++p
  let Q := D++[x]++I++[y]++F
  change GapMid.pw Y 2=Q at w
  have l : L=G++Q++t := by
    conv_lhs => rw [← List.take_append_drop cut L,←eq,w]
    simp only [G,List.append_assoc]
  obtain ⟨r,ex⟩ := lx
  obtain ⟨r',ea⟩ := la
  have word (K : Wd m) : L++K=G++Q++(t++K) := by
    conv_lhs => rw [l]
    simp only [List.append_assoc]
  rw [←ex,word] at scan turn
  rw [←ea,word] at can
  apply long_pair_guard T spec odd hn hc pow (by change S47.Short _ 63 Q; rwa [←w]) near far scan can turn
  simp only [G,List.length_append,List.length_take,Nat.min_eq_left bound]
  omega

theorem physical_left_pair {A' E B' Y X L M R C D F : Wd m} {s e pp qq : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n) (block : ProtectedPair T Y)
    (prod : ProdInst T (T.dec k) A' E B')
    (anc : Anchor12 T A' E B' X L M R) (st : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
    (live : pp < L.length) (raw : pp < qq) : CellCap Y (L.drop pp) 1 := by
  obtain ⟨A,_,hA,_,_,_,_,la,_⟩ := comparison_inputs T hn prod anc
  obtain ⟨P,u,S,I,tr,_,p,_⟩ := left_guard_cut T st live raw
  have lx : L <+: X := ⟨M++R,by rw [anc.2.2.1,List.append_assoc]⟩
  exact common_prefix_pair T spec odd hn block anc.1 hA tr lx la (by omega) live.le

theorem common_suffix_pair {X B Y R P u S : Wd m} {cut : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (block : ProtectedPair T Y)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : B∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) X P u S) (rx : R <:+ X) (rb : R <:+ B)
    (afterGuard : S.length≤cut) (bound : cut≤R.length) :
    CellCap Y (R.take (R.length-cut)) 1 := by
  let inv := (ctxR T).inv
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have sc := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-137+88≤n;linarith) scan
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
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (block : ProtectedPair T Y) (pass : Passes (ctxR T) Y)
    (prod : ProdInst T (T.dec k) A' E B') (anc : Anchor12 T A' E B' X L M R)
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

theorem longGrid (odd : n%2=1) (hn : 449≤n) : LongGrid m n := by
  intro k s A B A' E B' V a₀ a₁ G pre suf X L M R kr mm h prod anc _ long
  obtain ⟨a,ha,⟨agree⟩⟩ := maximal_agreement s.val hn h.2.1 long
  let i := agree.r+13*a.length
  obtain ⟨pass,D,I,F,c,x,y,hc,w,p,near,far⟩ := agreement_tile hn h.2.1.1.length_pos ha agree
  have block : ProtectedPair s.val (V.rotate i) :=
    ⟨D,I,F,c,x,y,hc,w,p,near,far,stream_short s.val hn h _ (GapMid.frac_rotate i ⟨2,List.infix_refl _⟩)⟩
  obtain ⟨g⟩ := priced_row s.val (by omega) hn h anc
  have caps := raw_pair_bounds s.val s.property.1 odd hn block pass prod anc g.stretch g.guard
  obtain ⟨la,ra,_,_⟩ := g.placed
  refine ⟨i,g.row,pass,?_,?_,?_⟩
  · have := g.price
    have := g.leftGain
    have := g.rightGain
    omega
  · rw [la]
    exact fun hit => caps.1 (hit.trans (seg_infix ..))
  · rw [ra]
    exact fun hit => caps.2 (hit.trans (seg_infix ..))

end BurnsideOdd.Sp12Y
