import BurnsideOdd.Sp12YGuards

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C Sp12X

variable {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))

theorem common_prefix_four {X A V L P u S : Wd m} {i cut : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (short : Short26 (ctxR T) V) (pass : Passes (ctxR T) (V.rotate i))
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : A∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) X P u S) (lx : L <+: X) (la : L <+: A)
    (before : P.length≤cut) (bound : cut≤L.length) : CellCap (V.rotate i) (L.drop cut) 3 := by
  intro hit
  obtain ⟨p,t,eq⟩ := hit
  let Y := V.rotate i
  let G := L.take cut++p
  have l : L=G++GapMid.pw Y 4++t := by
    conv_lhs => rw [← List.take_append_drop cut L,←eq]
    simp only [G,Y,List.append_assoc]
  obtain ⟨r,ex⟩ := lx
  obtain ⟨r',ea⟩ := la
  have w (K : Wd m) : L++K=G++GapMid.pw Y 4++(t++K) := by
    conv_lhs => rw [l]
    simp only [List.append_assoc]
  apply four_cells_guard T spec odd hn short pass (ex.symm.trans (w r)) (ea.symm.trans (w r')) scan can turn
  simp only [G,List.length_append,List.length_take,Nat.min_eq_left bound]
  omega

theorem physical_left_four {A' E B' V X L M R C D F : Wd m} {i s e pp qq : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n) (short : Short26 (ctxR T) V)
    (pass : Passes (ctxR T) (V.rotate i)) (prod : ProdInst T (T.dec k) A' E B')
    (anc : Anchor12 T A' E B' X L M R) (st : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
    (live : pp < L.length) (raw : pp < qq) : CellCap (V.rotate i) (L.drop pp) 3 := by
  obtain ⟨A,_,hA,_,_,_,_,la,_⟩ := comparison_inputs T hn prod anc
  obtain ⟨P,u,S,I,tr,_,p,_⟩ := left_guard_cut T st live raw
  have lx : L <+: X := ⟨M++R,by rw [anc.2.2.1,List.append_assoc]⟩
  exact common_prefix_four T spec odd hn short pass anc.1 hA tr lx la (by omega) live.le

private theorem invert_test {Y : Wd m} (ax : (ctxR T).Axioms) (p : Passes (ctxR T) Y) :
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

theorem common_suffix_four {X B V R P u S : Wd m} {i cut : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 449≤n)
    (short : Short26 (ctxR T) V) (pass : Passes (ctxR T) (V.rotate i))
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-137))
    (can : B∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) X P u S) (rx : R <:+ X) (rb : R <:+ B)
    (afterGuard : S.length≤cut) (bound : cut≤R.length) :
    CellCap (V.rotate i) (R.take (R.length-cut)) 3 := by
  let inv := (ctxR T).inv
  let Y := V.rotate i
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have sc := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-137+88≤n;linarith) scan
  have tr : Turned T (tieCR T) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax turn.1,by rw [winv_length];exact (GapMid.turned_winv T (by decide) (by omega) H turn.1).mp turn.2⟩
  have ci : winv inv B∈(rankData T (tieCR T) (T.dec k)).Can := by
    obtain ⟨W,rfl⟩ := can
    rw [show inv=(ctxR T).inv from rfl,ctxR_winv]
    exact ⟨FreeGroup.invRev W,R557.Floor.N37.W.N37.S.Final.comp_ih7 T (T.dec k) (by decide) (by omega) odd spec W⟩
  have revShort : Short26 (ctxR T) (winv inv Y) := by
    intro W fw
    have f := fracPower_winv inv fw
    rw [winv_winv ax.inv_inv] at f
    have sh := LayLarge.short_winv T ax (short _ (GapMid.frac_rotate i f))
    rwa [winv_winv ax.inv_inv] at sh
  have revPass := invert_test T ax pass
  have rp {W : Wd m} (suf : R <:+ W) : winv inv R <+: winv inv W := by
    obtain ⟨K,rfl⟩ := suf
    rw [winv_append]
    exact List.prefix_append _ _
  have cap := common_prefix_four T (i:=0) (cut:=cut) spec odd hn revShort (by simpa only [List.rotate_zero] using revPass)
    sc ci tr (rp rx) (rp rb) (by simpa only [winv_length] using afterGuard) (by simpa only [winv_length] using bound)
  rw [List.rotate_zero] at cap
  intro hit
  have rev := S47.winv_infix inv hit
  apply cap
  rw [S71c.winv_drop]
  simpa only [GapMid.pw,winv_pow] using rev

end BurnsideOdd.Sp12Y
