import BurnsideOdd.Tau11.AssemblyGeometry

namespace BurnsideOdd.LayoutCheck
open RankR RankCtx Ind GapMid Sp12C AssemblyGeometry

theorem prefix_interface {m n : ℕ} (odd : n % 2 = 1) (floor : 413 ≤ n) :
    PrefixGeometry m n ↔ PrefixCase m n 11 := by
  constructor
  · intro geo k s A B a E b V a₀ a₁ G L R kr mm pre choice pref
    have hr := pref.1
    subst b
    let w : AssemblyGeometry.Window s := ⟨A,B,a,E,[],V,a₀,a₁,G,L,R,kr,mm,pre,choice⟩
    have scan := Sp12C.prefix_scan s.val _ (by decide) odd (by omega) (by omega) s.property.1 pre.1
    rcases geo k s w pref (fun bad => bad scan) with h | ⟨_,_,h⟩
    · exact noMarkGrid floor w h
    · exact noGrid pre.2.1.1.length_pos le_rfl h
  · intro exc k s w pref _
    exact (exc k s _ _ _ _ _ _ _ _ _ _ _ _ _ w.pre w.choice pref).elim

theorem rank_two_seam {m n : ℕ} (odd : n % 2 = 1) (floor : 413 ≤ n)
    {s : Final5.Stage3 m n 11 1} (w : AssemblyGeometry.Window s) (g : ProductCuts w) :
    ∃ l d f e r, g.X = l ++ d ++ f ++ e ++ r ∧ l <+: w.left ∧ r <:+ w.right ∧
      P719a.Lr d ∧ GapMid2.Poor s.val f ∧ P719a.Lr e := by
  by_cases bad : w.prepared
  · obtain ⟨_,_,P,x,t,u,S,y,z,b,v,Y,Q,_,_,_,_,_,_,_,_,turn,leftEq,rightEq,_⟩ :=
      g.win.2.2.2 bad
    obtain ⟨l,d,f,e,r,eq,lp,rs,lr,poor,rr⟩ := Letter6.turn_poor' s.val
      s.property.1 (s.property.2.2 rfl) odd (by decide) (by omega) turn
    refine ⟨l,d,f,e,r,eq,?_,?_,lr,poor,rr⟩
    · rw [leftEq]
      exact lp.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))
    · rw [rightEq]
      exact rs.trans (List.suffix_append _ _)
  · obtain ⟨A,B,ha,hb,_,sel,_⟩ := g.win.1.2.1
    have i2 := Final.comp_ih2 s.val (s.val.dec 1) (by decide) (by omega)
    have thin := s.property.2.1.2 rfl A B (i2 ha) (i2 hb)
    rw [sel] at thin
    obtain ⟨fw,_⟩ := g.win.1.2.2.2.1
    obtain ⟨eq,_,_,anc⟩ := fw.2.2.2.2.2.1
    rcases anc with ⟨_,l,m,r⟩ | ⟨impossible,_⟩
    · exact ⟨w.left,w.side,[],[],w.right,by simpa [l,m,r] using eq,
        List.prefix_refl _,List.suffix_refl _,thin.2.2,Or.inl P719a.lr_nil,P719a.lr_nil⟩
    · exact (bad impossible).elim

open L510 S71 S71b S71c S71d RunCls Loc4 Sp12X

private theorem prefix_guard {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 11)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (scan : X++R ∈ S47.SCan (ctxR T) ((n:ℚ)-126))
    (can : X++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (X++R) P u S) (before : P.length < X.length)
    (clear₁ : ∀ i v, OccAt (ctxR T) 58 (X++R) i v → i<X.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR T) 58 (X++R') i v → i<X.length → i+v.length ≤ U.length) : False := by
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-126+81 ≤ n; linarith) scan
  obtain ⟨H',fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  have decision := SelectedNs.two_separator_decision11 T hn eq sep hd H H' turn.1 before clear₁ clear₂
  have win := decision.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

private theorem prefix_pair_hit {Y w G a H Z A P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    (D : PatD (ctxR T) Y w G a) {K j : ℕ} (hj : j+1 ≤ K)
    (prefixZ : H ++ Pat Y w K <+: Z) (prefixA : H ++ Pat Y w K <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-126)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ H.length+j*Y.length) :
    ∃ W ∈ [Z,A], ∃ b v, OccAt (ctxR T) 58 W b v ∧
      b < H.length+(j+1)*Y.length+w.length ∧ H.length+j*Y.length < b+v.length := by
  classical
  by_contra! no
  obtain ⟨r,e⟩ := prefixZ
  obtain ⟨r',e'⟩ := prefixA
  obtain ⟨t,split⟩ := Inert.pat_window (Pre:=H) (R:=([] : Wd m)) D.eq hj
    (show H ++ Pat Y w K = H ++ Pat Y w K ++ [] by simp)
  obtain ⟨l,s,hpow⟩ := D.pow
  let U := H ++ GapMid.pw Y j
  let F := Y ++ l
  let B := U ++ F ++ GapMid.pw a 11
  have fac : H ++ Pat Y w K = B ++ (s++t) := by
    rw [split, show Pat Y w 1=Y++w by simp [Pat,GapMid.pw], ← hpow]
    simp only [B,F,U,List.append_assoc]; rfl
  have se : (ctxR T).Sep F := by
    apply sep_mono (Blk.sep_of_pow (C:=ctxR T) (show (ctxR T).S ≤ (ctxR T).τ from le_rfl) D.root (G₀:=l) (G₁:=s))
    change l ++ _ ++ s <:+: Y ++ l
    rw [hpow, D.eq]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
  have z : Z=B++((s++t)++r) := by rw [← e,fac,List.append_assoc]
  have a' : A=B++((s++t)++r') := by rw [← e',fac,List.append_assoc]
  have ul : U.length=H.length+j*Y.length := by simp [U]
  have wl := congrArg List.length hpow
  simp only [List.length_append,length_flatten_replicate,ctxR_τ] at wl
  have bl : B.length = U.length+Y.length+l.length+11*a.length := by
    simp only [B,F,List.length_append,length_pw]; omega
  have ap := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive a D.root).length_pos
  rw [z] at scan turn
  rw [a'] at can
  apply prefix_guard T spec odd hn (X:=B) rfl se D.root scan can turn (by omega)
  · intro i v o hi
    have h := no Z (by simp) i v (z ▸ o) (by rw [Nat.succ_mul];omega)
    omega
  · intro i v o hi
    have h := no A (by simp) i v (a' ▸ o) (by rw [Nat.succ_mul];omega)
    omega

theorem six_marks11 {Y w G a H Z A P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    (D : PatD (ctxR T) Y w G a) (short : S47.Short (ctxR T) 58 (Pat Y w 5))
    (prefixZ : H ++ Pat Y w 5 <+: Z) (prefixA : H ++ Pat Y w 5 <+: A)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-126)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ H.length) : False := by
  obtain ⟨W,hW,b,v,occ,lo,hi⟩ := prefix_pair_hit T spec odd hn D (j:=2) (by decide)
    prefixZ prefixA scan can turn (by omega)
  have pre : H ++ Pat Y w 5 <+: W := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl|rfl <;> assumption
  obtain ⟨r,eq⟩ := pre
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have wt := D.t_le
  have wy := D.w_le
  by_cases early : b ≤ H.length
  · have := Loc4.occ_leftK ax D (by decide : 1≤5) eq.symm occ early
    omega
  by_cases late : H.length+(5*Y.length+w.length) ≤ b+v.length
  · have := Inert.occ_rightK ax D eq.symm occ (by omega) late
    omega
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have hit := win_sub W (i:=H.length) (l:=(Pat Y w 5).length) (j:=b) (m:=v.length)
    (by omega) (by rw [length_pat];omega) (by rw [← eq];simp)
  rw [occ.win, win_of_eq eq.symm] at hit
  exact (Nat.not_lt_of_le big) (short c hc v hit fc)

private theorem prefix_passing_pair {Z A G Y R R' P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    (z : Z=G++Y++Y++R) (a : A=G++Y++Y++R') (pass : AssemblyGeometry.Passes (ctxR T) Y)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-126))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ G.length)
    (clear : ∀ W ∈ [Z,A], ∀ i v, OccAt (ctxR T) 58 W i v → i < G.length+2*Y.length →
      i+v.length ≤ G.length) : False := by
  obtain ⟨d,hd,pre,suf,e⟩ := pass.1
  let X := G++(Y++pre)++GapMid.pw d 11
  have py : 0 < Y.length := by
    have pos := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive d hd).length_pos
    rw [← e];simp only [List.length_append,length_pw];omega
  have sx : (ctxR T).Sep (Y++pre) := by
    have hit : GapMid.pw d 11 <:+: Y := ⟨pre,suf,e⟩
    exact ⟨_,d,hd,⟨11,List.infix_refl _⟩,hit.trans (List.prefix_append _ _).isInfix,
      by rw [length_pw];exact le_rfl⟩
  have pref (J : Wd m) : G++Y++Y++J=X++(suf++J) := by
    conv_lhs => enter [1,2];rw [← e]
    simp only [X,List.append_assoc]
  have zz := z.trans (pref R)
  have aa := a.trans (pref R')
  have xlo : G.length < X.length := by simp only [X,List.length_append];omega
  have xhi : X.length ≤ G.length+2*Y.length := by
    have eq := congrArg List.length e
    simp only [X,List.length_append] at eq ⊢
    omega
  rw [zz] at scan turn
  rw [aa] at can
  exact prefix_guard T spec odd hn rfl sx hd scan can turn (lt_of_le_of_lt before xlo)
    (fun i v ov lt => clear Z (by simp) i v (zz ▸ ov) (lt_of_lt_of_le lt xhi))
    (fun i v ov lt => clear A (by simp) i v (aa ▸ ov) (lt_of_lt_of_le lt xhi))

theorem four_cells11 {Z A G V R R' P u S : Wd m} {i : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    (short : ∀ W, FracPower V W → S47.Short (ctxR T) 58 W) (pass : AssemblyGeometry.Passes (ctxR T) (V.rotate i))
    (z : Z=G++GapMid.pw (V.rotate i) 4++R) (a : A=G++GapMid.pw (V.rotate i) 4++R')
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-126))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ G.length+(V.rotate i).length) : False := by
  let Y := V.rotate i
  have word : GapMid.pw Y 4=Y++Y++Y++Y := by simp [GapMid.pw,List.append_assoc]
  have spelled (J : Wd m) : G++GapMid.pw Y 4++J=(G++Y)++Y++Y++(Y++J) := by
    simp only [word,List.append_assoc]
  apply prefix_passing_pair T spec odd hn (z.trans (spelled R)) (a.trans (spelled R')) pass scan can turn
    (by rwa [List.length_append])
  intro W hW b v hv blt
  obtain ⟨J,eq⟩ : ∃ J, W=G++GapMid.pw Y 4++J := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl
    · exact ⟨_,z⟩
    · exact ⟨_,a⟩
  rw [List.length_append] at blt ⊢
  by_contra! reach
  have len := hv.end_le
  obtain ⟨c,hc,fc,big⟩ := hv.root
  have fourLen : (GapMid.pw Y 4).length=4*Y.length := length_pw ..
  have long (o : ℕ) (pos : b ≤ o) (endp : o+Y.length ≤ b+v.length) (Yeq : win W o Y.length=Y) : False := by
    have hit := win_sub W pos endp len
    rw [Yeq,hv.win] at hit
    exact pass.2 _ hc (S47.frac_sub fc hit)
  by_cases early : b≤G.length
  · exact long G.length early (by omega) (win_of_eq (S:=Y++Y++Y++J) (by simp only [eq,word,List.append_assoc]))
  by_cases late : G.length+4*Y.length ≤ b+v.length
  · have l : (G++Y++Y++Y).length=G.length+3*Y.length := by simp only [List.length_append];omega
    exact long _ (by rw [l];omega) (by rw [l];omega) (win_of_eq (P:=G++Y++Y++Y) (S:=J)
      (by simp only [eq,word,List.append_assoc]))
  have WL : G.length+4*Y.length ≤ W.length := by rw [eq];simp only [List.length_append,fourLen];omega
  have sub := win_sub W (i:=G.length) (l:=(GapMid.pw Y 4).length) (j:=b) (m:=v.length)
    (by omega) (by omega) (by omega)
  rw [hv.win,win_of_eq eq] at sub
  have small := short _ (show FracPower V (GapMid.pw Y 4) from ⟨5,_,_,(GapMid.pw_rotate V i 4).symm⟩)
    _ hc _ sub fc
  omega

private theorem checked_window {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    {A B A' E B' V a₀ a₁ G L R : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 11 L R) :
    let C := Cw T (T.dec k) A' E B'
    let q := q0 T (T.dec k) A' E B' L
    seg C q (q+11*V.length)=GapMid.pw V 11 ∧ q+11*V.length ≤ C.length := by
  let C := Cw T (T.dec k) A' E B'
  have eq := P719.decomp C A' B'
  have mid : P719.dM C A' B' = L ++ GapMid.pw V 11 ++ R := h.2.2.2.1
  rw [mid] at eq
  have word : C = (P719.lcp C A' ++ L) ++ GapMid.pw V 11 ++ (R ++ P719.dQ C A' B') := by
    conv_lhs => rw [eq]
    simp only [List.append_assoc]
  have segw := GapMid.seg_eq word
  have size := congrArg List.length word
  change seg C ((P719.lcp C A').length+L.length) _ = _ ∧ _ ≤ C.length
  simp only [List.length_append,length_pw] at segw size
  exact ⟨segw, by change (P719.lcp C A').length+L.length+11*V.length ≤ C.length; omega⟩

private theorem window_short {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {A B A' E B' V a₀ a₁ G pre suf : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 11 pre suf) :
    ∀ W, FracPower V W → S47.Short (ctxR T) 58 W := by
  let C := Cw T (T.dec k) A' E B'
  let q := q0 T (T.dec k) A' E B' pre
  let a := a₀++a₁
  have nr := h.2.1
  have mark := h.2.2.1
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have vr : V ∉ (ctxR T).Root := fun r => nr.2.2.2 ((mem_root T).1 r)
  have vp := nr.1.length_pos
  have pref : GapMid.pw a 11 <:+: V.rotate kr := by
    rw [mark.2.2.2.1]
    exact (GapMid.pw_infix_of_le a mark.2.2.1 a₀).trans (List.prefix_append _ _).isInfix
  have size := pref.length_le
  rw [length_pw,List.length_rotate] at size
  obtain ⟨word,len⟩ := checked_window T h
  change seg C q (q+11*V.length)=GapMid.pw V 11 at word
  change q+11*V.length ≤ C.length at len
  intro W f c hc z sub fc
  have fz := S47.frac_sub f sub
  have small := frac_window_lt_two ax nr.1 vr mark.1 pref hc fz fc
  obtain ⟨r,letters⟩ := fz.letters
  have pos := Nat.mod_lt r vp
  have middle : z <:+: GapMid.pw V 3 := by
    apply infix_of_getElem (o:=r%V.length) (by rw [length_pw];omega)
    intro j hj
    rw [letters j hj,S71.getElem?_pow (by omega : r%V.length+j < 3*V.length)]
    apply pw_congr
    simp [Nat.add_mod]
  obtain ⟨L,R,eq⟩ := middle
  have full := GapMid.split3 C (i:=q) (j:=q+11*V.length) (by omega) len
  rw [word] at full
  let U := C.take q ++ GapMid.pw V 4 ++ L
  let F := R ++ GapMid.pw V 4 ++ C.drop (q+11*V.length)
  have cz : C=U++z++F := by
    conv_lhs => rw [full]
    rw [show GapMid.pw V 11=GapMid.pw V 4 ++ GapMid.pw V 3 ++ GapMid.pw V 4 by
      rw [← GapMid.pw_add,← GapMid.pw_add]]
    rw [← eq]
    simp only [U,F,List.append_assoc]
  have left : U.length=q+4*V.length+L.length := by
    simp only [U,List.length_append,length_pw,List.length_take,Nat.min_eq_left (by omega : q≤C.length)]
  have lr := congrArg List.length eq
  simp only [List.length_append,length_pw] at lr
  have ee : U.length+z.length ≤ C.length := by rw [cz];simp
  by_contra! big
  have hit := GapMid.flank T ax nr.1 vr mark.1 pref (N:=11) (by decide) size word len h.2.2.2.2
    hc (s:=U.length) (e:=U.length+z.length) (by omega) ee
    (by rwa [GapMid.seg_eq cz]) (by omega) (by omega) (by omega)
  dsimp only [a] at size
  rcases hit with ⟨lt,_⟩ | ⟨lt,_⟩ <;> omega

set_option maxHeartbeats 1600000 in
private theorem prefix_excluded11 (hodd : n%2=1) (hn : 413≤n) (hk : 1≤k)
    (hT : T.toTower.RelSpecUpTo k) {A B A'' E V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) (T.dec k) A B A'' E [] V a₀ a₁ G kr mm 11 L R)
    (choice : 12 ≤ mm ∨ Tight T V) : False := by
  let dec := T.dec k
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have scan := prefix_scan T dec (by omega) hodd hn hk hT pre.1
  obtain ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,win,-⟩ := win_data T dec (by omega) hodd hn hT pre
  obtain ⟨fw,stE,-,leftFl,rightBound,rightFrac,leftFrac,-⟩ := win
  obtain ⟨eX, -, -, anc'⟩ := fw.2.2.2.2.2.1
  have hLMR : L₀ = A'' ∧ M = E ∧ R₀ = [] := by
    rcases anc' with ⟨-,h1,h2,h3⟩ | ⟨bad,-⟩
    · exact ⟨h1,h2,h3⟩
    · exact absurd scan bad
  obtain ⟨h1,h2,h3⟩ := hLMR
  subst L₀
  subst M
  subst R₀
  subst X
  obtain ⟨inst,nr,data,word,-,-,can,noLong⟩ := id fw
  have hVl : 0 < V.length := nr.1.length_pos
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have hap : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ data.1).length_pos
  have wlen : (w0 a₀ a₁ mm).length = mm * (a₀ ++ a₁).length + a₀.length := by
    simp only [w0, List.length_append, GapMid.length_pw]
  have wle : (w0 a₀ a₁ mm).length ≤ V.length := by
    have h : (V.rotate kr).length = (w0 a₀ a₁ mm).length + G.length := by
      rw [eqY]; exact List.length_append
    omega
  have h11mm : 11 * (a₀ ++ a₁).length ≤ mm * (a₀ ++ a₁).length :=
    Nat.mul_le_mul_right _ data.2.2.1
  have wpos : 0 < (w0 a₀ a₁ mm).length := by
    have := Nat.mul_le_mul_right (a₀ ++ a₁).length (show 1 ≤ 11 by omega); omega
  have pin : GapMid.pw (a₀ ++ a₁) 11 <:+: w0 a₀ a₁ mm := pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀
  have Zlen : (A'' ++ E ++ []).length = A''.length + E.length := by simp
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,-,-⟩ := stE.1
  have parts : S71d.seg (Cw T dec A'' E []) s₀ s₃ =
      S₀ ++ (S71d.seg (A'' ++ E ++ []) pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split _ S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg (A'' ++ E ++ []) hpq hqZ
  have stretchLen := GapMid.length_seg _ hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  obtain ⟨c, hc⟩ : ∃ c, c = s₀ + S₀.length := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c + (qq - pp) := ⟨_, rfl⟩
  rw [← hc] at first rest
  have cs : c ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split _ (S71d.seg (A'' ++ E ++ []) pp qq) S₁ cs hs3C rest
  rw [oldLen, ← hb] at old last
  have bC : b ≤ (Cw T dec A'' E []).length := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b - c) = qq := by omega
  have align : ∀ i l, c ≤ i → i + l ≤ b →
      S71d.seg (Cw T dec A'' E []) i (i + l) =
        S71d.seg (A'' ++ E ++ []) (pp + (i - c)) (pp + (i - c) + l) := fun i l lo hi =>
    L718.seg_aligned bC cb (by rw [eqEnd]; exact hqZ) (by rw [eqEnd]; exact old) lo hi
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀ + (S₀.length + (WinLow.cut1 A'' pp qq - pp)) := ⟨_, rfl⟩
  have hcut : WinLow.cut1 A'' pp qq = max pp (min A''.length qq) := rfl
  have s1b : c ≤ s₁ ∧ s₁ ≤ b := by rw [hcut] at cut₁; omega
  obtain ⟨winSpell,hCq⟩ := checked_window T pre
  change S71d.seg (Cw T dec A'' E []) (q0 T dec A'' E [] L)
    (q0 T dec A'' E [] L + 11*V.length) = GapMid.pw V 11 at winSpell
  change q0 T dec A'' E [] L + 11*V.length ≤ (Cw T dec A'' E []).length at hCq
  have word' : P719.mid (rankData T (tieCR T) dec) A'' E [] = L ++ GapMid.pw V (11-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := CoreWide.block_of_midWide T dec kr hVl word'
  have op : U.length = q0 T dec A'' E [] L + kr % V.length := offset
  have rm := Nat.mod_lt kr hVl
  have spellAt : ∀ j K, j + K + 1 ≤ 11 - 1 →
      S71d.seg (Cw T dec A'' E []) (U.length + j * V.length)
        (U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length) =
          Pat (V.rotate kr) (w0 a₀ a₁ mm) K := by
    intro j K h
    obtain ⟨S, hS, hl⟩ := CoreWide.core_word frame eqY h
    have e := GapMid.seg_eq hS
    rwa [hl, yl] at e
  have wAt : ∀ j, j + 1 ≤ 11 - 1 →
      S71d.seg (Cw T dec A'' E []) (U.length + j * V.length)
        (U.length + j * V.length + (w0 a₀ a₁ mm).length) = w0 a₀ a₁ mm := by
    intro j h
    have e := spellAt j 0 (by omega)
    rwa [GapMid.pat_zero] at e
  have lenPat : ∀ K, (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length =
      K * V.length + (w0 a₀ a₁ mm).length := fun K => by rw [length_pat, yl]
  have zz : ∀ i j, (i + j) * V.length = i * V.length + j * V.length := fun i j => Nat.add_mul i j _
  have noW : ∀ S' : Wd m, SideBit T S' → ¬ w0 a₀ a₁ mm <:+: S' := by
    intro S' hS' hsub
    rcases hS' with rfl | ⟨D', hD', hSD⟩
    · have := hsub.length_le; simp only [List.length_nil] at this; omega
    · exact side_noPow T hC hD' hSD data.1 (pin.trans hsub)
  have nS0 : ∀ j, j ≤ 11 - 2 → s₀ ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ c → False := by
    intro j hj h1 h2
    apply noW S₀ side0
    rw [← wAt j (by omega), ← first]
    exact S71d.seg_sub _ h1 h2
  have nS1 : ∀ j, j ≤ 11 - 2 → b ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ s₃ → False := by
    intro j hj h1 h2
    apply noW S₁ side1
    rw [← wAt j (by omega), ← last]
    exact S71d.seg_sub _ h1 h2
  have hE_seg : S71d.seg (A'' ++ E ++ []) A''.length (A''.length + E.length) = E :=
    GapMid.seg_eq rfl
  have nE : ∀ j, j ≤ 11 - 2 → s₁ ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ b → False := by
    intro j hj h1 h2
    have al := align (U.length + j * V.length) (w0 a₀ a₁ mm).length (by omega) h2
    rw [wAt j (by omega)] at al
    have sub : S71d.seg (A'' ++ E ++ []) (pp + (U.length + j * V.length - c))
        (pp + (U.length + j * V.length - c) + (w0 a₀ a₁ mm).length) <:+: E := by
      have h := S71d.seg_sub (A'' ++ E ++ []) (i := A''.length) (j := A''.length + E.length)
        (i' := pp + (U.length + j * V.length - c))
        (j' := pp + (U.length + j * V.length - c) + (w0 a₀ a₁ mm).length)
        (by rw [hcut] at cut₁; omega) (by omega)
      rwa [hE_seg] at h
    have hw' : w0 a₀ a₁ mm <:+: E := by rw [al]; exact sub
    exact E_noPow T hk (by omega) hC inst.1.2.2.2.2.1 data.1 (pin.trans hw')
  have fshort : ∀ t t', q0 T dec A'' E [] L ≤ t → t ≤ t' →
      t' ≤ q0 T dec A'' E [] L + 11 * V.length →
      (∃ b' ∈ (ctxR T).Root, FracPower b' (S71d.seg (Cw T dec A'' E []) t t')) →
      t' - t < V.length + 11 * (a₀ ++ a₁).length := fun t t' h1 h2 h3 hf =>
    frac_short T hC nr data winSpell h1 h2 h3 hCq hf
  have fL : q0 T dec A'' E [] L < s₀ → ∀ i, i + 1 ≤ 11 - 2 →
      q0 T dec A'' E [] L ≤ U.length + i * V.length →
      U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤ s₀ → False := by
    intro late i hi h1 h2
    obtain ⟨b', hb', hf⟩ := leftFrac late
    have e1 := zz i 1
    have h := fshort (U.length + i * V.length) (U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      h1 (by omega) (by omega)
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have fR : s₃ < q0 T dec A'' E [] L + 11 * V.length → ∀ i, i + 1 ≤ 11 - 2 →
      s₃ ≤ U.length + i * V.length →
      U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤ q0 T dec A'' E [] L + 11 * V.length →
      False := by
    intro inside i hi h1 h2
    obtain ⟨b', hb', hf⟩ := rightFrac inside.le
    have e1 := zz i 1
    have h := fshort (U.length + i * V.length) (U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      (by omega) (by omega) h2
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have hz : ∀ j, (fun j => U.length + j * V.length) (j+1) =
      (fun j => U.length + j * V.length) j + V.length := fun j => by
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hend : (fun j => U.length + j * V.length) (11 - 2) + (w0 a₀ a₁ mm).length ≤
      q0 T dec A'' E [] L + 11 * V.length := by
    simp only; omega
  obtain ⟨j₁, hj₁c, hj₁3, hj₁clip, _, hj₁bad⟩ :=
    count_left (z := fun j => U.length + j * V.length) (q := q0 T dec A'' E [] L) (N := 11 - 2)
      hz wle (by simp only [Nat.zero_mul, Nat.add_zero]; omega) (by omega) nS0 fL
  have right : ∀ i, i ≤ 11 - 2 → s₁ < U.length + i * V.length + (w0 a₀ a₁ mm).length →
      11 - 2 < i + 4 ∧ (q0 T dec A'' E [] L + 11 * V.length ≤ s₃ → 11 - 2 < i + 2) ∧
        (i + 3 = 11 - 2 → s₃ < q0 T dec A'' E [] L + 11 * V.length ∧
          s₃ ≤ U.length + (11 - 2) * V.length) := fun i hi hs =>
    count_right (z := fun j => U.length + j * V.length) hz wle hend nE nS1 fR hi hs
  have guard : c < s₁ → ∃ P u S, Turned T (tieCR T) (A'' ++ E ++ []) P u S ∧
      P.length + u.length ≤ pp := by
    intro h
    have ppL : pp < A''.length := by rw [hcut] at cut₁; omega
    have ppq : pp < qq := by rw [hcut] at cut₁; omega
    obtain ⟨P,u,S,E₂,tr,-,sideWord⟩ := stE.2 ppL ppq
    have su := congrArg List.length tr.1.1
    rw [sideWord] at su
    simp only [List.length_append, List.length_drop, List.length_nil] at su
    exact ⟨P,u,S,tr,by omega⟩
  have toZ : ∀ j l, 0 < l → c ≤ j → j + l ≤ s₁ →
      S71d.seg (Cw T dec A'' E []) j (j + l) =
        S71d.seg (A'' ++ E ++ []) (pp + (j - c)) (pp + (j - c) + l) ∧
      pp + (j - c) + l ≤ A''.length := by
    intro j l hl h1 h2
    refine ⟨align j l h1 (by omega), ?_⟩
    rw [hcut] at cut₁; omega

  let Z := A'' ++ E ++ []
  have landed {j : ℕ} {K : Wd m} (hp : 0<K.length) (lo : c≤j) (hi : j+K.length≤s₁)
      (spell : S71d.seg (Cw T dec A'' E []) j (j+K.length)=K) :
      ∃ (D P u S : Wd m), D++K <+: Z ∧ D++K <+: A ∧
        Turned T (tieCR T) Z P u S ∧ P.length ≤ D.length := by
    obtain ⟨aligned,land⟩ := toZ j K.length hp lo hi
    let x := pp+(j-c)
    have fits : x+K.length ≤ Z.length := by dsimp [Z,x]; omega
    have read : Z = Z.take x ++ K ++ Z.drop (x+K.length) :=
      L718.eq_of_seg (aligned.symm.trans spell) fits
    have pz : Z.take x ++ K <+: Z := ⟨_,read.symm⟩
    have plen : (Z.take x).length=x := by rw [List.length_take];omega
    have pa : Z.take x ++ K <+: A'' := List.prefix_of_prefix_length_le pz
      (show A'' <+: Z from (List.prefix_append _ _).trans (List.prefix_append _ _)) (by
        rw [List.length_append,plen]; exact land)
    obtain ⟨P,u,S,tr,before⟩ := guard (by omega)
    exact ⟨_,P,u,S,pz,pa.trans inst.1.2.2.1,tr,by rw [plen];dsimp [x];omega⟩
  have short := window_short T hn pre
  rcases choice with thick | tight
  · obtain ⟨i,pass⟩ := AssemblyGeometry.thick_passing T hn (V:=V) (a₀:=a₀) (a₁:=a₁) (G:=G)
      (kr:=kr) (mm:=mm) nr data thick
    let Y := V.rotate i
    let v := V.length
    let q := q0 T dec A'' E [] L
    let C := Cw T dec A'' E []
    have ylen : Y.length=v := List.length_rotate ..
    obtain ⟨U',W',frame',off'⟩ := CoreWide.block_of_midWide T dec i hVl (N:=10) word'
    let z := fun j : ℕ => U'.length+j*v
    have start : q≤z 0 := by
      change U'.length = q + i%v at off'
      simp [z,off']
    have stop : z 10≤q+11*v := by
      change U'.length = q + i%v at off'
      have offlt : i%v<v := Nat.mod_lt i hVl
      dsimp only [z]
      omega
    have next (j : ℕ) : z j+Y.length=z (j+1) := by
      simp [z, ylen, Nat.add_mul, Nat.add_assoc]
    have lap (j N : ℕ) (room : j+N≤10) :
        S71d.seg C (z j) (z j+(GapMid.pw Y N).length)=GapMid.pw Y N := by
      have h : 10=j+N+(10-(j+N)) := by omega
      have eq := frame'
      rw [h,GapMid.pw_add,GapMid.pw_add] at eq
      have eq' : C=(U'++GapMid.pw Y j)++GapMid.pw Y N++
          (GapMid.pw Y (10-(j+N))++(V.drop (i%v)++W')) := by
        simpa only [C,Y,v,List.append_assoc] using eq
      have located := GapMid.seg_eq eq'
      simpa only [z,List.length_append,length_pw,ylen] using located
    have cell (j : ℕ) (room : j<10) : S71d.seg C (z j) (z (j+1))=Y := by
      have := lap j 1 (by omega)
      simpa only [GapMid.pw, List.replicate_one, List.flatten_cons,
        List.flatten_nil, List.append_nil, next] using this
    have blocks {W : Wd m} (side : SideBit T W) (embed : Y <:+: W) : False := by
      obtain ⟨a,ha,hit⟩ := pass.1
      rcases side with rfl | ⟨D,hD,hW⟩
      · have := embed.length_le; simp only [List.length_nil,ylen] at this; dsimp [v] at this;omega
      · exact side_noPow T hC hD hW ha (hit.trans embed)
    have mono {j l : ℕ} (h : j≤l) : z j≤z l :=
      Nat.add_le_add_left (Nat.mul_le_mul_right v h) _
    have z1 : s₀≤z 1 := by
      by_contra! back
      obtain ⟨d,hd,frac⟩ := leftFrac ((start.trans (mono (by decide : 0≤1))).trans_lt back)
      apply pass.2 d hd
      change FracPower d Y
      rw [← cell 0 (by decide)]
      exact S47.frac_sub frac (S71d.seg_sub C start back.le)
    have z2 : c≤z 2 := by
      by_contra! back
      apply blocks side0
      rw [← cell 1 (by decide),← first]
      exact S71d.seg_sub C z1 back.le
    have zBase : z 9≤s₃ := by
      by_contra! back
      obtain ⟨d,hd,frac⟩ := rightFrac (back.le.trans ((mono (by decide : 9≤10)).trans stop))
      apply pass.2 d hd
      change FracPower d Y
      rw [← cell 9 (by decide)]
      exact S47.frac_sub frac (S71d.seg_sub C back.le stop)
    have z8 : z 8≤b := by
      by_contra! back
      apply blocks side1
      rw [← cell 8 (by decide),← last]
      exact S71d.seg_sub C back.le zBase
    have z7 : z 7≤s₁ := by
      by_contra! back
      have zlen : z 7+Y.length=z 8 := next 7
      have eq := align (z 7) Y.length (by omega) (by omega)
      have sp := cell 7 (by decide)
      rw [← zlen] at sp
      have sub := S71d.seg_sub (A'' ++ E ++ []) (i:=A''.length) (j:=A''.length+E.length)
        (i':=pp+(z 7-c)) (j':=pp+(z 7-c)+Y.length) (by rw [hcut] at cut₁; omega) (by omega)
      rw [hE_seg,← eq,sp] at sub
      obtain ⟨d,hd,hit⟩ := pass.1
      exact E_noPow T hk (by omega) hC inst.1.2.2.2.2.1 hd (hit.trans sub)
    have within : z 2+(GapMid.pw Y 4).length≤s₁ := by
      have l := z7
      simp only [z,length_pw,ylen] at l ⊢
      omega
    obtain ⟨D,P,u,S,pz,pa,tr,before⟩ := landed (K:=GapMid.pw Y 4)
      (by rw [length_pw,ylen];dsimp [v];omega) z2 within (lap 2 4 (by decide))
    exact four_cells11 T hT hodd hn short pass pz.choose_spec.symm pa.choose_spec.symm
      scan inst.1.1 tr (by omega)
  · have same := tight_mm T tight data
    subst mm
    by_cases anch : q0 T dec A'' E [] L ≤ c
    · by_cases fits : U.length + (j₁+3)*V.length + (w0 a₀ a₁ 11).length ≤ s₁
      · have e3 := zz j₁ 3
        have lp := lenPat 3
        have hmono := Nat.mul_le_mul_right V.length (show j₁+3 ≤ 11-2 by omega)
        rw [zz] at hmono
        exact CoreWide.left_at T dec hT hodd (by decide) hn (d:=126) (by decide) tight fw stE
          cut₁ (spellAt j₁ 3 (by omega)) (by omega) (by omega) (by omega) (by omega)
      · have r := right (j₁+3) (by omega) (by omega)
        have j3 : j₁=3 := by omega
        obtain ⟨late,firstCore⟩ := hj₁bad j3
        obtain ⟨inside,lastCore⟩ := r.2.2 (by omega)
        exact Sp12D.twoEnd_contra T (by decide) hn nr data (N:=11) (by decide) winSpell hCq
          (by simp only [Nat.zero_mul,Nat.add_zero] at firstCore;omega) (by omega) (leftFrac late)
          (by omega) (rightFrac inside.le)
    · have j0 : j₁=0 := hj₁clip (by omega)
      subst j₁
      have fits : U.length+5*V.length+(w0 a₀ a₁ 11).length≤s₁ := by
        by_contra! bad
        have := right 5 (by decide) bad
        omega
      let K := Pat (V.rotate kr) (w0 a₀ a₁ 11) 5
      have KL : K.length=5*V.length+(w0 a₀ a₁ 11).length := lenPat 5
      obtain ⟨D,P,u,S,pz,pa,tr,before⟩ := landed (K:=K) (j:=U.length)
        (by omega) (by simpa using hj₁c) (by omega) (by simpa [K] using spellAt 0 5 (by decide))
      have fp : FracPower V K := by
        have inf := GapMid.pat_in_seg (C:=Cw T dec A'' E []) (j:=0) (w:=5) frame eqY
          (by decide) (s:=q0 T dec A'' E [] L) (s':=q0 T dec A'' E [] L+11*V.length)
          (by simp; omega) (by simp only [Nat.zero_mul,Nat.add_zero,yl];omega)
        rw [winSpell] at inf
        exact ⟨11,inf⟩
      exact six_marks11 T hT hodd hn (Loc4.patD_rotV T hC nr data)
        (short K fp) pz pa scan inst.1.1 tr before

theorem prefixGeometry_proved {m n : ℕ} (odd : n%2=1) (floor : 413≤n) : PrefixGeometry m n := by
  apply (prefix_interface odd floor).2
  intro k s A B a E b V a₀ a₁ G L R kr mm pre choice pref
  have hr := pref.1
  subst b
  exact prefix_excluded11 s.val odd floor (by omega) s.property.1 pre choice

end BurnsideOdd.LayoutCheck
