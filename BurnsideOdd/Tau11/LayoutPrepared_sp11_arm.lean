import BurnsideOdd.Tau11.LayoutPrepared_sp11_window
import BurnsideOdd.Tau11.SelectedCells

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP.Sp11Arm

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

def Reads34 {α : Type*} (C : RankCtx α) (U tail : List α) : Prop :=
  ∃ c ∈ C.Root, ∃ z Q j, U = Q ++ [z] ∧ j ≤ tail.length ∧ 34*c.length < j ∧
    FracPower c ([z] ++ tail.take j)

section Generic
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))

theorem two_separator_guard11 (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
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

theorem guard_entry_bound11 {W u v f : Wd m} {p b K t : ℕ} (ax : (ctxR T).Axioms)
    (guard : OccAt (ctxR T) 58 W p u) (occ : OccAt (ctxR T) 58 W b v)
    (hb : p<b) (hf : f ∈ (ctxR T).Root) (frac : FracPower f v)
    (short : S47.Short (ctxR T) t (win W (p+u.length) (K-(p+u.length))))
    (hend : b+v.length ≤ K) (hK : K ≤ W.length) : v.length < (12+t)*f.length := by
  obtain ⟨g,hg,fg,_⟩ := guard.root
  have overlap := guard.overlap ax occ hb hg fg hf frac
  rw [ctxR_τ] at overlap
  have minle := Nat.mul_le_mul_left 12 (Nat.min_le_right g.length f.length)
  have after := guard.lt_end ax (by change 12≤58;decide) occ hb
  let j := max b (p+u.length)
  let e := b+v.length
  have sub := win_sub W (i:=p+u.length) (l:=K-(p+u.length)) (j:=j) (m:=e-j)
    (by dsimp [j];omega) (by dsimp [j,e];omega) (by omega)
  have sv := win_sub W (i:=b) (l:=v.length) (j:=j) (m:=e-j)
    (by dsimp [j];omega) (by dsimp [j,e];omega) occ.end_le
  rw [occ.win] at sv
  have lt := short f hf _ sub (S47.frac_sub frac sv)
  rw [win_length (by dsimp [j,e];omega)] at lt
  rw [Nat.add_mul]
  dsimp [j,e] at lt
  omega

theorem pair_hit {Y w G a H Z A P u S : Wd m}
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
  apply two_separator_guard11 T spec odd hn (X:=B) rfl se D.root scan can turn (by omega)
  · intro i v o hi
    have h := no Z (by simp) i v (z ▸ o) (by rw [Nat.succ_mul];omega)
    omega
  · intro i v o hi
    have h := no A (by simp) i v (a' ▸ o) (by rw [Nat.succ_mul];omega)
    omega

end Generic

section Implicit
variable {α : Type*}
variable {m n k : ℕ} {T : TowerFull m n 11 0 (k : ℕ∞)}

theorem shared_span {Z A L W : Wd m} {p : ℕ} (lz : L <+: Z) (la : L <+: A)
    (room : p+W.length ≤ L.length) (sp : seg Z p (p+W.length)=W) :
    Z.take p ++ W <+: Z ∧ Z.take p ++ W <+: A := by
  have e := L718.eq_of_seg sp (room.trans lz.length_le)
  have pre : Z.take p ++ W <+: Z := ⟨_,e.symm⟩
  exact ⟨pre,(List.prefix_of_prefix_length_le pre lz (by rw [List.length_append,List.length_take];omega)).trans la⟩

theorem inverse_can (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413 ≤ n)
    {A : Wd m} (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can) :
    winv (ctxR T).inv A ∈ (rankData T (tieCR T) (T.dec k)).Can := by
  obtain ⟨B,rfl⟩ := can
  rw [ctxR_winv]
  exact ⟨FreeGroup.invRev B,R557.Floor.N37.W.N37.S.Final.comp_ih7 T (T.dec k) (by decide) (by omega) odd spec B⟩

theorem entry_read {W U tail v : Wd m} {b : ℕ} (spell : W=U++tail)
    (occ : OccAt (ctxR T) 58 W b v) (before : b<U.length)
    (short : S47.Short (ctxR T) 24 (seg W b U.length)) : Reads34 (ctxR T) U tail := by
  obtain ⟨c,hc,fc,big⟩ := occ.root
  have ew := occ.end_le
  have size : W.length=U.length+tail.length := by rw [spell,List.length_append]
  let stop := min U.length (b+v.length)
  have cut := win_sub W (i:=b) (l:=v.length) (j:=b) (m:=stop-b) le_rfl (by dsimp [stop];omega) ew
  rw [occ.win] at cut
  have sub : win W b (stop-b) <:+: seg W b U.length := by
    rw [L718.seg_eq_win];exact win_sub W le_rfl (by dsimp [stop];omega) (by omega)
  have bound := short c hc _ sub (S47.frac_sub fc cut)
  rw [win_length (by dsimp [stop];omega)] at bound
  dsimp [stop] at bound
  have ne : U≠[] := by rintro rfl;simp at before
  let z := U.getLast ne
  have uz : U=U.dropLast++[z] := (List.dropLast_append_getLast ne).symm
  have ul := congrArg List.length uz
  simp only [List.length_append,List.length_singleton] at ul
  let j := b+v.length-U.length
  have jp : 34*c.length < j := by dsimp [j];omega
  have jl : j≤tail.length := by dsimp [j];omega
  refine ⟨c,hc,z,U.dropLast,j,uz,jl,jp,?_⟩
  have w : W=U.dropLast++([z]++tail.take j)++tail.drop j := by
    rw [spell];conv_lhs => rw [uz]
    simp only [List.append_assoc,List.take_append_drop]
  apply S47.frac_sub fc
  rw [← win_of_eq w,← occ.win]
  exact win_sub W (by omega) (by simp only [List.length_append,List.length_singleton,List.length_take];dsimp [j];omega) ew

end Implicit

section Test
variable {α : Type*}

theorem common_seg {L Z A : List α} (lz : L <+: Z) (la : L <+: A) {b e : ℕ} (he : e≤L.length) :
    seg Z b e=seg A b e := by
  obtain ⟨s,hs⟩ := lz
  obtain ⟨t,ht⟩ := la
  simp only [←hs,←ht,seg,List.take_append_of_le_length he]

theorem occ_segment {C : RankCtx α} {W v c : List α} {θ b i e : ℕ}
    (occ : OccAt C θ W b v) (frac : FracPower c v) (lo : b≤ i) (hi : e≤b+v.length) (ord : i≤e) :
    FracPower c (seg W i e) := by
  rw [L718.seg_eq_win]
  apply S47.frac_sub frac
  rw [←occ.win]
  exact win_sub W lo (by omega) occ.end_le

theorem arm_test {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 413≤n)
    {Z A L D tail Y w G a P u S : Wd m} {p raw near far K j : ℕ}
    (pat : PatD (ctxR T) Y w G a) (span : seg Z p (p+(Pat Y w K).length)=Pat Y w K)
    (lz : L <+: Z) (wa : A=L++D++tail)
    (room : p+(Pat Y w K).length≤L.length) (endRaw : p+(Pat Y w K).length≤far)
    (np : near≤p) (rn : raw≤near) (fz : far≤Z.length)
    (sh : S47.Short (ctxR T) 13 (seg Z near far))
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-126)) (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S)
    (guard : P.length+u.length ≤ raw)
    (side : S47.Short (ctxR T) 11 (seg Z (P.length+u.length) raw))
    (pair : j+1≤K) (outer : 2≤j ∨ near=raw ∨
      (1≤j ∧ ∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z near (p+w.length))))
    (inner : j+3≤K ∨ (L.length≤far ∧ ((∀ c ∈ (ctxR T).Root, ¬ FracPower c (seg Z L.length far)) ∨
        (∀ b v, OccAt (ctxR T) 58 Z b v → near≤b → b≤L.length → far<b+v.length → False)) ∧
      S47.Short (ctxR T) 11 D ∧ ¬ Reads34 (ctxR T) (L++D) tail)) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have la : L <+: A := ⟨D++tail,by rw [wa,List.append_assoc]⟩
  obtain ⟨pz,pa⟩ := shared_span lz la room span
  have ts : (Z.take p).length=p := by rw [List.length_take];omega
  obtain ⟨W,hW,b,v,oc,bl,eh⟩ := pair_hit T spec odd hn pat pair pz pa scan can turn (by rw [ts];omega)
  rw [ts,Nat.succ_mul] at bl
  rw [ts] at eh
  obtain ⟨lw,pre⟩ : L <+: W ∧ Z.take p ++ Pat Y w K <+: W := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl|rfl
    · exact ⟨lz,pz⟩
    · exact ⟨la,pa⟩
  obtain ⟨rest,word⟩ := pre
  have lim := length_pat Y w K
  have innerStart := Nat.mul_le_mul_right Y.length pair
  rw [Nat.succ_mul] at innerStart
  have wy := pat.w_le
  have wl := pat.t_le
  have yp := pat.ypos
  have common {i e : ℕ} (le : e≤L.length) := common_seg lz lw (b:=i) le
  have shortSeg {i e : ℕ} (l : near≤ i) (h : e≤far) (ll : e≤L.length) :
      S47.Short (ctxR T) 13 (seg W i e) := common ll ▸ sh.infix (seg_sub _ l h)
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have contained (hs : near≤b) (hf : b+v.length≤far) (hl : b+v.length≤L.length) : False := by
    have ss := shortSeg hs hf hl
    rw [L718.seg_eq_win,Nat.add_sub_cancel_left,oc.win] at ss
    have := ss c hc v (List.infix_refl _) fc
    omega
  have earlyEnd (bef : b≤p) : b+v.length < p+Y.length+(ctxR T).τ*a.length := by
    have h := Loc4.occ_leftK ax pat (by omega : 1≤K) word.symm oc (by rwa [ts])
    rwa [ts] at h
  by_cases early : b<near
  · have stop := earlyEnd (by omega)
    have few := Nat.le_mul_of_pos_left Y.length (show 0<K by omega)
    rcases outer with two|anch|⟨one,unmarked⟩
    · have := Nat.mul_le_mul_right Y.length two
      omega
    · have endp : b+v.length ≤ p+(Pat Y w K).length := by omega
      have emin : P.length+u.length < L.length := by omega
      have ⟨S',ocW⟩ : ∃ S', (ctxR T).LongOcc 58 W P u S' := by
        obtain ⟨r,rr⟩ := lz
        obtain ⟨t,tt⟩ := lw
        have o := turn.1
        rw [←rr] at o
        rw [←tt];exact L519.longOcc_common_prefix o emin
      have g : OccAt (ctxR T) 58 W P.length u := ⟨P,S',ocW,rfl⟩
      by_cases bf : b < P.length
      · have := oc.lt_end ax (by change 12≤58;decide) g bf; omega
      by_cases same : b=P.length
      · subst b;have eq := oc.unique g;rw [eq] at eh;omega
      let e := p+(Pat Y w K).length
      have wshort : S47.Short (ctxR T) (11+13) (seg W (P.length+u.length) e) := by
        rw [←common room,←GapMid.seg_append Z guard (by omega) (by omega)]
        exact side.append (sh.infix (seg_sub _ anch.le endRaw))
      rw [L718.seg_eq_win] at wshort
      have := guard_entry_bound11 T ax g oc (by omega) hc fc wshort endp (room.trans lw.length_le)
      omega
    · have := Nat.le_mul_of_pos_left Y.length one
      apply unmarked c hc
      rw [common (by omega)]
      exact occ_segment oc fc (by omega) (by omega) (by omega)
  rcases inner with two|⟨lcut,block,loss,noRead⟩
  · by_cases endp : b+v.length≤p+(Pat Y w K).length
    · exact contained (by omega) (by omega) (by omega)
    by_cases bp : b≤p
    · have := earlyEnd bp
      have := Nat.le_mul_of_pos_left Y.length (show 0<K by omega)
      omega
    have h := Inert.occ_rightK ax pat word.symm oc (by rw [ts];omega) (by rw [ts];omega)
    rw [ts] at h
    have mult := Nat.mul_le_mul_right Y.length two
    rw [Nat.add_mul] at mult
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with heq|heq <;> rw [heq] at oc
    · by_cases stop : b+v.length≤far
      · have drop := sh.infix (seg_sub Z (by omega : near≤b) stop)
        rw [L718.seg_eq_win,Nat.add_sub_cancel_left,oc.win] at drop
        have := drop c hc v (List.infix_refl _) fc;omega
      rcases block with block|escape
      · exact block c hc (occ_segment oc fc (by omega) (by omega) lcut)
      · exact escape b v oc (by omega) (by omega) (by omega)
    · apply noRead
      apply entry_read wa oc (by rw [List.length_append];omega)
      have shL := shortSeg (i:=b) (by omega) lcut le_rfl
      rw [heq] at shL
      have ds : seg A L.length (L++D).length=D := by
        simpa only [List.length_append] using (GapMid.seg_eq wa)
      rw [←GapMid.seg_append A (by omega : b≤L.length) (by simp : L.length≤(L++D).length)
        (by rw [wa];simp),ds]
      exact shL.append loss

end Test

open Classical in
noncomputable def outer (clip marked : Prop) : ℕ :=
  if clip then (if marked then 2 else 1) else 0

section Tests
variable {m n r : ℕ} (d : Sp11.PWin m n r)

noncomputable abbrev ol := outer (d.c<d.q) d.leftEnd
noncomputable abbrev orr := outer (d.ev<d.b) d.rightEnd

theorem left_test (odd : n%2=1) (hn : 413≤n) {A tail : Wd m}
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=d.l₀++[]++tail)
    {K : ℕ} (pair : ol d+3≤K) : d.nl ≤ K := by
  classical
  by_contra! many
  obtain ⟨p,pl,room⟩ := d.left_place hn many
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.left_guard hn (by omega : 1≤K) (ppf.trans lo) (le_min (by omega) room)
  have lz : d.l₀ <+: d.X := ⟨_,by rw [d.fw.2.2.2.2.2.1.1,List.append_assoc]⟩
  apply arm_test d.T d.stage.property.1 odd hn (d.patData hn) pl.spell lz eq room en lo ppf (fe.trans qe)
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd (j := ol d) (by omega)
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [ol,outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,outer,clip,mark],fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp [Sp11.PWin.near];omega
  · exact Or.inl pair

theorem right_test (odd : n%2=1) (hn : 413≤n) {B tail : Wd m}
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv d.r₀++[]++tail)
    {K : ℕ} (pair : orr d+3≤K) : d.nr ≤ K := by
  classical
  by_contra! many
  obtain ⟨p,pl,room⟩ := d.right_place hn many
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have lo := pl.near_le
  have en := pl.le_far
  have len := length_pat d.Y d.w K
  have D := d.patData hn
  have pos := Nat.mul_pos (by omega : 0<K) D.ypos
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have sc := d.fw.2.2.2.2.1
  have H := GapMid.wordHyp_Z d.T (by decide) (by change (n:ℚ)-126+81≤n;linarith) sc
  obtain ⟨P,u,S,tr,bf,sd⟩ := d.right_guard hn (by omega : 1≤K) (max_le (by omega) room) (en.trans fe) pl.spell
  have tr' : Turned d.T (tieCR d.T) (d.inv d.X) (d.inv S) (d.inv u) (d.inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv d.T (by decide) (by omega) H tr.1).mp tr.2⟩
  let Y' := d.inv (d.gap++d.w)
  let w' := d.inv d.w
  have wy : w'.length=d.w.length := winv_length ..
  have yl : Y'.length=d.Y.length := by rw [D.eq];simp only [Y',Sp11.PWin.inv,winv_length,List.length_append];omega
  have flip (k : ℕ) : d.inv (Pat d.Y d.w k)=Pat Y' w' k := by
    have h := winv_pat (ctxR d.T).inv ax.inv_inv d.w d.gap k
    rw [← D.eq] at h
    rw [← h];exact winv_winv ax.inv_inv _
  have sl := congrArg List.length (flip K)
  rw [winv_length] at sl
  let p' := d.X.length-(p+(Pat d.Y d.w K).length)
  have ee : p'+(Pat Y' w' K).length=d.X.length-p := by dsimp [p'];omega
  have s' : seg (d.inv d.X) p' (p'+(Pat Y' w' K).length)=Pat Y' w' K := by
    rw [ee,d.flipped_seg (by omega) (by omega),pl.spell,flip]
  have hZ := d.fw.2.2.2.2.2.1.1
  have Xlen := congrArg List.length hZ
  simp only [List.length_append] at Xlen
  have lz : d.inv d.r₀ <+: d.inv d.X := ⟨_,by rw [hZ];exact (winv_append ..).symm⟩
  have lens := congrArg List.length tr.1.1
  simp only [List.length_append] at lens
  have ivS : (d.inv S).length=S.length := winv_length ..
  have ivu : (d.inv u).length=u.length := winv_length ..
  have rl : (d.inv d.r₀).length=d.r₀.length := winv_length ..
  let N := d.X.length
  have endS : (d.inv S).length+(d.inv u).length=N-P.length := by dsimp [N];omega
  have fseg := d.flipped_seg (by omega : d.near≤d.far) (fe.trans qe)
  have sh := LayLarge.short_winv d.T ax (d.raw_short hn (by omega))
  change S47.Short (ctxR d.T) 13 (d.inv _) at sh
  rw [←fseg] at sh
  have sc' := GapMid.scan_winv_ctxR d.T (by omega) (by decide) (by omega) sc
  apply arm_test d.T d.stage.property.1 odd hn (patD_inv d.T ax D) s' lz eq
    (by rw [ee,rl];omega) (far:=N-d.near) (by rw [ee];dsimp [N];omega)
    (near:=N-d.far) (by dsimp [N,p'];omega) (raw:=N-d.qq) (by dsimp [N];omega)
    (by rw [winv_length];dsimp [N];omega) sh sc' (inverse_can d.stage.property.1 odd hn can) tr'
    (by rw [endS];omega) (by rw [endS,d.flipped_seg bf (by omega)];exact LayLarge.short_winv d.T ax sd)
    (j := orr d) (by omega)
  · by_cases clip : d.ev<d.b
    · by_cases mark : d.rightEnd
      · left;simp [orr,outer,clip,mark]
      · right;right;refine ⟨by simp [orr,outer,clip,mark],?_⟩
        intro c hc fc
        have rel : p'+w'.length=N-(p+K*d.Y.length) := by dsimp [p',N];omega
        rw [rel,d.flipped_seg (by omega) (by omega)] at fc
        have back := fracPower_winv (ctxR d.T).inv fc
        simp only [Sp11.PWin.inv,winv_winv ax.inv_inv] at back
        exact mark (pl.right clip _ (ax.root_inv _ hc) back)
    · right;left;dsimp [Sp11.PWin.far,Sp11.PWin.b,N] at *;omega
  · exact Or.inl pair

end Tests

end BurnsideOdd.CLPREP.Sp11Arm
