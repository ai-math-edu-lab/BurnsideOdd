import BurnsideOdd.Tau11.LayoutUnprepared_count
import BurnsideOdd.Tau11.StreamStage

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLUnprep

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X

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

theorem not_fraction {Y w G a c : Wd m} (ax : (ctxR T).Axioms)
    (D : PatD (ctxR T) Y w G a) {K : ℕ} (one : 1≤K) (hc : c ∈ (ctxR T).Root) :
    ¬ FracPower c (Pat Y w K) := by
  intro fc
  have h := frac_window_lt ax D.prim D.notRoot D.root (k:=0) (by rw [List.rotate_zero];exact D.powY)
    hc (D.frac K) fc
  rw [length_pat] at h
  have := D.t_le
  have := Nat.le_mul_of_pos_left Y.length one
  omega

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

namespace UWin
variable {m n r : ℕ} (d : UWin m n r)
noncomputable abbrev C := Cw d.T d.dec d.left d.middle d.right
abbrev Y := d.V.rotate d.kr
abbrev w := w0 d.a₀ d.a₁ d.mm
noncomputable abbrev count (l h : ℕ) :=
  coresIn d.T d.dec d.left d.middle d.right d.V d.a₀ d.a₁ d.L d.kr d.mm l h
abbrev fw := d.valid.2.2.2.1.1
abbrev stretch := d.valid.2.2.2.1.2.1
noncomputable abbrev near := d.pp+(max d.q d.c-d.c)
noncomputable abbrev far := d.pp+(min d.ev d.b-d.c)
noncomputable abbrev inv := winv (ctxR d.T).inv

theorem anchor : d.l₀=d.left ∧ d.mid=d.middle ∧ d.r₀=d.right := by
  rcases d.fw.2.2.2.2.2.1.2.2.2 with ⟨_,h⟩|⟨h,_⟩
  · exact h
  · exact (d.direct h).elim

theorem align {x len : ℕ} (lo : d.c ≤ x) (hi : x+len ≤ d.b) :
    seg d.C x (x+len) = seg d.X (d.pp+(x-d.c)) (d.pp+(x-d.c)+len) := by
  obtain ⟨hs,he,pq,qe,sp,_⟩ := d.stretch.1
  change d.s₃ ≤ d.C.length at he
  have parts : seg d.C d.s₀ d.s₃=d.S₀++(seg d.X d.pp d.qq++d.S₁) := by
    simpa only [List.append_assoc] using sp
  obtain ⟨_,rest⟩ := GapMid.seg_split _ d.S₀ _ hs he parts
  have sl := GapMid.length_seg d.X pq qe
  have lenS := GapMid.length_seg _ hs he
  rw [parts,List.length_append,List.length_append,sl] at lenS
  obtain ⟨old,_⟩ := GapMid.seg_split _ (seg d.X d.pp d.qq) _ (by omega) he rest
  rw [sl] at old
  apply L718.seg_aligned (g:=d.pp) (by change d.s₀+d.S₀.length+(d.qq-d.pp) ≤ _;omega : d.b ≤ d.C.length)
    (Nat.le_add_right ..) _ _ lo hi
  all_goals rw [Nat.add_sub_cancel_left,Nat.add_sub_of_le pq]
  · exact qe
  · exact old

theorem patData (hn : 413 ≤ n) : PatD (ctxR d.T) d.Y d.w d.gap (d.a₀++d.a₁) :=
  patD_rotV d.T (hyps d.T (by omega) (by decide) (by omega)).1 d.fw.2.1 d.fw.2.2.1

theorem span (hn : 413 ≤ n) {K l h : ℕ} (many : K < d.count l h) :
    ∃ j x, j+K ≤ 9 ∧ x=d.q+d.kr%d.V.length+j*d.V.length ∧ l ≤ x ∧
      x+(Pat d.Y d.w K).length ≤ h ∧ seg d.C x (x+(Pat d.Y d.w K).length) = Pat d.Y d.w K := by
  let z := fun j => d.q+d.kr%d.V.length+j*d.V.length
  have step (j : ℕ) : z (j+1)=z j+d.V.length := by simp [z,Nat.add_mul,Nat.add_assoc]
  have D := d.patData hn
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have vp := d.fw.2.1.1.length_pos
  have off := Nat.mod_lt d.kr vp
  have wp : 0<d.w.length := by
    have := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ D.root).length_pos
    have ht := D.t_le
    rw [ctxR_τ] at ht
    omega
  have mono (i j : ℕ) (le : i≤j) := z_mono step le
  have hpos (j : ℕ) (hj : j≤9) : d.q ≤ z j ∧ z j+d.w.length ≤ d.q+11*d.V.length := by
    have := Nat.mul_le_mul_right d.V.length hj
    have := D.w_le
    dsimp [z]; omega
  have ex : ∃ j, j+K ≤ 9 ∧ clamp d.q (d.q+11*d.V.length) l ≤ z j ∧
      z (j+K)+d.w.length ≤ clamp d.q (d.q+11*d.V.length) h := by
    by_contra! miss
    exact (Nat.not_le_of_lt many) (inside_card_le step (fun j hj a b => (miss j hj a).not_ge b))
  obtain ⟨j,hj,lo,hi⟩ := ex
  have ⟨low,endp⟩ := unclamp (hpos j (by omega)).1 (hpos j (by omega)).2 wp lo
    (by have := mono j (j+K) (by omega);omega : z j+d.w.length ≤ clamp d.q (d.q+11*d.V.length) h)
  have hh := (unclamp (hpos _ hj).1 (hpos _ hj).2 wp
    (le_trans lo (mono j (j+K) (by omega))) hi).2
  obtain ⟨U,W,frame,offset⟩ := CoreWide.block_of_midWide d.T d.dec (N:=10) d.kr vp d.fw.2.2.2.1
  obtain ⟨S,word,len⟩ := CoreWide.core_word frame D.eq (by omega : j+K+1 ≤ 10)
  have spell := GapMid.seg_eq word
  change U.length=d.q+d.kr%d.V.length at offset
  rw [len,yl,offset] at spell
  refine ⟨j,z j,hj,rfl,low,?_,spell⟩
  rw [length_pat,yl]
  dsimp [z] at hh ⊢
  rw [Nat.add_mul] at hh
  omega

theorem right_span (hn : 413 ≤ n) {K : ℕ} (many : K<d.nr) :
    ∃ p, max d.pp (d.l₀.length+d.mid.length) ≤ p ∧ p+(Pat d.Y d.w K).length ≤ d.qq ∧
      seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K := by
  obtain ⟨j,x,hj,hx,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  rw [ctxR_τ] at wl
  have len := length_pat d.Y d.w K
  change d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp) ≤ x at lo
  change x+(Pat d.Y d.w K).length ≤ d.c+(d.qq-d.pp) at hi
  let p := d.pp+(x-d.c)
  have ord : max d.pp (d.l₀.length+d.mid.length) ≤ p ∧ p+(Pat d.Y d.w K).length ≤ d.qq := by dsimp [p];omega
  exact ⟨p,ord.1,ord.2,(d.align (by omega) hi).symm.trans sp⟩

theorem left_guard {K p : ℕ} (hn : 413 ≤ n) (one : 1 ≤ K) (lo : d.pp≤p)
    (hi : p+(Pat d.Y d.w K).length ≤ min d.qq d.l₀.length) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ P.length+u.length ≤ d.pp ∧
      S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have len := length_pat d.Y d.w K
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 (by omega) (by omega)
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have qe := d.stretch.1.2.2.2.1
  have pq := d.stretch.1.2.2.1
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  exact ⟨P,u,S,tr,by omega,old ▸ FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)⟩

theorem right_guard {K p : ℕ} (hn : 413 ≤ n) (one : 1 ≤ K) (lo : max d.pp (d.l₀.length+d.mid.length)≤p)
    (hi : p+(Pat d.Y d.w K).length ≤ d.qq) (sp : seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K) :
    ∃ P u S, Turned d.T (tieCR d.T) d.X P u S ∧ d.qq ≤ P.length ∧
      S47.Short (ctxR d.T) 11 (seg d.X d.qq P.length) := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have pos := Nat.mul_pos (by omega : 0<K) (d.patData hn).ypos
  have len := length_pat d.Y d.w K
  rcases d.valid.2.2.2.1.2.2.1 with ⟨P,u,S,tr,side,hpos⟩|empty|early
  · have bf : d.pp < P.length := by
      rcases hpos with h|⟨_,_,c,hc,fc⟩
      · omega
      · by_contra! bad
        apply not_fraction ax (d.patData hn) one hc
        rw [← sp]
        exact S47.frac_sub fc (seg_sub _ (by omega) hi)
    obtain ⟨after,sd⟩ := side bf
    exact ⟨P,u,S,tr,after,FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sd⟩
  all_goals omega

structure Placement (K p : ℕ) : Prop where
  near_le : d.near≤p
  le_far : p+(Pat d.Y d.w K).length≤d.far
  spell : seg d.X p (p+(Pat d.Y d.w K).length)=Pat d.Y d.w K
  left : d.c<d.q → ∀ c ∈ (ctxR d.T).Root, FracPower c (seg d.X d.near (p+d.w.length)) → d.leftEnd
  right : d.ev<d.b → ∀ c ∈ (ctxR d.T).Root,
    FracPower c (seg d.X (p+K*d.Y.length) d.far) → d.rightEnd

theorem bounds : d.pp ≤ d.near ∧ d.far ≤ d.qq ∧ d.qq ≤ d.X.length := by
  have pq := d.stretch.1.2.2.1
  exact ⟨Nat.le_add_right ..,by dsimp [far,b];omega,d.stretch.1.2.2.2.1⟩

theorem mapped {i e : ℕ} (lo : d.c≤ i) (ord : i≤e) (hi : e≤d.b) :
    seg d.C i e = seg d.X (d.pp+(i-d.c)) (d.pp+(e-d.c)) := by
  have h := d.align (len:=e-i) lo (by omega)
  rwa [Nat.add_sub_of_le ord,show d.pp+(i-d.c)+(e-i)=d.pp+(e-d.c) by omega] at h

theorem raw_short (hn : 413≤n) (live : d.near<d.far) : S47.Short (ctxR d.T) 13 (seg d.X d.near d.far) := by
  have op : max d.q d.c≤min d.ev d.b := by unfold near far at live;omega
  have same := d.mapped (le_max_right d.q d.c) op (min_le_right d.ev d.b)
  change _=seg d.X d.near d.far at same
  rw [←same]
  have window := (LossStageNs.pre_window d.T d.valid.1).1
  have f : FracPower d.V (seg d.C (max d.q d.c) (min d.ev d.b)) := by
    apply S47.frac_sub (show FracPower d.V (GapMid.pw d.V 11) from ⟨_,List.infix_refl _⟩)
    rw [←window];exact seg_sub _ (le_max_left ..) (min_le_left ..)
  have nr := d.fw.2.1
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  intro c hc w sub fc
  by_contra! big
  exact not_tight_of_frac d.T ax nr.1 (fun h => nr.2.2.2 ((mem_root d.T).1 h)) 0 hc
    (by rw [List.rotate_zero];exact S47.frac_sub f sub) fc big d.tight

theorem place (hn : 413≤n) {K j x : ℕ} (hj : j+K≤9)
    (eq : x=d.q+d.kr%d.V.length+j*d.V.length) (lo : d.c≤x)
    (hi : x+(Pat d.Y d.w K).length≤d.b) (sp : seg d.C x (x+(Pat d.Y d.w K).length)=Pat d.Y d.w K) :
    Placement d K (d.pp+(x-d.c)) := by
  let p := d.pp+(x-d.c)
  have yl : d.Y.length=d.V.length := List.length_rotate ..
  have wv := (d.patData hn).w_le
  rw [yl] at wv
  have off := Nat.mod_lt d.kr d.fw.2.1.1.length_pos
  have last := Nat.mul_le_mul_right d.V.length hj
  rw [Nat.add_mul] at last
  have pl := length_pat d.Y d.w K
  rw [yl] at pl
  have xq : d.q≤x := by omega
  have xe : x+(Pat d.Y d.w K).length≤d.ev := by dsimp [ev];omega
  refine ⟨by dsimp [near];omega,by dsimp [far];omega,(d.align lo hi).symm.trans sp,?_,?_⟩
  · intro clip c hc fc
    have equ := d.mapped (i:=d.q) (e:=x+d.w.length) clip.le (by omega) (by omega)
    change FracPower c (seg d.X d.near (p+d.w.length)) at fc
    rw [show d.near=d.pp+(d.q-d.c) by dsimp [near];omega,
      show p+d.w.length=d.pp+(x+d.w.length-d.c) by dsimp [p];omega,←equ] at fc
    exact ⟨x+d.w.length,by change d.q+d.kr%d.V.length+d.w.length≤_;omega,by change _≤d.ev;omega,c,hc,fc⟩
  · intro clip c hc fc
    have equ := d.mapped (i:=x+K*d.V.length) (e:=d.ev) (by omega) (by omega) clip.le
    change FracPower c (seg d.X (p+K*d.Y.length) d.far) at fc
    rw [yl,show d.far=d.pp+(d.ev-d.c) by dsimp [far];omega,
      show p+K*d.V.length=d.pp+(x+K*d.V.length-d.c) by dsimp [p];omega,←equ] at fc
    exact ⟨x+K*d.V.length,by change _≤d.q+d.kr%d.V.length+9*d.V.length;omega,c,hc,fc⟩

theorem left_place (hn : 413≤n) {K : ℕ} (many : K<d.nl) :
    ∃ p, Placement d K p ∧ p+(Pat d.Y d.w K).length≤d.l₀.length := by
  obtain ⟨j,x,hj,eq,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len := length_pat d.Y d.w K
  change x+(Pat d.Y d.w K).length≤d.s₀+(d.S₀.length+(max d.pp (min d.l₀.length d.qq)-d.pp)) at hi
  change d.s₀+d.S₀.length≤x at lo
  exact ⟨_,d.place hn hj eq lo (by dsimp [b,c];omega) sp,by dsimp [c];omega⟩

theorem right_place (hn : 413≤n) {K : ℕ} (many : K<d.nr) :
    ∃ p, Placement d K p ∧ d.l₀.length+d.mid.length≤p := by
  obtain ⟨j,x,hj,eq,lo,hi,sp⟩ := d.span hn many
  have pq := d.stretch.1.2.2.1
  have wl := (d.patData hn).t_le
  rw [ctxR_τ] at wl
  have ap := ((hyps d.T (by omega) (by decide) (by omega)).1.root_primitive _ (d.patData hn).root).length_pos
  have len := length_pat d.Y d.w K
  change d.c+(max (max d.pp (min d.l₀.length d.qq)) (min (d.l₀.length+d.mid.length) d.qq)-d.pp) ≤ x at lo
  change x+(Pat d.Y d.w K).length ≤ d.c+(d.qq-d.pp) at hi
  exact ⟨_,d.place hn hj eq (by omega) hi sp,by omega⟩

theorem left_escape (hn : 413≤n) (anch : ¬ d.c<d.q) (live : d.pp<d.l₀.length) (pos : d.pp<d.qq)
    {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 d.X b v) (hb : b<d.pp) (he : d.pp<b+v.length)
    (hf : b+v.length ≤ d.far) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have nearpp : d.near = d.pp := by dsimp [near]; omega
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  obtain ⟨P,u,S,D,tr,side,eq⟩ := d.stretch.2 live pos
  have h := congrArg List.length tr.1.1
  rw [eq] at h
  simp only [List.length_append,List.length_drop] at h
  have stop : P.length+u.length+D.length=d.pp := by omega
  have old : seg d.X (P.length+u.length) d.pp=D := by
    apply S71d.seg_eq (P:=P++u) (Q:=d.X.drop d.pp)
    · simpa only [List.append_assoc,eq] using tr.1.1
    · exact List.length_append.symm
    · simpa only [List.length_append] using stop.symm
  have sd : S47.Short (ctxR d.T) 11 (seg d.X (P.length+u.length) d.pp) :=
    old ▸ FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl (Or.inr ⟨D,side,List.infix_refl _⟩)
  have g : OccAt (ctxR d.T) 58 d.X P.length u := ⟨P,S,tr.1,rfl⟩
  have ee := oc.end_le
  obtain ⟨c,hc,fc,big⟩ := oc.root
  by_cases bf : b < P.length
  · have := oc.lt_end ax (by change 12≤58;decide) g bf; omega
  by_cases same : b=P.length
  · subst b; have e := oc.unique g; rw [e] at he; omega
  have band := d.raw_short hn (by omega)
  rw [nearpp] at band
  have ws : S47.Short (ctxR d.T) (11+13) (seg d.X (P.length+u.length) (b+v.length)) := by
    rw [←GapMid.seg_append d.X (by omega : P.length+u.length ≤ d.pp) he.le ee]
    exact sd.append (band.infix (seg_sub _ le_rfl hf))
  rw [L718.seg_eq_win] at ws
  have := guard_entry_bound11 d.T ax g oc (by omega) hc fc ws le_rfl ee
  omega

theorem right_escape (hn : 413≤n) (anch : ¬ d.ev<d.b) {K p : ℕ} (one : 1 ≤ K)
    (pl : d.Placement K p) (room : p+(Pat d.Y d.w K).length ≤ d.l₀.length)
    {t : ℕ} (other : d.Placement 0 t) (after : d.l₀.length+d.mid.length ≤ t)
    {b : ℕ} {v : Wd m} (oc : OccAt (ctxR d.T) 58 d.X b v) (hb : d.near≤b) (hbl : b≤d.l₀.length)
    (hfar : d.far<b+v.length) : False := by
  have ax := (hyps d.T (by omega) (by decide) (by omega)).1
  have D := d.patData hn
  obtain ⟨ppf,fe,qe⟩ := d.bounds
  have pq := d.stretch.1.2.2.1
  have farq : d.far = d.qq := by dsimp only [UWin.far,UWin.b,UWin.c,UWin.ev] at *; omega
  have len := length_pat d.Y d.w K
  have len0 := length_pat d.Y d.w 0
  have wp : 0 < d.w.length := by
    have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
  have ypos := D.ypos
  have pk := Nat.le_mul_of_pos_left d.Y.length (show 0<K by omega)
  have lo := pl.near_le
  have en := pl.le_far
  have ot := other.le_far
  have ee := oc.end_le
  obtain ⟨c,hc,fc,big⟩ := oc.root
  rcases d.valid.2.2.2.1.2.2.1 with ⟨P,u,S,tr,side,hpos⟩|empty|early
  · by_cases bf : d.pp < P.length
    · obtain ⟨after',sd⟩ := side bf
      have sd' := FinWide.sideBit_short ax (by change 1≤11;decide) le_rfl sd
      have g : OccAt (ctxR d.T) 58 d.X P.length u := ⟨P,S,tr.1,rfl⟩
      have gl := g.end_le
      have bP : b < P.length := by omega
      obtain ⟨gr,hgr,fgr,_⟩ := g.root
      have ov := oc.overlap ax g bP hc fc hgr fgr
      rw [ctxR_τ] at ov
      have minle := Nat.min_le_left c.length gr.length
      have band : S47.Short (ctxR d.T) (13+11) (seg d.X d.near P.length) := by
        rw [←GapMid.seg_append d.X (by omega : d.near ≤ d.qq) after' (by omega)]
        exact (farq ▸ d.raw_short hn (by omega)).append sd'
      let e := min (b+v.length) P.length
      have piece : FracPower c (seg d.X b e) :=
        occ_segment oc fc le_rfl (by dsimp [e]; omega) (by dsimp [e]; omega)
      have sub : seg d.X b e <:+: seg d.X d.near P.length := seg_sub _ hb (by dsimp [e]; omega)
      have bound := band c hc _ sub piece
      rw [GapMid.length_seg d.X (by dsimp [e]; omega) (by dsimp [e]; omega)] at bound
      dsimp [e] at bound
      omega
    · rcases hpos with h|⟨_,_,c',hc',fc'⟩
      · omega
      · apply not_fraction ax D one hc'
        rw [← pl.spell]
        exact S47.frac_sub fc' (seg_sub _ (by omega) (by omega))
  all_goals omega

theorem left_test (odd : n%2=1) (hn : 413≤n) {A D tail : Wd m}
    (can : A ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : A=d.l₀++D++tail)
    {K : ℕ} (pair : d.ol+1≤K)
    (inner : d.ol+3≤K ∨ ((1<d.nr ∨ (¬ d.ev<d.b ∧ 0<d.nr)) ∧ S47.Short (ctxR d.T) 11 D ∧
      ¬ Reads34 (ctxR d.T) (d.l₀++D) tail)) :
    d.nl ≤ K := by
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
    (d.raw_short hn (by omega)) d.fw.2.2.2.2.1 can tr bf sd pair
  · by_cases clip : d.c<d.q
    · by_cases mark : d.leftEnd
      · left;simp [ol,outer,clip,mark]
      · right;right
        exact ⟨by simp [ol,outer,clip,mark],fun c hc fc => mark (pl.left clip c hc fc)⟩
    · right;left;dsimp [near];omega
  · rcases inner with h|⟨two,ds,noread⟩
    · exact Or.inl h
    have one : 0 < d.nr := by rcases two with h|h <;> omega
    obtain ⟨t,other,after⟩ := d.right_place hn (K:=0) one
    have stop := other.le_far
    right;refine ⟨by omega,?_,ds,noread⟩
    rcases two with two|⟨anch,_⟩
    · left
      obtain ⟨t,other,after⟩ := d.right_place hn two
      have stop := other.le_far
      intro c hc fc
      apply not_fraction (hyps d.T (by omega) (by decide) (by omega)).1 (d.patData hn) le_rfl hc
      rw [←other.spell]
      exact S47.frac_sub fc (seg_sub _ (by omega) stop)
    · right
      intro b v oc hb hbl hfar
      exact d.right_escape hn anch (by omega) pl room other after oc hb hbl hfar

theorem flipped_seg {i e : ℕ} (ord : i≤e) (stop : e≤d.X.length) :
    seg (d.inv d.X) (d.X.length-e) (d.X.length-i)=d.inv (seg d.X i e) := by
  rw [LayLarge.seg_winv _ _ (by omega) (by omega),
    show d.X.length-(d.X.length-i)=i by omega,show d.X.length-(d.X.length-e)=e by omega]

theorem right_test (odd : n%2=1) (hn : 413≤n) {B F tail : Wd m}
    (can : B ∈ (rankData d.T (tieCR d.T) d.dec).Can) (eq : d.inv B=d.inv d.r₀++F++tail)
    {K : ℕ} (pair : d.orr+1≤K)
    (inner : d.orr+3≤K ∨ ((1<d.nl ∨ (¬ d.c<d.q ∧ 0<d.nl)) ∧ S47.Short (ctxR d.T) 11 F ∧
      ¬ Reads34 (ctxR d.T) (d.inv d.r₀++F) tail)) :
    d.nr ≤ K := by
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
  have yl : Y'.length=d.Y.length := by rw [D.eq];simp only [Y',inv,winv_length,List.length_append];omega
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
    (by rw [endS];omega) (by rw [endS,d.flipped_seg bf (by omega)];exact LayLarge.short_winv d.T ax sd) pair
  · by_cases clip : d.ev<d.b
    · by_cases mark : d.rightEnd
      · left;simp [orr,outer,clip,mark]
      · right;right;refine ⟨by simp [orr,outer,clip,mark],?_⟩
        intro c hc fc
        have rel : p'+w'.length=N-(p+K*d.Y.length) := by dsimp [p',N];omega
        rw [rel,d.flipped_seg (by omega) (by omega)] at fc
        have back := fracPower_winv (ctxR d.T).inv fc
        simp only [inv,winv_winv ax.inv_inv] at back
        exact mark (pl.right clip _ (ax.root_inv _ hc) back)
    · right;left;dsimp [far,b,N] at *;omega
  · rcases inner with h|⟨two,fs,noread⟩
    · exact Or.inl h
    have one : 0 < d.nl := by rcases two with h|h <;> omega
    obtain ⟨t,other,otherL⟩ := d.left_place hn (K:=0) one
    have oldlo := other.near_le
    have cut : d.l₀.length+d.mid.length=N-d.r₀.length := by dsimp [N];omega
    have wl0 := length_pat d.Y d.w 0
    have wp : 0 < d.w.length := by have := D.t_le; have := (ax.root_primitive _ D.root).length_pos; rw [ctxR_τ] at *; omega
    right;refine ⟨by rw [rl];dsimp [N];omega,?_,fs,noread⟩
    rcases two with two|⟨anch,_⟩
    swap
    · right
      intro b' v' oc' hb' hbl' hfar'
      obtain ⟨P',S',lo',hP'⟩ := oc'
      have lo2 := longOcc_winv ax lo'
      rw [winv_winv ax.inv_inv] at lo2
      have sz := congrArg List.length lo'.1
      simp only [List.length_append,winv_length] at sz
      have oX : OccAt (ctxR d.T) 58 d.X (winv (ctxR d.T).inv S').length (winv (ctxR d.T).inv v') :=
        ⟨_,_,lo2,rfl⟩
      have nearpp : d.near = d.pp := by dsimp [near]; omega
      rw [winv_length] at oX
      refine d.left_escape hn anch (by omega) (by omega) oX (by omega) (by rw [winv_length]; omega)
        (by rw [winv_length]; omega)
    left
    obtain ⟨t,other,otherL⟩ := d.left_place hn two
    have oldlo := other.near_le
    intro c hc fc
    have e : (d.inv d.r₀).length=N-(d.l₀.length+d.mid.length) := by dsimp [N];omega
    rw [e,d.flipped_seg (by omega) (by omega)] at fc
    have back := fracPower_winv (ctxR d.T).inv fc
    simp only [inv,winv_winv ax.inv_inv] at back
    apply not_fraction ax D le_rfl (ax.root_inv _ hc)
    rw [←other.spell]
    exact S47.frac_sub back (seg_sub _ oldlo (by omega))

end UWin

theorem selected_spell {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (floor : 413 ≤ n)
    {L R A B : Wd m}
    (ca : A ∈ (rankData T (tieCR T) (T.dec k)).Can) (cb : B ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (hL : (T.dec k A B).A' = L) (hR : (T.dec k A B).B' = R) :
    A = L ++ (T.dec k A B).D₁ ++ (T.dec k A B).X ∧
    winv (ctxR T).inv B = winv (ctxR T).inv R ++ winv (ctxR T).inv (T.dec k A B).D₂ ++
      (T.dec k A B).X ∧
    S47.Short (ctxR T) 11 (T.dec k A B).D₁ ∧
    S47.Short (ctxR T) 11 (winv (ctxR T).inv (T.dec k A B).D₂) := by
  classical
  let d := T.dec k A B
  have comp := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨tri,ea,eb,rd,_⟩ := T.ih10 k le_rfl A B (comp ca) (comp cb)
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  change (T.toTower.Tri k d.D₁ d.D₂ d.D₃) at tri
  have tri' : (ctxR T).Tri d.D₁ d.D₂ d.D₃ := by rwa [ctxR_Tri]
  have sh (s : Wd m) (hs : (ctxR T).Side s) : S47.Short (ctxR T) 11 s :=
    FinWide.sideBit_short ax (by change 1≤11; decide) le_rfl (Or.inr ⟨_,hs,List.infix_refl _⟩)
  change d.A'=L at hL
  change d.B'=R at hR
  change A=d.A'++d.D₁++d.X at ea
  change B=FreeGroup.invRev d.X++d.D₂++d.B' at eb
  rw [hL] at ea
  rw [hR] at eb
  refine ⟨ea, ?_, sh _ ⟨_,_,_,tri',Or.inl rfl⟩,
    LayLarge.short_winv T ax (sh _ ⟨_,_,_,tri',Or.inr (Or.inl rfl)⟩)⟩
  have e2 : winv (ctxR T).inv B = winv (ctxR T).inv R ++ winv (ctxR T).inv d.D₂ ++ d.X := by
    rw [eb]; simp only [ctxR_winv,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  exact e2

theorem clipNorm11 {m n : ℕ} (odd : n%2=1) (hn : 413 ≤ n) : ClipNorm11 m n := by
  intro r d A₁ B₁ ⟨ca,cb,hL,hE,hR⟩
  obtain ⟨ea,eb,ds,fs⟩ := selected_spell d.T hn ca cb hL hR
  obtain ⟨l0,_,r0⟩ := d.anchor
  rw [← l0] at ea
  rw [← r0] at eb
  refine ⟨fun _ => d.left_test odd hn ca ea (K:=d.ol+3) (by omega) (Or.inl le_rfl),
    fun _ => d.right_test odd hn cb eb (K:=d.orr+3) (by omega) (Or.inl le_rfl), ?_, ?_⟩
  · intro _ two no
    refine d.left_test odd hn ca ea (K:=d.ol+1) le_rfl (Or.inr ⟨Or.inl (by omega), ds, ?_⟩)
    rw [l0]; exact no
  · intro _ two no
    refine d.right_test odd hn cb eb (K:=d.orr+1) le_rfl (Or.inr ⟨Or.inl (by omega), fs, ?_⟩)
    rw [r0]; exact no

theorem farSave11 {m n : ℕ} (odd : n%2=1) (hn : 413 ≤ n) : FarSave11 m n := by
  intro r d A₁ B₁ ⟨ca,cb,hL,hE,hR⟩
  obtain ⟨ea,eb,ds,fs⟩ := selected_spell d.T hn ca cb hL hR
  obtain ⟨l0,_,r0⟩ := d.anchor
  rw [← l0] at ea
  rw [← r0] at eb
  constructor
  · intro anch one clip no
    refine d.right_test odd hn cb eb (K:=d.orr+1) le_rfl (Or.inr ⟨Or.inr ⟨anch, by omega⟩, fs, ?_⟩)
    rw [r0]; exact no
  · intro anch one clip no
    refine d.left_test odd hn ca ea (K:=d.ol+1) le_rfl (Or.inr ⟨Or.inr ⟨anch, by omega⟩, ds, ?_⟩)
    rw [l0]; exact no

theorem anchThreeBound {m n : ℕ} (odd : n%2=1) (hn : 413 ≤ n) {r : ℕ} (d : UWin m n r)
    {A₁ B₁ : Wd m} (sel : d.Selected A₁ B₁) :
    (¬ d.c<d.q → d.nl ≤ 3) ∧ (¬ d.ev<d.b → d.nr ≤ 3) := by
  obtain ⟨ca,cb,hL,hE,hR⟩ := sel
  obtain ⟨ea,eb,ds,fs⟩ := selected_spell d.T hn ca cb hL hR
  obtain ⟨l0,_,r0⟩ := d.anchor
  rw [← l0] at ea
  rw [← r0] at eb
  constructor
  · intro anch
    have o : d.ol = 0 := by unfold UWin.ol outer; rw [if_neg anch]
    exact d.left_test odd hn ca ea (K:=3) (by omega) (Or.inl (by omega))
  · intro anch
    have o : d.orr = 0 := by unfold UWin.orr outer; rw [if_neg anch]
    exact d.right_test odd hn cb eb (K:=3) (by omega) (Or.inl (by omega))

end BurnsideOdd.CLUnprep
