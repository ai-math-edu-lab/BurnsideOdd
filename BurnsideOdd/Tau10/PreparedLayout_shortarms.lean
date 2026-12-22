import BurnsideOdd.Tau10.PreparedLayout_rows
import BurnsideOdd.Tau10.WindowLayout_guard
import BurnsideOdd.Sp12YShortGrid

namespace BurnsideOdd.PreparedLayout

open RankCtx RankR Ind S71 S71b S71c S71d GapMid Sp12C RunCls

open WindowBranches

open Sp12X (seg_concat CellCap midSlice window_eq leftWing rightWing)

private theorem prefix_guard {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    {X U F d R R' P u S : Wd m} (eq : X=U++F++GapMid.pw d 10)
    (sep : (ctxR T).Sep F) (hd : d ∈ (ctxR T).Root)
    (scan : X++R ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : X++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (X++R) P u S) (before : P.length < X.length)
    (clear₁ : ∀ i v, OccAt (ctxR T) 53 (X++R) i v → i<X.length → i+v.length ≤ U.length)
    (clear₂ : ∀ i v, OccAt (ctxR T) 53 (X++R') i v → i<X.length → i+v.length ≤ U.length) : False := by
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74 ≤ n; linarith) scan
  obtain ⟨H',fixed⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T (T.dec k) spec odd (by decide) hn can
  have decision := WindowGuard.two_separator_decision10 T hn eq sep hd H H' turn.1 before clear₁ clear₂
  have win := decision.mp turn.2
  rw [fixed] at win
  exact List.not_mem_nil win

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem prefix_blocker {W P x t w S' a c v : Wd m} {b : ℕ}
    (hC : (ctxR T).Axioms) (hW : W=P++x++t) (hmax : (ctxR T).MaxOcc P w S')
    (ha : a ∈ (ctxR T).Root) (hfw : FracPower a w) (hxw : x <+: w)
    (hxl : 11*a.length ≤ x.length) (hv : OccAt (ctxR T) 53 W b v)
    (hc : c ∈ (ctxR T).Root) (hfc : FracPower c v) (hbefore : b<P.length) :
    b+v.length < P.length+11*c.length := by
  by_contra! hov
  have hcl := S47.root_pos hC hc
  have hal := S47.root_pos hC ha
  have hvW := hv.win
  have hvend := hv.end_le
  have hWl : W.length = P.length+x.length+t.length := by rw [hW]; simp only [List.length_append]
  obtain ⟨o, ho⟩ : ∃ o, o = min (b + v.length - P.length) x.length := ⟨_, rfl⟩
  have hol : o ≤ x.length := by omega
  have hO : win W P.length o <+: x := TurnProp.win_pre hW hol
  have hOl : (win W P.length o).length = o := win_length (by omega)
  have hOv : win W P.length o <:+: v := by
    have h0 := win_sub W (i := b) (l := v.length) (j := P.length) (m := o) (by omega)
      (by omega) hvend
    rwa [hvW] at h0
  have hOc : FracPower c (win W P.length o) := S71.fracPower_infix hfc hOv
  have hOa : FracPower a (win W P.length o) :=
    S71.fracPower_infix hfw (hO.trans hxw).isInfix
  have hca : c.length = a.length := by
    by_cases hcase : b + v.length - P.length ≤ x.length
    · exact (hC.root_length_eq hc ha hOc hOa (by rw [hOl, RankR.ctxR_τ]; omega)).symm
    · exact hC.root_length_eq ha hc hOa hOc (by rw [hOl, RankR.ctxR_τ]; omega)

  have hPne : P ≠ [] := by
    intro h0; rw [h0, List.length_nil] at hbefore; omega
  obtain ⟨P₀, z, hPz⟩ : ∃ P₀ z, P = P₀ ++ [z] :=
    ⟨P.dropLast, P.getLast hPne, (List.dropLast_append_getLast hPne).symm⟩
  have hP₀ : P₀.length + 1 = P.length := by
    rw [hPz, List.length_append, List.length_singleton]
  have hz : win W P₀.length 1 = [z] := by
    have h := win_of_eq (W := W) (P := P₀) (w := [z]) (S := x ++ t)
      (by rw [hW, hPz]; simp only [List.append_assoc])
    rwa [List.length_singleton] at h
  have hzO : [z] ++ win W P.length o = win W P₀.length (1 + o) := by
    rw [win_add, hz, hP₀]
  have hzv : [z] ++ win W P.length o <:+: v := by
    rw [hzO]
    have h0 := win_sub W (i := b) (l := v.length) (j := P₀.length) (m := 1 + o) (by omega)
      (by omega) hvend
    rwa [hvW] at h0
  have hzc : FracPower c ([z] ++ win W P.length o) := S71.fracPower_infix hfc hzv
  obtain ⟨z', hz'⟩ := FShape.frac_cons_left (List.ne_nil_of_length_pos hal) hfw
  have hz'O : FracPower a ([z'] ++ win W P.length o) := by
    refine S71.fracPower_infix hz' ?_
    exact (List.prefix_append_right_inj [z']).mpr (hO.trans hxw) |>.isInfix
  have hsuf := TurnProp.period_suffix hzc hz'O hca hcl (by rw [hOl]; omega) le_rfl
  have hzz : z = z' := by
    have := hsuf.eq_of_length (by simp)
    simpa using this
  subst hzz
  have h := (hmax.2 [z] [] P₀ S' hPz (by simp) ⟨a, ha, by simpa using hz'⟩).1
  exact List.cons_ne_nil _ _ h

private theorem factor_no_entry {A P w S a x t L D u : Wd m} {i b : ℕ}
    (ax : (ctxR T).Axioms) (hW : A=P++x++t) (hmax : (ctxR T).MaxOcc P w S)
    (ha : a ∈ (ctxR T).Root) (fw : FracPower a w) (xpre : x <+: w) (xl : 11*a.length ≤ x.length)
    (loss : P=L++D) (Dsh : S47.Short (ctxR T) 10 D) (arm : S47.Short (ctxR T) 32 (L.drop i))
    (hi : i≤b) (hb : b<L.length) (high : OccAt (ctxR T) 53 A b u) : False := by
  have plen : P.length = L.length+D.length := by rw [loss,List.length_append]
  obtain ⟨c,hc,fc,big⟩ := high.root
  have stop := prefix_blocker T ax hW hmax ha fw xpre xl high hc fc (by omega)
  let j := min (b+u.length) P.length
  have alen := high.end_le
  have pA : P.length ≤ A.length := by rw [hW];simp
  have sh := arm.append Dsh
  have eq : win A i (P.length-i) = L.drop i ++ D := by
    have e₁ : win A i (P.length-i) = win P i (P.length-i) :=
      FShape.win_pre_eq (show P <+: A from ⟨x++t,by rw [hW,List.append_assoc]⟩) (List.prefix_refl P) (by omega)
    rw [e₁,win,List.take_of_length_le (by rw [List.length_drop])]
    rw [loss,List.drop_append_of_le_length (by omega)]
  have sub := win_sub A (i:=i) (l:=P.length-i) (j:=b) (m:=j-b) hi (by dsimp [j];omega) (by omega)
  have vu := win_sub A (i:=b) (l:=u.length) (j:=b) (m:=j-b) le_rfl (by dsimp [j];omega) alen
  rw [eq] at sub
  rw [high.win] at vu
  have lt := sh c hc _ sub (S47.frac_sub fc vu)
  rw [win_length (by dsimp [j];omega)] at lt
  dsimp [j] at lt
  omega

theorem seam_no_entry {A B X P w S a v Y x Q y L M R D : Wd m} {i b : ℕ}
    (hn : 377 ≤ n) (d : SeamInput T A B X P w S a v Y x Q y) (cuts : Cuts (ctxR T) P w S a L M R)
    (mid : S47.Short (ctxR T) 32 M) (loss : P=L++D) (side : P719a.SideBitC (ctxR T) D)
    (arm : S47.Short (ctxR T) 32 (L.drop i)) (hi : i≤b) (hb : b<L.length)
    {u : Wd m} (high : OccAt (ctxR T) 53 A b u) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨_,xl,_⟩ := seam_lengths T d cuts mid hn
  obtain ⟨t,ht⟩ := d.left
  exact factor_no_entry T ax ht.symm d.turn.max d.turn.root (S47h.compl_fracPower d.turn.compl)
    ⟨Q++y,by rw [d.split,List.append_assoc]⟩ (by omega) loss
    (FinWide.sideBit_short ax (by change 1≤10;decide) le_rfl side) arm hi hb high

theorem seam_no_entry_right {A B X P w S a v Y x Q y L M R D : Wd m} {i b : ℕ}
    (hn : 377 ≤ n) (d : SeamInput T A B X P w S a v Y x Q y) (cuts : Cuts (ctxR T) P w S a L M R)
    (mid : S47.Short (ctxR T) 32 M) (loss : S=D++R) (side : P719a.SideBitC (ctxR T) D)
    (arm : S47.Short (ctxR T) 32 ((winv (ctxR T).inv R).drop i)) (hi : i≤b) (hb : b<R.length)
    {u : Wd m} (high : OccAt (ctxR T) 53 (winv (ctxR T).inv B) b u) : False := by
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨_,_,yl⟩ := seam_lengths T d cuts mid hn
  obtain ⟨t,ht⟩ := d.right
  let inv := (ctxR T).inv
  have hW : winv inv B=winv inv S ++ winv inv y ++ winv inv t := by
    rw [← ht];simp only [winv_append]
  have yp : winv inv y <+: winv inv w := by
    rw [d.split,winv_append];exact List.prefix_append _ _
  have ls : winv inv S=winv inv R++winv inv D := by rw [loss,winv_append]
  have ds : S47.Short (ctxR T) 10 D := FinWide.sideBit_short ax (by change 1≤10;decide) le_rfl side
  apply factor_no_entry T ax hW (ax.maxOcc_winv d.turn.max) (ax.root_inv _ d.turn.root)
    (fracPower_winv inv (S47h.compl_fracPower d.turn.compl)) yp (by simp only [winv_length];omega) ls
    (LayLarge.short_winv T ax ds) arm hi (by rwa [winv_length]) high

theorem guard_entry_bound {W u v f : Wd m} {p b K t : ℕ} (ax : (ctxR T).Axioms)
    (guard : OccAt (ctxR T) 53 W p u) (occ : OccAt (ctxR T) 53 W b v)
    (hb : p<b) (hf : f ∈ (ctxR T).Root) (frac : FracPower f v)
    (short : S47.Short (ctxR T) t (win W (p+u.length) (K-(p+u.length))))
    (hend : b+v.length ≤ K) (hK : K ≤ W.length) : v.length < (11+t)*f.length := by
  obtain ⟨g,hg,fg,_⟩ := guard.root
  have overlap := guard.overlap ax occ hb hg fg hf frac
  rw [ctxR_τ] at overlap
  have minle := Nat.mul_le_mul_left 11 (Nat.min_le_right g.length f.length)
  have after := guard.lt_end ax (by change 11≤53;decide) occ hb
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

theorem seamInput_witnesses {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 377 ≤ n)
    {A' E B' X P w S a v Y x Q y : Wd m} (prod : Sp12C.ProdInst T (T.dec k) A' E B')
    (d : SeamInput T A' B' X P w S a v Y x Q y) :
    ∃ A ∈ (rankData T (tieCR T) (T.dec k)).Can, ∃ B ∈ (rankData T (tieCR T) (T.dec k)).Can,
      (T.dec k A B).A'=A' ∧ (T.dec k A B).D₃=E ∧ (T.dec k A B).B'=B' ∧
      SeamInput T A B X P w S a v Y x Q y := by
  obtain ⟨A,B,hA,hB,rfl,rfl,rfl⟩ := prod
  have comp := Final.comp_ih2 T (T.dec k) (by decide) (by omega)
  obtain ⟨_,ea,eb,_,_⟩ := T.ih10 k le_rfl A B (comp hA) (comp hB)
  have la : (T.dec k A B).A' <+: A := ⟨_,by conv_rhs => rw [ea];simp only [List.append_assoc]⟩
  have rb : (T.dec k A B).B' <:+ B := ⟨_,eb.symm⟩
  exact ⟨A,hA,B,hB,rfl,rfl,rfl,{d with left := d.left.trans la, right := d.right.trans rb}⟩

theorem passing_pair_guard {Z A G Y R R' P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (z : Z=G++Y++Y++R) (a : A=G++Y++Y++R') (pass : Passes (ctxR T) Y)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ G.length)
    (clear : ∀ W ∈ [Z,A], ∀ i v, OccAt (ctxR T) 53 W i v → i < G.length+2*Y.length →
      i+v.length ≤ G.length) : False := by
  obtain ⟨d,hd,pre,suf,e⟩ := pass.1
  let X := G++(Y++pre)++GapMid.pw d 10
  have py : 0 < Y.length := by
    have pos := ((hyps T (by omega) (by decide) (by omega)).1.root_primitive d hd).length_pos
    rw [← e];simp only [List.length_append,length_pw];omega
  have sx : (ctxR T).Sep (Y++pre) := by
    have hit : GapMid.pw d 10 <:+: Y := ⟨pre,suf,e⟩
    exact ⟨_,d,hd,⟨10,List.infix_refl _⟩,hit.trans (List.prefix_append _ _).isInfix,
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

theorem four_cells_guard {Z A G V R R' P u S : Wd m} {i : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (short : Short32 (ctxR T) V) (pass : Passes (ctxR T) (V.rotate i))
    (z : Z=G++GapMid.pw (V.rotate i) 4++R) (a : A=G++GapMid.pw (V.rotate i) 4++R')
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ G.length+(V.rotate i).length) : False := by
  let Y := V.rotate i
  have word : GapMid.pw Y 4=Y++Y++Y++Y := by simp [GapMid.pw,List.append_assoc]
  have spelled (J : Wd m) : G++GapMid.pw Y 4++J=(G++Y)++Y++Y++(Y++J) := by
    simp only [word,List.append_assoc]
  apply passing_pair_guard T spec odd hn (z.trans (spelled R)) (a.trans (spelled R')) pass scan can turn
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

theorem three_cells_guard {P u S D E Y R R' : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n) (pass : Passes (ctxR T) Y)
    (side : S47.Short (ctxR T) 10 D) (short : S47.Short (ctxR T) 32 (E++Y++Y++Y))
    (scan : (P++u++D++E++Y++Y++Y)++R ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : (P++u++D++E++Y++Y++Y)++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) ((P++u++D++E++Y++Y++Y)++R) P u S) : False := by
  let G := P++u++D++E
  let B := G++Y++Y++Y
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have yp : 0<Y.length := by
    obtain ⟨d,hd,hit⟩ := pass.1
    have dp := (ax.root_primitive _ hd).length_pos
    have := hit.length_le
    rw [length_pw] at this
    omega
  have leG : P.length+u.length ≤ G.length := by simp [G,List.length_append]
  have lenB : B.length=G.length+3*Y.length := by simp only [B,List.length_append];omega
  have hcommon : (ctxR T).LongOcc 53 (B++R) P u S := turn.1
  obtain ⟨S',hB'⟩ := L519.longOcc_common_prefix (R':=R') hcommon (by omega)
  apply passing_pair_guard T spec odd hn (Z:=B++R) (A:=B++R') (G:=G) (R:=Y++R) (R':=Y++R')
    (by simp only [B,List.append_assoc]) (by simp only [B,List.append_assoc]) pass scan can turn (by omega)
  intro W hw b v hv lt
  obtain ⟨J,eq,guard⟩ : ∃ J, W=B++J ∧ OccAt (ctxR T) 53 W P.length u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨R,rfl,P,S,hcommon,rfl⟩
    · exact ⟨R',rfl,P,S',hB',rfl⟩
  by_cases early : b < P.length
  · have ord := hv.lt_end ax (by change 11≤53;decide) guard early
    omega
  by_cases atP : b=P.length
  · subst b; have same := hv.unique guard;rw [same];exact leG
  obtain ⟨c,hc,fc,big⟩ := hv.root
  by_cases past : B.length ≤ b+v.length
  · have l : (G++Y++Y).length=G.length+2*Y.length := by simp only [List.length_append];omega
    have sub := win_sub W (i:=b) (l:=v.length) (j:=(G++Y++Y).length) (m:=Y.length)
      (by omega) (by omega) hv.end_le
    have wy := win_of_eq (P:=G++Y++Y) (w:=Y) (S:=J) eq
    rw [wy,hv.win] at sub
    exact False.elim (pass.2 _ hc (S47.frac_sub fc sub))
  have winEq : win W (P.length+u.length) (B.length-(P.length+u.length))=D++(E++Y++Y++Y) := by
    have e : B=(P++u)++(D++(E++Y++Y++Y)) := by simp only [B,G,List.append_assoc]
    have l : B.length-(P.length+u.length)=(D++(E++Y++Y++Y)).length := by rw [e];simp only [List.length_append];omega
    rw [l,← List.length_append]
    apply win_of_eq (S:=J)
    rw [eq,e]
  have small := guard_entry_bound T ax guard hv (by omega) hc fc
    (K:=B.length) (winEq ▸ side.append short) (by omega) (by rw [eq];simp)
  omega

theorem common_prefix_four {X A V L P u S : Wd m} {i cut : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (short : Short32 (ctxR T) V) (pass : Passes (ctxR T) (V.rotate i))
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-115))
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
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n) (short : Short32 (ctxR T) V)
    (pass : Passes (ctxR T) (V.rotate i)) (prod : ProdInst T (T.dec k) A' E B')
    (anc : Anchor11 T A' E B' X L M R) (st : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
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
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (short : Short32 (ctxR T) V) (pass : Passes (ctxR T) (V.rotate i))
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : B∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) X P u S) (rx : R <:+ X) (rb : R <:+ B)
    (afterGuard : S.length≤cut) (bound : cut≤R.length) :
    CellCap (V.rotate i) (R.take (R.length-cut)) 3 := by
  let inv := (ctxR T).inv
  let Y := V.rotate i
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have sc := GapMid.scan_winv_ctxR T (by omega) (by decide) (by omega) scan
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74 ≤n;linarith) scan
  have tr : Turned T (tieCR T) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax turn.1,by rw [winv_length];exact (GapMid.turned_winv T (by decide) (by omega) H turn.1).mp turn.2⟩
  have ci : winv inv B∈(rankData T (tieCR T) (T.dec k)).Can := by
    obtain ⟨W,rfl⟩ := can
    rw [show inv=(ctxR T).inv from rfl,ctxR_winv]
    exact ⟨FreeGroup.invRev W,R557.Floor.N37.W.N37.S.Final.comp_ih7 T (T.dec k) (by decide) (by omega) odd spec W⟩
  have revShort : Short32 (ctxR T) (winv inv Y) := by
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

theorem raw_four_bounds {A' E B' V X L M R C D F : Wd m} {i s e pp qq : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (short : Short32 (ctxR T) V) (pass : Passes (ctxR T) (V.rotate i))
    (prod : ProdInst T (T.dec k) A' E B') (anc : Anchor11 T A' E B' X L M R)
    (st : Align.StretchE T (tieCR T) X L M C s e pp qq D F)
    (right : CoreWide.RightS T X L M pp qq) :
    CellCap (V.rotate i) (seg L pp qq) 3 ∧
    CellCap (V.rotate i) (seg R (pp-(L.length+M.length)) (qq-(L.length+M.length))) 3 := by
  let Y := V.rotate i
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have yp : 0<Y.length := by
    obtain ⟨c,hc,sub⟩ := pass.1
    have p := (ax.root_primitive c hc).length_pos
    have le := sub.length_le
    rw [length_pw] at le
    change 0<(V.rotate i).length
    omega
  have positive : 0 < (GapMid.pw Y 4).length := by rw [length_pw];omega
  have first : Y <:+: GapMid.pw Y 4 := by
    simpa [GapMid.pw,List.append_assoc] using (List.prefix_append Y (Y++Y++Y)).isInfix
  have pq := st.1.2.2.1
  have qx := st.1.2.2.2.1
  let h := L.length+M.length
  have old : X=L++M++R := anc.2.2.1
  have lenX : X.length=h+R.length := by rw [old];simp only [h,List.length_append]
  constructor
  · intro hit
    change GapMid.pw Y 4 <:+: seg L pp qq at hit
    have len := hit.length_le
    simp only [seg,List.length_drop,List.length_take] at len
    have cap := physical_left_four T spec odd hn short pass prod anc st (by omega) (by omega)
    apply cap
    have sub : seg L pp qq <:+: L.drop pp := by
      unfold seg
      rw [List.drop_take]
      exact (List.take_prefix ..).isInfix
    exact hit.trans sub
  · intro hit
    change GapMid.pw Y 4 <:+: seg R (pp-h) (qq-h) at hit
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
    have cap := common_suffix_four T (cut:=X.length-qq) spec odd hn short pass anc.1 can turn rx rb
      (by omega) (by omega)
    apply cap
    have cut : R.length-(X.length-qq)=qq-h := by omega
    rw [cut]
    exact hit.trans (List.drop_suffix ..).isInfix

theorem anchored_three_bound {P u S D U J J' Y : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (pass : Passes (ctxR T) Y) (side : S47.Short (ctxR T) 10 D) (short : S47.Short (ctxR T) 32 U)
    (scan : P++u++D++U++J ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : P++u++D++U++J' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) (P++u++D++U++J) P u S) : CellCap Y U 2 := by
  rintro ⟨E,F,eq⟩
  have e : U=E++Y++Y++Y++F := by simpa only [GapMid.pw,List.replicate_succ,List.replicate_zero,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using eq.symm
  have w (K : Wd m) : P++u++D++U++K=(P++u++D++E++Y++Y++Y)++(F++K) := by
    conv_lhs => rw [e]
    simp only [List.append_assoc]
  have sh : S47.Short (ctxR T) 32 (E++Y++Y++Y) := by
    intro c hc z sub f
    have h := short c hc z (sub.trans (show E++Y++Y++Y <:+: U by rw [e];exact List.infix_append_left)) f
    omega
  rw [w] at scan can turn
  exact three_cells_guard T spec odd hn pass side sh scan can turn

theorem opposite_no_entry {X G F Y R u : Wd m} {b : ℕ}
    (eq : X=G++F++Y++R) (short : S47.Short (ctxR T) 32 (F++Y))
    (pass : Passes (ctxR T) Y) (start : G.length ≤ b)
    (stop : b ≤ G.length+F.length) (oc : OccAt (ctxR T) 53 X b u) : False := by
  obtain ⟨c,hc,fc,big⟩ := oc.root
  have ends := oc.end_le
  have eq' : X=G++(F++Y)++R := by simpa only [List.append_assoc] using eq
  have len : G.length+(F++Y).length ≤ X.length := by rw [eq'];simp
  by_cases far : G.length+F.length+Y.length ≤ b+u.length
  · have sub := win_sub X (i:=b) (l:=u.length) (j:=(G++F).length) (m:=Y.length)
      (by simpa using stop) (by simpa using far) ends
    rw [oc.win,win_of_eq eq] at sub
    exact pass.2 c hc (S47.frac_sub fc sub)
  · have sub := win_sub X (i:=G.length) (l:=(F++Y).length) (j:=b) (m:=u.length)
      start (by simp only [List.length_append];omega) len
    rw [oc.win,win_of_eq eq'] at sub
    have := short c hc u sub fc
    omega

theorem clipped_three {Z A G Y R R' P u S : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (z : Z=G++Y++Y++Y++R) (a : A=G++Y++Y++Y++R') (pass : Passes (ctxR T) Y)
    (scan : Z ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : A ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (before : P.length ≤ (G++Y).length)
    (inward : ∀ W ∈ [Z,A], ∀ b v, G.length ≤ b → b < (G++Y++Y++Y).length →
      OccAt (ctxR T) 53 W b v → False) : False := by
  apply passing_pair_guard T spec odd hn (G:=G++Y) z a pass scan can turn before
  intro W hw b v oc early
  have cut : b < (G++Y++Y++Y).length := by simp only [List.length_append] at early ⊢;omega
  by_cases inside : G.length ≤ b
  · exact (inward W hw b v inside cut oc).elim
  obtain ⟨J,word⟩ : ∃ J, W=G++Y++Y++Y++J := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_,z⟩
    · exact ⟨_,a⟩
  by_contra! beyond
  have sub := win_sub W (i:=b) (l:=v.length) (j:=G.length) (m:=Y.length)
    (by omega) (by rw [List.length_append] at beyond;omega) oc.end_le
  have eq : W=G++Y++(Y++Y++J) := by simpa only [List.append_assoc] using word
  rw [oc.win,win_of_eq eq] at sub
  obtain ⟨c,hc,fc,_⟩ := oc.root
  exact pass.2 c hc (S47.frac_sub fc sub)

theorem anchored_two {P u S D E Y R R' : Wd m}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377 ≤ n)
    (pass : Passes (ctxR T) Y) (side : S47.Short (ctxR T) 10 D)
    (short : S47.Short (ctxR T) 32 (E++Y++Y))
    (scan : (P++u++D++E++Y++Y)++R ∈ S47.SCan (ctxR T) ((n:ℚ)-115))
    (can : (P++u++D++E++Y++Y)++R' ∈ (rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) ((P++u++D++E++Y++Y)++R) P u S)
    (inward : ∀ J ∈ [R,R'], ∀ b v, (P++u++D).length ≤ b → b < (P++u++D++E++Y++Y).length →
      OccAt (ctxR T) 53 ((P++u++D++E++Y++Y)++J) b v → False) : False := by
  let G := P++u++D++E
  let B := G++Y++Y
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have yp : 0 < Y.length := by
    obtain ⟨c,hc,h⟩ := pass.1
    have := (ax.root_primitive c hc).length_pos
    have le := h.length_le
    rw [length_pw] at le
    omega
  have gs : G.length=P.length+u.length+D.length+E.length := by simp [G,Nat.add_assoc]
  have bs : B.length=G.length+2*Y.length := by simp only [B,List.length_append];omega
  have hcommon : (ctxR T).LongOcc 53 (B++R) P u S := turn.1
  obtain ⟨S',guard'⟩ := L519.longOcc_common_prefix (R':=R') hcommon (by omega)
  apply passing_pair_guard T spec odd hn (Z:=B++R) (A:=B++R') (G:=G) rfl rfl pass scan can turn (by omega)
  intro W hw b v oc early
  obtain ⟨J,hJ,eq,guard⟩ : ∃ J ∈ [R,R'], W=B++J ∧ OccAt (ctxR T) 53 W P.length u := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨R,by simp,rfl,P,S,hcommon,rfl⟩
    · exact ⟨R',by simp,rfl,P,S',guard',rfl⟩
  by_cases inside : (P++u++D).length ≤ b
  · exact (inward J hJ b v inside (by change b<B.length;omega) (eq ▸ oc)).elim
  have left : b < G.length := by simp only [List.length_append] at inside;omega
  by_cases pre : b < P.length
  · have := oc.lt_end ax (by change 11≤53;decide) guard pre
    omega
  by_cases same : b=P.length
  · subst b
    rw [oc.unique guard]
    omega
  obtain ⟨c,hc,fc,big⟩ := oc.root
  by_cases far : B.length ≤ b+v.length
  · have sub := win_sub W (i:=b) (l:=v.length) (j:=G.length) (m:=Y.length)
      (by omega) (by omega) oc.end_le
    have word : W=G++Y++(Y++J) := by simpa only [B,List.append_assoc] using eq
    rw [oc.win,win_of_eq word] at sub
    exact (pass.2 c hc (S47.frac_sub fc sub)).elim
  have w : W=(P++u)++(D++(E++Y++Y))++J := by simpa only [B,G,List.append_assoc] using eq
  have ew := win_of_eq w
  rw [List.length_append] at ew
  have size : B.length-(P.length+u.length)=(D++(E++Y++Y)).length := by
    simp only [List.length_append];omega
  have bound := guard_entry_bound T ax guard oc (by omega) hc fc (K:=B.length) (t:=42)
    (by rw [size,ew];exact side.append short) (by omega) (by rw [eq];simp)
  omega

theorem arm_caps {Z A G W P u S D Y : Wd m} {e : ℕ}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (pass : Passes (ctxR T) Y) (short : S47.Short (ctxR T) 32 W)
    (scan : Z∈S47.SCan (ctxR T) ((n:ℚ)-115)) (can : A∈(rankData T (tieCR T) (T.dec k)).Can)
    (turn : Turned T (tieCR T) Z P u S) (zx : G++W <+: Z) (ax : G++W <+: A)
    (before : P.length≤G.length) (anch : e=0 → G=P++u++D ∧ S47.Short (ctxR T) 10 D)
    (flag : e≤1) (three : CellCap Y W 3) :
    CellCap Y W (2+e) ∧
    ((∀ X∈[Z,A], ∀ b v, G.length≤b → b<G.length+W.length → OccAt (ctxR T) 53 X b v → False) →
      CellCap Y W (1+e)) := by
  obtain ⟨J,ez⟩ := zx
  obtain ⟨K,ea⟩ := ax
  rw [←ez] at scan turn
  rw [←ea] at can
  constructor
  · by_cases off : e=0
    · obtain ⟨rfl,side⟩ := anch off
      simpa only [off,Nat.add_zero] using anchored_three_bound T spec odd hn pass side short scan can turn
    · simpa only [show e=1 by omega] using three
  intro no hit
  obtain ⟨l,r,er⟩ := hit
  have limit {p : ℕ} (hp : p≤W.length) {b : ℕ} {v : Wd m} {X : Wd m} (hx : X∈[Z,A])
      (start : G.length≤b) (stop : b<G.length+p) (oc : OccAt (ctxR T) 53 X b v) : False :=
    no X hx b v start (by omega) oc
  by_cases off : e=0
  · have ww : W=l++Y++Y++r := by simpa [off,GapMid.pw,List.append_assoc] using er.symm
    have sh : S47.Short (ctxR T) 32 (l++Y++Y) :=
      fun c hc z hz f => short c hc z (hz.trans (ww ▸ (List.prefix_append _ _).isInfix)) f
    have eq (H : Wd m) : G++W++H=G++l++Y++Y++(r++H) := by rw [ww]; simp only [List.append_assoc]
    obtain ⟨eg,side⟩ := anch off
    rw [eq,eg] at scan can turn
    apply anchored_two T spec odd hn pass side sh scan can turn
    intro H mem b v lo hi oc
    obtain rfl | rfl : H=r++J ∨ H=r++K := by simpa using mem
    all_goals
      rw [←eg,←eq] at oc
      rw [←eg] at lo hi
      have len := congrArg List.length ww
      simp only [List.length_append] at len hi
      first
      | rw [ez] at oc; exact no Z (by simp) b v lo (by omega) oc
      | rw [ea] at oc; exact no A (by simp) b v lo (by omega) oc
  · have ww : W=l++Y++Y++Y++r := by simpa [show e=1 by omega,GapMid.pw,List.append_assoc] using er.symm
    have eq (H : Wd m) : G++W++H=(G++l)++Y++Y++Y++(r++H) := by rw [ww];simp only [List.append_assoc]
    apply clipped_three T spec odd hn (Z:=Z) (A:=A) (ez.symm.trans (eq J)) (ea.symm.trans (eq K)) pass
      (ez ▸ scan) (ea ▸ can) (ez ▸ turn) (by simp only [List.length_append];omega)
    intro X hx b v left right oc
    have len := congrArg List.length ww
    simp only [List.length_append] at len left right
    exact no X hx b v (by omega) (by omega) oc

def Outer (X : Wd m) (base : ℕ) : Prop :=
  ∃ P u S D, Turned T (tieCR T) X P u S ∧ S47.Short (ctxR T) 10 D ∧
    P++u++D <+: X ∧ (P++u++D).length=base

theorem outer_left {X L M C D F : Wd m} {s e p q : ℕ} (hn : 377≤n)
    (st : Align.StretchE T (tieCR T) X L M C s e p q D F) (live : p<L.length) (pos : p<q) :
    Outer T X p := by
  obtain ⟨P,u,S,I,tr,side,len,spell⟩ := left_guard_cut T st live pos
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  exact ⟨P,u,S,I,tr,FinWide.sideBit_short ax (by change 1≤10;decide) le_rfl (Or.inr ⟨I,side,List.infix_refl _⟩),
    ⟨X.drop p,by
      conv_rhs => rw [tr.1.1,spell]
      simp only [List.append_assoc]⟩,by simpa only [List.length_append] using len⟩

theorem outer_right {X L M Y : Wd m} {p q : ℕ} (hn : 377≤n)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-115)) (guard : CoreWide.RightS T X L M p q)
    (live : L.length+M.length<q) (pos : p<q) (pass : Passes (ctxR T) Y) (hit : Y <:+: seg X p q) :
    Outer T (winv (ctxR T).inv X) (X.length-q) := by
  obtain ⟨P,u,S,tr,after,side⟩ := right_guard_cut T guard live pos pass hit
  let inv := (ctxR T).inv
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have H := GapMid.wordHyp_Z T (by decide) (by change (n:ℚ)-115+74 ≤n;linarith) scan
  have tr' : Turned T (tieCR T) (winv inv X) (winv inv S) (winv inv u) (winv inv P) :=
    ⟨longOcc_winv ax tr.1,by rw [winv_length];exact (GapMid.turned_winv T (by decide) (by omega) H tr.1).mp tr.2⟩
  have len := congrArg List.length tr.1.1
  simp only [List.length_append] at len
  let D := seg X q P.length
  have dl : D.length=P.length-q := length_seg X after (by omega)
  have ds : S47.Short (ctxR T) 10 D := FinWide.sideBit_short ax (by change 1≤10;decide) le_rfl side
  have eq := GapMid.split3 X after (by omega : P.length≤X.length)
  have drop : X.drop P.length=u++S := by conv_lhs => rw [tr.1.1,List.append_assoc,List.drop_left]
  rw [drop] at eq
  exact ⟨_,_,_,winv inv D,tr',LayLarge.short_winv T ax ds,⟨winv inv (X.take q),by
    conv_rhs => rw [eq]
    simp only [D,inv,winv_append,List.append_assoc]⟩,by simp only [List.length_append,winv_length];omega⟩

def NoEntry (X G W : Wd m) : Prop := ∀ b v, G.length≤b → b<G.length+W.length →
  OccAt (ctxR T) 53 X b v → False

theorem opposite_entry {X G W M R Z Y : Wd m} (eq : X=G++W++M++R++Z)
    (sh : S47.Short (ctxR T) 32 (W++M++R)) (pass : Passes (ctxR T) Y) (hit : Y <:+: R) :
    NoEntry T X G W := by
  obtain ⟨l,r,er⟩ := hit
  have ec : X=G++(W++M++l)++Y++(r++Z) := by rw [eq,←er];simp only [List.append_assoc]
  have sub : (W++M++l)++Y <:+: W++M++R := by
    rw [←er];exact ⟨[],r,by simp only [List.nil_append,List.append_assoc]⟩
  intro b v start stop oc
  exact opposite_no_entry T ec (fun c hc u hu f => sh c hc u (hu.trans sub) f) pass start
    (by simp only [List.length_append];omega) oc

theorem factor_bounds {X G W Y : Wd m} {base e gain : ℕ} {other : Prop}
    (spec : T.toTower.RelSpecUpTo k) (odd : n%2=1) (hn : 377≤n)
    (pass : Passes (ctxR T) Y) (sh : S47.Short (ctxR T) 32 W)
    (scan : X∈S47.SCan (ctxR T) ((n:ℚ)-115)) (common : G++W <+: X)
    (flag : e≤1) (gb : gain≤1) (three : CellCap Y W 3)
    (outer : Y <:+: W → Outer T X base ∧ base≤G.length ∧ (e=0 → G.length=base))
    (factor : ∃ A∈(rankData T (tieCR T) (T.dec k)).Can, G++W <+: A)
    (improve : Y <:+: W → other → gain=1 → NoEntry T X G W ∧
      ∃ A∈(rankData T (tieCR T) (T.dec k)).Can, G++W <+: A ∧ NoEntry T A G W) :
    CellCap Y W (2+e) ∧ (Y <:+: W → other → CellCap Y W (2+e-gain)) := by
  by_cases hit : Y <:+: W
  · obtain ⟨⟨P,u,S,D,tr,ds,prf,plen⟩,ge,anchor⟩ := outer hit
    have gg := (List.prefix_append G W).trans common
    have before : P.length≤G.length := by simp only [List.length_append] at plen;omega
    have ea (off : e=0) : G=P++u++D ∧ S47.Short (ctxR T) 10 D := by
      have len := (anchor off).trans plen.symm
      exact ⟨(List.prefix_iff_eq_take.mp gg).trans (by rw [len,←List.prefix_iff_eq_take.mp prf]),ds⟩
    obtain ⟨A,can,pre⟩ := factor
    have basecap := (arm_caps T spec odd hn pass sh scan can tr common pre before ea flag three).1
    refine ⟨basecap,fun _ both => ?_⟩
    by_cases g : gain=0
    · simpa only [g,Nat.sub_zero] using basecap
    obtain ⟨direct,B,bc,bp,input⟩ := improve hit both (by omega)
    have better := (arm_caps T spec odd hn pass sh scan bc tr common bp before ea flag three).2
      (by intro Z hz;rcases (by simpa using hz : Z=X ∨ Z=B) with rfl|rfl;exact direct;exact input)
    simpa only [show 2+e-gain=1+e by omega] using better
  · refine ⟨?_,fun h => (hit h).elim⟩
    intro h
    have pre : Y <+: GapMid.pw Y (2+e+1) := by simpa [GapMid.pw] using (TowerFull.pow_prefix_le (a:=Y) (by omega : 1≤2+e+1))
    exact hit (pre.isInfix.trans h)

end BurnsideOdd.PreparedLayout
