import BurnsideOdd.TightWideD

namespace BurnsideOdd.TwoWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem winv_w0 (inv : Fin m × Bool → Fin m × Bool) (a₀ a₁ : Wd m) (t : ℕ) :
    winv inv (w0 a₀ a₁ t) = GapMid.pw (winv inv a₀ ++ winv inv a₁) t ++ winv inv a₀ := by
  change winv inv (GapMid.pw (a₀ ++ a₁) t ++ a₀) = _
  rw [winv_append, GapMid.pw, winv_pow, winv_append, GapMid.pw, pow_append_comm]

theorem patD_invA (ax : (ctxR T).Axioms) {V a₀ a₁ G : Wd m} {kr : ℕ}
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ) :
    PatD (ctxR T) (winv (ctxR T).inv (G ++ w0 a₀ a₁ τ)) (winv (ctxR T).inv (w0 a₀ a₁ τ))
      (winv (ctxR T).inv G) (winv (ctxR T).inv a₀ ++ winv (ctxR T).inv a₁) ∧
    (List.replicate τ (winv (ctxR T).inv a₀ ++ winv (ctxR T).inv a₁)).flatten <+:
      winv (ctxR T).inv (w0 a₀ a₁ τ) := by
  have D := Loc4.patD_rotV T ax nr data
  have Di := Loc4.patD_inv T ax D
  have pre : (List.replicate τ (winv (ctxR T).inv a₀ ++ winv (ctxR T).inv a₁)).flatten <+:
      winv (ctxR T).inv (w0 a₀ a₁ τ) := by
    rw [winv_w0]; exact List.prefix_append _ _
  have root : winv (ctxR T).inv a₀ ++ winv (ctxR T).inv a₁ ∈ (ctxR T).Root := by
    have h := ax.root_inv _ data.1
    rw [winv_append] at h
    have h2 := ax.root_rotate _ h (winv (ctxR T).inv a₁).length
    rwa [List.rotate_append_length_eq] at h2
  refine ⟨⟨Di.eq, Di.prim, Di.notRoot, root, ?_⟩, pre⟩
  rw [ctxR_τ]; exact pre.isInfix

theorem pat3_eq (Y w : Wd m) : Pat Y w 3 = Y ++ Pat Y w 2 := by
  simp only [Pat, GapMid.pw_succ, List.append_assoc]

theorem no_wGaa (ax : (ctxR T).Axioms) (hτ : 5 ≤ τ) {V a₀ a₁ G c v : Wd m} {kr : ℕ}
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ)
    (hc : c ∈ (ctxR T).Root) (fc : FracPower c v) :
    ¬ (w0 a₀ a₁ τ ++ G ++ ((a₀++a₁) ++ (a₀++a₁)) <:+: v) := by
  intro hit
  let a := a₀++a₁
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  have rot : Y = w++G := data.2.2.2.1
  have prim := ax.root_primitive _ data.1
  have len : a₀.length < a.length := by
    have := List.length_pos_of_ne_nil data.2.1; simp only [a,List.length_append]; omega
  have py := S71.primitive_rotate nr.1 kr
  change Primitive Y at py
  rw [rot] at py
  have h46 (j : ℕ) := ax.cor_4_6 _ data.1 _ (ax.root_rotate _ hc j)
  by_cases nil : G=[]
  · subst G
    simp only [List.append_nil] at py hit
    exact tail_right prim (List.prefix_append _ _) len py (by omega : 4 ≤ τ) le_rfl
      (ax.root_primitive _ hc) h46 fc (by simpa only [w,a,w0,GapMid.pw,List.append_assoc] using hit)
  · exact lemma_7_6_2_list prim (List.prefix_append _ _) len (by omega : 2 ≤ τ) le_rfl nil
      (data.2.2.2.2.resolve_left nil) py h46 fc
      (by simpa only [w,a,w0,GapMid.pw,List.append_assoc] using hit)

open private no_left_tail from BurnsideOdd.SeamOv in
theorem no_bbGw (ax : (ctxR T).Axioms) (hτ : 5 ≤ τ) {V a₀ a₁ G c v : Wd m} {kr : ℕ}
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ)
    (hc : c ∈ (ctxR T).Root) (fc : FracPower c v) :
    ¬ ((a₁ ++ a₀) ++ (a₁ ++ a₀) ++ G ++ w0 a₀ a₁ τ <:+: v) :=
  no_left_tail ax (by omega) nr.1 data hc fc

theorem far_tails_inv (ax : (ctxR T).Axioms) (hτ : 5 ≤ τ)
    {Z' A' L' U W V a₀ a₁ G z : Wd m} {kr f : ℕ}
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr τ) (lz : L' <+: Z') (la : L' <+: A')
    (spell : Z' = U ++ Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ τ))
      (winv (ctxR T).inv (w0 a₀ a₁ τ)) 2 ++ W)
    (entry : f < U.length+(w0 a₀ a₁ τ).length)
    (cut : U.length+2*(V.rotate kr).length < L'.length)
    (reach : L'.length ≤ f+z.length) (occ : OccAt (ctxR T) (5*τ+3) A' f z) :
    U.length+(w0 a₀ a₁ τ).length < f+2*(a₀++a₁).length ∧
    L'.length < U.length+2*(V.rotate kr).length+2*(a₀++a₁).length := by
  let inv := (ctxR T).inv
  have hinv : ∀ x, inv (inv x) = x := ax.inv_inv
  let a := a₀++a₁
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let w' := winv inv w
  let G' := winv inv G
  let b' := winv inv a
  let a' := winv inv a₀ ++ winv inv a₁
  have rot : Y = w++G := data.2.2.2.1
  have ylen : Y.length = w.length+G.length := by
    simpa only [List.length_append] using congrArg List.length rot
  have lw' : w'.length = w.length := winv_length _ _
  have lG' : G'.length = G.length := winv_length _ _
  have lb' : b'.length = a.length := winv_length _ _
  have la' : a'.length = a.length := by simp only [a', a, winv_length, List.length_append]
  have display : Z' = U ++ w' ++ G' ++ w' ++ G' ++ w' ++ W := by
    rw [spell]
    simp only [Pat,GapMid.pw,List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.append_nil,winv_append,List.append_assoc,w',G',w]
    rfl
  obtain ⟨c,hc,fc,_⟩ := occ.root
  obtain ⟨P,S,ofr,ef⟩ := occ
  have get {P' H J : Wd m} (eq : Z' = P'++H++J) (lo : f ≤ P'.length)
      (hi : P'.length+H.length ≤ L'.length) : H <:+: z := by
    rw [← GapMid.seg_eq eq,← seg_pre_eq la lz hi]
    rw [← S71d.seg_eq ofr.1 ef.symm (by rw [ef] : f+z.length=P.length+z.length)]
    exact S71d.seg_sub A' lo (hi.trans reach)
  have hci : winv inv c ∈ (ctxR T).Root := ax.root_inv _ hc
  have fci : FracPower (winv inv c) (winv inv z) := fracPower_winv inv fc
  let rest := winv inv a₀ ++ GapMid.pw b' (τ-2)
  have back : w' = rest++b'++b' := by
    change winv inv (GapMid.pw a τ ++ a₀) = _
    rw [winv_append, GapMid.pw, winv_pow, show τ=(τ-2)+1+1 by omega, flatten_replicate_succ',
      flatten_replicate_succ']
    simp only [rest, b', GapMid.pw, List.append_assoc]
  have front : w' = (a'++a') ++ (GapMid.pw a' (τ-2) ++ winv inv a₀) := by
    change winv inv (w0 a₀ a₁ τ) = _
    rw [winv_w0, show τ=2+(τ-2) by omega, GapMid.pw_add]
    simp only [a', GapMid.pw, List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil, List.append_assoc, show 2 + (τ - 2) - 2 = τ - 2 by omega]
  have wl := congrArg List.length back
  simp only [List.length_append,lb'] at wl
  have wtl : τ*a.length ≤ w.length := by
    simp only [w, w0, List.length_append, GapMid.length_pw, a]; nlinarith
  have tw : (τ-2)*a.length + 2*a.length ≤ w.length := by
    have : (τ-2)*a.length + 2*a.length = τ*a.length := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  change f < U.length+w.length at entry
  change U.length+2*Y.length < L'.length at cut
  change U.length+w.length < f+2*a.length ∧ L'.length < U.length+2*Y.length+2*a.length
  constructor <;> by_contra! bad
  · have hit : b'++b'++G'++w' <:+: z := by
      apply get (P' := U++rest) (J := G'++w'++W)
      · calc Z' = U ++ (rest++b'++b') ++ G' ++ w' ++ G' ++ w' ++ W := by rw [← back]; exact display
             _ = _ := by simp only [List.append_assoc]
      · simp only [List.length_append]; omega
      · simp only [List.length_append,lb',lG',lw']; omega
    have hi := winv_inf inv hit
    have e : winv inv (b'++b'++G'++w') = w0 a₀ a₁ τ ++ G ++ ((a₀++a₁) ++ (a₀++a₁)) := by
      simp only [b',G',w',w,a,winv_append,winv_winv hinv,List.append_assoc]
    rw [e] at hi
    exact no_wGaa T ax hτ nr data hci fci hi
  · have hit : w'++G'++(a'++a') <:+: z := by
      apply get (P' := U++w'++G') (J := (GapMid.pw a' (τ-2) ++ winv inv a₀)++W)
      · calc Z' = U++w'++G'++w'++G'++((a'++a')++(GapMid.pw a' (τ-2) ++ winv inv a₀))++W := by
              rw [← front]; exact display
             _ = _ := by simp only [List.append_assoc]
      · simp only [List.length_append, lw', lG']; omega
      · simp only [List.length_append, lw', lG', la']; omega
    have hi := winv_inf inv hit
    have e : winv inv (w'++G'++(a'++a')) = (a₁ ++ a₀) ++ (a₁ ++ a₀) ++ G ++ w0 a₀ a₁ τ := by
      simp only [a',G',w',w,winv_append,winv_winv hinv,List.append_assoc]
    rw [e] at hi
    exact no_bbGw T ax hτ nr data hci fci hi

open private compare_three from BurnsideOdd.SpBroadD in
theorem exclude_three_right (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (hodd : n%2=1) (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {d : ℕ} (hd : 7*τ+4 ≤ d)
    {B Z R V a₀ a₁ G P u S E : Wd m} {kr x qq : ℕ}
    (can : B ∈ (rankData T (tieCR T) dec).Can) (rz : R <:+ Z) (rb : R <:+ B)
    (scan : Z ∈ S47.SCan (ctxR T) ((n : ℚ)-d))
    (nr : NonRoot T V) (ht : Tight T V) (data : R78Data T V a₀ a₁ G kr τ)
    (turn : Turned T (tieCR T) Z P u S) (side : SideBit T E)
    (old : S71d.seg Z qq P.length = E) (qP : qq ≤ P.length)
    (xe : x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length ≤ qq)
    (spell : S71d.seg Z x (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) =
      Pat (V.rotate kr) (w0 a₀ a₁ τ) 3)
    (period : FracPower (V.rotate kr) (S71d.seg Z x qq))
    (cutLo : x ≤ Z.length - R.length) (cutHi : Z.length - R.length < x + (w0 a₀ a₁ τ).length)
    (iso : ∀ f z, succOf S.length
        (TState.ofWord (ctxR T) (5*τ+3) (winv (ctxR T).inv B)).labels = some f →
      OccAt (ctxR T) (5*τ+3) (winv (ctxR T).inv B) f z →
      Z.length - (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) + (V.rotate kr).length < f →
      f < Z.length - (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) + (V.rotate kr).length +
        τ*(a₀++a₁).length →
      R.length ≤ f + z.length →
      Z.length - (x+(Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length) + (V.rotate kr).length +
        (w0 a₀ a₁ τ).length < f + 2*(a₀++a₁).length →
      x + (w0 a₀ a₁ τ).length < Z.length - R.length + 2*(a₀++a₁).length →
      ¬ (TState.ofWord (ctxR T) (5*τ+3) (winv (ctxR T).inv B)).EssNonIso (ctxR T) S.length f) :
    False := by
  let := fbOrd m
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have ax := K.ax
  let D := Loc4.patD_rotV T ax nr data
  obtain ⟨Di, pwi⟩ := patD_invA T ax nr data
  let inv := (ctxR T).inv
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  let Pt := Pat Y w 3
  let Pt2 := Pat Y w 2
  let Y' := winv inv (G ++ w)
  let w' := winv inv w
  let a' := winv inv a₀ ++ winv inv a₁
  have eqY : Y = w ++ G := D.eq
  have yl : Y.length = (V.rotate kr).length := rfl
  have pl : (Pat Y w 3).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length := rfl
  have wl0 : w.length = (w0 a₀ a₁ τ).length := rfl
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length turn.1.1; simpa only [List.length_append] using this
  have ypos : 0 < Y.length := D.ypos
  have wy : w.length ≤ Y.length := D.w_le
  have tw : τ*(a₀++a₁).length ≤ w.length := by have := D.t_le; rwa [ctxR_τ] at this
  have hPt : Pt.length = 3*Y.length + w.length := length_pat Y w 3
  have hPt2 : Pt2.length = 2*Y.length + w.length := length_pat Y w 2
  have lY' : Y'.length = Y.length := by
    simp only [Y', winv_length, List.length_append, eqY]; omega
  have lw' : w'.length = w.length := winv_length _ _
  have la' : a'.length = (a₀++a₁).length := by
    simp only [a', winv_length, List.length_append]
  change x + Pt.length ≤ qq at xe
  change S71d.seg Z x (x+Pt.length) = Pt at spell
  have full := eq_of_seg spell (by omega)
  let X₀ := Z.take x
  let F₀ := S71d.seg Z (x+Pt.length) P.length
  have hX₀ : X₀.length = x := by simp only [X₀, List.length_take]; omega
  have lF₀ : F₀.length = P.length - (x+Pt.length) := S71d.length_seg Z (by omega)
  have dropP : Z.drop P.length = u ++ S := by
    rw [turn.1.1, List.append_assoc, List.drop_left]
  have e1 : Z.drop (x+Pt.length) = F₀ ++ Z.drop P.length := by
    conv_lhs => rw [← List.take_append_drop P.length Z]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rfl
  have split : Z = X₀ ++ Pt ++ F₀ ++ (u ++ S) := by
    calc Z = Z.take x ++ Pt ++ Z.drop (x+Pt.length) := full
    _ = _ := by rw [e1, dropP]; simp only [X₀, List.append_assoc]
  have hP : P = X₀ ++ Pt ++ F₀ := by
    apply List.append_cancel_right (bs := u ++ S)
    calc P ++ (u ++ S) = P ++ u ++ S := (List.append_assoc ..).symm
    _ = Z := turn.1.1.symm
    _ = _ := split
  obtain ⟨Lz, hLz⟩ := rz
  have lLz : Lz.length = Z.length - R.length := by
    have := congrArg List.length hLz; simp only [List.length_append] at this; omega
  let X₁ := Y.drop (Lz.length - x)
  have hX₁ : X₁.length = x + Y.length - Lz.length := by
    simp only [X₁, List.length_drop]; omega
  have yy : Y ++ Pat Y w 2 = Y.take (Lz.length - x) ++ (X₁ ++ Pat Y w 2) := by
    simp only [X₁, ← List.append_assoc, List.take_append_drop]
  have split2 : Z = X₀ ++ Y.take (Lz.length - x) ++ (X₁ ++ Pt2 ++ F₀ ++ (u ++ S)) := by
    rw [split]
    change X₀ ++ Pat Y w 3 ++ F₀ ++ (u ++ S) = _
    rw [pat3_eq, yy]
    simp only [Pt2, List.append_assoc]
  have hR : R = X₁ ++ Pt2 ++ F₀ ++ (u ++ S) := by
    have h1 : Z.drop Lz.length = R := by rw [← hLz, List.drop_left]
    rw [← h1, split2, List.drop_left']
    simp only [List.length_append, hX₀, List.length_take]; omega
  obtain ⟨B₀, hB₀⟩ := rb
  have rx : R.length + x ≤ Z.length := by
    have := congrArg List.length hLz; simp only [List.length_append] at this; omega
  have hPt' : winv inv Pt = Pat Y' w' 3 := by
    have h1 := Loc4.winv_pat inv ax.inv_inv w G 3
    change winv inv (Pat Y w 3) = _
    rw [eqY, ← h1, winv_winv ax.inv_inv]
  have hPt2' : winv inv Pt2 = Pat Y' w' 2 := by
    have h1 := Loc4.winv_pat inv ax.inv_inv w G 2
    change winv inv (Pat Y w 2) = _
    rw [eqY, ← h1, winv_winv ax.inv_inv]
  let Fi := winv inv F₀ ++ Pat Y' w' 2 ++ winv inv X₁
  have winvR : winv inv R = winv inv S ++ winv inv u ++ Fi := by
    rw [hR]; simp only [Fi, winv_append, hPt2', List.append_assoc]
  have winvZ : winv inv Z = (winv inv S ++ winv inv u ++ Fi) ++ winv inv Lz := by
    rw [← hLz, winv_append, winvR]
  have winvB : winv inv B = (winv inv S ++ winv inv u ++ Fi) ++ winv inv B₀ := by
    rw [← hB₀, winv_append, winvR]
  have winvZ3 : winv inv Z = (winv inv S ++ winv inv u ++ winv inv F₀) ++ Pat Y' w' 3 ++
      winv inv X₀ := by
    conv_lhs => rw [split]
    simp only [winv_append, hPt', List.append_assoc]
  have lPre : (winv inv S ++ winv inv u ++ winv inv F₀).length = Z.length - (x+Pt.length) := by
    simp only [List.length_append, winv_length, lF₀]; omega
  have lQ : (winv inv S ++ winv inv u ++ Fi).length = R.length := by
    rw [← winvR, winv_length]
  have hκ : ((n : ℚ)-d)+((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HB,fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn can
  have HZi := L510.wordHyp_winv ax (ctxR_can_winv T) HZ
  have HBi := L510.wordHyp_winv ax (ctxR_can_winv T) HB
  change (ctxR T).WordHyp _ (winv inv Z) at HZi
  change (ctxR T).WordHyp _ (winv inv B) at HBi
  rw [winvZ] at HZi
  rw [winvB] at HBi
  have hu : (ctxR T).LongOcc (5*τ+3) ((winv inv S ++ winv inv u ++ Fi) ++ winv inv Lz)
      (winv inv S) (winv inv u) (Fi ++ winv inv Lz) := by
    have h := RankR.longOcc_winv ax turn.1
    change (ctxR T).LongOcc _ (winv inv Z) (winv inv S) (winv inv u) (winv inv P) at h
    rw [winvZ] at h
    have ep : winv inv P = Fi ++ winv inv Lz := by
      have h2 : P ++ (u ++ S) = Lz ++ R := by rw [hLz, ← List.append_assoc]; exact turn.1.1.symm
      rw [hR] at h2
      have h3 : P = Lz ++ (X₁ ++ Pt2 ++ F₀) := by
        apply List.append_cancel_right (bs := u ++ S)
        rw [h2]; simp only [List.append_assoc]
      rw [h3]; simp only [Fi, winv_append, hPt2', List.append_assoc]
    rw [ep] at h
    exact h
  have noZ : ∀ i v, OccAt (ctxR T) (5*τ+3) (winv inv Z) i v →
      i + v.length + x ≤ Z.length → (winv inv S).length < i → False := by
    intro i v hv hi hs
    have hve := hv.end_le
    have h0 := occAt_of_winv ax hv
    rw [winv_length] at hve
    rw [winv_length] at hs
    exact CoreBroad.no_earlier T ax nr ht turn.1 side old period h0 (by omega)
      (by rw [winv_length]; omega)
  have key := compare_three T hτ hn Di
    (Pre := winv inv S ++ winv inv u ++ winv inv F₀) (X := winv inv X₁)
    (P := winv inv S) (u := winv inv u) (F := Fi) (R := winv inv Lz) (R' := winv inv B₀)
    (by simp only [Fi, List.append_assoc] <;> rfl)
    (by simp only [List.length_append]; omega)
    HZi HBi hu (by
      intro i v hv hlo hhi
      rw [← winvZ] at hv
      have hve := hv.end_le
      rw [lQ] at hhi
      exact noZ i v hv (by have := rx; omega) hlo)
    (by
      intro J hj f z sf hz lo hi reaches
      rw [lPre, lY'] at lo hi
      rw [la'] at hi
      rw [lQ] at reaches
      rcases hj with rfl | rfl
      · rw [← winvZ] at hz
        intro _
        by_cases ends : f + z.length + x ≤ Z.length
        · exact noZ f z hz ends (by
            simp only [winv_length]; omega)
        · have far := Inert.occ_rightK ax Di winvZ3 hz (by rw [lPre]; omega) (by
            rw [lPre, length_pat, lY', lw']; omega)
          rw [lPre, lY', lw', ctxR_τ, la'] at far
          omega
      · rw [← winvB] at sf hz ⊢
        rw [winv_length] at sf ⊢
        have lzR : winv inv R <+: winv inv Z := ⟨winv inv Lz, by rw [winvZ, winvR]⟩
        have laR : winv inv R <+: winv inv B := ⟨winv inv B₀, by rw [winvB, winvR]⟩
        have sp : winv inv Z = (winv inv S ++ winv inv u ++ winv inv F₀ ++ Y') ++
            Pat Y' w' 2 ++ winv inv X₀ := by
          rw [winvZ3, pat3_eq]; simp only [List.append_assoc]
        have lR : (winv inv R).length = R.length := winv_length _ _
        have lU : (winv inv S ++ winv inv u ++ winv inv F₀ ++ Y').length =
            Z.length - (x+Pt.length) + Y.length := by
          rw [List.length_append, lPre, lY']
        have ft := far_tails_inv T ax hτ nr data lzR laR sp (by rw [lU]; omega)
          (by rw [lU, lR]; omega) (by rw [lR]; exact reaches) hz
        rw [lU, lR] at ft
        have hq : Z.length - (x+Pt.length) + (x + Pt.length) = Z.length :=
          Nat.sub_add_cancel (by omega)
        have hr : Z.length - R.length + R.length = Z.length := Nat.sub_add_cancel (by omega)
        exact iso f z sf hz lo hi reaches
          (by change Z.length - (x+Pt.length) + Y.length + w.length < f + 2*(a₀++a₁).length
              omega)
          (by change x + w.length < Z.length - R.length + 2*(a₀++a₁).length
              omega))
    pwi
  have h2n : 2 ≤ (ctxR T).n := by rw [ctxR_n]; omega
  have m₁ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HZ turn.1
  have hlZ : (ctxR T).LongOcc (5*τ+3) (Lz ++ R) P u S := by
    rw [hLz]; exact turn.1
  obtain ⟨PB,hPB,_⟩ := L510.longOcc_common_suffix (L' := B₀) ax hlZ (by
    have : Lz.length ≤ x + Y.length := by omega
    have yl : Y.length ≤ Pt.length := by omega
    omega)
  rw [hB₀] at hPB
  have m₂ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HB hPB
  change _ ↔ _ ∈ (ctxR T).canCfgW _ _ _ ((ctxR T).tieC _ _ _ (winv inv Z)) (winv inv Z) at m₁
  change _ ↔ _ ∈ (ctxR T).canCfgW _ _ _ ((ctxR T).tieC _ _ _ (winv inv B)) (winv inv B) at m₂
  rw [winvZ] at m₁
  rw [winvB] at m₂
  have h1 := m₁.mp turn.2
  rw [← winv_length inv S] at h1
  have h2 := key.mp h1
  rw [winv_length] at h2
  have h3 := m₂.mpr h2
  change PB.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T B) B at h3
  rw [fix] at h3
  exact List.not_mem_nil h3

variable (dec : Wd m → Wd m → Dec10 m)

end BurnsideOdd.TwoWide
