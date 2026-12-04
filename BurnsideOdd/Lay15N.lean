import BurnsideOdd.Lay15M

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide BurnsideOdd.TwoWide
  BurnsideOdd.FinWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 3200000 in
theorem coreTerm_false (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (hτ : 5 ≤ τ)
    (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq K : ℕ}
    {S₀ S₁ U W P Q : Wd m}
    (win : WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W)
    (sR : SeamZR T A' B' Z L M R) (tight : Tight T V)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (word : Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) K ++ Q)
    {i jc : ℕ} (hiK : i + 1 ≤ K) (hjK : jc + 4 ≤ K) (lo1 : s₁ ≤ P.length + i*V.length)
    (hi1 : P.length + (i+1)*V.length + (w0 a₀ a₁ τ).length ≤ s₂)
    (mj : P.length + jc*V.length < s₂) (mj' : s₂ ≤ P.length + (jc+1)*V.length)
    (oldEnd0 : P.length + jc*V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length ≤
      s₀ + S₀.length + (qq - pp))
    (hwin : P.length + jc*V.length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length ≤
      q0 T dec A' E B' L₁ + τ*V.length)
    (farLc : s₀ + S₀.length + 2*V.length ≤ P.length + jc*V.length)
    (farLq : q0 T dec A' E B' L₁ + 2*V.length ≤ P.length + jc*V.length)
    (hq1 : q0 T dec A' E B' L₁ ≤ s₁) (h1 : s₀ + S₀.length < s₁) : False := by
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have hd : 7*τ+4 ≤ 11*τ+5 := by omega
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have ejc : (jc+1)*V.length = jc*V.length + V.length := by ring
  have l4' := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 4
  have eqY : V.rotate kr = w0 a₀ a₁ τ ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have l1 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 1
  have l3 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 3
  have lK := length_pat (V.rotate kr) (w0 a₀ a₁ τ) K
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have noFour : ¬ Pat (V.rotate kr) (w0 a₀ a₁ τ) 3 <:+: M :=
    midPieceBudget_holds T hC (by omega) M form V fw.2.1 a₀ a₁ G kr τ fw.2.2.1 M
      (List.infix_refl _)
  have bS := CoreWider.old_le_s3 T stE.1
  obtain ⟨Ps, xs, ts, ws, Ss, ys, as, vs, Ys, Qs, us, ps, tg, hA'', hLP, has, hfw, hmax, hw, hQs,
    lx, ly, hshape, hBe, hSe, hright⟩ := sR
  have sideFree (S : Wd m) (hs : P719a.SideBitC (ctxR T) S) : ¬ w0 a₀ a₁ τ <:+: S := by
    intro hit
    have pow := (pw_infix_of_le (a₀ ++ a₁) (le_refl τ) a₀).trans hit
    rcases hs with rfl | ⟨F,hF,hs⟩
    · simpa using hit.length_le.trans_lt (by simpa using wp : ([] : Wd m).length < (w0 a₀ a₁ τ).length)
    · exact side_noPow T hC hF hs fw.2.2.1.1 pow
  have sp : P719a.SideBitC (ctxR T) ps := by
    rcases hright with h | ⟨t₁, t₂, hM, s1, s2⟩
    · exact h
    · exfalso
      have hp := pat_at eqY (i := i) (j := 1) (by omega) word
      have iV : (i+1)*V.length = i*V.length + V.length := by ring
      have iY : i*(V.rotate kr).length = i*V.length := by rw [yl]
      have sub : S71d.seg (Cw T dec A' E B') (P.length + i*(V.rotate kr).length)
          (P.length + i*(V.rotate kr).length + (Pat (V.rotate kr) (w0 a₀ a₁ τ) 1).length) <:+:
          S71d.seg (Cw T dec A' E B') s₁ s₂ := S71d.seg_sub _ (by omega) (by omega)
      rw [hp] at sub
      have e1 : Pat (V.rotate kr) (w0 a₀ a₁ τ) 1 = w0 a₀ a₁ τ ++ G ++ w0 a₀ a₁ τ := by
        change GapMid.pw (V.rotate kr) 1 ++ w0 a₀ a₁ τ = _
        simp [GapMid.pw, eqY]
      rw [e1] at sub
      have inT := sub.trans inM
      rw [hM] at inT
      rcases two_cores_split (w := w0 a₀ a₁ τ) (g := G) inT with h1 | h2
      · exact sideFree t₁ s1 h1
      · exact sideFree t₂ s2 h2
  have spS : S47.Short (ctxR T) τ ps := by
    have := sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ]) sp
    rwa [ctxR_τ] at this
  have Mper := mid_per' T dec hτ hn fw stE cut₁ cut₂ hq1 h1 (by omega) (by omega)
  have aspos : 0 < as.length := (hC.root_primitive _ has).length_pos
  have fQ : FracPower as Qs := S47.frac_sub hfw ⟨xs, ys, by rw [hw]⟩
  have hQl : Qs.length < 4*τ*as.length := hQs as has Qs (List.infix_refl _) fQ
  have hwl : ws.length = xs.length + Qs.length + ys.length := by
    rw [hw]; simp only [List.length_append]
  have hnq : ((36 : ℚ)*τ+17) ≤ n := by exact_mod_cast hn
  have h3 : ((Qs.length : ℕ) : ℚ) < 4*(τ:ℚ)*as.length := by exact_mod_cast hQl
  have h4 : ((ws.length : ℕ) : ℚ) = xs.length + Qs.length + ys.length := by exact_mod_cast hwl
  have h5 : (0:ℚ) < as.length := by exact_mod_cast aspos
  have hy : (τ+1)*as.length ≤ ys.length := by
    rcases hshape with ⟨D₁, D₃, v', E₃, bb, hM, hPs, sD1, sD3, sE3, hbb, fv, lbb, hnw⟩ |
      ⟨p, hPs, sp', hbig⟩ | ⟨E₁, x₁, D₁, t₁, t₂, ρ, hPs, sE1, sD1, hM, s1, s2, fρ, hx1, hbig⟩
    · have fvY : FracPower (V.rotate kr) v' :=
        S71.fracPower_infix Mper (by rw [hM]; exact ⟨D₃, E₃, rfl⟩)
      have hv' : v'.length < (τ+2)*as.length := by
        by_contra! big
        exact not_tight_of_frac T hC fw.2.1.1 (fun h => fw.2.1.2.2.2 ((mem_root T).1 h)) kr hbb
          fvY fv (by rw [lbb]; exact big) tight
      rw [ctxR_n, ctxR_τ] at hnw
      have h1 : ((n : ℚ) * as.length) < ws.length + v'.length + 2*τ*as.length := by
        exact_mod_cast hnw
      have h2 : ((v'.length : ℕ) : ℚ) < ((τ:ℚ)+2)*as.length := by exact_mod_cast hv'
      have h6 : ((τ:ℚ)+1)*as.length ≤ ys.length := by nlinarith
      exact_mod_cast h6
    · rw [ctxR_n, ctxR_τ] at hbig
      have h1 : ((n : ℚ) * as.length) < ws.length + 2*τ*as.length := by exact_mod_cast hbig
      have h6 : ((τ:ℚ)+1)*as.length ≤ ys.length := by nlinarith
      exact_mod_cast h6
    · rw [ctxR_n, ctxR_τ] at hbig
      have h1 : ((n : ℚ) * as.length) < ws.length + 2*τ*as.length := by exact_mod_cast hbig
      have h6 : ((τ:ℚ)+1)*as.length ≤ ys.length := by nlinarith
      exact_mod_cast h6
  have st := stE.1
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  let Y := V.rotate kr
  let w := w0 a₀ a₁ τ
  have Dp : Loc4.PatD (ctxR T) Y w G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have hY : Y = w ++ G := Dp.eq
  have tw : τ*(a₀++a₁).length ≤ w.length := by
    have := Dp.t_le; rw [ctxR_τ] at this; exact this
  have yl2 : Y.length = (V.rotate kr).length := rfl
  have wl : w.length = (w0 a₀ a₁ τ).length := rfl
  have p3 : (Pat Y w 3).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) 3).length := rfl
  have pK : (Pat Y w K).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) K).length := rfl
  have size3 := length_pat Y w 3
  have sizeK := length_pat Y w K
  have yp : 0 < Y.length := Dp.ypos
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
  change C = P ++ Pat Y w K ++ Q at word
  let c := s₀ + S₀.length
  let b := c + (qq-pp)
  have hc : c = s₀ + S₀.length := rfl
  have hb : b = c + (qq-pp) := rfl
  have parts : S71d.seg C s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split C S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg C hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : c ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split C (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  change S71d.seg C c b = S71d.seg Z pp qq at old
  clear_value b c
  have bs : b ≤ s₃ := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b-c) = qq := by clear * - hb hpq; omega
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  let q := q0 T dec A' E B' L₁
  let v := τ * V.length
  have hq1' : q ≤ s₁ := hq1
  have decomp := P719.decomp C A' B'
  change P719.dM C A' B' = _ at window
  rw [window] at decomp
  have whole : C = (P719.lcp C A' ++ L₁) ++ GapMid.pw V τ ++ (R₁ ++ P719.dQ C A' B') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg C q (q+v) = GapMid.pw V τ := by
    apply S71d.seg_eq whole <;> simp [q,q0,off,v,C]
  have winFrac {i j : ℕ} (hi : q ≤ i) (hj : j ≤ q+v) : FracPower Y (S71d.seg C i j) := by
    apply S71b.fracPower_rotate nr.1.length_pos _ kr
    apply S71.fracPower_infix (show FracPower V (GapMid.pw V τ) from ⟨τ,List.infix_refl _⟩)
    rw [← winSpell]
    exact S71d.seg_sub C hi hj
  have c1 : pp ≤ WinLow.cut1 L pp qq := by unfold WinLow.cut1; omega
  have c2 : WinLow.cut1 L pp qq ≤ WinLow.cut2 L M pp qq := by unfold WinLow.cut2; omega
  have k2eq : WinLow.cut2 L M pp qq < qq → pp < WinLow.cut1 L pp qq →
      WinLow.cut2 L M pp qq = L.length + M.length := by
    intro h1 h2
    clear * - h1 h2
    unfold WinLow.cut2 WinLow.cut1 at *; omega
  generalize hk1 : WinLow.cut1 L pp qq = k1 at *
  generalize hk2 : WinLow.cut2 L M pp qq = k2 at *
  have s2eq : s₂ + pp = c + k2 := by clear * - cut₁ cut₂ c1 c2 hc; omega
  have s1eq : s₁ + pp = c + k1 := by clear * - cut₁ c1 hc; omega
  have k1pp : pp < k1 := by omega
  have k2q : k2 < qq := by omega
  have LM : k2 = L.length + M.length := k2eq k2q k1pp
  let j := P.length + jc*Y.length
  have jY : jc * Y.length = jc * V.length := by show jc * (V.rotate kr).length = _; rw [yl]
  have spell : S71d.seg C j (j+(Pat Y w 4).length) = Pat Y w 4 := by
    simpa only [j] using pat_at hY (i := jc) (j := 4) (by omega) word
  have size4 := length_pat Y w 4
  have p4 : (Pat Y w 4).length = (Pat (V.rotate kr) (w0 a₀ a₁ τ) 4).length := rfl
  have cj : c ≤ j := by dsimp [j]; omega
  have oldEnd : j + (Pat Y w 4).length ≤ b := by dsimp [j]; omega
  obtain ⟨x, hx⟩ : ∃ x, x = pp + (j - c) := ⟨_, rfl⟩
  have text : S71d.seg Z x (x+(Pat Y w 4).length) = Pat Y w 4 := by
    rw [hx]; exact (align cj oldEnd).symm.trans spell
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = max c q := ⟨_, rfl⟩
  have m0c : c ≤ m0 := by rw [hm0]; exact le_max_left _ _
  have m0q : q ≤ m0 := by rw [hm0]; exact le_max_right _ _
  have m0s : m0 + 2*V.length ≤ j := by
    have hc2 : c + 2*V.length ≤ j := by dsimp [j]; omega
    have hq2 : q + 2*V.length ≤ j := by dsimp [j]; omega
    rw [hm0]; omega
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = pp + (m0 - c) := ⟨_, rfl⟩
  have per : S71d.seg C m0 (m0 + (j + (Pat Y w 4).length - m0)) =
      S71d.seg Z xs (xs + (j + (Pat Y w 4).length - m0)) := by
    rw [hxs]; exact align m0c (by omega)
  have xq : xs + (j + (Pat Y w 4).length - m0) = x + (Pat Y w 4).length := by omega
  have mb : m0 + (j + (Pat Y w 4).length - m0) = j + (Pat Y w 4).length := by omega
  rw [xq, mb] at per
  have period : FracPower Y (S71d.seg Z xs (x + (Pat Y w 4).length)) := by
    rw [← per]; exact winFrac m0q (by dsimp [j]; omega)
  have lz := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lz]; simp only [List.length_append]
  have rz : R <:+ Z := ⟨L ++ M, lz.symm⟩
  have rb : R <:+ B := anc.2.2.1.trans inst.1.2.2.2.1
  have cutLo : x < Z.length - R.length := by dsimp [j] at hx; omega
  have cutHi : Z.length - R.length ≤ x + V.length := by dsimp [j] at hx; omega
  have farL' : xs + 2*V.length ≤ x := by omega
  have perCut : FracPower Y (S71d.seg Z (Z.length - R.length) (x + (Pat Y w 4).length)) :=
    S71.fracPower_infix period (S71d.seg_sub Z (by omega) le_rfl)
  obtain ⟨P₀,u₀,S₂,tr,hqP,sideR⟩ : ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length ∧
      SideBit T (S71d.seg Z qq P.length) := by
    rcases rightS with ⟨P,u,S,tr,hs,hpos⟩ | hh | hh
    · have hpP : pp < P.length := by
        rcases hpos with hle | ⟨h1,h2,cc,hcc,fcc⟩
        · omega
        · by_contra! hP
          have sub : S71d.seg Z (Z.length - R.length) (x + (Pat Y w 4).length) <:+:
              S71d.seg Z P.length qq := S71d.seg_sub Z (by omega) (by omega)
          have fc : FracPower cc (S71d.seg Z (Z.length - R.length) (x + (Pat Y w 4).length)) :=
            S71.fracPower_infix fcc sub
          have lt := S71b.frac_window_lt hC Dp.prim Dp.notRoot Dp.root (k := 0)
            (by rw [List.rotate_zero]; exact Dp.powY) hcc perCut fc
          rw [GapMid.length_seg Z (by omega) (by omega), ctxR_τ] at lt
          omega
      obtain ⟨g1,g2⟩ := hs hpP
      exact ⟨P,u,S,tr,g1,g2⟩
    · omega
    · omega
  obtain ⟨B₀, hB₀⟩ := inst.1.2.2.2.1
  have hB : B = B₀ ++ us ++ ys ++ Ss := by rw [← hB₀, hBe]; simp only [List.append_assoc]
  exact right_term_false T dec hT hodd hτ hn (d := 11*τ+5) (by omega) inst.1.2.1 rz rb scan nr
    tight data tr hqP text (by omega) period farL' cutLo cutHi hB hSe spS hmax hw has hfw hy

def TightLatePast15EAt : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr s₀ s₁ s₂ s₃ pp qq : ℕ}
    {S₀ S₁ U W P Q : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr τ s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R → Tight T V →
    q0 T dec A' E B' L₁ < s₀ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ →
    s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) →
    s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) →
    Cw T dec A' E B' = P ++ Pat (V.rotate kr) (w0 a₀ a₁ τ) 11 ++ Q →
    P.length = U.length + 2*V.length →
    U.length + V.length < s₀ →
    V.length < kr % V.length + (w0 a₀ a₁ τ).length →
    P.length + 2*V.length < s₁ → s₁ < P.length + 4*V.length + (w0 a₀ a₁ τ).length →
    P.length + 6*V.length < s₂ → s₂ < P.length + 7*V.length + (w0 a₀ a₁ τ).length →
    q0 T dec A' E B' L₁ + τ*V.length < s₀ + S₀.length + (qq - pp) →
    P.length + 4*V.length < s₁ → s₂ < P.length + 6*V.length + (w0 a₀ a₁ τ).length →
    P.length < s₀ + S₀.length →
    TightWide.LeftIsoFail T A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr → SeamZ4 T A' Z L M → False

set_option maxHeartbeats 3200000 in
theorem tightLatePast15D_ofE (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (rE : TightLatePast15EAt T dec) : TightLatePast15DAt T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W P Q win sR tight late past
    cut₁ cut₂ word hP hs0 hroom hs1 hs1' hs2 hs2' alt
  rcases alt with ⟨bp, a4, a6, ac, hf, s4⟩ | ⟨bp, h7, h3, -⟩
  · exact rE win sR tight late past cut₁ cut₂ word hP hs0 hroom hs1 hs1' hs2 hs2' bp a4 a6 ac hf s4
  have hτ : 5 ≤ τ := by omega
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have tv : τ*V.length = 15*V.length := by rw [h]
  have rm := Nat.mod_lt kr vp
  have l4 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 4
  have l11 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 11
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have ob := old_bounds T dec hτ hn fw stE.1 word (by omega) (by omega)
  have c1 := cut₁
  unfold WinLow.cut1 at c1
  exact coreTerm_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ word (i := 5) (jc := 7)
    (by norm_num) (by norm_num) (by omega) (by omega) h7 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 3200000 in
theorem tightEarlyPast15D_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : TightEarlyPast15DAt T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr s₀ s₁ s₂ s₃ pp qq S₀ S₁ U W Q win sR tight early past
    cut₁ cut₂ word hroom hs1 hs1' hs2 hs2' bp left
  have hτ : 5 ≤ τ := by omega
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have tv : τ*V.length = 15*V.length := by rw [h]
  have rm := Nat.mod_lt kr vp
  have l4 := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 4
  have lUpper := length_pat (V.rotate kr) (w0 a₀ a₁ τ) 13
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have ob := old_bounds T dec hτ hn fw stE.1 word (by omega) (by omega)
  have c1 := cut₁
  unfold WinLow.cut1 at c1
  exact coreTerm_false T dec hT hodd hτ hn win0 sR tight cut₁ cut₂ word (i := 6) (jc := 9)
    (by norm_num) (by norm_num) (by omega) (by omega) hs2 (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

end BurnsideOdd.Lay15
