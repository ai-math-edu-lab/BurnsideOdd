import BurnsideOdd.Lay15ZB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem mid_perT (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n)
    {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₁ s₂ s₃ pp qq : ℕ} {S₀ S₁ : Wd m}
    (fw : FreeWin T dec (11*τ+5) A B A' E B' V a₀ a₁ G kr mm τ L₁ R₁ Z L M R)
    (stE : Align.StretchE T (tieCR T) Z L M (Cw T dec A' E B') s₀ s₃ pp qq S₀ S₁)
    (cut₁ : s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)))
    (cut₂ : s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq))
    (late : q0 T dec A' E B' L₁ ≤ s₁) (h1 : s₀ + S₀.length < s₁)
    (h2 : s₂ < s₀ + S₀.length + (qq - pp)) (h3 : s₂ ≤ q0 T dec A' E B' L₁ + τ*V.length) :
    FracPower (V.rotate kr) M := by
  obtain ⟨st,_⟩ := stE
  let Y := V.rotate kr
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  let C := Cw T dec A' E B'
  change s₃ ≤ C.length at hs3C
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
  change s₂ < b at h2
  change c < s₁ at h1
  clear_value b c
  have bs : b ≤ s₃ := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b-c) = qq := by rw [hb, Nat.add_sub_cancel_left]; exact Nat.add_sub_cancel' hpq
  have align {j l : ℕ} (lo : c ≤ j) (hi : j+l ≤ b) :=
    seg_aligned (W := C) (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  let q := q0 T dec A' E B' L₁
  let v := τ * V.length
  change q ≤ s₁ at late
  change s₂ ≤ q + v at h3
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
  have k1eq : WinLow.cut1 L pp qq < qq → pp < WinLow.cut1 L pp qq →
      WinLow.cut1 L pp qq = L.length := by
    intro h1 h2
    clear * - h1 h2
    unfold WinLow.cut1 at *; omega
  have k2eq : WinLow.cut2 L M pp qq < qq → pp < WinLow.cut1 L pp qq →
      WinLow.cut2 L M pp qq = L.length + M.length := by
    intro h1 h2
    clear * - h1 h2
    unfold WinLow.cut2 WinLow.cut1 at *; omega
  generalize hk1 : WinLow.cut1 L pp qq = k1 at cut₁ cut₂ c1 c2 k1eq k2eq
  generalize hk2 : WinLow.cut2 L M pp qq = k2 at cut₂ c2 k2eq
  have s2eq : s₂ + pp = c + k2 := by clear * - cut₁ cut₂ c1 c2 hc; omega
  have s1eq : s₁ + pp = c + k1 := by clear * - cut₁ c1 hc; omega
  have k1pp : pp < k1 := by omega
  have k2q : k2 < qq := by omega
  have k1q : k1 < qq := by omega
  have LM : k2 = L.length + M.length := k2eq k2q k1pp
  have Lk : k1 = L.length := k1eq k1q k1pp
  have lz := anc.1
  have lenZ : Z.length = L.length + M.length + R.length := by
    rw [lz]; simp only [List.length_append]
  have Mseg : S71d.seg Z L.length (L.length + M.length) = M := GapMid.seg_eq lz
  have al := align (j := s₁) (l := s₂ - s₁) (by omega) (by omega)
  have e1 : pp + (s₁ - c) = L.length := by omega
  have e2 : s₂ - s₁ = M.length := by omega
  rw [e1, e2, Mseg] at al
  rw [← al]
  exact winFrac (by omega) (by omega)

def FourMarkR15Sp : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ : Wd m} {j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R →
    τ+1 ≤ mm → G ≠ [] →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) (τ-1) ++ W₀ →
    q0 T dec A' E B' L₁ < U₀.length → U₀.length ≤ q0 T dec A' E B' L₁ + V.length →
    s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
    4 ≤ j → j + 3 ≤ τ - 1 →
    s₀ + S₀.length ≤ U₀.length - 1 + (j - 4) * V.length →
    U₀.length - 1 + (j - 4) * V.length < s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) ≤ U₀.length - 1 + (j - 3) * V.length →
    U₀.length - 1 + (j - 1) * V.length <
      s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq) →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length - 1 + j * V.length →
    U₀.length - 1 + (j + 3) * V.length < s₀ + S₀.length + (qq - pp) →
    ¬ LapDense (ctxR T) (winv (ctxR T).inv (V.rotate kr)) → False

set_option maxHeartbeats 16000000 in
theorem fourMarkR15Sp_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : FourMarkR15Sp T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ j win seam thick hG frame0
    hU0 hU0' hbq hj4 hj a4 b4 a3 b1 m2 m4 hsp
  have m0 : s₀ + S₀.length ≤ U₀.length - 1 + (j - 1) * V.length := by
    have := Nat.mul_le_mul_right V.length (show j - 4 ≤ j - 1 by omega); omega
  have hj1 : 1 ≤ j := by omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at m0
  let := fbOrd m
  have hτ : 5 ≤ τ := by omega
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K.ax
  obtain ⟨fw,bad,stE,rightS,sx,-,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  clear sx leftFl rightBound rightFrac leftFrac
  obtain ⟨wp, wv, vp⟩ := core_len T dec hτ hn fw
  have fw0 := fw
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw0
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have wG : (w0 a₀ a₁ mm).length + G.length = V.length := by
    have := congrArg List.length eqY
    rw [yl, List.length_append] at this
    omega
  have Gpos := List.length_pos_of_ne_nil hG
  have rm := Nat.mod_lt kr vp
  have D : PatD (ctxR T) (V.rotate kr) (w0 a₀ a₁ mm) G (a₀ ++ a₁) := Loc4.patD_rotV T hC nr data
  have Di := Loc4.patD_inv T hC D
  have tv : τ * V.length = 15 * V.length := by rw [h]
  have iv : i * V.length ≤ 10 * V.length := Nat.mul_le_mul_right _ (by omega)
  have e1 : (i + 1) * V.length = i * V.length + V.length := by ring
  have e4 : (i + 1 + 3) * V.length = i * V.length + 4 * V.length := by ring
  have hτq : (τ : ℚ) = 15 := by exact_mod_cast h
  have hYp' : Primitive (winv (ctxR T).inv (V.rotate kr)) := GapMid.primitive_winv hC.inv_inv D.prim
  have hYR' : winv (ctxR T).inv (V.rotate kr) ∉ (ctxR T).Root := by
    intro hr
    have := hC.root_inv _ hr
    rw [winv_winv hC.inv_inv] at this
    exact D.notRoot this
  obtain ⟨Ps, xs, ts, ws, Ss, ys, as, vs, Ys, Qs, us, ps, tg, hA'', hLP, has, hfw, hmax, hw, hQs,
    lx, ly, hshape, hBe, hSe, hright⟩ := seam
  have spS : S47.Short (ctxR T) τ ps := by
    obtain ⟨sp1, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
    obtain ⟨sp2, cut₂⟩ : ∃ s₂, s₂ = sp1+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
    have a3' := a3
    have b1' := b1
    rw [← cut₁] at a3'
    rw [← cut₁, ← cut₂, Nat.add_sub_cancel] at b1'
    obtain ⟨-, inM⟩ := mid_data T dec bad fw stE.1 cut₁ cut₂
    have sideFree (Sd : Wd m) (hs : P719a.SideBitC (ctxR T) Sd) : ¬ w0 a₀ a₁ mm <:+: Sd := by
      intro hit
      have pow := (pw_infix_of_le (a₀ ++ a₁) (by omega : τ ≤ mm) a₀).trans hit
      rcases hs with rfl | ⟨Fd,hF,hs⟩
      · simpa using hit.length_le.trans_lt (by simpa using wp : ([] : Wd m).length < (w0 a₀ a₁ mm).length)
      · exact side_noPow T hC hF hs fw.2.2.1.1 pow
    have sp : P719a.SideBitC (ctxR T) ps := by
      rcases hright with hs | ⟨t₁, t₂, hM, s1, s2⟩
      · exact hs
      · exfalso
        have winTop : Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) 14 ++ W₀ := by
          have eTop : τ - 1 = 14 := by rw [h]
          rw [← eTop]; exact frame0
        obtain ⟨Sx, hw1, -⟩ := core_word winTop eqY (j := i + 1 - 3) (K := 1) (by omega)
        have e := S71d.seg_eq hw1 rfl rfl
        have lenU : (U₀ ++ GapMid.pw (V.rotate kr) (i + 1 - 3)).length =
            U₀.length + (i + 1 - 3) * V.length := by
          rw [List.length_append, GapMid.length_pw, yl]
        have e3' : (i + 1 - 3) * V.length + 2 * V.length = i * V.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have lP1 := length_pat (V.rotate kr) (w0 a₀ a₁ mm) 1
        have sub := S71d.seg_sub (Cw T dec A' E B') (i := sp1) (j := sp2)
          (i' := (U₀ ++ GapMid.pw (V.rotate kr) (i + 1 - 3)).length)
          (j' := (U₀ ++ GapMid.pw (V.rotate kr) (i + 1 - 3)).length +
            (Pat (V.rotate kr) (w0 a₀ a₁ mm) 1).length)
          (by rw [lenU]; omega) (by rw [lenU, lP1, yl]; omega)
        rw [e] at sub
        have e1 : Pat (V.rotate kr) (w0 a₀ a₁ mm) 1 = w0 a₀ a₁ mm ++ G ++ w0 a₀ a₁ mm := by
          change GapMid.pw (V.rotate kr) 1 ++ w0 a₀ a₁ mm = _
          simp [GapMid.pw, eqY]
        rw [e1] at sub
        have inT := sub.trans inM
        rw [hM] at inT
        rcases two_cores_split (w := w0 a₀ a₁ mm) (g := G) inT with h1 | h2
        · exact sideFree t₁ s1 h1
        · exact sideFree t₂ s2 h2
    have := FinWide.sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ]) sp
    rwa [ctxR_τ] at this
  have hy : (τ+1)*as.length ≤ ys.length := by
    obtain ⟨sp1, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
    obtain ⟨sp2, cut₂⟩ : ∃ s₂, s₂ = sp1+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
    have a4' := a4
    have b4' := b4
    have m2' := m2
    rw [← cut₁] at b4'
    rw [← cut₁, ← cut₂] at m2'
    have i4 := Nat.mul_le_mul_right V.length (show i + 1 - 4 ≤ i + 1 by omega)
    have i11 := Nat.mul_le_mul_right V.length (show i + 1 ≤ 11 by omega)
    have Mper : FracPower (V.rotate kr) M :=
      mid_perT T dec hτ hn fw stE cut₁ cut₂ (by omega) (by omega) (by omega) (by omega)
    have aspos : 0 < as.length := (hC.root_primitive _ has).length_pos
    have fQ : FracPower as Qs := S47.frac_sub hfw ⟨xs, ys, by rw [hw]⟩
    have hQl : Qs.length < 4*τ*as.length := hQs as has Qs (List.infix_refl _) fQ
    have hwl : ws.length = xs.length + Qs.length + ys.length := by
      rw [hw]; simp only [List.length_append]
    have hnq : ((557 : ℚ)) ≤ n := by exact_mod_cast (show 557 ≤ n by omega)
    have h3 : ((Qs.length : ℕ) : ℚ) < 4*(τ:ℚ)*as.length := by exact_mod_cast hQl
    have h4 : ((ws.length : ℕ) : ℚ) = xs.length + Qs.length + ys.length := by exact_mod_cast hwl
    have h5 : (0:ℚ) < as.length := by exact_mod_cast aspos
    rw [hτq] at h3 lx
    have hcore : ((n : ℚ) * as.length) < ws.length + 46 * as.length + 2*15*as.length →
        ((τ:ℚ)+1)*as.length ≤ ys.length := by
      intro h1
      rw [hτq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hnq) h5.le]
    have hfin : ((τ:ℚ)+1)*as.length ≤ ys.length := by
      rcases hshape with ⟨D₁, D₃, v', E₃, rb, hM, hPs, sD1, sD3, sE3, hrb, fv, lrb, hnw⟩ |
        ⟨p, hPs, sp', hbig⟩ | ⟨E₁, x₁, D₁, t₁, t₂, ρ, hPs, sE1, sD1, hM, s1, s2, fρ, hx1, hbig⟩
      · have fvY : FracPower (V.rotate kr) v' :=
          S71.fracPower_infix Mper (by rw [hM]; exact ⟨D₃, E₃, rfl⟩)
        have l46 := lap_short_46 hC (by rw [ctxR_τ, h]) hYp' hYR' hsp (hC.root_inv rb hrb)
          (fracPower_winv _ fvY) (fracPower_winv _ fv)
        rw [winv_length, winv_length] at l46
        rw [ctxR_n, ctxR_τ] at hnw
        have h1 : ((n : ℚ) * as.length) < ws.length + v'.length + 2*τ*as.length := by
          exact_mod_cast hnw
        have h2 : ((v'.length : ℕ) : ℚ) < 46*rb.length := by exact_mod_cast l46
        have lrb' : (rb.length : ℚ) = as.length := by exact_mod_cast lrb
        rw [lrb'] at h2
        rw [hτq] at h1
        exact hcore (by linarith)
      · rw [ctxR_n, ctxR_τ] at hbig
        have h1 : ((n : ℚ) * as.length) < ws.length + 2*τ*as.length := by exact_mod_cast hbig
        rw [hτq] at h1
        exact hcore (by linarith)
      · rw [ctxR_n, ctxR_τ] at hbig
        have h1 : ((n : ℚ) * as.length) < ws.length + 2*τ*as.length := by exact_mod_cast hbig
        rw [hτq] at h1
        exact hcore (by linarith)
    exact_mod_cast hfin
  clear hright hshape tg hA'' hLP lx ly hQs bad
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,-,-⟩ := stE.1
  obtain ⟨cc, hc⟩ : ∃ cc, cc = s₀ + S₀.length := ⟨_, rfl⟩
  obtain ⟨bb, hb⟩ : ∃ bb, bb = cc + (qq-pp) := ⟨_, rfl⟩
  have parts : S71d.seg (Cw T dec A' E B') s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split (Cw T dec A' E B') S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg (Cw T dec A' E B') hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : s₀ + S₀.length ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split (Cw T dec A' E B') (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen, ← hc] at old
  rw [← hb] at old
  have bs : bb ≤ s₃ := by omega
  have cb : cc ≤ bb := by omega
  have eqEnd : pp + (bb-cc) = qq := by clear * - hb hpq; omega
  have align {i l : ℕ} (lo : cc ≤ i) (hi : i+l ≤ bb) :=
    seg_aligned (W := Cw T dec A' E B') (Z := Z) (g := pp) (bs.trans hs3C) cb
      (by rw [eqEnd]; exact hqZ) (by rw [eqEnd]; exact old) lo hi
  have hb' : bb + pp = cc + qq := by omega
  clear eqEnd hb first last rest stretch parts stretchLen oldLen cs
  obtain ⟨k1, hk1⟩ : ∃ k1, WinLow.cut1 L pp qq = k1 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2, WinLow.cut2 L M pp qq = k2 := ⟨_, rfl⟩
  have c1 : pp ≤ k1 := by rw [← hk1]; exact le_max_left _ _
  have c2 : k1 ≤ k2 := by rw [← hk2, ← hk1]; exact le_max_left _ _
  have c3 : min (L.length + M.length) qq ≤ k2 := by rw [← hk2]; exact le_max_right _ _
  rw [hk1, hk2] at m2
  rw [hk1] at a3 b4
  rw [hk1, hk2] at b1
  rw [Nat.add_sub_cancel] at b1
  have LMeq : k1 < k2 → k2 < qq → L.length + M.length = k2 := by
    intro h1 h2
    rw [← hk1, ← hk2] at h1
    rw [← hk2] at h2 ⊢
    clear * - h1 h2
    unfold WinLow.cut2 WinLow.cut1 at *
    omega
  clear hk1 hk2
  have Upos : 1 ≤ U₀.length := by omega
  obtain ⟨mu, hmu⟩ : ∃ mu, mu + 1 = U₀.length + i * V.length := ⟨U₀.length + i * V.length - 1, by omega⟩
  have m0' : cc ≤ mu := by omega
  have m4' : mu + 1 + 4 * V.length ≤ bb := by omega
  have m2' : cc + (k2 - pp) ≤ mu + V.length := by omega
  clear m0 m4 m2
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 + cc = pp + mu := ⟨pp + mu - cc, by omega⟩
  have pq : p1 + 1 + 4 * V.length ≤ qq := by omega
  have k2le : k2 ≤ p1 + V.length := by omega
  have LMle : L.length + M.length ≤ p1 + V.length := by
    by_contra hcon
    have := lt_min (Nat.lt_of_not_le hcon) (show p1 + V.length < qq by omega)
    omega
  have e3 : (i + 1 - 3) * V.length + 2 * V.length = i * V.length := by
    rw [← Nat.add_mul]; congr 1; omega
  have k12 : k1 < k2 := by omega
  have LM : L.length + M.length = k2 := LMeq k12 (by omega)
  have mus : mu < cc + (k2 - pp) := by omega
  clear c3 m2' k2le LMeq
  have fr5 : S71d.seg (Cw T dec A' E B') (mu + 1) (mu + 1 + 4 * V.length) =
      GapMid.pw (V.rotate kr) 4 := by
    have e : GapMid.pw (V.rotate kr) (τ-1) = GapMid.pw (V.rotate kr) i ++
        GapMid.pw (V.rotate kr) 4 ++ GapMid.pw (V.rotate kr) (τ-1-i-4) := by
      rw [← GapMid.pw_add, ← GapMid.pw_add]; congr 1; omega
    apply S71d.seg_eq (P := U₀ ++ GapMid.pw (V.rotate kr) i)
      (Q := GapMid.pw (V.rotate kr) (τ-1-i-4) ++ W₀)
    · rw [frame0, e]; simp only [List.append_assoc]
    · rw [List.length_append, GapMid.length_pw, yl]; omega
    · rw [List.length_append, GapMid.length_pw, GapMid.length_pw, yl]; omega
  have oldZ5 : S71d.seg Z (p1 + 1) (p1 + 1 + 4 * V.length) = GapMid.pw (V.rotate kr) 4 := by
    have al := align (i := mu + 1) (l := 4 * V.length) (by omega) (by omega)
    rw [show pp + (mu + 1 - cc) = p1 + 1 by omega] at al
    exact al.symm.trans fr5
  clear fr5
  have zfull := eq_of_seg oldZ5 (by omega)
  have tp : (Z.take (p1 + 1)).length = p1 + 1 := by rw [List.length_take]; omega
  have fz : ∀ c ∈ (ctxR T).Root, FracPower c (w0 a₀ a₁ mm ++ G.take 1) → False :=
    fun c hc hf => CoreWider.thick_max_right T hC (by omega) data (by omega) hG hc hf
  have hG1 : (w0 a₀ a₁ mm ++ G.take 1).length = (w0 a₀ a₁ mm).length + 1 := by
    rw [List.length_append, List.length_take]; omega
  have hcore : ∀ t, t < 4 → S71d.seg Z (p1 + 1 + t * V.length)
      (p1 + 1 + t * V.length + (w0 a₀ a₁ mm ++ G.take 1).length) = w0 a₀ a₁ mm ++ G.take 1 := by
    intro t ht
    have := core_seg zfull eqY ht
    rw [tp, yl] at this
    exact this
  have h00 := hcore 0 (by norm_num)
  rw [Nat.zero_mul, Nat.add_zero] at h00
  have h04 := hcore 3 (by norm_num)
  clear hcore
  obtain ⟨P, u, S, tr, hqP, sideR⟩ : ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length ∧
      SideBit T (S71d.seg Z qq P.length) := by
    rcases rightS with ⟨P', u, S, tr, hs, hpos⟩ | hh | hh
    · have hpP : pp < P'.length := by
        rcases hpos with hle | ⟨h1, h2, c, hc', fc⟩
        · omega
        · by_contra! hP'
          have sub := S71d.seg_sub Z (i := P'.length) (j := qq) (i' := p1 + 1)
            (j' := p1 + 1 + (w0 a₀ a₁ mm ++ G.take 1).length) (by omega) (by rw [hG1]; omega)
          rw [h00] at sub
          exact fz c hc' (S71.fracPower_infix fc sub)
      obtain ⟨g1, g2⟩ := hs hpP
      exact ⟨P', u, S, tr, g1, g2⟩
    · omega
    · omega
  clear rightS
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length tr.1.1; simpa only [List.length_append] using this
  have hPZ : P.length ≤ Z.length := by omega
  obtain ⟨e', he'⟩ : ∃ e', e' = p1 + V.length := ⟨_, rfl⟩
  have dropP : Z.drop P.length = u ++ S := by
    rw [tr.1.1, List.append_assoc, List.drop_left]
  obtain ⟨F, hF⟩ : ∃ F, F = S71d.seg Z e' P.length := ⟨_, rfl⟩
  have lF : F.length + e' = P.length := by
    have := S71d.length_seg Z (i := e') hPZ
    rw [← hF] at this; omega
  have eF0 : Z.drop e' = F ++ Z.drop P.length := by
    rw [hF]
    conv_lhs => rw [← List.take_append_drop P.length Z]
    rw [List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rfl
  have eF : Z.drop e' = F ++ (u ++ S) := by rw [eF0, dropP]
  clear eF0
  have split : Z = Z.take e' ++ F ++ (u ++ S) := by
    rw [List.append_assoc, ← eF, List.take_append_drop]
  have hP : P = Z.take e' ++ F := by
    apply List.append_cancel_right (bs := u ++ S)
    calc P ++ (u ++ S) = P ++ u ++ S := (List.append_assoc ..).symm
    _ = Z := tr.1.1.symm
    _ = _ := split
  have dR : Z.drop (L.length + M.length) = R := by
    conv_lhs => rw [anc.1]
    exact List.drop_left' (by simp only [List.length_append])
  have suf : Z.drop e' <:+ B := by
    have e5 : Z.drop e' = (Z.drop (L.length + M.length)).drop (e' - (L.length + M.length)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e5, dR]
    exact (List.drop_suffix _ _).trans (anc.2.2.1.trans inst.1.2.2.2.1)
  obtain ⟨B₀, hB₀⟩ := suf
  have p5 : GapMid.pw (V.rotate kr) 4 = w0 a₀ a₁ mm ++ G ++
      (Pat (V.rotate kr) (w0 a₀ a₁ mm) 2 ++ G) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, GapMid.pw_succ, show (3 : ℕ) = 2 + 1 from rfl,
      GapMid.pw_succ', eqY]
    simp only [Pat, List.append_assoc]
  have hd1 : Z.drop (p1 + 1 + (w0 a₀ a₁ mm).length) =
      G ++ (Pat (V.rotate kr) (w0 a₀ a₁ mm) 2 ++ (G ++ Z.drop (p1 + 1 + 4 * V.length))) := by
    conv_lhs => rw [zfull, p5]
    rw [show Z.take (p1 + 1) ++ (w0 a₀ a₁ mm ++ G ++ (Pat (V.rotate kr) (w0 a₀ a₁ mm) 2 ++ G)) ++
        Z.drop (p1 + 1 + 4 * V.length) = (Z.take (p1 + 1) ++ w0 a₀ a₁ mm) ++
        (G ++ (Pat (V.rotate kr) (w0 a₀ a₁ mm) 2 ++ (G ++ Z.drop (p1 + 1 + 4 * V.length)))) by
      simp only [List.append_assoc]]
    exact List.drop_left' (by rw [List.length_append, tp])
  have hdrop : Z.drop e' = G.drop (G.length - 1) ++
      (Pat (V.rotate kr) (w0 a₀ a₁ mm) 2 ++ (G ++ Z.drop (p1 + 1 + 4 * V.length))) := by
    have e6 : Z.drop e' = (Z.drop (p1 + 1 + (w0 a₀ a₁ mm).length)).drop (G.length - 1) := by
      rw [List.drop_drop]; congr 1; omega
    rw [e6, hd1, List.drop_append_of_le_length (by omega)]
  clear hd1 p5
  have hPatInv : winv (ctxR T).inv (Pat (V.rotate kr) (w0 a₀ a₁ mm) 2) =
      Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 2 := by
    have := Loc4.winv_pat (ctxR T).inv hC.inv_inv (w0 a₀ a₁ mm) G 2
    rw [eqY, ← this, winv_winv hC.inv_inv]
  have hX' : winv (ctxR T).inv (Z.drop e') =
      (winv (ctxR T).inv (Z.drop (p1 + 1 + 4 * V.length)) ++ winv (ctxR T).inv G) ++
        Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 2 ++
        winv (ctxR T).inv (G.drop (G.length - 1)) := by
    rw [hdrop]
    simp only [winv_append, hPatInv, List.append_assoc]
  obtain ⟨Pre', hPre'⟩ : ∃ Pre', Pre' = winv (ctxR T).inv (Z.drop (p1 + 1 + 4 * V.length)) ++
      winv (ctxR T).inv G := ⟨_, rfl⟩
  rw [← hPre'] at hX'
  have lPre' : Pre'.length + (p1 + 1 + 4 * V.length) = Z.length + G.length := by
    rw [hPre', List.length_append, winv_length, winv_length, List.length_drop]; omega
  obtain ⟨xx, hxx⟩ : ∃ xx, xx + 1 = Pre'.length := ⟨Pre'.length - 1, by omega⟩
  have hXX : winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F =
      winv (ctxR T).inv (Z.drop e') := by
    rw [eF]; simp only [winv_append, List.append_assoc]
  have lX : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length + e' =
      Z.length := by
    rw [hXX, winv_length, List.length_drop]; omega
  have hXpat : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      Pre' ++ Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 2 ++
        (winv (ctxR T).inv (G.drop (G.length - 1)) ++ Q) := by
    intro Q; rw [hXX, hX']; simp only [List.append_assoc]
  have lY' : (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)).length = V.length := by
    rw [winv_length, List.length_append]; omega
  have lw' : (winv (ctxR T).inv (w0 a₀ a₁ mm)).length = (w0 a₀ a₁ mm).length := winv_length _ _
  have lg' : (winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv (G.drop (G.length - 1))).length =
      (w0 a₀ a₁ mm).length + 1 := by
    rw [List.length_append, winv_length, winv_length, List.length_drop]; omega
  have hG' : winv (ctxR T).inv G = winv (ctxR T).inv (G.drop (G.length - 1)) ++
      winv (ctxR T).inv (G.take (G.length - 1)) := by
    conv_lhs => rw [← List.take_append_drop (G.length - 1) G]
    rw [winv_append]
  have pat3 : Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 2 =
      (winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv (G.drop (G.length - 1))) ++
        (winv (ctxR T).inv (G.take (G.length - 1)) ++
          Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1) := by
    calc Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 2 =
        winv (ctxR T).inv (G ++ w0 a₀ a₁ mm) ++
          Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1 := by
          show GapMid.pw _ (1+1) ++ _ = _ ++ (GapMid.pw _ 1 ++ _)
          rw [GapMid.pw_succ, List.append_assoc]
    _ = _ := by rw [winv_append, hG']; simp only [List.append_assoc]
  have nf := inv_mark_nofrac T hC (by omega) data (by omega) hG
  have seg0 : ∀ Q : Wd m, S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) Pre'.length (Pre'.length + (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
        winv (ctxR T).inv (G.drop (G.length - 1))).length) =
      winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv (G.drop (G.length - 1)) := by
    intro Q
    apply S71d.seg_eq (P := Pre') (Q := winv (ctxR T).inv (G.take (G.length - 1)) ++
      Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1 ++
        (winv (ctxR T).inv (G.drop (G.length - 1)) ++ Q))
    · rw [hXpat Q, pat3]; simp only [List.append_assoc]
    · rfl
    · rfl
  have seg2 : ∀ Q : Wd m, S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) (Pre'.length + 2 * V.length)
      (Pre'.length + 2 * V.length + (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
        winv (ctxR T).inv (G.drop (G.length - 1))).length) =
      winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv (G.drop (G.length - 1)) := by
    intro Q
    apply S71d.seg_eq (P := Pre' ++ GapMid.pw (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) 2) (Q := Q)
    · rw [hXpat Q]; simp only [Pat, List.append_assoc]
    · simp only [List.length_append, GapMid.length_pw, lY']
    · simp only [List.length_append, GapMid.length_pw, lY']
  clear pat3 hG' hX' hXX hdrop hPatInv
  have hκ : ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) + ((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ ((11*τ+5 : ℕ) : ℚ) := by exact_mod_cast (by omega : 7*τ+4 ≤ 11*τ+5)
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HB, fix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn inst.1.2.1
  have eZ0 : winv (ctxR T).inv Z = winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      (winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e')) := by
    conv_lhs => rw [split]
    simp only [winv_append, List.append_assoc]
  have eZ1 : winv (ctxR T).inv Z = [] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      (winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e')) := by
    rw [eZ0]; simp only [List.nil_append]
  have eB1 : winv (ctxR T).inv B = [] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      (winv (ctxR T).inv F ++ winv (ctxR T).inv B₀) := by
    rw [← hB₀, eF]; simp only [winv_append, List.nil_append, List.append_assoc]
  have H1 := L510.wordHyp_winv hC (ctxR_can_winv T) HZ
  rw [eZ1] at H1
  have H2 := L510.wordHyp_winv hC (ctxR_can_winv T) HB
  rw [eB1] at H2
  have hl1 : (ctxR T).LongOcc (5*τ+3) ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      (winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e'))) ([] ++ winv (ctxR T).inv S)
      (winv (ctxR T).inv u) (winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e')) := by
    have h0 := RankR.longOcc_winv hC tr.1
    have ep : winv (ctxR T).inv P = winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e') := by
      rw [hP, winv_append]
    rw [eZ1, ep] at h0
    simpa only [List.nil_append] using h0
  have hl2 : (ctxR T).LongOcc (5*τ+3) ([] ++ winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      (winv (ctxR T).inv F ++ winv (ctxR T).inv B₀)) ([] ++ winv (ctxR T).inv S)
      (winv (ctxR T).inv u) (winv (ctxR T).inv F ++ winv (ctxR T).inv B₀) := by
    have hQ1 : (ctxR T).LongOcc (5*τ+3)
        ((winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F) ++
          winv (ctxR T).inv (Z.take e')) (winv (ctxR T).inv S) (winv (ctxR T).inv u)
        (winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e')) := by
      simpa only [List.nil_append, List.append_assoc] using hl1
    obtain ⟨S', ho⟩ := L519.longOcc_common_prefix (R' := winv (ctxR T).inv B₀) hQ1
      (by simp only [List.length_append, winv_length]; omega)
    have eq : S' = winv (ctxR T).inv F ++ winv (ctxR T).inv B₀ :=
      List.append_cancel_left (as := winv (ctxR T).inv S ++ winv (ctxR T).inv u)
        (by simpa only [List.append_assoc] using ho.1.symm)
    rw [eq] at ho
    simpa only [List.nil_append, List.append_assoc] using ho
  have hu : OccAt (ctxR T) (5 * τ + 3) Z P.length u := ⟨P, S, tr.1, rfl⟩
  have decomp := P719.decomp (Cw T dec A' E B') A' B'
  change P719.dM (Cw T dec A' E B') A' B' = _ at window
  rw [window] at decomp
  have whole : Cw T dec A' E B' = (P719.lcp (Cw T dec A' E B') A' ++ L₁) ++ GapMid.pw V τ ++
      (R₁ ++ P719.dQ (Cw T dec A' E B') A' B') := by
    simpa only [List.append_assoc] using decomp
  have winSpell : S71d.seg (Cw T dec A' E B') (q0 T dec A' E B' L₁)
      (q0 T dec A' E B' L₁ + τ * V.length) = GapMid.pw V τ := by
    apply S71d.seg_eq whole <;> simp [q0, off]
  have winFrac {i₁ j₁ : ℕ} (hi : q0 T dec A' E B' L₁ ≤ i₁) (hj : j₁ ≤ q0 T dec A' E B' L₁ + τ * V.length) :
      FracPower (V.rotate kr) (S71d.seg (Cw T dec A' E B') i₁ j₁) := by
    apply S71b.fracPower_rotate nr.1.length_pos _ kr
    apply S71.fracPower_infix (show FracPower V (GapMid.pw V τ) from ⟨τ, List.infix_refl _⟩)
    rw [← winSpell]
    exact S71d.seg_sub _ hi hj
  clear decomp whole winSpell
  have perZ : ∀ s t, pp ≤ s → s ≤ t → t ≤ qq → q0 T dec A' E B' L₁ ≤ cc + (s - pp) →
      FracPower (V.rotate kr) (S71d.seg Z s t) := by
    intro s t h1 h2 h3 h4
    have al := align (i := cc + (s - pp)) (l := t - s) (by omega) (by omega)
    rw [show pp + (cc + (s - pp) - cc) = s by omega, show s + (t - s) = t by omega] at al
    rw [← al]
    exact winFrac (by omega) (by omega)
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 + qq = Z.length := ⟨Z.length - qq, by omega⟩
  have hXlen : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length =
      Pre'.length + 2 * V.length + (w0 a₀ a₁ mm).length + 1 := by
    have := congrArg List.length (hXpat [])
    simp only [List.append_nil] at this
    rw [this, List.length_append, List.length_append, length_pat, lY', lw', winv_length,
      List.length_drop]
    omega
  have d0Pre : d0 + 1 ≤ Pre'.length := by omega
  have eZ0' : winv (ctxR T).inv Z = (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F) ++ winv (ctxR T).inv (Z.take e') := by
    rw [eZ0]; simp only [List.append_assoc]
  have hfarS : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv Z) b v → d0 < b →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ b := by
    intro b v hov hb
    have hve := hov.end_le
    have h0 := occAt_of_winv hC hov
    rw [winv_length] at hve
    obtain ⟨zb, hzb⟩ : ∃ zb, zb + b + v.length = Z.length := ⟨Z.length - b - v.length, by omega⟩
    rw [show Z.length - b - v.length = zb by omega] at h0
    by_contra! hcon
    by_cases hz : zb ≤ p1 + 1
    · exact mark_seg fz h00 h0 hz (by rw [hG1, winv_length]; omega)
    · have al := align (i := mu) (l := bb - mu) (by omega) (by omega)
      rw [show pp + (mu - cc) = p1 by omega] at al
      have hq1 : mu + (bb - mu) ≤ q0 T dec A' E B' L₁ + τ * V.length := by omega
      exact L718.noLong_transfer T al (by omega) (by omega) (by omega) hq1 noLong _ _ h0
        (by omega) (by rw [winv_length]; omega)
  have hRZ : R <:+ Z := ⟨L ++ M, anc.1.symm⟩
  have lR : R.length + (L.length + M.length) = Z.length := by
    have := congrArg List.length anc.1
    simp only [List.length_append] at this; omega
  obtain ⟨Bp, hBp⟩ : R <:+ B := anc.2.2.1.trans inst.1.2.2.2.1
  obtain ⟨Bpre, hBpre⟩ : B' <:+ B := inst.1.2.2.2.1
  have hBs : B = Bpre ++ us ++ ys ++ Ss := by rw [← hBpre, hBe]; simp only [List.append_assoc]
  have hfarT : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv B) b v → d0 < b →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ b := by
    intro b v hov hb
    by_contra! hcon
    by_cases hend : b + v.length < R.length
    · have eBR : winv (ctxR T).inv B = winv (ctxR T).inv R ++ winv (ctxR T).inv Bp := by
        rw [← hBp, winv_append]
      have eZR : winv (ctxR T).inv Z = winv (ctxR T).inv R ++ winv (ctxR T).inv (L ++ M) := by
        conv_lhs => rw [anc.1]
        rw [winv_append]
      rw [eBR] at hov
      have h' := Inert.occAt_back (R := winv (ctxR T).inv (L ++ M)) hov
        (by rw [winv_length]; exact hend)
      rw [← eZR] at h'
      have := hfarS b v h' hb
      omega
    · push Not at hend
      have hper : FracPower (V.rotate kr) (S71d.seg Z (Z.length - R.length) (Z.length - b)) := by
        rw [show Z.length - R.length = L.length + M.length by omega]
        exact perZ _ _ (by omega) (by omega) (by omega) (by omega)
      exact exit46_false T hC h (B₀ := Bpre) (P := Ps) (Q := Qs) (x := xs) D.prim D.notRoot hsp hBs hSe hRZ
        spS hmax hw has hfw hy hov (by omega) hend hper
  have sideS : S47.Short (ctxR T) 15 (winv (ctxR T).inv (S71d.seg Z qq P.length)) := by
    have hs : S47.Short (ctxR T) τ (S71d.seg Z qq P.length) := by
      have := FinWide.sideBit_short hC (by rw [ctxR_τ]; omega) (by rw [ctxR_S, ctxR_τ]) sideR
      rwa [ctxR_τ] at this
    rw [← h]; exact short_winv T hC hs
  have hFsplit : F = S71d.seg Z e' qq ++ S71d.seg Z qq P.length := by
    rw [hF]; exact (GapMid.seg_append Z (by omega) hqP hPZ).symm
  have hWdec : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv (S71d.seg Z qq P.length) ++
        (winv (ctxR T).inv (S71d.seg Z e' qq) ++ Q) := by
    intro Q; rw [hFsplit, winv_append]; simp only [List.append_assoc]
  have lside : (winv (ctxR T).inv (S71d.seg Z qq P.length)).length = P.length - qq := by
    rw [winv_length, S71d.length_seg Z hPZ]
  have hQ1 : (ctxR T).LongOcc (5*τ+3)
      ((winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F) ++
        winv (ctxR T).inv (Z.take e')) (winv (ctxR T).inv S) (winv (ctxR T).inv u)
      (winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e')) := by
    simpa only [List.nil_append, List.append_assoc] using hl1
  have hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q) b v → b ≤ d0 → b + v.length < d0 + 1 := by
    intro Q b v ho hb
    have hmk : b + v.length < Pre'.length + V.length := by
      by_contra! hcon
      exact mark_seg nf (seg0 Q) ho (by omega) (by rw [lg']; omega)
    obtain ⟨S', ho'⟩ := L519.longOcc_common_prefix (R' := Q) hQ1
      (by simp only [List.length_append, winv_length]; omega)
    have hu' : OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) (winv (ctxR T).inv S).length (winv (ctxR T).inv u) :=
      ⟨_, S', ho', rfl⟩
    have ed : (winv (ctxR T).inv S).length + (winv (ctxR T).inv u).length +
        (winv (ctxR T).inv (S71d.seg Z qq P.length)).length = d0 := by
      rw [winv_length, winv_length, lside]; omega
    have hR : FracPower (winv (ctxR T).inv (V.rotate kr))
        (S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q)
          ((winv (ctxR T).inv S).length + (winv (ctxR T).inv u).length +
            (winv (ctxR T).inv (S71d.seg Z qq P.length)).length) (Pre'.length + V.length)) := by
      rw [ed]
      have e1 : S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q)
          d0 (Pre'.length + V.length) =
          S71d.seg (winv (ctxR T).inv Z) d0 (Pre'.length + V.length) := by
        apply S71d.seg_congr (c := (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
          winv (ctxR T).inv F).length) _ (by omega)
        rw [eZ0', List.take_left' rfl, List.take_left' rfl]
      rw [e1, seg_winv _ Z (by omega) (by rw [winv_length] at *; omega),
        show Z.length - d0 = qq by omega]
      apply fracPower_winv
      exact perZ _ _ (by omega) (by omega) le_rfl (by omega)
    have := sparse_endS (C := ctxR T) hC (by rw [ctxR_τ, h]) (by omega : 78 ≤ 5 * τ + 3)
      (hWdec Q) hYp' hYR' hsp hu' ho (by omega) sideS hR (by omega)
    omega
  have hiso : ∀ (Q : Wd m) i' kk, i' ≤ d0 + 1 →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).StrongIsoIn (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    exact Inert.strongIso_win Di (K := 2) (i := 0) (by norm_num) (hXpat Q) (by omega)
      (by rw [lY', lw']; omega) hkl
  have p21' : Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 2 =
      Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1 ++
        (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm)) := by
    show GapMid.pw _ (1+1) ++ _ = (GapMid.pw _ 1 ++ _) ++ _
    rw [GapMid.pw_succ', winv_append]; simp only [List.append_assoc]
  have hafter : ∀ e₀, e₀ < d0 + 1 → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧
      (ctxR T).Sep N ∧ ∀ Q : Wd m,
        (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).drop e₀ =
          (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    obtain ⟨N, M₀, d, Z₀, hd, hN, hQ⟩ := prefix_blockP (C := ctxR T) (by rw [ctxR_S, ctxR_τ]) Di
      (Pre := Pre') (e := e₀) (by omega)
    refine ⟨N, M₀, d, Z₀ ++ (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++
      winv (ctxR T).inv (G.drop (G.length - 1))), hd, hN, fun Q => ?_⟩
    rw [hXpat Q, p21']
    rw [show Pre' ++ (Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1 ++
        (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm))) ++
        (winv (ctxR T).inv (G.drop (G.length - 1)) ++ Q) =
        (Pre' ++ Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1) ++
        ((winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++
          winv (ctxR T).inv (G.drop (G.length - 1))) ++ Q) by simp only [List.append_assoc], hQ]
    simp only [List.append_assoc]
  obtain ⟨h1t, -, -⟩ := thr_ok (by omega : 4 ≤ τ) (by omega : 32 * τ + 14 ≤ n)
  have key := decTransferIso_word (ctxR_std T (by omega) (by omega)) (by rw [ctxR_S, ctxR_τ])
    (by rw [ctxR_n, ctxR_S, ctxR_τ]; exact h1t)
    (L := []) (M := winv (ctxR T).inv S) (u := winv (ctxR T).inv u) (M' := winv (ctxR T).inv F)
    (R := winv (ctxR T).inv (Z.take e')) (R' := winv (ctxR T).inv B₀) (x := d0) (E := d0 + 1)
    H1 H2 hl1 hl2
    (by simp only [List.nil_append, List.length_append, winv_length]; omega) (by omega)
    (by simp only [List.nil_append]; omega)
    (fun b v hov hb => hfarS b v (by rw [eZ1]; exact hov) hb)
    (fun b v hov hb => hfarT b v (by rw [eB1]; exact hov) hb) hleft hiso hafter
  rw [← eZ1, ← eB1, List.nil_append] at key
  have h2n : 2 ≤ (ctxR T).n := by rw [ctxR_n]; omega
  have m₁ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HZ tr.1
  have hlZ : (ctxR T).LongOcc (5*τ+3) (Z.take e' ++ Z.drop e') P u S := by
    rw [List.take_append_drop]; exact tr.1
  obtain ⟨PB, hPB, _⟩ := L510.longOcc_common_suffix (L' := B₀) hC hlZ
    (by rw [List.length_take]; omega)
  rw [hB₀] at hPB
  have m₂ := Thin.canCfgW_winv (lam := thr n τ) (m := mSeq) K (ctxR_can_winv T)
    (ctxR_tri_winv T) h2n HB hPB
  have h1 := m₁.mp tr.2
  rw [← winv_length (ctxR T).inv S] at h1
  have h2 := key.mp h1
  rw [winv_length] at h2
  have h3 := m₂.mpr h2
  change PB.length ∈ (ctxR T).canCfgW (5*τ+3) (thr n τ) mSeq (tieCR T B) B at h3
  rw [fix] at h3
  exact List.not_mem_nil h3

end BurnsideOdd.Lay15
