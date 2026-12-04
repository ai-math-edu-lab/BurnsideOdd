import BurnsideOdd.Lay15ZW

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

theorem fracPower_rotV {α : Type*} {V M : List α} {kr kr' : ℕ} (hV : 0 < V.length)
    (h : FracPower (V.rotate kr) M) : FracPower (V.rotate kr') M := by
  have h2 := S71b.fracPower_rotate (by rw [List.length_rotate]; exact hV) h
    (kr' % V.length + V.length - kr % V.length)
  rw [List.rotate_rotate] at h2
  have e : (kr + (kr' % V.length + V.length - kr % V.length)) % V.length = kr' % V.length := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < V.length ∧ kr = r + V.length * q :=
      ⟨kr / V.length, kr % V.length, Nat.mod_lt _ hV, by rw [Nat.add_comm]; exact (Nat.div_add_mod _ _).symm⟩
    have e1 : (r + V.length * q) % V.length = r := by
      rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hr
    have hm := Nat.mod_lt kr' hV
    rw [e1, show r + V.length * q + (kr' % V.length + V.length - r) =
      kr' % V.length + V.length * (q + 1) by rw [Nat.mul_succ]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_mod]
  rwa [← List.rotate_mod, e, List.rotate_mod] at h2

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def FourMarkR15SpN : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ a₀' a₁' : Wd m} {kr' j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    SeamZR T A' B' Z L M R →
    τ+1 ≤ mm → G = [] → R78Data T V a₀' a₁' [] kr' mm → NoGapBrk a₀' a₁' (V.rotate kr') →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr') 14 ++ ((V.rotate kr').take 1 ++ W₀) →
    U₀.length = q0 T dec A' E B' L₁ + kr' % V.length →
    s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
    4 ≤ j → j + 3 ≤ τ - 1 →
    s₀ + S₀.length ≤ U₀.length + (j - 4) * V.length →
    U₀.length + (j - 4) * V.length < s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) ≤ U₀.length + (j - 3) * V.length →
    U₀.length + (j - 1) * V.length <
      s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq) →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length + j * V.length →
    U₀.length + (j + 3) * V.length < s₀ + S₀.length + (qq - pp) →
    ¬ LapDense (ctxR T) (winv (ctxR T).inv (V.rotate kr')) → False

set_option maxHeartbeats 16000000 in
theorem fourMarkR15SpN_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : FourMarkR15SpN T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ a₀' a₁' kr' j win
    seam thick hG data' brk frame0 hU₀ hbq hj4 hj a4 b4 a3 b1 m2 m3 hsp
  have m0 : s₀ + S₀.length ≤ U₀.length + (j - 1) * V.length := by
    have := Nat.mul_le_mul_right V.length (show j - 4 ≤ j - 1 by omega); omega
  have LMlo : U₀.length + (j - 1) * V.length < s₀ + S₀.length + (L.length + M.length - pp) := by
    have c1 : pp ≤ WinLow.cut1 L pp qq := le_max_left _ _
    have hc2 : WinLow.cut2 L M pp qq = WinLow.cut1 L pp qq ∨
        WinLow.cut2 L M pp qq = min (L.length + M.length) qq := max_choice _ _
    have q1 := Nat.mul_le_mul_right V.length (show j - 3 ≤ j - 1 by omega)
    have q2 := Nat.mul_le_mul_right V.length (show j - 1 ≤ j + 3 by omega)
    rcases hc2 with e | e <;> rw [e] at b1 <;> omega
  have hj1 : 1 ≤ j := by omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at m0 LMlo
  let := fbOrd m
  have hτ : 5 ≤ τ := by omega
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K.ax
  obtain ⟨fw,bad,stE,rightS,sx,-,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  clear sx leftFl rightBound rightFrac leftFrac
  obtain ⟨wp, wv, vp⟩ := core_len T dec hτ hn fw
  have fw0 := fw
  obtain ⟨inst,nr,data,window,scan,anc,can,noLong⟩ := fw0
  have eqYG : V.rotate kr' = w0 a₀' a₁' mm ++ [] := data'.2.2.2.1
  have eqY : V.rotate kr' = w0 a₀' a₁' mm := by rw [eqYG, List.append_nil]
  have yl : (V.rotate kr').length = V.length := List.length_rotate _ _
  have hY0 : V.rotate kr' ≠ [] := by
    intro h0; have := congrArg List.length h0; rw [yl, List.length_nil] at this; omega
  have l1 : ((V.rotate kr').take 1).length = 1 := by
    rw [List.length_take]; have := List.length_pos_iff.mpr hY0; omega
  have wl : (w0 a₀' a₁' mm).length = V.length := by rw [← eqY, yl]
  have rm := Nat.mod_lt kr' vp
  have D : PatD (ctxR T) (V.rotate kr') (w0 a₀' a₁' mm) [] (a₀' ++ a₁') := Loc4.patD_rotV T hC nr data'
  have Di := Loc4.patD_inv T hC D
  have tv : τ * V.length = 15 * V.length := by rw [h]
  have iv : i * V.length ≤ 10 * V.length := Nat.mul_le_mul_right _ (by omega)
  have e1 : (i + 1) * V.length = i * V.length + V.length := by ring
  have e3 : (i + 1 + 3) * V.length = i * V.length + 4 * V.length := by ring
  have hτq : (τ : ℚ) = 15 := by exact_mod_cast h
  have hYp' : Primitive (winv (ctxR T).inv (V.rotate kr')) := GapMid.primitive_winv hC.inv_inv D.prim
  have hYR' : winv (ctxR T).inv (V.rotate kr') ∉ (ctxR T).Root := by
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
    have sideFree (Sd : Wd m) (hs : P719a.SideBitC (ctxR T) Sd) : ¬ w0 a₀' a₁' mm <:+: Sd := by
      intro hit
      have pow := (pw_infix_of_le (a₀' ++ a₁') (by omega : τ ≤ mm) a₀').trans hit
      rcases hs with rfl | ⟨Fd,hF,hs⟩
      · have := hit.length_le; rw [wl, List.length_nil] at this; omega
      · exact side_noPow T hC hF hs data'.1 pow
    have sp : P719a.SideBitC (ctxR T) ps := by
      rcases hright with hs | ⟨t₁, t₂, hM, s1, s2⟩
      · exact hs
      · exfalso
        have lap2 := lapAt frame0 (j := i + 1 - 3) (K := 2) (by omega)
        rw [yl] at lap2
        have e3' : (i + 1 - 3) * V.length + 2 * V.length = i * V.length := by
          rw [← Nat.add_mul]; congr 1; omega
        have sub := S71d.seg_sub (Cw T dec A' E B') (i := sp1) (j := sp2)
          (i' := U₀.length + (i + 1 - 3) * V.length)
          (j' := U₀.length + (i + 1 - 3) * V.length + 2 * V.length) (by omega) (by omega)
        rw [lap2] at sub
        have e2 : GapMid.pw (V.rotate kr') 2 = w0 a₀' a₁' mm ++ [] ++ w0 a₀' a₁' mm := by
          rw [← eqY]; simp [GapMid.pw]
        rw [e2] at sub
        have inT := sub.trans inM
        rw [hM] at inT
        rcases two_cores_split (w := w0 a₀' a₁' mm) (g := []) inT with h1 | h2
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
    have Mper0 : FracPower (V.rotate kr) M :=
      mid_perT T dec hτ hn fw stE cut₁ cut₂ (by omega) (by omega) (by omega) (by omega)
    have Mper : FracPower (V.rotate kr') M := fracPower_rotV vp Mper0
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
      · have fvY : FracPower (V.rotate kr') v' :=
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
  clear hright hshape tg hA'' hLP lx ly hQs bad a4 b4 a3 b1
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
  clear hk1 hk2
  obtain ⟨mu, hmu⟩ : ∃ mu, mu = U₀.length + i * V.length := ⟨_, rfl⟩
  have m0' : cc ≤ mu := by omega
  have m3' : mu + (4 * V.length + 1) ≤ bb := by omega
  have m2' : cc + (k2 - pp) ≤ mu + V.length := by omega
  clear m0 m3 m2
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 + cc = pp + mu := ⟨pp + mu - cc, by omega⟩
  have pq : p1 + (4 * V.length + 1) ≤ qq := by omega
  have k2le : k2 ≤ p1 + V.length := by omega
  have LMle : L.length + M.length ≤ p1 + V.length := by
    by_contra hcon
    have := lt_min (Nat.lt_of_not_le hcon) (show p1 + V.length < qq by omega)
    omega
  clear c1 c2 c3 m2' k2le
  have fr5 : S71d.seg (Cw T dec A' E B') mu (mu + (4 * V.length + 1)) =
      GapMid.pw (V.rotate kr') 4 ++ (V.rotate kr').take 1 := by
    have := lapsNext hY0 frame0 (i := i) (K := 4) (by omega)
    rw [yl, ← hmu] at this
    exact this
  have oldZ : S71d.seg Z p1 (p1 + (4 * V.length + 1)) =
      GapMid.pw (V.rotate kr') 4 ++ (V.rotate kr').take 1 := by
    have al := align (i := mu) (l := 4 * V.length + 1) m0' m3'
    rw [show pp + (mu - cc) = p1 by omega] at al
    exact al.symm.trans fr5
  clear fr5
  have zfull := eq_of_seg oldZ (by omega)
  have tp : (Z.take p1).length = p1 := by rw [List.length_take]; omega
  have fz := noGap_piece_nofrac T h hC data' thick brk
  have lpiece : (V.rotate kr' ++ (V.rotate kr').take 1).length = V.length + 1 := by
    rw [List.length_append, yl, l1]
  have h00 : S71d.seg Z p1 (p1 + (V.rotate kr' ++ (V.rotate kr').take 1).length) =
      V.rotate kr' ++ (V.rotate kr').take 1 := by
    apply S71d.seg_eq (P := Z.take p1) (Q := (V.rotate kr').drop 1 ++ GapMid.pw (V.rotate kr') 2 ++
      (V.rotate kr').take 1 ++ Z.drop (p1 + (4 * V.length + 1)))
    · conv_lhs => rw [zfull]
      rw [show (4 : ℕ) = 2 + 2 from rfl, pw_piece]
      simp only [List.append_assoc]
    · rw [tp]
    · rw [tp]
  obtain ⟨P, u, S, tr, hqP, sideR⟩ : ∃ P u S, Turned T (tieCR T) Z P u S ∧ qq ≤ P.length ∧
      SideBit T (S71d.seg Z qq P.length) := by
    rcases rightS with ⟨P', u, S, tr, hs, hpos⟩ | hh | hh
    · have hpP : pp < P'.length := by
        rcases hpos with hle | ⟨h1, h2, c, hc', fc⟩
        · omega
        · by_contra! hP'
          have sub := S71d.seg_sub Z (i := P'.length) (j := qq) (i' := p1)
            (j' := p1 + (V.rotate kr' ++ (V.rotate kr').take 1).length) (by omega)
            (by rw [lpiece]; omega)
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
  have h03 : S71d.seg Z (p1 + 3 * V.length) (p1 + 3 * V.length + (V.rotate kr' ++ (V.rotate kr').take 1).length) =
      V.rotate kr' ++ (V.rotate kr').take 1 := by
    have := pieceAt hY0 zfull (t := 3) (by norm_num)
    rw [tp, yl] at this
    rw [lpiece]; exact this
  have sidePiece : ∀ c ∈ (ctxR T).Root, ∀ t, qq ≤ t → t ≤ P.length →
      FracPower c (S71d.seg Z qq t) → t - qq < τ * c.length := by
    intro c hc t h1 h2 hf
    have hcl := (hC.root_primitive c hc).length_pos
    rcases sideR with h0 | ⟨Dd, hD, hsub⟩
    · have := GapMid.length_seg Z hqP hPZ
      rw [h0] at this
      simp only [List.length_nil] at this
      have : 0 < τ * c.length := Nat.mul_pos (by omega) hcl
      omega
    · have lt := CanAlt.frac_in_side hC hD hc hf
        ((S71d.seg_sub Z (le_refl qq) h2).trans hsub)
      rw [GapMid.length_seg Z h1 (by omega), ctxR_S] at lt
      exact lt
  have oldPiece : ∀ c ∈ (ctxR T).Root, ∀ s t, pp ≤ s → s ≤ t → t ≤ qq →
      mu + 1 ≤ cc + (s - pp) →
      FracPower c (S71d.seg Z s t) → t - s < (5 * τ + 3) * c.length := by
    intro c hc s t h1 h2 h3 h4 hf
    have al := align (i := cc + (s - pp)) (l := t - s) (by omega) (by omega)
    rw [show pp + (cc + (s - pp) - cc) = s by omega, show s + (t - s) = t by omega] at al
    have fr : FracPower c (S71d.seg (Cw T dec A' E B') (cc + (s - pp)) (cc + (s - pp) + (t - s))) := by
      rw [al]; exact hf
    have := win_short T dec hτ hn fw (by omega) (by omega) (s := cc + (s - pp))
      (e := cc + (s - pp) + (t - s)) (by omega) (by omega) (by omega) hc fr
    omega
  have pat3 : GapMid.pw (V.rotate kr') 4 = V.rotate kr' ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 2 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, GapMid.pw_succ, show (3 : ℕ) = 2 + 1 from rfl,
      GapMid.pw_succ', eqY]
    rfl
  have hdrop : Z.drop e' = Pat (V.rotate kr') (w0 a₀' a₁' mm) 2 ++
      ((V.rotate kr').take 1 ++ Z.drop (p1 + (4 * V.length + 1))) := by
    conv_lhs => rw [zfull, pat3]
    rw [show Z.take p1 ++ (V.rotate kr' ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 2 ++
        (V.rotate kr').take 1) ++ Z.drop (p1 + (4 * V.length + 1)) =
        (Z.take p1 ++ V.rotate kr') ++ (Pat (V.rotate kr') (w0 a₀' a₁' mm) 2 ++
          ((V.rotate kr').take 1 ++ Z.drop (p1 + (4 * V.length + 1)))) by
      simp only [List.append_assoc]]
    exact List.drop_left' (by rw [List.length_append, tp, yl, he'])
  clear pat3
  have hPatInv : winv (ctxR T).inv (Pat (V.rotate kr') (w0 a₀' a₁' mm) 2) =
      Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 2 := by
    have := Loc4.winv_pat (ctxR T).inv hC.inv_inv (w0 a₀' a₁' mm) [] 2
    rw [eqYG, ← this, winv_winv hC.inv_inv]
  obtain ⟨Pre', hPre'⟩ : ∃ Pre', Pre' = winv (ctxR T).inv (Z.drop (p1 + (4 * V.length + 1))) ++
      winv (ctxR T).inv ((V.rotate kr').take 1) := ⟨_, rfl⟩
  have hX' : winv (ctxR T).inv (Z.drop e') =
      Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 2 := by
    rw [hdrop, hPre']
    simp only [winv_append, hPatInv, List.append_assoc]
  have lPre' : Pre'.length + (p1 + (4 * V.length + 1)) = Z.length + 1 := by
    rw [hPre', List.length_append, winv_length, winv_length, List.length_drop, l1]; omega
  obtain ⟨xx, hxx⟩ : ∃ xx, xx + 1 = Pre'.length := ⟨Pre'.length - 1, by omega⟩
  have hXX : winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F =
      winv (ctxR T).inv (Z.drop e') := by
    rw [eF]; simp only [winv_append, List.append_assoc]
  have lX : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length + e' =
      Z.length := by
    rw [hXX, winv_length, List.length_drop]; omega
  have hXpat : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 2 ++ Q := by
    intro Q; rw [hXX, hX']
  have lY' : (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)).length = V.length := by
    rw [winv_length, List.nil_append, wl]
  have lw' : (winv (ctxR T).inv (w0 a₀' a₁' mm)).length = (w0 a₀' a₁' mm).length := winv_length _ _
  have Yi : winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm) = winv (ctxR T).inv (V.rotate kr') := by
    rw [List.nil_append, eqY]
  have wi : winv (ctxR T).inv (w0 a₀' a₁' mm) = winv (ctxR T).inv (V.rotate kr') := by rw [eqY]
  have nf := noGap_inv_nofrac T h hC data' thick brk
  have lpi : (winv (ctxR T).inv ((V.rotate kr').take 1) ++ winv (ctxR T).inv (V.rotate kr')).length =
      V.length + 1 := by
    rw [List.length_append, winv_length, winv_length, l1, yl]; omega
  have hsplitY : winv (ctxR T).inv (V.rotate kr') = winv (ctxR T).inv ((V.rotate kr').drop 1) ++
      winv (ctxR T).inv ((V.rotate kr').take 1) := by
    conv_lhs => rw [← List.take_append_drop 1 (V.rotate kr')]
    rw [winv_append]
  have lYi : (winv (ctxR T).inv (V.rotate kr')).length = V.length := by rw [winv_length, yl]
  have hXw : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      Pre' ++ winv (ctxR T).inv (V.rotate kr') ++ winv (ctxR T).inv (V.rotate kr') ++
        winv (ctxR T).inv (V.rotate kr') ++ Q := by
    intro Q; rw [hXpat Q, Yi, wi]
    show Pre' ++ (GapMid.pw _ 2 ++ _) ++ Q = _
    simp [GapMid.pw, List.append_assoc]
  have lXp : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length =
      Pre'.length + 3 * V.length := by
    have := congrArg List.length (hXw [])
    simp only [List.append_nil, List.length_append, lYi] at this
    omega
  have seg0 : ∀ Q : Wd m, S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) xx (xx + (winv (ctxR T).inv ((V.rotate kr').take 1) ++
        winv (ctxR T).inv (V.rotate kr')).length) =
      winv (ctxR T).inv ((V.rotate kr').take 1) ++ winv (ctxR T).inv (V.rotate kr') := by
    intro Q
    apply S71d.seg_eq (P := winv (ctxR T).inv (Z.drop (p1 + (4 * V.length + 1))))
      (Q := winv (ctxR T).inv (V.rotate kr') ++ winv (ctxR T).inv (V.rotate kr') ++ Q)
    · rw [hXw Q, hPre']; simp only [List.append_assoc]
    · rw [hPre', List.length_append, winv_length (ctxR T).inv ((V.rotate kr').take 1), l1] at hxx
      omega
    · rw [hPre', List.length_append, winv_length (ctxR T).inv ((V.rotate kr').take 1), l1] at hxx
      omega
  have seg2 : ∀ Q : Wd m, S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) (xx + 2 * V.length)
      (xx + 2 * V.length + (winv (ctxR T).inv ((V.rotate kr').take 1) ++
        winv (ctxR T).inv (V.rotate kr')).length) =
      winv (ctxR T).inv ((V.rotate kr').take 1) ++ winv (ctxR T).inv (V.rotate kr') := by
    intro Q
    apply S71d.seg_eq (P := Pre' ++ winv (ctxR T).inv (V.rotate kr') ++
      winv (ctxR T).inv ((V.rotate kr').drop 1)) (Q := Q)
    · rw [hXw Q]
      conv_lhs => rw [show Pre' ++ winv (ctxR T).inv (V.rotate kr') ++ winv (ctxR T).inv (V.rotate kr') ++
          winv (ctxR T).inv (V.rotate kr') ++ Q =
          Pre' ++ winv (ctxR T).inv (V.rotate kr') ++
          (winv (ctxR T).inv ((V.rotate kr').drop 1) ++ winv (ctxR T).inv ((V.rotate kr').take 1)) ++
          winv (ctxR T).inv (V.rotate kr') ++ Q by rw [← hsplitY]]
      simp only [List.append_assoc]
    · simp only [List.length_append, winv_length, List.length_drop, yl]
      omega
    · simp only [List.length_append, winv_length, List.length_drop, yl, l1]
      omega
  clear hX' hXX hdrop hPatInv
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
      FracPower (V.rotate kr') (S71d.seg (Cw T dec A' E B') i₁ j₁) := by
    apply S71b.fracPower_rotate nr.1.length_pos _ kr'
    apply S71.fracPower_infix (show FracPower V (GapMid.pw V τ) from ⟨τ, List.infix_refl _⟩)
    rw [← winSpell]
    exact S71d.seg_sub _ hi hj
  clear decomp whole winSpell
  have perZ : ∀ s t, pp ≤ s → s ≤ t → t ≤ qq → q0 T dec A' E B' L₁ ≤ cc + (s - pp) →
      FracPower (V.rotate kr') (S71d.seg Z s t) := by
    intro s t h1 h2 h3 h4
    have al := align (i := cc + (s - pp)) (l := t - s) (by omega) (by omega)
    rw [show pp + (cc + (s - pp) - cc) = s by omega, show s + (t - s) = t by omega] at al
    rw [← al]
    exact winFrac (by omega) (by omega)
  obtain ⟨d0, hd0⟩ : ∃ d0, d0 + qq = Z.length := ⟨Z.length - qq, by omega⟩
  have hXlen := lXp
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
    by_cases hz : zb ≤ p1
    · exact mark_seg fz h00 h0 hz (by rw [lpiece, winv_length]; omega)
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
      have hper : FracPower (V.rotate kr') (S71d.seg Z (Z.length - R.length) (Z.length - b)) := by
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
      exact mark_seg nf (seg0 Q) ho (by omega) (by rw [lpi]; omega)
    obtain ⟨S', ho'⟩ := L519.longOcc_common_prefix (R' := Q) hQ1
      (by simp only [List.length_append, winv_length]; omega)
    have hu' : OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) (winv (ctxR T).inv S).length (winv (ctxR T).inv u) :=
      ⟨_, S', ho', rfl⟩
    have ed : (winv (ctxR T).inv S).length + (winv (ctxR T).inv u).length +
        (winv (ctxR T).inv (S71d.seg Z qq P.length)).length = d0 := by
      rw [winv_length, winv_length, lside]; omega
    have hR : FracPower (winv (ctxR T).inv (V.rotate kr'))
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
      (by rw [lY', lw', wl]; omega) hkl
  have p21' : Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 2 =
      Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 1 ++
        (winv (ctxR T).inv [] ++ winv (ctxR T).inv (w0 a₀' a₁' mm)) := by
    show GapMid.pw _ (1+1) ++ _ = (GapMid.pw _ 1 ++ _) ++ _
    rw [GapMid.pw_succ', winv_append]; simp only [List.append_assoc]
  have hafter : ∀ e₀, e₀ < d0 + 1 → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧
      (ctxR T).Sep N ∧ ∀ Q : Wd m,
        (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).drop e₀ =
          (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    obtain ⟨N, M₀, d, Z₀, hd, hN, hQ⟩ := prefix_blockP (C := ctxR T) (by rw [ctxR_S, ctxR_τ]) Di
      (Pre := Pre') (e := e₀) (by omega)
    refine ⟨N, M₀, d, Z₀ ++ (winv (ctxR T).inv [] ++ winv (ctxR T).inv (w0 a₀' a₁' mm)), hd, hN,
      fun Q => ?_⟩
    rw [hXpat Q, p21']
    rw [show Pre' ++ (Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 1 ++
        (winv (ctxR T).inv [] ++ winv (ctxR T).inv (w0 a₀' a₁' mm))) ++ Q =
        (Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 1) ++
        ((winv (ctxR T).inv [] ++ winv (ctxR T).inv (w0 a₀' a₁' mm)) ++ Q) by simp only [List.append_assoc], hQ]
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

theorem fourMarkR15SN_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : FourMarkR15SN T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ a₀' a₁' kr' j win
    seam thick hG data' brk frame0 hU₀ hbq hj4 hj a4 b4 a3 b1 m2 m3
  by_cases hden : LapDense (ctxR T) (winv (ctxR T).inv (V.rotate kr'))
  · have m0 : s₀ + S₀.length ≤ U₀.length + (j - 1) * V.length := by
      have := Nat.mul_le_mul_right V.length (show j - 4 ≤ j - 1 by omega); omega
    exact fourMarkR15DN_holds T dec hT hodd h hn win thick hG data' brk frame0 hU₀ hbq
      (by omega) hj m2 m3 m0 hden
  · exact fourMarkR15SpN_holds T dec hT hodd h hn win seam thick hG data' brk frame0 hU₀ hbq hj4 hj
      a4 b4 a3 b1 m2 m3 hden

theorem burnside_infinite_15_uncond {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 557 ≤ n) :
    Infinite (Burnside m n) :=
  burnside_infinite_15_ofM1 hm hodd hn fun k s =>
    fourMarkR15SN_holds s.val _ s.property.1 hodd rfl (by omega)

end BurnsideOdd.Lay15
