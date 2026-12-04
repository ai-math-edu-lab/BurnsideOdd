import BurnsideOdd.Lay15ZA

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def FourMarkR15D : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ : Wd m} {j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G ≠ [] →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) (τ-1) ++ W₀ →
    q0 T dec A' E B' L₁ < U₀.length → U₀.length ≤ q0 T dec A' E B' L₁ + V.length →
    s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
    1 ≤ j → j + 3 ≤ τ - 1 →
    s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) + (WinLow.cut2 L M pp qq - WinLow.cut1 L pp qq)
      ≤ U₀.length - 1 + j * V.length →
    U₀.length - 1 + (j + 3) * V.length < s₀ + S₀.length + (qq - pp) →
    s₀ + S₀.length ≤ U₀.length - 1 + (j - 1) * V.length →
    LapDense (ctxR T) (winv (ctxR T).inv (V.rotate kr)) → False

set_option maxHeartbeats 16000000 in
theorem fourMarkR15D_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : FourMarkR15D T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ j win thick hG frame0
    hU0 hU0' hbq hj1 hj m2 m4 m0 hden
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at m0
  let := fbOrd m
  have hτ : 5 ≤ τ := by omega
  have K := ctxR_std T (by omega : 2 ≤ τ) (by omega : 34*τ+14 ≤ n)
  have hC := K.ax
  obtain ⟨fw,bad,stE,rightS,sx,-,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  clear bad sx leftFl rightBound rightFrac leftFrac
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
  clear c1 c2 c3 m2' k2le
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
  clear sideR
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
  clear eF0 hF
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
  have hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q) b v → b ≤ xx →
      b + v.length < Pre'.length + V.length := by
    intro Q b v ho hb
    by_contra! hcon
    exact mark_seg nf (seg0 Q) ho (by omega) (by rw [lg']; omega)
  have hright : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q) b v → xx < b →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ b + v.length →
      xx + 2 * V.length < b := by
    intro Q b v ho hb hend
    by_contra! hcon
    exact mark_seg nf (seg2 Q) ho (by omega) (by rw [lg']; omega)
  have hden' : LapDense (ctxR T) (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm)) := by
    rw [eqY, winv_append] at hden; exact hden
  have isoWX : (ctxR T).StrongIsoIn (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
      (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm))) := by
    obtain ⟨d₁, hd₁, d₂, hd₂, Mm, s, t, hst⟩ := hden'
    obtain ⟨s', t', hst'⟩ := Di.pow
    refine ⟨_, Di.root, d₁, hd₁, d₂, hd₂, t' ++ s, Mm, s', t, ?_⟩
    rw [← hst, ← hst']; simp only [List.append_assoc]
  have sepW : (ctxR T).Sep (winv (ctxR T).inv (w0 a₀ a₁ mm)) := by
    have sep0 : (ctxR T).Sep (List.replicate (ctxR T).τ (winv (ctxR T).inv (a₀ ++ a₁))).flatten :=
      ⟨_, winv (ctxR T).inv (a₀ ++ a₁), Di.root, ⟨(ctxR T).τ, List.infix_refl _⟩, List.infix_refl _,
        by rw [length_flatten_replicate]; exact Nat.mul_le_mul_right _ (by rw [ctxR_S, ctxR_τ])⟩
    exact sep_mono sep0 Di.pow
  have hXw : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      Pre' ++ (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
        (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm))) ++
        ((winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm)) ++
          (winv (ctxR T).inv (G.drop (G.length - 1)) ++ Q)) := by
    intro Q
    rw [hXpat Q]
    simp only [Pat, GapMid.pw, List.replicate, List.flatten_cons, List.flatten_nil, List.append_nil,
      winv_append, List.append_assoc]
  have hXw2 : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      (Pre' ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv G) ++
        (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
          (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm))) ++
        (winv (ctxR T).inv (G.drop (G.length - 1)) ++ Q) := by
    intro Q; rw [hXw Q]; simp only [List.append_assoc]
  have hXw3 : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      (Pre' ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv G) ++
        winv (ctxR T).inv (w0 a₀ a₁ mm) ++
        ((winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm)) ++
          (winv (ctxR T).inv (G.drop (G.length - 1)) ++ Q)) := by
    intro Q; rw [hXw Q]; simp only [List.append_assoc]
  have lG' : (winv (ctxR T).inv G).length = G.length := winv_length _ _
  have lPWG : (Pre' ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv G).length =
      Pre'.length + V.length := by
    have w2 := wG
    simp only [List.length_append, winv_length] at w2 ⊢; omega
  have lWX : (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
      (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm))).length =
      (w0 a₀ a₁ mm).length + V.length := by
    have w2 := wG
    simp only [List.length_append, winv_length] at w2 ⊢; omega
  have lXp : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length =
      Pre'.length + 2 * V.length + (w0 a₀ a₁ mm).length + 1 := by
    have := congrArg List.length (hXw [])
    rw [List.append_nil] at this
    have w2 := wG
    rw [this]; simp only [List.length_append, winv_length, List.length_drop, List.length_nil] at w2 ⊢; omega
  have hiso2 : ∀ (Q : Wd m) i' kk, i' ≤ Pre'.length + V.length →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).StrongIsoIn (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    rw [← L718.seg_eq_win]
    refine strongIso_mono isoWX ?_
    have e := S71d.seg_eq (hXw2 Q) rfl rfl
    have sub := S71d.seg_sub (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) (i := i') (j := kk)
      (i' := (Pre' ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv G).length)
      (j' := (Pre' ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv G).length +
        (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
          (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm))).length)
      (by rw [lPWG]; omega) (by rw [lPWG, lWX]; omega)
    rwa [e] at sub
  have hiso0 : ∀ (Q : Wd m) i' kk, i' ≤ xx → xx + 2 * V.length < kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).StrongIsoIn (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    rw [← L718.seg_eq_win]
    refine strongIso_mono isoWX ?_
    have e := S71d.seg_eq (hXw Q) rfl rfl
    have sub := S71d.seg_sub (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) (i := i') (j := kk) (i' := Pre'.length)
      (j' := Pre'.length + (winv (ctxR T).inv (w0 a₀ a₁ mm) ++
          (winv (ctxR T).inv G ++ winv (ctxR T).inv (w0 a₀ a₁ mm))).length)
      (by omega) (by rw [lWX]; omega)
    rwa [e] at sub
  have hsep : ∀ (Q : Wd m) i' kk, i' < Pre'.length + V.length → xx + 2 * V.length < kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).Sep (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    rw [← L718.seg_eq_win]
    refine sep_mono sepW ?_
    have e := S71d.seg_eq (hXw3 Q) rfl rfl
    have sub := S71d.seg_sub (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) (i := i') (j := kk)
      (i' := (Pre' ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv G).length)
      (j' := (Pre' ++ winv (ctxR T).inv (w0 a₀ a₁ mm) ++ winv (ctxR T).inv G).length +
        (winv (ctxR T).inv (w0 a₀ a₁ mm)).length)
      (by rw [lPWG]; omega) (by rw [lPWG, winv_length]; omega)
    rwa [e] at sub
  have p21 : Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 2 =
      winv (ctxR T).inv (G ++ w0 a₀ a₁ mm) ++
        Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1 := by
    show GapMid.pw _ (1+1) ++ _ = _ ++ (GapMid.pw _ 1 ++ _)
    rw [GapMid.pw_succ, List.append_assoc]
  have hafter : ∀ e₀, e₀ < Pre'.length + V.length → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧
      (ctxR T).Sep N ∧ ∀ Q : Wd m,
        (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).drop e₀ =
          (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    obtain ⟨N, M₀, d, Z₀, hd, hN, hQ⟩ := prefix_blockP (C := ctxR T) (by rw [ctxR_S, ctxR_τ]) Di
      (Pre := Pre' ++ winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (e := e₀)
      (by rw [List.length_append, lY']; omega)
    refine ⟨N, M₀, d, Z₀ ++ winv (ctxR T).inv (G.drop (G.length - 1)), hd, hN, fun Q => ?_⟩
    rw [hXpat Q, p21]
    rw [show Pre' ++ (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm) ++
        Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1) ++
        (winv (ctxR T).inv (G.drop (G.length - 1)) ++ Q) =
        ((Pre' ++ winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) ++
          Pat (winv (ctxR T).inv (G ++ w0 a₀ a₁ mm)) (winv (ctxR T).inv (w0 a₀ a₁ mm)) 1) ++
          (winv (ctxR T).inv (G.drop (G.length - 1)) ++ Q) by simp only [List.append_assoc], hQ]
    simp only [List.append_assoc]
  clear hXw hXw2 hXw3 lG' lPWG lWX lXp isoWX sepW hden' p21
  have hfar : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      (winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e'))) b v → xx < b →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ b := by
    intro b v hov hb
    rw [← eZ0] at hov
    have hve := hov.end_le
    have h0 := occAt_of_winv hC hov
    rw [winv_length] at hve
    obtain ⟨zb, hzb⟩ : ∃ zb, zb + b + v.length = Z.length := ⟨Z.length - b - v.length, by omega⟩
    rw [show Z.length - b - v.length = zb by omega] at h0
    by_contra! hcon
    by_cases hz : zb ≤ p1 + 1
    · exact mark_seg fz h00 h0 hz (by rw [hG1, winv_length]; omega)
    · have al := align (i := mu) (l := 4 * V.length + 1) (by omega) (by omega)
      rw [show pp + (mu - cc) = p1 by omega] at al
      have hq1 : mu + (4 * V.length + 1) ≤ q0 T dec A' E B' L₁ + τ * V.length := by omega
      exact L718.noLong_transfer T al (by omega) (by omega) (by omega) hq1 noLong _ _ h0
        (by omega) (by rw [winv_length]; omega)
  have hent : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      (winv (ctxR T).inv F ++ winv (ctxR T).inv (Z.take e'))) b v →
      (winv (ctxR T).inv S).length < b → b ≤ xx → xx < b + v.length →
      ∀ c ∈ (ctxR T).Root, FracPower c v → v.length ≤ (7 * τ + 4) * c.length := by
    intro b v hov hSb hbx hxe c hc hfv
    rw [← eZ0] at hov
    have hve := hov.end_le
    have h0 := occAt_of_winv hC hov
    rw [winv_length] at hve
    rw [winv_length] at hSb
    have hc' := hC.root_inv c hc
    have hfc' := fracPower_winv (ctxR T).inv hfv
    have lc' : (winv (ctxR T).inv c).length = c.length := winv_length _ _
    have hcl := (hC.root_primitive c hc).length_pos
    obtain ⟨zb, hzb⟩ : ∃ zb, zb + b + v.length = Z.length := ⟨Z.length - b - v.length, by omega⟩
    rw [show Z.length - b - v.length = zb by omega] at h0
    have hvseg : S71d.seg Z zb (zb + v.length) = winv (ctxR T).inv v := by
      rw [seg_eq_win, Nat.add_sub_cancel_left, ← winv_length (ctxR T).inv v]; exact h0.win
    have hstart : p1 + 1 + 3 * V.length < zb := by
      by_contra! hcon
      exact mark_seg fz h04 h0 hcon (by rw [hG1, winv_length]; omega)
    have fsub : ∀ s t, zb ≤ s → s ≤ t → t ≤ zb + v.length →
        FracPower (winv (ctxR T).inv c) (S71d.seg Z s t) := by
      intro s t h1 h2 h3
      apply S71.fracPower_infix hfc'
      rw [← hvseg]; exact S71d.seg_sub Z h1 h3
    have q7 : (7 * τ + 4) * c.length = 7 * (τ * c.length) + 4 * c.length := by ring
    have q5 : (5 * τ + 3) * c.length = 5 * (τ * c.length) + 3 * c.length := by ring
    by_cases hzq : zb + v.length ≤ qq
    · have o := oldPiece _ hc' zb (zb + v.length) (by omega) (by omega) hzq (by omega)
        (fsub _ _ le_rfl (by omega) le_rfl)
      rw [lc'] at o
      clear * - o q5 q7
      omega
    · have o := oldPiece _ hc' zb qq (by omega) (by omega) le_rfl (by omega)
        (fsub _ _ le_rfl (by omega) (by omega))
      rw [lc'] at o
      by_cases hzP : zb + v.length ≤ P.length
      · have s := sidePiece _ hc' (zb + v.length) (by omega) hzP
          (fsub _ _ (by omega) (by omega) le_rfl)
        rw [lc'] at s
        clear * - o s q5 q7 hzq
        omega
      · have s := sidePiece _ hc' P.length hqP le_rfl (fsub _ _ (by omega) (by omega) (by omega))
        rw [lc'] at s
        obtain ⟨bu, hbu, hfbu, -⟩ := hu.root
        have hov := OccAt.overlap hC h0 hu (by omega) hc' hfc' hbu hfbu
        rw [ctxR_τ, winv_length, lc'] at hov
        have hm : (τ + 1) * min c.length bu.length ≤ τ * c.length + c.length := by
          have := Nat.mul_le_mul_left (τ + 1) (Nat.min_le_left c.length bu.length)
          have e : (τ + 1) * c.length = τ * c.length + c.length := by ring
          omega
        clear * - o s q5 q7 hzq hzP hqP hov hm
        omega
  have key := decTransferMk T hτ (by omega) (L := []) (M := winv (ctxR T).inv S)
    (u := winv (ctxR T).inv u) (M' := winv (ctxR T).inv F) (R := winv (ctxR T).inv (Z.take e'))
    (R' := winv (ctxR T).inv B₀) (x := xx) (E := Pre'.length + V.length)
    (R3 := xx + 2 * V.length) H1 H2 hl1 hl2
    (by simp only [List.nil_append, List.length_append, winv_length]; omega) (by omega) (by omega)
    (by simp only [List.nil_append]; omega) hfar hleft hright hiso2 hiso0 hsep hafter hent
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
