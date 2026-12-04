import BurnsideOdd.Lay15ZT

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 16000000 in
theorem fiveMarkR15N_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : FiveMarkR15N T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ a₀' a₁' kr' j win
    thick hG data' brk frame0 hU₀ hbq hj1 hj m2 m4 m0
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
  have iv : i * V.length ≤ 9 * V.length := Nat.mul_le_mul_right _ (by omega)
  have e1 : (i + 1) * V.length = i * V.length + V.length := by ring
  have e4 : (i + 1 + 4) * V.length = i * V.length + 5 * V.length := by ring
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
  have m4' : mu + (5 * V.length + 1) ≤ bb := by omega
  have m2' : cc + (k2 - pp) ≤ mu + V.length := by omega
  clear m0 m4 m2
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 + cc = pp + mu := ⟨pp + mu - cc, by omega⟩
  have pq : p1 + (5 * V.length + 1) ≤ qq := by omega
  have k2le : k2 ≤ p1 + V.length := by omega
  have LMle : L.length + M.length ≤ p1 + V.length := by
    by_contra hcon
    have := lt_min (Nat.lt_of_not_le hcon) (show p1 + V.length < qq by omega)
    omega
  clear c1 c2 c3 m2' k2le
  have fr5 : S71d.seg (Cw T dec A' E B') mu (mu + (5 * V.length + 1)) =
      GapMid.pw (V.rotate kr') 5 ++ (V.rotate kr').take 1 := by
    have := lapsNext hY0 frame0 (i := i) (K := 5) (by omega)
    rw [yl, ← hmu] at this
    exact this
  have oldZ : S71d.seg Z p1 (p1 + (5 * V.length + 1)) =
      GapMid.pw (V.rotate kr') 5 ++ (V.rotate kr').take 1 := by
    have al := align (i := mu) (l := 5 * V.length + 1) m0' m4'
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
    apply S71d.seg_eq (P := Z.take p1) (Q := (V.rotate kr').drop 1 ++ GapMid.pw (V.rotate kr') 3 ++
      (V.rotate kr').take 1 ++ Z.drop (p1 + (5 * V.length + 1)))
    · conv_lhs => rw [zfull]
      rw [show (5 : ℕ) = 3 + 2 from rfl, pw_piece]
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
  have h04 : S71d.seg Z (p1 + 4 * V.length) (p1 + 4 * V.length + (V.rotate kr' ++ (V.rotate kr').take 1).length) =
      V.rotate kr' ++ (V.rotate kr').take 1 := by
    have := pieceAt hY0 zfull (t := 4) (by norm_num)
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
  have pat4 : GapMid.pw (V.rotate kr') 5 = V.rotate kr' ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 3 := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, GapMid.pw_succ, show (4 : ℕ) = 3 + 1 from rfl,
      GapMid.pw_succ', eqY]
    rfl
  have hdrop : Z.drop e' = Pat (V.rotate kr') (w0 a₀' a₁' mm) 3 ++
      ((V.rotate kr').take 1 ++ Z.drop (p1 + (5 * V.length + 1))) := by
    conv_lhs => rw [zfull, pat4]
    rw [show Z.take p1 ++ (V.rotate kr' ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 3 ++
        (V.rotate kr').take 1) ++ Z.drop (p1 + (5 * V.length + 1)) =
        (Z.take p1 ++ V.rotate kr') ++ (Pat (V.rotate kr') (w0 a₀' a₁' mm) 3 ++
          ((V.rotate kr').take 1 ++ Z.drop (p1 + (5 * V.length + 1)))) by
      simp only [List.append_assoc]]
    exact List.drop_left' (by rw [List.length_append, tp, yl, he'])
  clear pat4
  have hPatInv : winv (ctxR T).inv (Pat (V.rotate kr') (w0 a₀' a₁' mm) 3) =
      Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 3 := by
    have := Loc4.winv_pat (ctxR T).inv hC.inv_inv (w0 a₀' a₁' mm) [] 3
    rw [eqYG, ← this, winv_winv hC.inv_inv]
  obtain ⟨Pre', hPre'⟩ : ∃ Pre', Pre' = winv (ctxR T).inv (Z.drop (p1 + (5 * V.length + 1))) ++
      winv (ctxR T).inv ((V.rotate kr').take 1) := ⟨_, rfl⟩
  have hX' : winv (ctxR T).inv (Z.drop e') =
      Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 3 := by
    rw [hdrop, hPre']
    simp only [winv_append, hPatInv, List.append_assoc]
  have lPre' : Pre'.length + (p1 + (5 * V.length + 1)) = Z.length + 1 := by
    rw [hPre', List.length_append, winv_length, winv_length, List.length_drop, l1]; omega
  obtain ⟨xx, hxx⟩ : ∃ xx, xx + 1 = Pre'.length := ⟨Pre'.length - 1, by omega⟩
  have hXX : winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F =
      winv (ctxR T).inv (Z.drop e') := by
    rw [eF]; simp only [winv_append, List.append_assoc]
  have lX : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length + e' =
      Z.length := by
    rw [hXX, winv_length, List.length_drop]; omega
  have hXpat : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 3 ++ Q := by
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
  have seg0 : ∀ Q : Wd m, S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) xx (xx + (winv (ctxR T).inv ((V.rotate kr').take 1) ++
        winv (ctxR T).inv (V.rotate kr')).length) =
      winv (ctxR T).inv ((V.rotate kr').take 1) ++ winv (ctxR T).inv (V.rotate kr') := by
    intro Q
    apply S71d.seg_eq (P := winv (ctxR T).inv (Z.drop (p1 + (5 * V.length + 1))))
      (Q := Pat (winv (ctxR T).inv (V.rotate kr')) (winv (ctxR T).inv (V.rotate kr')) 2 ++ Q)
    · rw [hXpat Q, Yi, wi, hPre']
      show _ = _ ++ _ ++ (GapMid.pw _ 2 ++ _ ++ Q)
      rw [show Pat (winv (ctxR T).inv (V.rotate kr')) (winv (ctxR T).inv (V.rotate kr')) 3 =
        GapMid.pw (winv (ctxR T).inv (V.rotate kr')) (2 + 1) ++ winv (ctxR T).inv (V.rotate kr')
        from rfl, GapMid.pw_succ]
      simp only [List.append_assoc]
    · rw [hPre', List.length_append, winv_length (ctxR T).inv ((V.rotate kr').take 1), l1] at hxx
      omega
    · rw [hPre', List.length_append, winv_length (ctxR T).inv ((V.rotate kr').take 1), l1] at hxx
      omega
  have seg3 : ∀ Q : Wd m, S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) (xx + 3 * V.length)
      (xx + 3 * V.length + (winv (ctxR T).inv ((V.rotate kr').take 1) ++
        winv (ctxR T).inv (V.rotate kr')).length) =
      winv (ctxR T).inv ((V.rotate kr').take 1) ++ winv (ctxR T).inv (V.rotate kr') := by
    intro Q
    apply S71d.seg_eq (P := Pre' ++ GapMid.pw (winv (ctxR T).inv (V.rotate kr')) 2 ++
      winv (ctxR T).inv ((V.rotate kr').drop 1)) (Q := Q)
    · rw [hXpat Q, Yi, wi]
      rw [show Pat (winv (ctxR T).inv (V.rotate kr')) (winv (ctxR T).inv (V.rotate kr')) 3 =
        GapMid.pw (winv (ctxR T).inv (V.rotate kr')) 2 ++ winv (ctxR T).inv (V.rotate kr') ++
          winv (ctxR T).inv (V.rotate kr') by
        show GapMid.pw _ (2 + 1) ++ _ = _; rw [GapMid.pw_succ']]
      conv_lhs => rw [show Pre' ++ (GapMid.pw (winv (ctxR T).inv (V.rotate kr')) 2 ++
          winv (ctxR T).inv (V.rotate kr') ++ winv (ctxR T).inv (V.rotate kr')) ++ Q =
          Pre' ++ GapMid.pw (winv (ctxR T).inv (V.rotate kr')) 2 ++
          (winv (ctxR T).inv ((V.rotate kr').drop 1) ++ winv (ctxR T).inv ((V.rotate kr').take 1)) ++
          winv (ctxR T).inv (V.rotate kr') ++ Q by
        rw [← hsplitY]; simp only [List.append_assoc]]
      simp only [List.append_assoc]
    · simp only [List.length_append, GapMid.length_pw, winv_length, List.length_drop, yl]
      omega
    · simp only [List.length_append, GapMid.length_pw, winv_length, List.length_drop, yl, l1]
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
  have hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q) b v → b ≤ xx →
      b + v.length < Pre'.length + V.length := by
    intro Q b v ho hb
    by_contra! hcon
    exact mark_seg nf (seg0 Q) ho hb (by rw [lpi]; omega)
  have hright : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q) b v → xx < b →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ b + v.length →
      xx + 3 * V.length < b := by
    intro Q b v ho hb hend
    by_contra! hcon
    exact mark_seg nf (seg3 Q) ho hcon (by rw [lpi]; omega)
  have hiso2 : ∀ (Q : Wd m) i' kk, i' ≤ Pre'.length + V.length →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).StrongIsoIn (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    exact Inert.strongIso_win Di (K := 3) (i := 1) (by norm_num) (hXpat Q) (by rw [lY']; omega)
      (by rw [lY', lw', wl]; omega) hkl
  have hiso0 : ∀ (Q : Wd m) i' kk, i' ≤ xx → xx + 3 * V.length < kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).StrongIsoIn (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    exact Inert.strongIso_win Di (K := 3) (i := 0) (by norm_num) (hXpat Q) (by rw [lY']; omega)
      (by rw [lY', lw', wl]; omega) hkl
  have hsep : ∀ (Q : Wd m) i' kk, i' < Pre'.length + V.length → xx + 3 * V.length < kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).Sep (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    exact Inert.sep_win (by rw [ctxR_S, ctxR_τ]) Di (K := 3) (i := 1) (by norm_num) (hXpat Q)
      (by rw [lY']; omega) (by rw [lY', lw', wl]; omega) hkl
  have hafter : ∀ e₀, e₀ < Pre'.length + V.length → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧
      (ctxR T).Sep N ∧ ∀ Q : Wd m,
        (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).drop e₀ =
          (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    obtain ⟨N, M₀, d, Z₀, hd, hN, hQ⟩ := block_after3 (C := ctxR T) (by rw [ctxR_S, ctxR_τ]) Di
      (Q := Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 3)
      rfl (e₀ := e₀) (by rw [lY']; omega)
    refine ⟨N, M₀, d, Z₀, hd, hN, fun Q => ?_⟩
    rw [hXpat Q, hQ Q]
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
    by_cases hz : zb ≤ p1
    · exact mark_seg fz h00 h0 hz (by rw [lpiece, winv_length]; omega)
    · have al := align (i := mu) (l := 5 * V.length + 1) m0' m4'
      rw [show pp + (mu - cc) = p1 by omega] at al
      have hq1 : mu + (5 * V.length + 1) ≤ q0 T dec A' E B' L₁ + τ * V.length := by omega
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
    have hstart : p1 + 4 * V.length < zb := by
      by_contra! hcon
      exact mark_seg fz h04 h0 hcon (by rw [lpiece, winv_length]; omega)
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
    (R3 := xx + 3 * V.length) H1 H2 hl1 hl2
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

def Residual15M2 : Prop := FiveMarkL15N T dec ∧ FourMarkR15SN T dec

theorem residual15M3_of_M2 (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (res : Residual15M2 T dec) : Residual15M3 T dec := by
  obtain ⟨a, c⟩ := res
  exact ⟨a, fiveMarkR15N_holds T dec hT hodd h hn, c⟩

theorem burnside_infinite_15_ofM2 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 557 ≤ n)
    (res : ∀ (k : ℕ) (s : Final5.Stage3 m n 15 (k+1)), Residual15M2 s.val (s.val.dec (k+1))) :
    Infinite (Burnside m n) :=
  burnside_infinite_15_ofM3 hm hodd hn fun k s =>
    residual15M3_of_M2 s.val _ s.property.1 hodd rfl (by omega) (res k s)

end BurnsideOdd.Lay15
