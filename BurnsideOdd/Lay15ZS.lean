import BurnsideOdd.Lay15ZR

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

section Words

variable {α : Type*}

theorem lapsNext {C U Y W : List α} (hY : Y ≠ []) (hC : C = U ++ GapMid.pw Y 14 ++ (Y.take 1 ++ W))
    {i K : ℕ} (hiK : i + K ≤ 14) :
    S71d.seg C (U.length + i * Y.length) (U.length + i * Y.length + (K * Y.length + 1)) =
      GapMid.pw Y K ++ Y.take 1 := by
  have l1 : (Y.take 1).length = 1 := by
    rw [List.length_take]; have := List.length_pos_iff.mpr hY; omega
  have hpre : ∀ r, Y.take 1 <+: GapMid.pw Y r ++ Y.take 1 := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [GapMid.pw]
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [GapMid.pw_succ, List.append_assoc]
      exact (List.take_prefix 1 Y).trans (List.prefix_append _ _)
  obtain ⟨Rest, hRest⟩ := hpre (14 - i - K)
  have e : GapMid.pw Y 14 = GapMid.pw Y i ++ GapMid.pw Y K ++ GapMid.pw Y (14 - i - K) := by
    rw [← GapMid.pw_add, ← GapMid.pw_add]; congr 1; omega
  apply S71d.seg_eq (P := U ++ GapMid.pw Y i) (Q := Rest ++ W)
  · rw [hC, e]
    have : GapMid.pw Y (14 - i - K) ++ (Y.take 1 ++ W) = Y.take 1 ++ (Rest ++ W) := by
      rw [← List.append_assoc, ← hRest, List.append_assoc]
    simp only [List.append_assoc] at this ⊢
    rw [this]
  · simp only [List.length_append, GapMid.length_pw]
  · simp only [List.length_append, GapMid.length_pw, l1]

theorem pw_piece (Y : List α) (k : ℕ) :
    GapMid.pw Y (k+2) ++ Y.take 1 = (Y ++ Y.take 1) ++ (Y.drop 1 ++ GapMid.pw Y k ++ Y.take 1) := by
  rw [GapMid.pw_succ, GapMid.pw_succ]
  conv_lhs => rw [show Y ++ (Y ++ GapMid.pw Y k) ++ Y.take 1 =
    Y ++ ((Y.take 1 ++ Y.drop 1) ++ GapMid.pw Y k) ++ Y.take 1 by rw [List.take_append_drop]]
  simp only [List.append_assoc]

end Words

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem noGap_piece_nofrac (hτ : τ = 15) (hC : (ctxR T).Axioms) {V a₀' a₁' : Wd m} {kr' mm : ℕ}
    (data' : R78Data T V a₀' a₁' [] kr' mm) (thick : τ+1 ≤ mm) (brk : NoGapBrk a₀' a₁' (V.rotate kr')) :
    ∀ c ∈ (ctxR T).Root, FracPower c (V.rotate kr' ++ (V.rotate kr').take 1) → False := by
  intro b hb fp
  have eY : V.rotate kr' = GapMid.pw (a₀' ++ a₁') mm ++ a₀' := by
    have := data'.2.2.2.1; rw [List.append_nil] at this; exact this
  have ha := data'.1
  have hal := (hC.root_primitive _ ha).length_pos
  have pow : GapMid.pw (a₀' ++ a₁') ((ctxR T).τ + 1) <:+: V.rotate kr' ++ (V.rotate kr').take 1 := by
    rw [ctxR_τ, eY]
    have e : GapMid.pw (a₀' ++ a₁') mm = GapMid.pw (a₀' ++ a₁') (τ+1) ++
        GapMid.pw (a₀' ++ a₁') (mm - (τ+1)) := by
      rw [← GapMid.pw_add]; congr 1; omega
    rw [e]
    simp only [List.append_assoc]
    exact (List.prefix_append _ _).isInfix
  obtain ⟨r, hr⟩ := LeftEntry.root_of_pow_succ hC (by rw [ctxR_τ]; omega) ha hb fp pow
  have fa : FracPower (a₀' ++ a₁') (V.rotate kr' ++ (V.rotate kr').take 1) := by
    rw [hr]; exact S71b.fracPower_rotate (hC.root_primitive _ hb).length_pos fp r
  have pre0 : a₀' ++ a₁' <+: V.rotate kr' := by
    rw [eY]
    have p1 : a₀' ++ a₁' <+: GapMid.pw (a₀' ++ a₁') mm := by
      rw [← Nat.sub_add_cancel (show 1 ≤ mm by omega), GapMid.pw_succ]
      exact List.prefix_append _ _
    exact p1.trans (List.prefix_append _ _)
  exact brk _ (LeftEntry.frac_phase0 hal fa (pre0.trans (List.prefix_append _ _)))

theorem noGap_inv_nofrac (hτ : τ = 15) (hC : (ctxR T).Axioms) {V a₀' a₁' : Wd m} {kr' mm : ℕ}
    (data' : R78Data T V a₀' a₁' [] kr' mm) (thick : τ+1 ≤ mm) (brk : NoGapBrk a₀' a₁' (V.rotate kr')) :
    ∀ c ∈ (ctxR T).Root, FracPower c (winv (ctxR T).inv ((V.rotate kr').take 1) ++
      winv (ctxR T).inv (V.rotate kr')) → False := by
  intro c hc hf
  rw [← winv_append] at hf
  have h2 := fracPower_winv (ctxR T).inv hf
  rw [winv_winv hC.inv_inv] at h2
  exact noGap_piece_nofrac T hτ hC data' thick brk _ (hC.root_inv c hc) h2

set_option maxHeartbeats 16000000 in
theorem sixMarkR15N_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : SixMarkR15N T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ a₀' a₁' kr' j win
    thick hG data' brk frame0 hU₀ hj1 hj m2 m5 m0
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
  have iv : i * V.length ≤ 8 * V.length := Nat.mul_le_mul_right _ (by omega)
  have e1 : (i + 1) * V.length = i * V.length + V.length := by ring
  have e5 : (i + 1 + 5) * V.length = i * V.length + 6 * V.length := by ring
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
  have m5' : mu + (6 * V.length + 1) ≤ bb := by omega
  have m2' : cc + (k2 - pp) ≤ mu + V.length := by omega
  clear m0 m5 m2
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 + cc = pp + mu := ⟨pp + mu - cc, by omega⟩
  have pq : p1 + (6 * V.length + 1) ≤ qq := by omega
  have k2le : k2 ≤ p1 + V.length := by omega
  have LMle : L.length + M.length ≤ p1 + V.length := by
    by_contra hcon
    have := lt_min (Nat.lt_of_not_le hcon) (show p1 + V.length < qq by omega)
    omega
  clear c1 c2 c3 m2' k2le
  have fr6 : S71d.seg (Cw T dec A' E B') mu (mu + (6 * V.length + 1)) =
      GapMid.pw (V.rotate kr') 6 ++ (V.rotate kr').take 1 := by
    have := lapsNext hY0 frame0 (i := i) (K := 6) (by omega)
    rw [yl, ← hmu] at this
    exact this
  have oldZ : S71d.seg Z p1 (p1 + (6 * V.length + 1)) =
      GapMid.pw (V.rotate kr') 6 ++ (V.rotate kr').take 1 := by
    have al := align (i := mu) (l := 6 * V.length + 1) m0' m5'
    rw [show pp + (mu - cc) = p1 by omega] at al
    exact al.symm.trans fr6
  clear fr6
  have zfull := eq_of_seg oldZ (by omega)
  have tp : (Z.take p1).length = p1 := by rw [List.length_take]; omega
  have fz := noGap_piece_nofrac T h hC data' thick brk
  have lpiece : (V.rotate kr' ++ (V.rotate kr').take 1).length = V.length + 1 := by
    rw [List.length_append, yl, l1]
  have h00 : S71d.seg Z p1 (p1 + (V.rotate kr' ++ (V.rotate kr').take 1).length) =
      V.rotate kr' ++ (V.rotate kr').take 1 := by
    apply S71d.seg_eq (P := Z.take p1) (Q := (V.rotate kr').drop 1 ++ GapMid.pw (V.rotate kr') 4 ++
      (V.rotate kr').take 1 ++ Z.drop (p1 + (6 * V.length + 1)))
    · conv_lhs => rw [zfull]
      rw [show (6 : ℕ) = 4 + 2 from rfl, pw_piece]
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
  have pat5 : GapMid.pw (V.rotate kr') 6 = V.rotate kr' ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 4 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, GapMid.pw_succ, show (5 : ℕ) = 4 + 1 from rfl,
      GapMid.pw_succ', eqY]
    rfl
  have hdrop : Z.drop e' = Pat (V.rotate kr') (w0 a₀' a₁' mm) 4 ++
      ((V.rotate kr').take 1 ++ Z.drop (p1 + (6 * V.length + 1))) := by
    conv_lhs => rw [zfull, pat5]
    rw [show Z.take p1 ++ (V.rotate kr' ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 4 ++
        (V.rotate kr').take 1) ++ Z.drop (p1 + (6 * V.length + 1)) =
        (Z.take p1 ++ V.rotate kr') ++ (Pat (V.rotate kr') (w0 a₀' a₁' mm) 4 ++
          ((V.rotate kr').take 1 ++ Z.drop (p1 + (6 * V.length + 1)))) by
      simp only [List.append_assoc]]
    exact List.drop_left' (by rw [List.length_append, tp, yl, he'])
  clear pat5
  have hPatInv : winv (ctxR T).inv (Pat (V.rotate kr') (w0 a₀' a₁' mm) 4) =
      Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 4 := by
    have := Loc4.winv_pat (ctxR T).inv hC.inv_inv (w0 a₀' a₁' mm) [] 4
    rw [eqYG, ← this, winv_winv hC.inv_inv]
  obtain ⟨Pre', hPre'⟩ : ∃ Pre', Pre' = winv (ctxR T).inv (Z.drop (p1 + (6 * V.length + 1))) ++
      winv (ctxR T).inv ((V.rotate kr').take 1) := ⟨_, rfl⟩
  have hX' : winv (ctxR T).inv (Z.drop e') =
      Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 4 := by
    rw [hdrop, hPre']
    simp only [winv_append, hPatInv, List.append_assoc]
  have lPre' : Pre'.length + (p1 + (6 * V.length + 1)) = Z.length + 1 := by
    rw [hPre', List.length_append, winv_length, winv_length, List.length_drop, l1]; omega
  obtain ⟨xx, hxx⟩ : ∃ xx, xx + 1 = Pre'.length := ⟨Pre'.length - 1, by omega⟩
  have hXX : winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F =
      winv (ctxR T).inv (Z.drop e') := by
    rw [eF]; simp only [winv_append, List.append_assoc]
  have lX : (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length + e' =
      Z.length := by
    rw [hXX, winv_length, List.length_drop]; omega
  have hXpat : ∀ Q : Wd m, winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q =
      Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 4 ++ Q := by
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
  have ldrop : (winv (ctxR T).inv ((V.rotate kr').drop 1)).length = V.length - 1 := by
    rw [winv_length, List.length_drop, yl]
  have seg0 : ∀ Q : Wd m, S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) xx (xx + (winv (ctxR T).inv ((V.rotate kr').take 1) ++
        winv (ctxR T).inv (V.rotate kr')).length) =
      winv (ctxR T).inv ((V.rotate kr').take 1) ++ winv (ctxR T).inv (V.rotate kr') := by
    intro Q
    apply S71d.seg_eq (P := winv (ctxR T).inv (Z.drop (p1 + (6 * V.length + 1))))
      (Q := Pat (winv (ctxR T).inv (V.rotate kr')) (winv (ctxR T).inv (V.rotate kr')) 3 ++ Q)
    · rw [hXpat Q, Yi, wi, hPre']
      show _ = _ ++ _ ++ (GapMid.pw _ 3 ++ _ ++ Q)
      rw [show Pat (winv (ctxR T).inv (V.rotate kr')) (winv (ctxR T).inv (V.rotate kr')) 4 =
        GapMid.pw (winv (ctxR T).inv (V.rotate kr')) (3 + 1) ++ winv (ctxR T).inv (V.rotate kr')
        from rfl, GapMid.pw_succ]
      simp only [List.append_assoc]
    · rw [hPre', List.length_append, winv_length (ctxR T).inv ((V.rotate kr').take 1), l1] at hxx
      omega
    · rw [hPre', List.length_append, winv_length (ctxR T).inv ((V.rotate kr').take 1), l1] at hxx
      omega
  have seg4 : ∀ Q : Wd m, S71d.seg (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
      winv (ctxR T).inv F ++ Q) (xx + 4 * V.length)
      (xx + 4 * V.length + (winv (ctxR T).inv ((V.rotate kr').take 1) ++
        winv (ctxR T).inv (V.rotate kr')).length) =
      winv (ctxR T).inv ((V.rotate kr').take 1) ++ winv (ctxR T).inv (V.rotate kr') := by
    intro Q
    apply S71d.seg_eq (P := Pre' ++ GapMid.pw (winv (ctxR T).inv (V.rotate kr')) 3 ++
      winv (ctxR T).inv ((V.rotate kr').drop 1)) (Q := Q)
    · rw [hXpat Q, Yi, wi]
      show _ = _ ++ _ ++ Q
      rw [show Pat (winv (ctxR T).inv (V.rotate kr')) (winv (ctxR T).inv (V.rotate kr')) 4 =
        GapMid.pw (winv (ctxR T).inv (V.rotate kr')) 3 ++ winv (ctxR T).inv (V.rotate kr') ++
          winv (ctxR T).inv (V.rotate kr') by
        show GapMid.pw _ (3 + 1) ++ _ = _; rw [GapMid.pw_succ']]
      conv_rhs => rw [hsplitY]
      conv_lhs => rw [show Pre' ++ (GapMid.pw (winv (ctxR T).inv (V.rotate kr')) 3 ++
          winv (ctxR T).inv (V.rotate kr') ++ winv (ctxR T).inv (V.rotate kr')) ++ Q =
          Pre' ++ GapMid.pw (winv (ctxR T).inv (V.rotate kr')) 3 ++
          winv (ctxR T).inv (V.rotate kr') ++ winv (ctxR T).inv (V.rotate kr') ++ Q by
        simp only [List.append_assoc]]
      conv_lhs => rw [hsplitY]
      simp only [List.append_assoc]
    · simp only [List.length_append, GapMid.length_pw, winv_length, List.length_drop, yl]
      omega
    · simp only [List.length_append, GapMid.length_pw, winv_length, List.length_drop, yl, l1]
      omega
  have pat43 : Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 4 =
      Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 3 ++
        (winv (ctxR T).inv [] ++ winv (ctxR T).inv (w0 a₀' a₁' mm)) := by
    show GapMid.pw _ (3+1) ++ _ = (GapMid.pw _ 3 ++ _) ++ _
    rw [GapMid.pw_succ', winv_append]; simp only [List.append_assoc]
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
  have hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q) b v → b ≤ xx →
      b + v.length < Pre'.length + V.length := by
    intro Q b v ho hb
    by_contra! hcon
    exact mark_seg nf (seg0 Q) ho hb (by rw [lpi]; omega)
  have hright : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (winv (ctxR T).inv S ++
      winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q) b v → xx < b →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ b + v.length →
      xx + 4 * V.length < b := by
    intro Q b v ho hb hend
    by_contra! hcon
    exact mark_seg nf (seg4 Q) ho hcon (by rw [lpi]; omega)
  have hiso2 : ∀ (Q : Wd m) i' kk, i' ≤ Pre'.length + V.length →
      (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F).length ≤ kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).StrongIsoIn (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    exact Inert.strongIso_win Di (K := 4) (i := 1) (by norm_num) (hXpat Q) (by rw [lY']; omega)
      (by rw [lY', lw', wl]; omega) hkl
  have hiso0 : ∀ (Q : Wd m) i' kk, i' ≤ xx → xx + 4 * V.length < kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).StrongIsoIn (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    exact Inert.strongIso_win Di (K := 4) (i := 0) (by norm_num) (hXpat Q) (by rw [lY']; omega)
      (by rw [lY', lw', wl]; omega) hkl
  have hiso1 : ∀ (Q : Wd m) i' kk, i' < Pre'.length + V.length → xx + 4 * V.length < kk →
      kk ≤ (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).length →
      (ctxR T).StrongIsoIn (win (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++
        winv (ctxR T).inv F ++ Q) i' (kk - i')) := by
    intro Q i' kk hi hk hkl
    exact Inert.strongIso_win Di (K := 4) (i := 1) (by norm_num) (hXpat Q) (by rw [lY']; omega)
      (by rw [lY', lw', wl]; omega) hkl
  have hafter : ∀ e₀, e₀ < Pre'.length + V.length → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧
      (ctxR T).Sep N ∧ ∀ Q : Wd m,
        (winv (ctxR T).inv S ++ winv (ctxR T).inv u ++ winv (ctxR T).inv F ++ Q).drop e₀ =
          (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    obtain ⟨N, M₀, d, Z₀, hd, hN, hQ⟩ := block_after3 (C := ctxR T) (by rw [ctxR_S, ctxR_τ]) Di
      (Q := Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 3)
      rfl (e₀ := e₀) (by rw [lY']; omega)
    refine ⟨N, M₀, d, Z₀ ++ (winv (ctxR T).inv [] ++ winv (ctxR T).inv (w0 a₀' a₁' mm)), hd, hN,
      fun Q => ?_⟩
    rw [hXpat Q, pat43, show Pre' ++ (Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm))
        (winv (ctxR T).inv (w0 a₀' a₁' mm)) 3 ++ (winv (ctxR T).inv [] ++ winv (ctxR T).inv (w0 a₀' a₁' mm))) ++ Q =
        (Pre' ++ Pat (winv (ctxR T).inv ([] ++ w0 a₀' a₁' mm)) (winv (ctxR T).inv (w0 a₀' a₁' mm)) 3) ++
        ((winv (ctxR T).inv [] ++ winv (ctxR T).inv (w0 a₀' a₁' mm)) ++ Q) by simp only [List.append_assoc],
      hQ]
    simp only [List.append_assoc]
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
    · have al := align (i := mu) (l := 6 * V.length + 1) m0' m5'
      rw [show pp + (mu - cc) = p1 by omega] at al
      have hq1 : mu + (6 * V.length + 1) ≤ q0 T dec A' E B' L₁ + τ * V.length := by omega
      exact L718.noLong_transfer T al (by omega) (by omega) (by omega) hq1 noLong _ _ h0
        (by omega) (by rw [winv_length]; omega)
  have key := decTransferIso1 T hτ (by omega) (L := []) (M := winv (ctxR T).inv S)
    (u := winv (ctxR T).inv u) (M' := winv (ctxR T).inv F) (R := winv (ctxR T).inv (Z.take e'))
    (R' := winv (ctxR T).inv B₀) (x := xx) (E := Pre'.length + V.length)
    (R3 := xx + 4 * V.length) H1 H2 hl1 hl2
    (by simp only [List.nil_append, List.length_append, winv_length]; omega) (by omega) (by omega)
    (by simp only [List.nil_append]; omega) hfar hleft hright hiso2 hiso0 hiso1 hafter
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

def Residual15M4 : Prop :=
  SixMarkL15N T dec ∧ FiveMarkL15N T dec ∧ FiveMarkR15N T dec ∧ FourMarkR15SN T dec

theorem residual15N5_of_M4 (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (res : Residual15M4 T dec) : Residual15N5 T dec := by
  obtain ⟨a, b, c, d⟩ := res
  exact ⟨a, b, sixMarkR15N_holds T dec hT hodd h hn, c, d⟩

theorem burnside_infinite_15_ofM4 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 557 ≤ n)
    (res : ∀ (k : ℕ) (s : Final5.Stage3 m n 15 (k+1)), Residual15M4 s.val (s.val.dec (k+1))) :
    Infinite (Burnside m n) :=
  burnside_infinite_15_ofN5 hm hodd hn fun k s =>
    residual15N5_of_M4 s.val _ s.property.1 hodd rfl (by omega) (res k s)

end BurnsideOdd.Lay15
