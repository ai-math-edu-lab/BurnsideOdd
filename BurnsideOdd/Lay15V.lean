import BurnsideOdd.Lay15T

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 8000000 in
theorem fiveMarkL15_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : FiveMarkL15 T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ j win thick hG hq0s frame0 hU0 hU0'
    hj m0 m4 m5
  have hτ : 5 ≤ τ := by omega
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨fw,bad,stE,rightS,sx,-,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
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
  have tv : τ * V.length = 15 * V.length := by rw [h]
  have jv : j * V.length ≤ 9 * V.length := Nat.mul_le_mul_right _ (by omega)
  have e4 : (j + 4) * V.length = j * V.length + 4 * V.length := by ring
  have e5 : (j + 5) * V.length = j * V.length + 5 * V.length := by ring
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
    seg_aligned (W := Cw T dec A' E B') (Z := Z) (g := pp) (bs.trans hs3C) cb (by rw [eqEnd]; exact hqZ)
      (by rw [eqEnd]; exact old) lo hi
  obtain ⟨k1, hk1⟩ : ∃ k1, WinLow.cut1 L pp qq = k1 := ⟨_, rfl⟩
  rw [hk1] at m4
  have Upos : 1 ≤ U₀.length := by omega
  obtain ⟨p, hp⟩ : ∃ p, p = pp + (U₀.length + j * V.length - cc) := ⟨_, rfl⟩
  have k1pp : pp < k1 := by omega
  have k1L : k1 ≤ L.length := by
    have h1 : k1 ≤ max pp L.length := by
      rw [← hk1]; exact max_le_max le_rfl (min_le_left _ _)
    rcases le_max_iff.1 h1 with h2 | h2
    · exact (Nat.lt_irrefl _ (lt_of_lt_of_le k1pp h2)).elim
    · exact h2
  have pL : p + 4 * V.length ≤ L.length := by omega
  have pq : p + 5 * V.length ≤ qq := by omega
  have ppL : pp < L.length := by omega
  have fr5 : S71d.seg (Cw T dec A' E B') (U₀.length + j * V.length) (U₀.length + j * V.length + 5 * V.length) =
      GapMid.pw (V.rotate kr) 5 := by
    have e : GapMid.pw (V.rotate kr) (τ-1) = GapMid.pw (V.rotate kr) j ++
        GapMid.pw (V.rotate kr) 5 ++ GapMid.pw (V.rotate kr) (τ-1-j-5) := by
      rw [← GapMid.pw_add, ← GapMid.pw_add]; congr 1; omega
    apply S71d.seg_eq (P := U₀ ++ GapMid.pw (V.rotate kr) j)
      (Q := GapMid.pw (V.rotate kr) (τ-1-j-5) ++ W₀)
    · rw [frame0, e]; simp only [List.append_assoc]
    · rw [List.length_append, GapMid.length_pw, yl]
    · rw [List.length_append, GapMid.length_pw, GapMid.length_pw, yl]
  have oldZ5 : S71d.seg Z p (p + 5 * V.length) = GapMid.pw (V.rotate kr) 5 := by
    have al := align (i := U₀.length + j * V.length) (l := 5 * V.length) (by omega) (by omega)
    rw [← hp] at al
    exact al.symm.trans fr5
  have zfull := eq_of_seg oldZ5 (by omega)
  have tp : (Z.take p).length = p := by rw [List.length_take]; omega
  have pw54 : GapMid.pw (V.rotate kr) 5 = GapMid.pw (V.rotate kr) 4 ++ V.rotate kr :=
    GapMid.pw_succ' _ 4
  have zsplit : Z = (Z.take p ++ GapMid.pw (V.rotate kr) 4) ++
      (V.rotate kr ++ Z.drop (p + 5 * V.length)) := by
    conv_lhs => rw [zfull]
    rw [pw54]; simp only [List.append_assoc]
  have hXp : Z.take (p + 4 * V.length) = Z.take p ++ GapMid.pw (V.rotate kr) 4 := by
    conv_lhs => rw [zsplit]
    rw [List.take_left' (by rw [List.length_append, tp, GapMid.length_pw, yl])]
  have pw4 : GapMid.pw (V.rotate kr) 4 = Pat (V.rotate kr) (w0 a₀ a₁ mm) 3 ++ G := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, GapMid.pw_succ', eqY]; simp only [Pat, List.append_assoc]
  have hXpat : ∀ Q : Wd m, Z.take (p + 4 * V.length) ++ Q =
      Z.take p ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 3 ++ (G ++ Q) := by
    intro Q; rw [hXp, pw4]; simp only [List.append_assoc]
  have hXlen : (Z.take (p + 4 * V.length)).length = p + 4 * V.length := by
    rw [List.length_take]; omega
  obtain ⟨P, u, S, E₂, hTu, hE₂, hS⟩ := stE.2 ppL (by omega)
  obtain ⟨hl, hmem⟩ := hTu
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length hl.1; simpa only [List.length_append] using this
  have lenS : S.length = E₂.length + (Z.length - pp) := by
    rw [hS, List.length_append, List.length_drop]
  have Pupp : P.length + u.length + E₂.length = pp := by omega
  have hZE : Z = (P ++ u) ++ E₂ ++ Z.drop pp := by
    conv_lhs => rw [hl.1, hS]
    simp only [List.append_assoc]
  have hLA : L <+: A := anc.2.1.trans inst.1.2.2.1
  have hκ : ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) + ((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ ((11*τ+5 : ℕ) : ℚ) := by exact_mod_cast (by omega : 7*τ+4 ≤ 11*τ+5)
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HA, hfix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn inst.1.1
  obtain ⟨A₁, hA₁⟩ := hLA
  obtain ⟨e, he⟩ : ∃ e, e = p + 4 * V.length := ⟨_, rfl⟩
  rw [← he] at hXp hXpat hXlen
  have heL : e ≤ L.length := by omega
  have hZe : Z.take e = L.take e := by
    rw [anc.1, List.append_assoc, List.take_append_of_le_length heL]
  have hAe : A.take e = L.take e := by
    rw [← hA₁, List.take_append_of_le_length heL]
  have eZQ : Z = Z.take e ++ Z.drop e := (List.take_append_drop e _).symm
  have eAQ : A = Z.take e ++ A.drop e := by
    rw [hZe, ← hAe, List.take_append_drop]
  have hPuQ : P ++ u <+: Z.take e :=
    List.prefix_of_prefix_length_le ⟨S, hl.1.symm⟩ (List.take_prefix e _)
      (by simp only [List.length_append, List.length_take]; omega)
  obtain ⟨M', hM'⟩ := hPuQ
  have eZ : Z = P ++ u ++ (M' ++ Z.drop e) := by
    conv_lhs => rw [eZQ, ← hM']
    simp only [List.append_assoc]
  have hA2 : Z.take e ++ A.drop e = P ++ u ++ (M' ++ A.drop e) := by
    rw [← hM']; simp only [List.append_assoc]
  have hSeq : S = M' ++ Z.drop e := by
    have h2 := hl.1.symm.trans eZ
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  have hu : OccAt (ctxR T) (5 * τ + 3) Z P.length u := ⟨P, S, hl, rfl⟩
  rw [hSeq] at hl
  have hlt : P.length + u.length < (Z.take e).length := by rw [hXlen]; omega
  have hlQ : (ctxR T).LongOcc (5 * τ + 3) (Z.take e ++ Z.drop e) P u (M' ++ Z.drop e) := by
    rw [← eZQ]; exact hl
  obtain ⟨S', hS'⟩ := L519.longOcc_common_prefix (R' := A.drop e) hlQ hlt
  have hS'eq : S' = M' ++ A.drop e := by
    have h2 := hS'.1.symm.trans hA2
    simpa only [List.append_assoc, List.append_cancel_left_eq] using h2
  rw [hS'eq, hA2] at hS'
  have HZ' : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) := by rw [← eZ]; exact HZ
  have HA' : (ctxR T).WordHyp (5 * τ + 3) (P ++ u ++ (M' ++ A.drop e)) := by
    rw [← hA2, ← eAQ]; exact HA
  have hlZ : (ctxR T).LongOcc (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) P u (M' ++ Z.drop e) := by
    rw [← eZ]; exact hl
  have hXl : (P ++ u ++ M').length = e := by rw [hM', hXlen]
  have hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ M' ++ Q) b v → b ≤ p - 1 →
      b + v.length < p + V.length := by
    intro Q b v ho hb
    rw [hM'] at ho
    by_contra! hcon
    exact mark_occ T hC (by omega) data (by omega) hG eqY (W := Z.take e ++ Q) (Pre := Z.take p)
      (N := 4) (i := 0) (by rw [hXp]) (by norm_num) ho (by rw [tp]; omega) (by rw [tp, yl]; omega)
  have hright : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ M' ++ Q) b v → p - 1 < b →
      (P ++ u ++ M').length ≤ b + v.length → p + 3 * V.length - 1 < b := by
    intro Q b v ho hb hend
    rw [hM'] at ho hend
    rw [hXlen] at hend
    by_contra! hcon
    exact mark_occ T hC (by omega) data (by omega) hG eqY (W := Z.take e ++ Q) (Pre := Z.take p)
      (N := 4) (i := 3) (by rw [hXp]) (by norm_num) ho (by rw [tp, yl]; omega)
      (by rw [tp, yl]; omega)
  have hfar : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) b v → p - 1 < b →
      (P ++ u ++ M').length ≤ b := by
    intro b v ho hb
    rw [← eZ] at ho
    rw [hXl]
    by_contra! hcon
    by_cases hend : p + 4 * V.length + (w0 a₀ a₁ mm).length + 1 ≤ b + v.length
    · exact mark_occ T hC (by omega) data (by omega) hG eqY (W := Z) (Pre := Z.take p)
        (N := 5) (i := 4) zfull (by norm_num) ho (by rw [tp, yl]; omega) (by rw [tp, yl]; omega)
    · have al := align (i := U₀.length + j * V.length - 1) (l := 5 * V.length + 1) (by omega)
        (by omega)
      rw [show pp + (U₀.length + j * V.length - 1 - cc) = p - 1 by omega] at al
      have hq1 : U₀.length + j * V.length - 1 + (5 * V.length + 1) ≤
          q0 T dec A' E B' L₁ + τ * V.length := by omega
      exact L718.noLong_transfer T al (by omega) (by omega) (by omega) hq1 noLong b v ho hb
        (by omega)
  have hiso2 : ∀ (Q : Wd m) i kk, i ≤ p + V.length → (P ++ u ++ M').length ≤ kk →
      kk ≤ (P ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hk hkl ⊢
    rw [hXlen] at hk
    exact Inert.strongIso_win D (K := 3) (i := 1) (by norm_num) (hXpat Q) (by rw [tp, yl]; omega)
      (by rw [tp, yl]; omega) hkl
  have hiso0 : ∀ (Q : Wd m) i kk, i ≤ p - 1 → p + 3 * V.length - 1 < kk →
      kk ≤ (P ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hkl ⊢
    exact Inert.strongIso_win D (K := 3) (i := 0) (by norm_num) (hXpat Q) (by rw [tp, yl]; omega)
      (by rw [tp, yl]; omega) hkl
  have hsep : ∀ (Q : Wd m) i kk, i < p + V.length → p + 3 * V.length - 1 < kk →
      kk ≤ (P ++ u ++ M' ++ Q).length → (ctxR T).Sep (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hkl ⊢
    exact Inert.sep_win (by rw [ctxR_S, ctxR_τ]) D (K := 3) (i := 1) (by norm_num) (hXpat Q)
      (by rw [tp, yl]; omega) (by rw [tp, yl]; omega) hkl
  have hafter : ∀ e₀, e₀ < p + V.length → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧
      (ctxR T).Sep N ∧ ∀ Q : Wd m,
        (P ++ u ++ M' ++ Q).drop e₀ = (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    obtain ⟨N, M₀, d, Z₀, hd, hN, hQ⟩ := block_after3 (C := ctxR T) (by rw [ctxR_S, ctxR_τ]) D
      (Q := Z.take p ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 3) rfl (e₀ := e₀) (by rw [tp, yl]; omega)
    refine ⟨N, M₀, d, Z₀ ++ G, hd, hN, fun Q => ?_⟩
    rw [hM', hXpat Q, hQ (G ++ Q)]
    simp only [List.append_assoc]
  have hent : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) b v → P.length < b →
      b ≤ p - 1 → p - 1 < b + v.length →
      ∀ f ∈ (ctxR T).Root, FracPower f v → v.length ≤ (7 * τ + 4) * f.length := by
    intro b v ho hPb hbx hxe f hf hfv
    rw [← eZ] at ho
    have hvZ := ho.end_le
    have hfl := (hC.root_primitive f hf).length_pos
    have endle : b + v.length ≤ p + (w0 a₀ a₁ mm).length := by
      by_contra! hcon
      exact mark_occ T hC (by omega) data (by omega) hG eqY (W := Z) (Pre := Z.take p)
        (N := 5) (i := 0) zfull (by norm_num) ho (by rw [tp]; omega) (by rw [tp, yl]; omega)
    have hvseg : S71d.seg Z b (b + v.length) = v := by
      rw [seg_eq_win, Nat.add_sub_cancel_left]; exact ho.win
    have old3 : ∀ s', b ≤ s' → pp ≤ s' → s' ≤ b + v.length →
        b + v.length - s' < (5 * τ + 3) * f.length := by
      intro s' h1 h2 h3
      have sub : S71d.seg Z s' (b + v.length) <:+: v := by
        have := S71d.seg_sub Z (i := b) (j := b + v.length) h1 (le_refl (b + v.length))
        rwa [hvseg] at this
      have al := align (i := cc + (s' - pp)) (l := b + v.length - s') (by omega) (by omega)
      rw [show pp + (cc + (s' - pp) - cc) = s' by omega,
        show s' + (b + v.length - s') = b + v.length by omega] at al
      have fr : FracPower f (S71d.seg (Cw T dec A' E B') (cc + (s' - pp)) (cc + (s' - pp) + (b + v.length - s'))) := by
        rw [al]; exact S71.fracPower_infix hfv sub
      have := win_short T dec hτ hn fw (by omega) (by omega) (s := cc + (s' - pp))
        (e := cc + (s' - pp) + (b + v.length - s')) (by omega) (by omega) (by omega) hf fr
      omega
    have q7 : (7 * τ + 4) * f.length = 7 * (τ * f.length) + 4 * f.length := by ring
    have q5 : (5 * τ + 3) * f.length = 5 * (τ * f.length) + 3 * f.length := by ring
    by_cases hbp : pp ≤ b
    · have := old3 b le_rfl hbp (by omega)
      omega
    · have h3 := old3 pp (by omega) le_rfl (by omega)
      have hE₂piece : (win Z (max b (P.length + u.length))
          (pp - max b (P.length + u.length))).length < (ctxR T).S * f.length := by
        apply CanAlt.frac_in_side hC hE₂ hf
        · apply S71.fracPower_infix hfv
          rw [← ho.win]
          exact win_sub Z (le_max_left _ _) (by omega) hvZ
        · have hE := win_of_eq hZE
          have hsub := win_sub Z (i := (P ++ u).length) (l := E₂.length)
            (j := max b (P.length + u.length)) (m := pp - max b (P.length + u.length))
            (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
            (by simp only [List.length_append]; omega)
          rw [hE] at hsub
          exact hsub
      rw [win_length (by omega), ctxR_S] at hE₂piece
      by_cases hbu : b < P.length + u.length
      · obtain ⟨bu, hbu', hfbu, -⟩ := hu.root
        have hov := OccAt.overlap hC hu ho hPb hbu' hfbu hf hfv
        rw [ctxR_τ] at hov
        have hm : (τ + 1) * min bu.length f.length ≤ τ * f.length + f.length := by
          have := Nat.mul_le_mul_left (τ + 1) (Nat.min_le_right bu.length f.length)
          have e : (τ + 1) * f.length = τ * f.length + f.length := by ring
          omega
        omega
      · omega
  have key := decTransferMk T hτ (by omega) (L := []) (M := P) (u := u) (M' := M')
    (R := Z.drop e) (R' := A.drop e) (x := p - 1) (E := p + V.length)
    (R3 := p + 3 * V.length - 1) HZ' HA' hlZ hS'
    (by simp only [List.nil_append, List.length_append]; omega) (by omega) (by omega)
    (by simp only [List.nil_append]; rw [hXl]; omega) hfar hleft hright hiso2 hiso0 hsep hafter hent
  simp only [List.nil_append] at key
  rw [← eZ, ← hA2, ← eAQ, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

end BurnsideOdd.Lay15
