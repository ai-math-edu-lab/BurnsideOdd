import BurnsideOdd.Lay15ZS

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

theorem pieceAt {α : Type*} {W Pre Y R : List α} (hY : Y ≠ [])
    {K : ℕ} (hW : W = Pre ++ (GapMid.pw Y K ++ Y.take 1) ++ R) {t : ℕ} (ht : t + 1 ≤ K) :
    S71d.seg W (Pre.length + t * Y.length) (Pre.length + t * Y.length + (Y.length + 1)) =
      Y ++ Y.take 1 := by
  have l1 : (Y.take 1).length = 1 := by
    rw [List.length_take]; have := List.length_pos_iff.mpr hY; omega
  obtain ⟨r, rfl⟩ : ∃ r, K = t + (r + 1) := ⟨K - t - 1, by omega⟩
  have hpre : Y.take 1 <+: GapMid.pw Y r ++ Y.take 1 := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [GapMid.pw]
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [GapMid.pw_succ, List.append_assoc]
      exact (List.take_prefix 1 Y).trans (List.prefix_append _ _)
  obtain ⟨Rest, hRest⟩ := hpre
  apply S71d.seg_eq (P := Pre ++ GapMid.pw Y t) (Q := Rest ++ R)
  · rw [hW, GapMid.pw_add, GapMid.pw_succ]
    have h1 : GapMid.pw Y r ++ (Y.take 1 ++ R) = Y.take 1 ++ (Rest ++ R) := by
      rw [← List.append_assoc, ← hRest, List.append_assoc]
    simp only [List.append_assoc]
    rw [h1]
  · simp only [List.length_append, GapMid.length_pw]
  · simp only [List.length_append, GapMid.length_pw, l1]

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

set_option maxHeartbeats 8000000 in
theorem sixMarkL15N_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : SixMarkL15N T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ a₀' a₁' kr' j win
    thick hG data' brk frame0 hU₀ hj m0 m5 m6
  have hτ : 5 ≤ τ := by omega
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨fw,bad,stE,rightS,sx,-,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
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
  have tv : τ * V.length = 15 * V.length := by rw [h]
  have jv : j * V.length ≤ 8 * V.length := Nat.mul_le_mul_right _ (by omega)
  have e5 : (j + 5) * V.length = j * V.length + 5 * V.length := by ring
  have e6 : (j + 6) * V.length = j * V.length + 6 * V.length := by ring
  have fz := noGap_piece_nofrac T h hC data' thick brk
  have lpiece : (V.rotate kr' ++ (V.rotate kr').take 1).length = V.length + 1 := by
    rw [List.length_append, yl, l1]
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
  rw [hk1] at m5
  obtain ⟨p, hp⟩ : ∃ p, p = pp + (U₀.length + j * V.length - cc) := ⟨_, rfl⟩
  have k1pp : pp < k1 := by omega
  have k1L : k1 ≤ L.length := by
    have h1 : k1 ≤ max pp L.length := by
      rw [← hk1]; exact max_le_max le_rfl (min_le_left _ _)
    rcases le_max_iff.1 h1 with h2 | h2
    · exact (Nat.lt_irrefl _ (lt_of_lt_of_le k1pp h2)).elim
    · exact h2
  have pL : p + 5 * V.length + 1 ≤ L.length := by omega
  have pq : p + (6 * V.length + 1) ≤ qq := by omega
  have ppL : pp < L.length := by omega
  have fr6 : S71d.seg (Cw T dec A' E B') (U₀.length + j * V.length)
      (U₀.length + j * V.length + (6 * V.length + 1)) =
      GapMid.pw (V.rotate kr') 6 ++ (V.rotate kr').take 1 := by
    have := lapsNext hY0 frame0 (i := j) (K := 6) (by omega)
    rw [yl] at this
    exact this
  have oldZ6 : S71d.seg Z p (p + (6 * V.length + 1)) = GapMid.pw (V.rotate kr') 6 ++ (V.rotate kr').take 1 := by
    have al := align (i := U₀.length + j * V.length) (l := 6 * V.length + 1) (by omega) (by omega)
    rw [← hp] at al
    exact al.symm.trans fr6
  have zfull := eq_of_seg oldZ6 (by omega)
  have tp : (Z.take p).length = p := by rw [List.length_take]; omega
  have piece5 : S71d.seg Z (p + 5 * V.length) (p + 5 * V.length + (V.rotate kr' ++ (V.rotate kr').take 1).length) =
      V.rotate kr' ++ (V.rotate kr').take 1 := by
    have := pieceAt hY0 zfull (t := 5) (by norm_num)
    rw [tp, yl] at this
    rw [lpiece]; exact this
  have p65 : GapMid.pw (V.rotate kr') 6 ++ (V.rotate kr').take 1 =
      (GapMid.pw (V.rotate kr') 5 ++ (V.rotate kr').take 1) ++
        ((V.rotate kr').drop 1 ++ (V.rotate kr').take 1) := by
    rw [GapMid.pw_succ']
    conv_lhs => rw [show GapMid.pw (V.rotate kr') 5 ++ V.rotate kr' ++ (V.rotate kr').take 1 =
      GapMid.pw (V.rotate kr') 5 ++ ((V.rotate kr').take 1 ++ (V.rotate kr').drop 1) ++
        (V.rotate kr').take 1 by rw [List.take_append_drop]]
    simp only [List.append_assoc]
  have hXp : Z.take (p + 5 * V.length + 1) = Z.take p ++ (GapMid.pw (V.rotate kr') 5 ++ (V.rotate kr').take 1) := by
    conv_lhs => rw [zfull, p65]
    rw [show Z.take p ++ ((GapMid.pw (V.rotate kr') 5 ++ (V.rotate kr').take 1) ++
        ((V.rotate kr').drop 1 ++ (V.rotate kr').take 1)) ++ Z.drop (p + (6 * V.length + 1)) =
        (Z.take p ++ (GapMid.pw (V.rotate kr') 5 ++ (V.rotate kr').take 1)) ++
        (((V.rotate kr').drop 1 ++ (V.rotate kr').take 1) ++ Z.drop (p + (6 * V.length + 1))) by
      simp only [List.append_assoc]]
    exact List.take_left' (by rw [List.length_append, tp, List.length_append, GapMid.length_pw, yl, l1]; ring)
  have P4 : Pat (V.rotate kr') (w0 a₀' a₁' mm) 4 = GapMid.pw (V.rotate kr') 5 := by
    rw [← eqY]; show GapMid.pw _ 4 ++ _ = _; rw [← GapMid.pw_succ']
  have P3 : Pat (V.rotate kr') (w0 a₀' a₁' mm) 3 = GapMid.pw (V.rotate kr') 4 := by
    rw [← eqY]; show GapMid.pw _ 3 ++ _ = _; rw [← GapMid.pw_succ']
  have hXpat : ∀ Q : Wd m, Z.take (p + 5 * V.length + 1) ++ Q =
      Z.take p ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 4 ++ ((V.rotate kr').take 1 ++ Q) := by
    intro Q; rw [hXp, P4]; simp only [List.append_assoc]
  have hXpat3 : ∀ Q : Wd m, Z.take (p + 5 * V.length + 1) ++ Q =
      Z.take p ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 3 ++
        (V.rotate kr' ++ ((V.rotate kr').take 1 ++ Q)) := by
    intro Q; rw [hXp, P3, GapMid.pw_succ' _ 4]; simp only [List.append_assoc]
  have hXlen : (Z.take (p + 5 * V.length + 1)).length = p + 5 * V.length + 1 := by
    rw [List.length_take]; omega
  have pieceQ : ∀ (Q : Wd m) t, t + 1 ≤ 5 →
      S71d.seg (Z.take (p + 5 * V.length + 1) ++ Q) (p + t * V.length)
        (p + t * V.length + (V.rotate kr' ++ (V.rotate kr').take 1).length) =
      V.rotate kr' ++ (V.rotate kr').take 1 := by
    intro Q t ht
    have := pieceAt hY0 (W := Z.take (p + 5 * V.length + 1) ++ Q) (R := Q) (by rw [hXp]) ht
    rw [tp, yl] at this
    rw [lpiece]; exact this
  obtain ⟨P, u, S, E₂, hTu, hE₂, hS⟩ := stE.2 ppL (by omega)
  obtain ⟨hl, hmem⟩ := hTu
  have lenZ : Z.length = P.length + u.length + S.length := by
    have := congrArg List.length hl.1; simpa only [List.length_append] using this
  have lenS : S.length = E₂.length + (Z.length - pp) := by
    rw [hS, List.length_append, List.length_drop]
  have Pupp : P.length + u.length + E₂.length = pp := by omega
  have hLA : L <+: A := anc.2.1.trans inst.1.2.2.1
  have hκ : ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) + ((7*τ+4 : ℕ) : ℚ) ≤ n := by
    have : ((7*τ+4 : ℕ) : ℚ) ≤ ((11*τ+5 : ℕ) : ℚ) := by exact_mod_cast (by omega : 7*τ+4 ≤ 11*τ+5)
    linarith
  have HZ := GapMid.wordHyp_Z T hτ hκ scan
  obtain ⟨HA, hfix⟩ := R557.Floor.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn inst.1.1
  obtain ⟨A₁, hA₁⟩ := hLA
  obtain ⟨e, he⟩ : ∃ e, e = p + 5 * V.length + 1 := ⟨_, rfl⟩
  rw [← he] at hXp hXpat hXpat3 hXlen pieceQ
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
  have hleft : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ M' ++ Q) b v → b ≤ p →
      b + v.length < p + V.length + 1 := by
    intro Q b v ho hb
    rw [hM'] at ho
    by_contra! hcon
    have := pieceQ Q 0 (by norm_num)
    rw [Nat.zero_mul, Nat.add_zero] at this
    exact mark_seg fz this ho hb (by rw [lpiece]; omega)
  have hright : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ M' ++ Q) b v → p < b →
      (P ++ u ++ M').length ≤ b + v.length → p + 4 * V.length < b := by
    intro Q b v ho hb hend
    rw [hM'] at ho hend
    rw [hXlen] at hend
    by_contra! hcon
    exact mark_seg fz (pieceQ Q 4 (by norm_num)) ho hcon (by rw [lpiece]; omega)
  have hfar : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) b v → p < b →
      (P ++ u ++ M').length ≤ b := by
    intro b v ho hb
    rw [← eZ] at ho
    rw [hXl]
    by_contra! hcon
    by_cases hend : p + 6 * V.length + 1 ≤ b + v.length
    · exact mark_seg fz piece5 ho (by omega) (by rw [lpiece]; omega)
    · have al := align (i := U₀.length + j * V.length) (l := 6 * V.length + 1) (by omega)
        (by omega)
      rw [← hp] at al
      have hq1 : U₀.length + j * V.length + (6 * V.length + 1) ≤
          q0 T dec A' E B' L₁ + τ * V.length := by omega
      exact L718.noLong_transfer T al (by omega) (by omega) (by omega) hq1 noLong b v ho hb
        (by omega)
  have hiso2 : ∀ (Q : Wd m) i kk, i ≤ p + V.length + 1 → (P ++ u ++ M').length ≤ kk →
      kk ≤ (P ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hk hkl ⊢
    rw [hXlen] at hk
    exact Inert.strongIso_win D (K := 4) (i := 2) (by norm_num) (hXpat Q) (by rw [tp, yl]; omega)
      (by rw [tp, yl, wl]; omega) hkl
  have hiso0 : ∀ (Q : Wd m) i kk, i ≤ p → p + 4 * V.length < kk →
      kk ≤ (P ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hkl ⊢
    exact Inert.strongIso_win D (K := 4) (i := 0) (by norm_num) (hXpat Q) (by rw [tp, yl]; omega)
      (by rw [tp, yl, wl]; omega) hkl
  have hiso1 : ∀ (Q : Wd m) i kk, i < p + V.length + 1 → p + 4 * V.length < kk →
      kk ≤ (P ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hkl ⊢
    exact Inert.strongIso_win D (K := 4) (i := 1) (by norm_num) (hXpat Q) (by rw [tp, yl]; omega)
      (by rw [tp, yl, wl]; omega) hkl
  have hafter : ∀ e₀, e₀ < p + V.length + 1 → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧
      (ctxR T).Sep N ∧ ∀ Q : Wd m,
        (P ++ u ++ M' ++ Q).drop e₀ = (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    obtain ⟨N, M₀, d, Z₀, hd, hN, hQ⟩ := block_after3 (C := ctxR T) (by rw [ctxR_S, ctxR_τ]) D
      (Q := Z.take p ++ Pat (V.rotate kr') (w0 a₀' a₁' mm) 3) rfl (e₀ := e₀) (by rw [tp, yl]; omega)
    refine ⟨N, M₀, d, Z₀ ++ (V.rotate kr' ++ (V.rotate kr').take 1), hd, hN, fun Q => ?_⟩
    rw [hM', hXpat3 Q, hQ (V.rotate kr' ++ ((V.rotate kr').take 1 ++ Q))]
    simp only [List.append_assoc]
  have key := decTransferIso1 T hτ (by omega) (L := []) (M := P) (u := u) (M' := M')
    (R := Z.drop e) (R' := A.drop e) (x := p) (E := p + V.length + 1)
    (R3 := p + 4 * V.length) HZ' HA' hlZ hS'
    (by simp only [List.nil_append, List.length_append]; omega) (by omega) (by omega)
    (by simp only [List.nil_append]; rw [hXl]; omega) hfar hleft hright hiso2 hiso0 hiso1 hafter
  simp only [List.nil_append] at key
  rw [← eZ, ← hA2, ← eAQ, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

def Residual15M3 : Prop :=
  FiveMarkL15N T dec ∧ FiveMarkR15N T dec ∧ FourMarkR15SN T dec

theorem residual15M4_of_M3 (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) (res : Residual15M3 T dec) : Residual15M4 T dec := by
  obtain ⟨a, b, c⟩ := res
  exact ⟨sixMarkL15N_holds T dec hT hodd h hn, a, b, c⟩

theorem burnside_infinite_15_ofM3 {m n : ℕ} (hm : 2 ≤ m) (hodd : n % 2 = 1) (hn : 557 ≤ n)
    (res : ∀ (k : ℕ) (s : Final5.Stage3 m n 15 (k+1)), Residual15M3 s.val (s.val.dec (k+1))) :
    Infinite (Burnside m n) :=
  burnside_infinite_15_ofM4 hm hodd hn fun k s =>
    residual15M4_of_M3 s.val _ s.property.1 hodd rfl (by omega) (res k s)

end BurnsideOdd.Lay15
