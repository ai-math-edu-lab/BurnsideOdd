import BurnsideOdd.Lay15ZN

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Lay15

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert CoreWide S47h BurnsideOdd.LayLarge

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def SixMarkL15 : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ}
    {S₀ S₁ U W U₀ W₀ : Wd m} {j : ℕ},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G ≠ [] →
    Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) (τ-1) ++ W₀ →
    q0 T dec A' E B' L₁ < U₀.length → U₀.length ≤ q0 T dec A' E B' L₁ + V.length →
    j + 6 ≤ τ - 1 →
    s₀ + S₀.length ≤ U₀.length - 1 + j * V.length →
    U₀.length - 1 + (j + 5) * V.length < s₀ + (S₀.length + (WinLow.cut1 L pp qq - pp)) →
    U₀.length - 1 + (j + 6) * V.length < s₀ + S₀.length + (qq - pp) → False

set_option maxHeartbeats 8000000 in
theorem sixMarkL15_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : SixMarkL15 T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W U₀ W₀ j win thick hG frame0 hU0 hU0'
    hj m0 m5 m6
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
  have jv : j * V.length ≤ 8 * V.length := Nat.mul_le_mul_right _ (by omega)
  have e5 : (j + 5) * V.length = j * V.length + 5 * V.length := by ring
  have e6 : (j + 6) * V.length = j * V.length + 6 * V.length := by ring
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
  have Upos : 1 ≤ U₀.length := by omega
  obtain ⟨p, hp⟩ : ∃ p, p = pp + (U₀.length + j * V.length - cc) := ⟨_, rfl⟩
  have k1pp : pp < k1 := by omega
  have k1L : k1 ≤ L.length := by
    have h1 : k1 ≤ max pp L.length := by
      rw [← hk1]; exact max_le_max le_rfl (min_le_left _ _)
    rcases le_max_iff.1 h1 with h2 | h2
    · exact (Nat.lt_irrefl _ (lt_of_lt_of_le k1pp h2)).elim
    · exact h2
  have pL : p + 5 * V.length ≤ L.length := by omega
  have pq : p + 6 * V.length ≤ qq := by omega
  have ppL : pp < L.length := by omega
  have fr6 : S71d.seg (Cw T dec A' E B') (U₀.length + j * V.length) (U₀.length + j * V.length + 6 * V.length) =
      GapMid.pw (V.rotate kr) 6 := by
    have e : GapMid.pw (V.rotate kr) (τ-1) = GapMid.pw (V.rotate kr) j ++
        GapMid.pw (V.rotate kr) 6 ++ GapMid.pw (V.rotate kr) (τ-1-j-6) := by
      rw [← GapMid.pw_add, ← GapMid.pw_add]; congr 1; omega
    apply S71d.seg_eq (P := U₀ ++ GapMid.pw (V.rotate kr) j)
      (Q := GapMid.pw (V.rotate kr) (τ-1-j-6) ++ W₀)
    · rw [frame0, e]; simp only [List.append_assoc]
    · rw [List.length_append, GapMid.length_pw, yl]
    · rw [List.length_append, GapMid.length_pw, GapMid.length_pw, yl]
  have oldZ6 : S71d.seg Z p (p + 6 * V.length) = GapMid.pw (V.rotate kr) 6 := by
    have al := align (i := U₀.length + j * V.length) (l := 6 * V.length) (by omega) (by omega)
    rw [← hp] at al
    exact al.symm.trans fr6
  have zfull := eq_of_seg oldZ6 (by omega)
  have tp : (Z.take p).length = p := by rw [List.length_take]; omega
  have pw65 : GapMid.pw (V.rotate kr) 6 = GapMid.pw (V.rotate kr) 5 ++ V.rotate kr :=
    GapMid.pw_succ' _ 5
  have zsplit : Z = (Z.take p ++ GapMid.pw (V.rotate kr) 5) ++
      (V.rotate kr ++ Z.drop (p + 6 * V.length)) := by
    conv_lhs => rw [zfull]
    rw [pw65]; simp only [List.append_assoc]
  have hXp : Z.take (p + 5 * V.length) = Z.take p ++ GapMid.pw (V.rotate kr) 5 := by
    conv_lhs => rw [zsplit]
    rw [List.take_left' (by rw [List.length_append, tp, GapMid.length_pw, yl])]
  have pw5 : GapMid.pw (V.rotate kr) 5 = Pat (V.rotate kr) (w0 a₀ a₁ mm) 4 ++ G := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, GapMid.pw_succ', eqY]; simp only [Pat, List.append_assoc]
  have pw5' : GapMid.pw (V.rotate kr) 5 =
      Pat (V.rotate kr) (w0 a₀ a₁ mm) 3 ++ (G ++ w0 a₀ a₁ mm ++ G) := by
    rw [show (5 : ℕ) = 3 + 1 + 1 from rfl, GapMid.pw_succ', GapMid.pw_succ', eqY]
    simp only [Pat, List.append_assoc]
  have hXpat : ∀ Q : Wd m, Z.take (p + 5 * V.length) ++ Q =
      Z.take p ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 4 ++ (G ++ Q) := by
    intro Q; rw [hXp, pw5]; simp only [List.append_assoc]
  have hXpat3 : ∀ Q : Wd m, Z.take (p + 5 * V.length) ++ Q =
      Z.take p ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 3 ++ (G ++ w0 a₀ a₁ mm ++ G ++ Q) := by
    intro Q; rw [hXp, pw5']; simp only [List.append_assoc]
  have hXlen : (Z.take (p + 5 * V.length)).length = p + 5 * V.length := by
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
  obtain ⟨e, he⟩ : ∃ e, e = p + 5 * V.length := ⟨_, rfl⟩
  rw [← he] at hXp hXpat hXpat3 hXlen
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
      (N := 5) (i := 0) (by rw [hXp]) (by norm_num) ho (by rw [tp]; omega) (by rw [tp, yl]; omega)
  have hright : ∀ (Q : Wd m) b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ M' ++ Q) b v → p - 1 < b →
      (P ++ u ++ M').length ≤ b + v.length → p + 4 * V.length - 1 < b := by
    intro Q b v ho hb hend
    rw [hM'] at ho hend
    rw [hXlen] at hend
    by_contra! hcon
    exact mark_occ T hC (by omega) data (by omega) hG eqY (W := Z.take e ++ Q) (Pre := Z.take p)
      (N := 5) (i := 4) (by rw [hXp]) (by norm_num) ho (by rw [tp, yl]; omega)
      (by rw [tp, yl]; omega)
  have hfar : ∀ b v, OccAt (ctxR T) (5 * τ + 3) (P ++ u ++ (M' ++ Z.drop e)) b v → p - 1 < b →
      (P ++ u ++ M').length ≤ b := by
    intro b v ho hb
    rw [← eZ] at ho
    rw [hXl]
    by_contra! hcon
    by_cases hend : p + 5 * V.length + (w0 a₀ a₁ mm).length + 1 ≤ b + v.length
    · exact mark_occ T hC (by omega) data (by omega) hG eqY (W := Z) (Pre := Z.take p)
        (N := 6) (i := 5) zfull (by norm_num) ho (by rw [tp, yl]; omega) (by rw [tp, yl]; omega)
    · have al := align (i := U₀.length + j * V.length - 1) (l := 6 * V.length + 1) (by omega)
        (by omega)
      rw [show pp + (U₀.length + j * V.length - 1 - cc) = p - 1 by omega] at al
      have hq1 : U₀.length + j * V.length - 1 + (6 * V.length + 1) ≤
          q0 T dec A' E B' L₁ + τ * V.length := by omega
      exact L718.noLong_transfer T al (by omega) (by omega) (by omega) hq1 noLong b v ho hb
        (by omega)
  have hiso2 : ∀ (Q : Wd m) i kk, i ≤ p + V.length → (P ++ u ++ M').length ≤ kk →
      kk ≤ (P ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hk hkl ⊢
    rw [hXlen] at hk
    exact Inert.strongIso_win D (K := 4) (i := 1) (by norm_num) (hXpat Q) (by rw [tp, yl]; omega)
      (by rw [tp, yl]; omega) hkl
  have hiso0 : ∀ (Q : Wd m) i kk, i ≤ p - 1 → p + 4 * V.length - 1 < kk →
      kk ≤ (P ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hkl ⊢
    exact Inert.strongIso_win D (K := 4) (i := 0) (by norm_num) (hXpat Q) (by rw [tp, yl]; omega)
      (by rw [tp, yl]; omega) hkl
  have hafter : ∀ e₀, e₀ < p + V.length → ∃ N M₀ d Z₀ : Wd m, d ∈ (ctxR T).Root ∧
      (ctxR T).Sep N ∧ ∀ Q : Wd m,
        (P ++ u ++ M' ++ Q).drop e₀ = (N ++ M₀) ++ (List.replicate (ctxR T).τ d).flatten ++ (Z₀ ++ Q) := by
    intro e₀ he₀
    obtain ⟨N, M₀, d, Z₀, hd, hN, hQ⟩ := block_after3 (C := ctxR T) (by rw [ctxR_S, ctxR_τ]) D
      (Q := Z.take p ++ Pat (V.rotate kr) (w0 a₀ a₁ mm) 3) rfl (e₀ := e₀) (by rw [tp, yl]; omega)
    refine ⟨N, M₀, d, Z₀ ++ (G ++ w0 a₀ a₁ mm ++ G), hd, hN, fun Q => ?_⟩
    rw [hM', hXpat3 Q, hQ (G ++ w0 a₀ a₁ mm ++ G ++ Q)]
    simp only [List.append_assoc]
  have hiso1 : ∀ (Q : Wd m) i kk, i < p + V.length → p + 4 * V.length - 1 < kk →
      kk ≤ (P ++ u ++ M' ++ Q).length →
      (ctxR T).StrongIsoIn (win (P ++ u ++ M' ++ Q) i (kk - i)) := by
    intro Q i kk hi hk hkl
    rw [hM'] at hkl ⊢
    exact Inert.strongIso_win D (K := 4) (i := 1) (by norm_num) (hXpat Q) (by rw [tp, yl]; omega)
      (by rw [tp, yl]; omega) hkl
  have key := decTransferIso1 T hτ (by omega) (L := []) (M := P) (u := u) (M' := M')
    (R := Z.drop e) (R' := A.drop e) (x := p - 1) (E := p + V.length)
    (R3 := p + 4 * V.length - 1) HZ' HA' hlZ hS'
    (by simp only [List.nil_append, List.length_append]; omega) (by omega) (by omega)
    (by simp only [List.nil_append]; rw [hXl]; omega) hfar hleft hright hiso2 hiso0 hiso1 hafter
  simp only [List.nil_append] at key
  rw [← eZ, ← hA2, ← eAQ, hfix] at key
  exact List.not_mem_nil (key.mp hmem)

def ThickGapEarlyPast15At : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → G ≠ [] →
    s₀ ≤ q0 T dec A' E B' L₁ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ → False

def ThickNoGapEarlyPast15At : Prop :=
  ∀ {A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R : Wd m} {kr mm s₀ s₃ pp qq : ℕ} {S₀ S₁ U W : Wd m},
    WinLarge T dec A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W →
    τ+1 ≤ mm → mm ≤ 2*τ → G = [] →
    s₀ ≤ q0 T dec A' E B' L₁ → q0 T dec A' E B' L₁ + τ*V.length ≤ s₃ → False

theorem thickEarlyPast15_of (rG : ThickGapEarlyPast15At T dec)
    (rN : ThickNoGapEarlyPast15At T dec) : ThickEarlyPast15At T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W win thick hm early past
  by_cases hG : G = []
  · exact rN win thick hm hG early past
  · exact rG win thick hG early past

set_option maxHeartbeats 8000000 in
theorem thickGapEarlyPast15_holds (hT : T.toTower.RelSpecUpTo k) (hodd : n%2=1) (h : τ = 15)
    (hn : 36*τ+17 ≤ n) : ThickGapEarlyPast15At T dec := by
  intro A B A' E B' V a₀ a₁ G L₁ R₁ Z L M R kr mm s₀ s₃ pp qq S₀ S₁ U W win thick hG early past
  have rL : SixMarkL15 T dec := sixMarkL15_holds T dec hT hodd h hn
  have rS : SixMarkR15 T dec := sixMarkR15_holds T dec hT hodd h hn
  have rR : FiveMarkR15 T dec := fiveMarkR15_holds T dec hT hodd h hn
  have hτ : 5 ≤ τ := by omega
  have hC := (hyps T (by omega) (by omega) (by omega)).1
  have win0 := win
  obtain ⟨fw,bad,stE,rightS,sx,frame,op,leftFl,rightBound,rightFrac,leftFrac⟩ := win
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := fw.2.2.1.2.2.2.1
  obtain ⟨wp, wy, vp⟩ := core_len T dec hτ hn fw
  have tv : τ*V.length = 15*V.length := by rw [h]
  obtain ⟨U₀, W₀, frame0, hU0, hU0'⟩ := frame_base15 T dec (by omega) win0 vp
  have frameTop : Cw T dec A' E B' = U₀ ++ GapMid.pw (V.rotate kr) 14 ++ W₀ := by
    have eTop : τ - 1 = 14 := by rw [h]
    rw [← eTop]; exact frame0
  have stE0 := stE
  obtain ⟨st, side⟩ := stE
  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,turnL,turnR⟩ := st
  have parts : S71d.seg (Cw T dec A' E B') s₀ s₃ = S₀ ++ (S71d.seg Z pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split (Cw T dec A' E B') S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg Z hpq hqZ
  have stretchLen := GapMid.length_seg (Cw T dec A' E B') hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  have cs : s₀ + S₀.length ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split (Cw T dec A' E B') (S71d.seg Z pp qq) S₁ cs hs3C rest
  rw [oldLen] at old last
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀+(S₀.length+(WinLow.cut1 L pp qq-pp)) := ⟨_, rfl⟩
  obtain ⟨s₂, cut₂⟩ : ∃ s₂, s₂ = s₁+(WinLow.cut2 L M pp qq-WinLow.cut1 L pp qq) := ⟨_, rfl⟩
  have c1 : pp ≤ WinLow.cut1 L pp qq := by unfold WinLow.cut1; omega
  have c2 : WinLow.cut1 L pp qq ≤ WinLow.cut2 L M pp qq := by unfold WinLow.cut2; omega
  have c3 : WinLow.cut2 L M pp qq ≤ qq := by unfold WinLow.cut2 WinLow.cut1; omega
  obtain ⟨form, inM⟩ := mid_data T dec bad fw stE0.1 cut₁ cut₂
  have lenUj : ∀ j, (U₀ ++ GapMid.pw (V.rotate kr) j).length = U₀.length + j * V.length := by
    intro j; rw [List.length_append, GapMid.length_pw, yl]
  have patIn : ∀ j K x y, j + K + 1 ≤ 14 → x ≤ U₀.length + j * V.length →
      U₀.length + j * V.length + (K * V.length + (w0 a₀ a₁ mm).length) ≤ y →
      Pat (V.rotate kr) (w0 a₀ a₁ mm) K <:+: S71d.seg (Cw T dec A' E B') x y := by
    intro j K x y hjK hx hy
    obtain ⟨S, hw, -⟩ := core_word frameTop eqY (j := j) (K := K) hjK
    have e := S71d.seg_eq hw rfl rfl
    rw [← e]
    apply S71d.seg_sub _ (by rw [lenUj]; exact hx)
    rw [lenUj, length_pat, yl]; exact hy
  have coreIn : ∀ j x y, j ≤ 13 → x ≤ U₀.length + j * V.length →
      U₀.length + j * V.length + (w0 a₀ a₁ mm).length ≤ y →
      w0 a₀ a₁ mm <:+: S71d.seg (Cw T dec A' E B') x y := by
    intro j x y hj hx hy
    have := patIn j 0 x y (by omega) hx (by omega)
    rwa [GapMid.pat_zero] at this
  have sideFree (S : Wd m) (hs : SideBit T S) : ¬ w0 a₀ a₁ mm <:+: S := by
    intro hit
    have pow := (pw_infix_of_le (a₀ ++ a₁) fw.2.2.1.2.2.1 a₀).trans hit
    rcases hs with rfl | ⟨F,hF,hs⟩
    · simpa using hit.length_le.trans_lt (by simpa using wp : ([] : Wd m).length < (w0 a₀ a₁ mm).length)
    · exact side_noPow T hC hF hs fw.2.2.1.1 pow
  have capM : markIdx15 U₀.length V.length s₂ ≤ markIdx15 U₀.length V.length s₁ + 3 :=
    cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      exact SpBroad.mid_no_three_thick T hC (by omega) form fw.2.1 fw.2.2.1 thick
        ((patIn j 2 s₁ s₂ (by omega) (by omega) (by omega)).trans inM))
  have capS0 : markIdx15 U₀.length V.length (s₀ + S₀.length) ≤
      markIdx15 U₀.length V.length s₀ + 1 :=
    cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      exact sideFree S₀ side0 (first ▸ coreIn j _ _ (by omega) (by omega) (by omega)))
  have capS1 : markIdx15 U₀.length V.length s₃ ≤
      markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) + 1 :=
    cap15_of vp (fun j hj h1 h2 => by
      simp only [Nat.add_mul] at h2
      exact sideFree S₁ side1 (last ▸ coreIn j _ _ (by omega) (by omega) (by omega)))
  have hb15 := markIdx15_le (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) vp
  have hs115 := markIdx15_le (U := U₀.length) (B := s₁) vp
  have capSixL : markIdx15 U₀.length V.length s₁ ≤ markIdx15 U₀.length V.length (s₀ + S₀.length) + 5 ∨
      (markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ≤ markIdx15 U₀.length V.length s₁ ∧
        markIdx15 U₀.length V.length s₁ ≤ markIdx15 U₀.length V.length (s₀ + S₀.length) + 6) := by
    by_contra! hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 U₀.length V.length (s₀ + S₀.length) := ⟨_, rfl⟩
    rw [← hjj] at hc
    have m0 := mark15_ge (U := U₀.length) (B := s₀ + S₀.length) (j := jj) vp (by omega) (by omega)
    have m5 := mark15_lt (U := U₀.length) (B := s₁) (j := jj + 5) vp (by omega)
    have m6 : U₀.length - 1 + (jj + 6) * V.length < s₀ + S₀.length + (qq - pp) := by
      by_cases h7 : jj + 6 < markIdx15 U₀.length V.length s₁
      · have := mark15_lt (U := U₀.length) (B := s₁) (j := jj + 6) vp h7
        clear * - this cut₁ c1 c2 c3 cut₂
        omega
      · exact mark15_lt (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 6) vp
          (by omega)
    rw [cut₁] at m5
    exact rL win0 thick hG frame0 hU0 hU0' (j := jj) (by omega) m0 m5 m6
  have capSixR : markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ≤
        markIdx15 U₀.length V.length s₂ + 5 ∨
      markIdx15 U₀.length V.length s₂ ≤ markIdx15 U₀.length V.length (s₀ + S₀.length) := by
    by_contra! hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 U₀.length V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at h1 h2
    have m0 := mark15_ge (U := U₀.length) (B := s₂) (j := jj) vp (by omega) (by omega)
    have m5 := mark15_lt (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 5) vp
      (by omega)
    have mm1 := mark15_ge (U := U₀.length) (B := s₀ + S₀.length) (j := jj - 1) vp (by omega)
      (by omega)
    rw [cut₂, cut₁] at m0
    exact rS win0 thick hG frame0 hU0 hU0' (j := jj) (by omega) (by omega) m0 m5 mm1
  have capSixR2 : markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ≤
      markIdx15 U₀.length V.length s₂ + 6 := by
    by_contra! hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 U₀.length V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at hc
    have m0 := mark15_ge (U := U₀.length) (B := s₂) (j := jj + 1) vp (by omega) (by omega)
    have m5 := mark15_lt (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 1 + 5) vp
      (by omega)
    have mm1 := mark15_ge (U := U₀.length) (B := s₂) (j := jj) vp (by omega) (by omega)
    rw [cut₂, cut₁] at m0 mm1
    exact rS win0 thick hG frame0 hU0 hU0' (j := jj + 1) (by omega) (by omega) m0 m5
      (by simp only [Nat.add_sub_cancel]; clear * - mm1 cut₁ c1 c2; omega)
  have capFiveR : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length →
      markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ≤
        markIdx15 U₀.length V.length s₂ + 4 ∨
      markIdx15 U₀.length V.length s₂ ≤ markIdx15 U₀.length V.length (s₀ + S₀.length) := by
    intro bIn
    by_contra! hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨jj, hjj⟩ : ∃ jj, jj = markIdx15 U₀.length V.length s₂ := ⟨_, rfl⟩
    rw [← hjj] at h1 h2
    have m0 := mark15_ge (U := U₀.length) (B := s₂) (j := jj) vp (by omega) (by omega)
    have m4 := mark15_lt (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := jj + 4) vp
      (by omega)
    have mm1 := mark15_ge (U := U₀.length) (B := s₀ + S₀.length) (j := jj - 1) vp (by omega)
      (by omega)
    rw [cut₂, cut₁] at m0
    exact rR win0 thick hG frame0 hU0 hU0' bIn (j := jj) (by omega) (by omega) m0 m4 mm1
  have i0 := markIdx15_zero (U := U₀.length) (B := q0 T dec A' E B' L₁) vp (by omega)
  have i15 := markIdx15_15 (U := U₀.length) (B := q0 T dec A' E B' L₁ + τ*V.length) vp (by omega)
  have o1 := markIdx15_mono (U := U₀.length) vp (show s₀ ≤ s₀ + S₀.length by omega)
  have o2 := markIdx15_mono (U := U₀.length) vp (show s₀ + S₀.length ≤ s₁ by omega)
  have o3 := markIdx15_mono (U := U₀.length) vp (show s₁ ≤ s₂ by omega)
  have o4 := markIdx15_mono (U := U₀.length) vp
    (show s₂ ≤ s₀ + S₀.length + (qq - pp) by clear * - cut₁ cut₂ c1 c2 c3; omega)
  have z0 := markIdx15_mono (U := U₀.length) vp early
  have z3 := markIdx15_mono (U := U₀.length) vp past
  have h15t := markIdx15_le (U := U₀.length) (B := s₃) vp
  have bIn : s₀ + S₀.length + (qq - pp) ≤ q0 T dec A' E B' L₁ + τ*V.length := by
    have hle : markIdx15 U₀.length V.length (s₀ + S₀.length + (qq - pp)) ≤ 14 := by omega
    have := mark15_ge (U := U₀.length) (B := s₀ + S₀.length + (qq - pp)) (j := 14) vp le_rfl hle
    omega
  have f5 := capFiveR bIn
  omega

end BurnsideOdd.Lay15
