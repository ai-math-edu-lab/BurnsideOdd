import BurnsideOdd.Cnt6D

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.New6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem pre_data (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk) :
    q₀ ≤ X.length ∧
    (RankR.canRw T (RankR.tieCR T) X).take q₀ = X.take q₀ ∧
    ∀ c' ∈ turnedX T X, q₀ ≤ c' := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hqX : q₀ ≤ X.length := by
    rcases Nat.eq_zero_or_pos (turnedX T X).length with h0 | h0
    · rw [hA.2.2.2.1 h0]
    · exact CorrT.q0_le T hC HX hA h0
  refine ⟨hqX, ?_, ?_⟩
  · rw [hA.1]
    unfold CanAlt.altWord
    rw [List.take_left' (by rw [List.length_take]; omega)]
  · intro c' hc'
    have h0 : 0 < (turnedX T X).length := List.length_pos_of_mem hc'
    obtain ⟨P1, x1, k1, y1, S1, b1, ho1⟩ := CorrT.occ_turned T hC HX h0
    obtain ⟨-, D₁, -, hD⟩ := (hA.2.2.2.2 h0).2 P1 x1 k1 y1 S1 b1 ho1
    have hP1 := (TState.ofWord_occ hC HX ho1).1
    have lD := congrArg List.length hD
    rw [List.length_append, List.length_take, Nat.min_eq_left hqX] at lD
    have := CorrT.mem_drop_ge hσs h0 (show c' ∈ (turnedX T X).drop 0 by simpa using hc')
    omega

set_option maxHeartbeats 2000000 in
theorem pre_img_gen (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {c : ℕ} {w ρ : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ w) {L : ℕ}
    (hL1 : (τ + 1) * ρ.length ≤ L) (hLw : L ≤ w.length) (hq : c + L ≤ q₀)
    (hlongX : ∀ P₁ xm wm S₁ : Wd m, X = P₁ ++ (xm ++ win X c L ++ wm) ++ S₁ →
      (RankR.ctxR T).MaxOcc P₁ (xm ++ win X c L ++ wm) S₁ →
      (5 * τ + 3) * ρ.length ≤ (xm ++ win X c L ++ wm).length) :
    ∃ x, CertM.LiveT T X x ∧ E x = c := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have K : TC.Std (RankR.ctxR T) := ⟨hC, HX.S_pos, HX.S_le, HX.τ_le⟩
  have hs := TState.ofWord_invG hC HX
  have hnd := TState.ofWord_nodup hC HX
  have hsort := TState.ofWord_sorted hC HX
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  obtain ⟨hqX, hTk, hσq⟩ := pre_data T hτ hn hX hA
  have hρp := (hC.root_primitive ρ hρ).length_pos
  obtain ⟨Pc, Sc, hlc, hPc⟩ := ho
  have ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w :=
    ⟨Pc, Sc, hlc, hPc⟩
  obtain ⟨hCe, hMc, ρ', hρ', hfρ', hθρ'⟩ := hlc
  have lCe := congrArg List.length hCe
  simp only [List.length_append] at lCe
  have eρ' : ρ'.length = ρ.length := (hC.root_length_eq hρ' hρ hfρ' hfρ (by
    rw [hττ]
    have : (τ + 1) * ρ'.length ≤ (5 * τ + 3) * ρ'.length := Nat.mul_le_mul_right _ (by omega)
    omega)).symm
  rw [eρ'] at hθρ'
  have hLpos : 0 < L := by
    have := Nat.mul_pos (show 0 < τ + 1 by omega) hρp
    omega
  have hFC : win (RankR.canRw T (RankR.tieCR T) X) c L <:+: w := by
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := c) (l := w.length)
      (j := c) (m := L) le_rfl (by omega) (by omega)
    rwa [ho.win] at hsub
  have hFX : win (RankR.canRw T (RankR.tieCR T) X) c L = win X c L := win_take_eq hTk hq
  have hfF : FracPower ρ (win X c L) := by rw [← hFX]; exact S71.fracPower_infix hfρ hFC
  have hFl : (win X c L).length = L := win_length (by omega)
  obtain ⟨P₁, xm, wm, S₁, hP1, hS1, hMm⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
    ⟨ρ, hρ, hfF⟩ (X.take c) (X.drop (c + L))
  have hWm : X = P₁ ++ (xm ++ win X c L ++ wm) ++ S₁ := by
    conv_lhs => rw [split_win (X := X) (i := c) (l := L), hP1, hS1]
    simp only [List.append_assoc]
  have lWm := congrArg List.length hWm
  simp only [List.length_append, hFl] at lWm
  have hP1l : P₁.length + xm.length = c := by
    have := congrArg List.length hP1
    rw [List.length_take, List.length_append] at this
    omega
  obtain ⟨r1, hr1, hfr1⟩ := hMm.1
  have hfr1F : FracPower r1 (win X c L) := S71.fracPower_infix hfr1 ⟨xm, wm, rfl⟩
  have er1 : r1.length = ρ.length := hC.root_length_eq hρ hr1 hfF hfr1F (by rw [hFl, hττ]; exact hL1)
  have hlong : (RankR.ctxR T).LongOcc (5 * τ + 3) X P₁ (xm ++ win X c L ++ wm) S₁ := by
    refine ⟨hWm, hMm, r1, hr1, hfr1, ?_⟩
    rw [er1]
    exact hlongX _ _ _ _ hWm hMm
  obtain ⟨hzl, x0, k0, y0, b0, hu0, h0⟩ := TState.ofWord_occ_of_long hC HX hlong
  have hPc1 : P₁.length = c := by
    by_contra hne
    have hlt : P₁.length < c := by omega
    have hG : win (RankR.canRw T (RankR.tieCR T) X) P₁.length (c + L - P₁.length) =
        win X P₁.length (c + L - P₁.length) := win_take_eq hTk (by omega)
    have hGX : win X P₁.length (c + L - P₁.length) <:+: xm ++ win X c L ++ wm := by
      have hsub := win_sub X (i := P₁.length) (l := (xm ++ win X c L ++ wm).length)
        (j := P₁.length) (m := c + L - P₁.length) le_rfl
        (by simp only [List.length_append, hFl]; omega)
        (by simp only [List.length_append, hFl]; omega)
      rwa [win_of_eq hWm] at hsub
    have hfG : FracPower r1 (win (RankR.canRw T (RankR.tieCR T) X) P₁.length
        (c + L - P₁.length)) := by
      rw [hG]; exact S71.fracPower_infix hfr1 hGX
    have hGl : (win (RankR.canRw T (RankR.tieCR T) X) P₁.length (c + L - P₁.length)).length =
        c + L - P₁.length := win_length (by omega)
    obtain ⟨P₂, x₂, w₂, S₂, hP2, hS2, hM2⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
      ⟨r1, hr1, hfG⟩ ((RankR.canRw T (RankR.tieCR T) X).take P₁.length)
      ((RankR.canRw T (RankR.tieCR T) X).drop (P₁.length + (c + L - P₁.length)))
    have hC2 : RankR.canRw T (RankR.tieCR T) X = P₂ ++ (x₂ ++ win (RankR.canRw T (RankR.tieCR T) X)
        P₁.length (c + L - P₁.length) ++ w₂) ++ S₂ := by
      conv_lhs => rw [split_win (X := RankR.canRw T (RankR.tieCR T) X) (i := P₁.length)
        (l := c + L - P₁.length), hP2, hS2]
      simp only [List.append_assoc]
    have hP2l : P₂.length + x₂.length = P₁.length := by
      have := congrArg List.length hP2
      rw [List.length_take, List.length_append] at this
      omega
    obtain ⟨r2, hr2, hfr2⟩ := hM2.1
    have ov := hC.occ_overlap (hC2.symm.trans hCe) hM2 hr2 hfr2 hMc hρ' hfρ' (by omega)
    rw [hττ] at ov
    have hm : (τ + 1) * min r2.length ρ'.length ≤ (τ + 1) * ρ.length := by
      rw [← eρ']; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    simp only [List.length_append, hGl] at ov
    omega
  have hgt : ∀ a ∈ turnedX T X, P₁.length < a := fun a ha => by have := hσq a ha; omega
  have hzσ : P₁.length ∉ turnedX T X := fun h => lt_irrefl _ (hgt _ h)
  obtain ⟨y', S', b', hof, hb'⟩ := run_keep_left_occ K (turnedX T X) _ hs hnd hsort hgt h0
  have hCw : RankR.canRw T (RankR.tieCR T) X =
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T) (turnedX T X)).word :=
    RankCtx.canR_eq _ _ _ _ _ _
  obtain ⟨hMf, -, -, -⟩ := occAux_data _ _ _ hof
  have hWf := TState.occ_word hof
  rw [← hCw] at hWf
  obtain ⟨-, hu, -⟩ := RankCtx.maxOcc_eq_of_start hCe hWf hMc hMf (by omega)
  have hside : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Side (RankR.ctxR T) (turnedX T X)
      P₁.length w b'.length := by
    rw [TState.side_of_not_mem hzσ]
    exact ⟨P₁, x0, k0, y', S', b', hof, hu, rfl⟩
  obtain ⟨-, hb0, hfb0, -⟩ := occAux_data _ _ _ h0
  rw [← hu0] at hfb0
  have eb0 : b0.length = r1.length := hC.root_length_eq hr1 hb0 hfr1 hfb0 (by
    rw [er1, hττ]; simp only [List.length_append, hFl]; omega)
  have hbig : (5 * τ + 3) * b'.length ≤ w.length := by
    rw [hb', eb0, er1]; exact hθρ'
  have hnb : ¬ ((∃ p ∈ turnedX T X,
        succOf p (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels = some P₁.length) ∧
      (∃ q ∈ turnedX T X,
        succOf P₁.length (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels = some q)) := by
    rintro ⟨⟨p, hp, ep⟩, -⟩
    have := (CertM.succOf_lt_le _ hsort ep).1
    have := hgt p hp
    omega
  have hlive := GapMid.liveT_of_final_nb T (by omega) (by omega) hX hzl hzσ hside hbig hnb
  have HC := HT.1
  rw [List.take_length] at HC
  refine ⟨P₁.length, hlive, ?_⟩
  rw [HC.pos _ hlive hzσ _ _ _ _ _ _ hof, hPc1]

theorem pre_img (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {c : ℕ} {w ρ : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ w)
    (hq : c + (5 * τ + 3) * ρ.length ≤ q₀) :
    ∃ x, CertM.LiveT T X x ∧ E x = c := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  obtain ⟨hqX, -, -⟩ := pre_data T hτ hn hX hA
  obtain ⟨ρ', hρ', hfρ', hθρ'⟩ := ho.root
  have eρ' : ρ'.length = ρ.length := (hC.root_length_eq hρ' hρ hfρ' hfρ (by
    rw [RankR.ctxR_τ]
    have : (τ + 1) * ρ'.length ≤ (5 * τ + 3) * ρ'.length := Nat.mul_le_mul_right _ (by omega)
    omega)).symm
  rw [eρ'] at hθρ'
  refine pre_img_gen T hτ hn hX hA HT ho hρ hfρ (Nat.mul_le_mul_right _ (by omega)) hθρ' hq ?_
  intro P₁ xm wm S₁ _ _
  rw [List.length_append, List.length_append, win_length (by omega)]
  omega

set_option maxHeartbeats 2000000 in
theorem big_img (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) (hTP : CertQ.TurnPosQ T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {c : ℕ} {w ρ : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ w)
    (hbig : (9 * τ + 5) * ρ.length ≤ w.length) :
    ∃ x, CertM.LiveT T X x ∧ E x = c := by
  classical
  by_contra hnew
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hρp := (hC.root_primitive ρ hρ).length_pos
  have hcq := FloorWide.W.N37.W.GapMid.new_big_prefix T hτ hn hX hA hS hTP HT ho hnew hρ hfρ hbig
  obtain ⟨hqX, -, -⟩ := pre_data T hτ hn hX hA
  have e1 : (9 * τ + 5) * ρ.length = 9 * (τ * ρ.length) + 5 * ρ.length := by ring
  have e2 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
  have e3 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  by_cases hq : c + (5 * τ + 3) * ρ.length ≤ q₀
  · exact hnew (pre_img T hτ hn hX hA HT ho hρ hfρ hq)
  push Not at hq
  have hend := ho.end_le
  rcases Nat.eq_zero_or_pos (turnedX T X).length with ht | ht
  ·
    have hCl : (RankR.canRw T (RankR.tieCR T) X).length ≤ q₀ := by
      rw [hA.1, ht]; unfold CanAlt.altWord; simp
    omega
  obtain ⟨P1, x1, k1, y1, S1, b1, h01⟩ := CorrT.occ_turned T hC HX ht
  obtain ⟨w₀, c₀, ho₀, hle₀, -, hc₀, hfc₀, -⟩ := CorrT.img_turn T (by omega) (by omega) hX hA hS HT ht h01
  have hQ0 := GapMid.altLen_zero X q₀ Bk hqX
  have hlive0 : CertM.LiveT T X ((turnedX T X).getD 0 0) :=
    CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem ht) _
  have hcE : c < E ((turnedX T X).getD 0 0) := by
    rcases lt_trichotomy c (E ((turnedX T X).getD 0 0)) with h | h | h
    · exact h
    · exact absurd ⟨_, hlive0, h.symm⟩ hnew
    · exfalso
      exact GapMid.no_after T (by omega) (by omega) hX hA hS HT ht ho h
        (by unfold CertP.remPos; omega)
  have ov := ho.overlap hC ho₀ hcE hρ hfρ hc₀ hfc₀
  rw [hττ] at ov
  have hm : (τ + 1) * min ρ.length c₀.length ≤ (τ + 1) * ρ.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  obtain ⟨a, B, -, -, -, -, -⟩ := CorrT.blk_data T hC HX hX hA ht
  have hDl := B.Dl
  have hℓ := B.hℓ
  simp only [List.length_append] at hℓ
  have hBl := B.len
  have hCD : RankR.canRw T (RankR.tieCR T) X = CanAlt.altWord X q₀ Bk 0 ++ (Bk 0).D ++
      (((Bk 0).v ++ (Bk 0).E).take ((Bk 0).ℓ - (Bk 0).D.length) ++
        (CanAlt.wseg X (Bk 0).p (Bk 0).q ++ ((List.range ((turnedX T X).length - (0 + 1))).map
          (fun r => (Bk (0 + 1 + r)).word X)).flatten)) := by
    conv_lhs => rw [B.word]
    rw [show (Bk 0).D ++ (Bk 0).v ++ (Bk 0).E = (Bk 0).D ++ ((Bk 0).v ++ (Bk 0).E) by
      simp only [List.append_assoc], CanAlt.take_app_ge _ _ (by omega)]
    simp only [List.append_assoc]
  have hwD := win_of_eq hCD
  rw [hQ0] at hwD
  obtain ⟨M, hM⟩ : ∃ v, v = min (c + w.length) (q₀ + (Bk 0).D.length) - q₀ := ⟨_, rfl⟩
  have hMD : win (RankR.canRw T (RankR.tieCR T) X) q₀ M <:+: (Bk 0).D := by
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := q₀) (l := (Bk 0).D.length)
      (j := q₀) (m := M) le_rfl (by omega) (by omega)
    rwa [hwD] at hsub
  have hMw : win (RankR.canRw T (RankR.tieCR T) X) q₀ M <:+: w := by
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := c) (l := w.length)
      (j := q₀) (m := M) (by omega) (by omega) hend
    rwa [ho.win] at hsub
  have hfs := CanAlt.frac_in_side hC B.sD hρ (S71.fracPower_infix hfρ hMw) hMD
  rw [win_length (by omega), hSτ] at hfs
  unfold CertP.remPos at hle₀
  rw [hQ0] at hle₀
  omega

theorem clauseB (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {c : ℕ} {w ρ : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ w)
    (hbig : (9 * τ + 5) * ρ.length ≤ w.length) :
    ∃ x, CertM.LiveT T X x ∧ E x = c := by
  obtain ⟨q₀, Bk, hAD, hS, hTP⟩ := FloorWide.W.N37.W.CertQ.altRunExistsQ T hτ (by omega) hX
  exact big_img T hτ hn hX hAD hS hTP HT ho hρ hfρ hbig

end Tower

end BurnsideOdd.New6
