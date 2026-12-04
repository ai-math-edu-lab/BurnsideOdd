import BurnsideOdd.New6C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.New6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 1000000 in
theorem final_pos (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {j : ℕ} (hj : j < (turnedX T X).length)
    (hunc : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length)
    {z : ℕ} {P₀ xz kz yz S₀ bz : Wd m}
    (h0 : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) z P₀ xz kz yz S₀ bz)
    (hlt : ∀ c ∈ (turnedX T X).take (j + 1), c < z)
    (hgt : ∀ c ∈ (turnedX T X).drop (j + 1), z < c)
    {A' B' : ℕ}
    (hA1 : (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ ≤ A')
    (hB'Q : B' ≤ (CanAlt.altWord X q₀ Bk (j + 1)).length)
    (hAB : A' + (τ + 1) * bz.length ≤ B')
    (hzs : P₀.length ≤ (Bk j).p + (A' - ((CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ)))
    (hze : (Bk j).p + (B' - ((CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ)) ≤
      P₀.length + (xz ++ kz ++ yz).length)
    {c : ℕ} {u : Wd m}
    (hc : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c u)
    (hcA : c ≤ A') (hcB : B' ≤ c + u.length) :
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Side (RankR.ctxR T) (turnedX T X) z u
      bz.length ∧ ∃ (P' x' y'' S'' b'' : Wd m),
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T) (turnedX T X)).Occ
        (RankR.ctxR T) z P' x' kz y'' S'' b'' ∧ P'.length = c := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have K : TC.Std (RankR.ctxR T) := ⟨hC, HX.S_pos, HX.S_le, HX.τ_le⟩
  have hs := TState.ofWord_invG hC HX
  have hnd := TState.ofWord_nodup hC HX
  have hsort := TState.ofWord_sorted hC HX
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hzσ : z ∉ turnedX T X := by
    intro h
    rw [← List.take_append_drop (j + 1) (turnedX T X)] at h
    rcases List.mem_append.mp h with h | h
    · exact lt_irrefl _ (hlt z h)
    · exact lt_irrefl _ (hgt z h)
  obtain ⟨-, -, -, -, -, hpos, -⟩ := CorrT.blk_data T hC HX hX hA hj
  obtain ⟨hℓ, hpq, hqX⟩ := hpos
  have hQ1 := GapMid.altLen_succ X q₀ Bk j ⟨hℓ, hpq, hqX⟩
  obtain ⟨hM0, hb0, hfb0, hkb0⟩ := occAux_data _ _ _ h0
  have hX0 := TState.occ_word h0
  rw [TState.ofWord_word] at hX0
  have lX0 := congrArg List.length hX0
  simp only [List.length_append] at lX0
  obtain ⟨P', x', b', ho', hb'⟩ := run_keep_right_occ K ((turnedX T X).take (j + 1)) _ hs hnd
    hsort hlt h0
  obtain ⟨hM1, hb1, hfb1, hkb1⟩ := occAux_data _ _ _ ho'
  have hW1 := TState.occ_word ho'
  have hWj := hS j hj
  set W₁ := ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T)
    ((turnedX T X).take (j + 1))).word with hW₁
  have lW1 := congrArg List.length hW1
  have lWj := congrArg List.length hWj
  simp only [List.length_append, List.length_drop] at lW1 lWj
  rw [hττ] at hkb1 hkb0
  have hDvE : ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length = (Bk j).ℓ := hunc.symm
  simp only [List.length_append] at hDvE
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk j).length + (Bk j).ℓ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ v, v = bz.length := ⟨_, rfl⟩
  rw [← hA₁] at hA1 hzs hze
  rw [← hL] at hAB
  rw [hb', ← hL] at hkb1
  have hb'L : b'.length = L := by rw [hb', hL]
  obtain ⟨tL, htL⟩ : ∃ v, v = (τ + 1) * L := ⟨_, rfl⟩
  rw [← htL] at hAB hkb1
  have hmin : ∀ r : Wd m, (τ + 1) * min b'.length r.length ≤ tL := by
    intro r
    rw [htL, ← hb'L]
    exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have hmin' : ∀ r : Wd m, (τ + 1) * min r.length b'.length ≤ tL := by
    intro r
    rw [htL, ← hb'L]
    exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  obtain ⟨e₁, he₁⟩ : ∃ v, v = P'.length + (x' ++ kz ++ yz).length := ⟨_, rfl⟩
  have he₁' : e₁ = A₁ + (P₀.length + (xz ++ kz ++ yz).length) - (Bk j).p := by
    simp only [List.length_append] at he₁ ⊢
    omega
  simp only [List.length_append] at he₁'
  have hze' := hze
  simp only [List.length_append] at hze'
  have hBe : B' ≤ e₁ := by omega
  have hpre : CanAlt.altWord X q₀ Bk j ++ ((Bk j).D ++ (Bk j).v ++ (Bk j).E) ++
      X.drop (Bk j).p = W₁ := hWj.symm
  have hPrel : (CanAlt.altWord X q₀ Bk j ++ ((Bk j).D ++ (Bk j).v ++ (Bk j).E)).length = A₁ := by
    simp only [List.length_append]; omega
  have hF : win W₁ A' (e₁ - A') = win X ((Bk j).p + (A' - A₁)) (e₁ - A') := by
    rw [← hpre, win_app_drop (by rw [hPrel]; exact hA1), hPrel]
  have hFX : win X ((Bk j).p + (A' - A₁)) (e₁ - A') <:+: xz ++ kz ++ yz := by
    have hsub := win_sub X (i := P₀.length) (l := (xz ++ kz ++ yz).length)
      (j := (Bk j).p + (A' - A₁)) (m := e₁ - A') (by omega)
      (by simp only [List.length_append]; omega) (by rw [hX0]; simp only [List.length_append]; omega)
    rwa [win_of_eq hX0] at hsub
  have hfF : FracPower bz (win W₁ A' (e₁ - A')) := by
    rw [hF]; exact S71.fracPower_infix hfb0 hFX
  have hW1l : W₁.length = e₁ + S₀.length := by rw [hW1]; simp only [List.length_append]; omega
  have hFl : (win W₁ A' (e₁ - A')).length = e₁ - A' := win_length (by omega)
  obtain ⟨P₁, xm, wm, S₁, hP1, hS1, hMm⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
    ⟨bz, hb0, hfF⟩ (W₁.take A') (W₁.drop (A' + (e₁ - A')))
  have hWm : W₁ = P₁ ++ (xm ++ win W₁ A' (e₁ - A') ++ wm) ++ S₁ := by
    conv_lhs => rw [split_win (X := W₁) (i := A') (l := e₁ - A'), hP1, hS1]
    simp only [List.append_assoc]
  have hP1l : P₁.length + xm.length = A' := by
    have := congrArg List.length hP1
    rw [List.length_take, List.length_append] at this
    omega
  obtain ⟨r1, hr1, hfr1⟩ := hMm.1
  have hW1' : W₁ = P' ++ (x' ++ kz ++ yz) ++ S₀ := hW1
  have hPP : P'.length = P₁.length := by
    rcases lt_trichotomy P'.length P₁.length with h | h | h
    · exfalso
      have ov := hC.occ_overlap (hW1'.symm.trans hWm) hM1 hb1 hfb1 hMm hr1 hfr1 h
      rw [hττ] at ov
      have := hmin r1
      omega
    · exact h
    · exfalso
      have ov := hC.occ_overlap (hWm.symm.trans hW1') hMm hr1 hfr1 hM1 hb1 hfb1 h
      rw [hττ] at ov
      have := hmin' r1
      simp only [List.length_append] at ov he₁
      omega
  have hs₁ : P'.length ≤ A' := by omega
  have hCw : RankR.canRw T (RankR.tieCR T) X =
      ((TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).run (RankR.ctxR T) (turnedX T X)).word :=
    RankCtx.canR_eq _ _ _ _ _ _
  have eword : (Bk j).word X = ((Bk j).D ++ (Bk j).v ++ (Bk j).E) ++
      CanAlt.wseg X (Bk j).p (Bk j).q := by
    rw [CanAlt.Blk.word, List.take_of_length_le (by rw [hunc])]
  have hpreW : CanAlt.altWord X q₀ Bk (j + 1) <+: W₁ := by
    rw [← hpre, CanAlt.altWord_succ, eword]
    refine ⟨(X.drop (Bk j).p).drop ((Bk j).q - (Bk j).p), ?_⟩
    unfold CanAlt.wseg
    simp only [List.append_assoc, List.take_append_drop]
  have hpreC : CanAlt.altWord X q₀ Bk (j + 1) <+: RankR.canRw T (RankR.tieCR T) X := by
    rw [hA.1]; exact CorrT.altWord_prefix X q₀ Bk (by omega)
  have hTk : (RankR.canRw T (RankR.tieCR T) X).take (CanAlt.altWord X q₀ Bk (j + 1)).length =
      W₁.take (CanAlt.altWord X q₀ Bk (j + 1)).length := by
    rw [← List.prefix_iff_eq_take.mp hpreC, ← List.prefix_iff_eq_take.mp hpreW]
  obtain ⟨Pc, Sc, hlc, hPc⟩ := hc
  obtain ⟨hCe, hMc, c1, hc1, hfc1, -⟩ := hlc
  have lCe := congrArg List.length hCe
  simp only [List.length_append] at lCe
  have hcle : c ≤ P'.length := by
    have hG : win (RankR.canRw T (RankR.tieCR T) X) P'.length (B' - P'.length) =
        win W₁ P'.length (B' - P'.length) := win_take_eq hTk (by omega)
    have hGz : win W₁ P'.length (B' - P'.length) <:+: x' ++ kz ++ yz := by
      have hsub := win_sub W₁ (i := P'.length) (l := (x' ++ kz ++ yz).length)
        (j := P'.length) (m := B' - P'.length) le_rfl (by omega) (by omega)
      rwa [win_of_eq hW1'] at hsub
    have hfG : FracPower b' (win (RankR.canRw T (RankR.tieCR T) X) P'.length (B' - P'.length)) := by
      rw [hG]; exact S71.fracPower_infix hfb1 hGz
    have hCl : (RankR.canRw T (RankR.tieCR T) X).length = c + u.length + Sc.length := by
      rw [hCe]; simp only [List.length_append]; omega
    have hGl : (win (RankR.canRw T (RankR.tieCR T) X) P'.length (B' - P'.length)).length =
        B' - P'.length := win_length (by omega)
    obtain ⟨P₂, x₂, w₂, S₂, hP2, hS2, hM2⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
      ⟨b', hb1, hfG⟩ ((RankR.canRw T (RankR.tieCR T) X).take P'.length)
      ((RankR.canRw T (RankR.tieCR T) X).drop (P'.length + (B' - P'.length)))
    have hC2 : RankR.canRw T (RankR.tieCR T) X = P₂ ++ (x₂ ++ win (RankR.canRw T (RankR.tieCR T) X)
        P'.length (B' - P'.length) ++ w₂) ++ S₂ := by
      conv_lhs => rw [split_win (X := RankR.canRw T (RankR.tieCR T) X) (i := P'.length)
        (l := B' - P'.length), hP2, hS2]
      simp only [List.append_assoc]
    have hP2l : P₂.length + x₂.length = P'.length := by
      have := congrArg List.length hP2
      rw [List.length_take, List.length_append] at this
      omega
    obtain ⟨r2, hr2, hfr2⟩ := hM2.1
    have hfG2 : FracPower r2 (win (RankR.canRw T (RankR.tieCR T) X) P'.length (B' - P'.length)) :=
      S71.fracPower_infix hfr2 ⟨x₂, w₂, rfl⟩
    have er2 : r2.length = b'.length := hC.root_length_eq hb1 hr2 hfG hfG2
      (by rw [hGl, hττ, hb'L]; omega)
    have hm2 : (τ + 1) * min c1.length r2.length ≤ tL := by
      rw [htL, ← hb'L, ← er2]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    have hm2' : (τ + 1) * min r2.length c1.length ≤ tL := by
      rw [htL, ← hb'L, ← er2]; exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    have hP2c : P₂.length = Pc.length := by
      rcases lt_trichotomy Pc.length P₂.length with h | h | h
      · exfalso
        have ov := hC.occ_overlap (hCe.symm.trans hC2) hMc hc1 hfc1 hM2 hr2 hfr2 h
        rw [hττ] at ov
        omega
      · exact h.symm
      · exfalso
        have ov := hC.occ_overlap (hC2.symm.trans hCe) hM2 hr2 hfr2 hMc hc1 hfc1 h
        rw [hττ] at ov
        simp only [List.length_append] at ov
        omega
    omega
  have hlec : P'.length ≤ c := by
    have hH : win W₁ c (B' - c) = win (RankR.canRw T (RankR.tieCR T) X) c (B' - c) :=
      (win_take_eq hTk (by omega)).symm
    have hHu : win (RankR.canRw T (RankR.tieCR T) X) c (B' - c) <:+: u := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := Pc.length) (l := u.length)
        (j := c) (m := B' - c) (by omega) (by omega) (by rw [hCe]; simp only [List.length_append]; omega)
      rwa [win_of_eq hCe] at hsub
    have hfH : FracPower c1 (win W₁ c (B' - c)) := by
      rw [hH]; exact S71.fracPower_infix hfc1 hHu
    obtain ⟨P₃, x₃, w₃, S₃, hP3, hS3, hM3⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
      ⟨c1, hc1, hfH⟩ (W₁.take c) (W₁.drop (c + (B' - c)))
    have hW3 : W₁ = P₃ ++ (x₃ ++ win W₁ c (B' - c) ++ w₃) ++ S₃ := by
      conv_lhs => rw [split_win (X := W₁) (i := c) (l := B' - c), hP3, hS3]
      simp only [List.append_assoc]
    have hP3l : P₃.length + x₃.length = c := by
      have := congrArg List.length hP3
      rw [List.length_take, List.length_append] at this
      omega
    have hHl : (win W₁ c (B' - c)).length = B' - c := win_length (by omega)
    obtain ⟨r3, hr3, hfr3⟩ := hM3.1
    have hP3P : P₃.length = P'.length := by
      rcases lt_trichotomy P'.length P₃.length with h | h | h
      · exfalso
        have ov := hC.occ_overlap (hW1'.symm.trans hW3) hM1 hb1 hfb1 hM3 hr3 hfr3 h
        rw [hττ] at ov
        have := hmin r3
        simp only [List.length_append] at ov he₁
        omega
      · exact h.symm
      · exfalso
        have ov := hC.occ_overlap (hW3.symm.trans hW1') hM3 hr3 hfr3 hM1 hb1 hfb1 h
        rw [hττ] at ov
        have := hmin' r3
        simp only [List.length_append] at ov
        omega
    omega
  have hs0 := TState.invG_run hC K.S1 K.Sle K.τS ((turnedX T X).take (j + 1)) _ hs
  have hnd0 := TState.labels_run_nodup (RankR.ctxR T) ((turnedX T X).take (j + 1)) _ hnd
  have hsort0 := sorted_run (C := RankR.ctxR T) ((turnedX T X).take (j + 1)) _ hsort
  obtain ⟨y'', S'', b'', hof, hb''⟩ :=
    run_keep_left_occ K ((turnedX T X).drop (j + 1)) _ hs0 hnd0 hsort0 hgt ho'
  rw [← TC.run_append, List.take_append_drop] at hof
  obtain ⟨hMf, -, -, -⟩ := occAux_data _ _ _ hof
  have hWf := TState.occ_word hof
  rw [← hCw] at hWf
  obtain ⟨-, hu, -⟩ := RankCtx.maxOcc_eq_of_start hCe hWf hMc hMf (by omega)
  refine ⟨?_, P', x', y'', S'', b'', hof, by omega⟩
  rw [TState.side_of_not_mem hzσ]
  exact ⟨P', x', kz, y'', S'', b'', hof, hu, by rw [hb'', hb']⟩

set_option maxHeartbeats 2000000 in
theorem stretch_lab (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {g : ℕ} (hg1 : g + 1 < (turnedX T X).length)
    {u ρ : Wd m} (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ u)
    (ho₁ : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD (g + 1) 0)) u)
    {A' B' : ℕ}
    (hA1 : (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ ≤ A')
    (hBQ : B' ≤ (CanAlt.altWord X q₀ Bk (g + 1)).length)
    (hlen : (5 * τ + 3) * ρ.length ≤ B' - A') (hAB : A' ≤ B')
    (hY : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X) A' (B' - A'))) :
    ∃ (P₀ xz kz yz S₀ bz : Wd m),
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) P₀.length P₀ xz kz yz S₀
        bz ∧
      P₀.length ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels ∧
      bz ∈ (RankR.ctxR T).Root ∧ bz.length = ρ.length ∧ FracPower bz (xz ++ kz ++ yz) ∧
      (turnedX T X).getD g 0 < P₀.length ∧ P₀.length < (turnedX T X).getD (g + 1) 0 ∧
      P₀.length ≤ (Bk g).p + (A' - ((CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ)) ∧
      (Bk g).p + (B' - ((CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ)) ≤
        P₀.length + (xz ++ kz ++ yz).length := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hg : g < (turnedX T X).length := by omega
  have hθ1 : (RankR.ctxR T).τ + 1 ≤ 5 * τ + 3 := by rw [hττ]; omega
  have hρp := (hC.root_primitive ρ hρ).length_pos
  have hm1 : (τ + 1) * ρ.length ≤ (5 * τ + 3) * ρ.length := Nat.mul_le_mul_right _ (by omega)
  have hm0 : 0 < (τ + 1) * ρ.length := Nat.mul_pos (by omega) hρp
  obtain ⟨P, x, k, y, S, b, h0⟩ := CorrT.occ_turned T hC HX hg
  obtain ⟨a, B1, -, -, -, hpos1, hf1⟩ := CorrT.blk_data T hC HX hX hA hg
  obtain ⟨-, hend0⟩ := hf1 P x k y S b h0
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hg1
  obtain ⟨a2, B2, -, -, -, -, hf2⟩ := CorrT.blk_data T hC HX hX hA hg1
  obtain ⟨hba2, -⟩ := hf2 P' x' k' y' S' b' h0'
  obtain ⟨w2, c2, ho2, hle2, hcov2, hc2, hfc2, hcl2⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hg1 h0'
  have ew2 : u = w2 := (OccAt.unique ho2 ho₁).symm
  subst ew2
  simp only [CertP.remPos] at hle2 hcov2
  have hu2 : ((RankR.ctxR T).τ + 1) * c2.length ≤ u.length := by
    rw [hττ, hcl2]; omega
  have eρ : ρ.length = c2.length := hC.root_length_eq hc2 hρ hfc2 hfρ hu2
  have hbb' : b'.length = ρ.length := by rw [eρ, hcl2]
  have hend2 := ho2.end_le
  have hQ2 := GapMid.altLen_succ X q₀ Bk g hpos1
  obtain ⟨hℓ1, hpq1, hqX1⟩ := hpos1
  have hKl : (((Bk g).D ++ (Bk g).v ++ (Bk g).E).take (Bk g).ℓ).length = (Bk g).ℓ := by
    rw [List.length_take]; omega
  obtain ⟨hPl, hlj⟩ := TState.ofWord_occ hC HX h0
  have hoj : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD g 0) (x ++ k ++ y) :=
    ⟨P, S, hlj, hPl⟩
  obtain ⟨hPl', hlj'⟩ := TState.ofWord_occ hC HX h0'
  have hoj' : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD (g + 1) 0)
      (x' ++ k' ++ y') := ⟨P', S', hlj', hPl'⟩
  obtain ⟨-, hb'r, hfb', hkb'⟩ := occAux_data _ _ _ h0'
  have hcore := hA.2.2.1 g hg1 P' x' k' y' S' b' h0'
  simp only [List.length_append] at hcore hend0
  rw [hττ, hbb'] at hkb'
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ := ⟨_, rfl⟩
  rw [← hA₁] at hA1 ⊢
  have hQK : (CanAlt.altWord X q₀ Bk g).length +
      (((Bk g).D ++ (Bk g).v ++ (Bk g).E).take (Bk g).ℓ).length = A₁ := by rw [hKl, hA₁]
  obtain ⟨i₀, hi₀⟩ : ∃ v, v = (Bk g).p + (A' - A₁) := ⟨_, rfl⟩
  have hwin : win (RankR.canRw T (RankR.tieCR T) X) A' (B' - A') = win X i₀ (B' - A') := by
    have := win_stretch B1.word hpq1 hqX1 (i := A') (l := B' - A') (by omega) (by omega)
    rw [hQK, ← hi₀] at this
    exact this
  have hYc : FracPower ρ (win X i₀ (B' - A')) := by rw [← hwin]; exact hY
  have hYl : (win X i₀ (B' - A')).length = B' - A' := win_length (by omega)
  have hsplit := split_win (X := X) (i := i₀) (l := B' - A')
  obtain ⟨P₀, xz, wz', S₀, hP₀, hS₀, hmax⟩ := RankCtx.exists_maxOcc (RankR.ctxR T)
    ⟨ρ, hρ, hYc⟩ (X.take i₀) (X.drop (i₀ + (B' - A')))
  have hXz : X = P₀ ++ (xz ++ win X i₀ (B' - A') ++ wz') ++ S₀ := by
    conv_lhs => rw [hsplit, hP₀, hS₀]
    simp only [List.append_assoc]
  have hPx : P₀.length + xz.length = i₀ := by
    have := congrArg List.length hP₀
    rw [List.length_take, List.length_append] at this
    omega
  obtain ⟨r, hr, hfr⟩ := hmax.1
  have hYr : FracPower r (win X i₀ (B' - A')) := S71.fracPower_infix hfr ⟨xz, wz', rfl⟩
  have hrl : r.length = ρ.length :=
    hC.root_length_eq hρ hr hYc hYr (by rw [hττ, hYl]; omega)
  have hlong : (RankR.ctxR T).LongOcc (5 * τ + 3) X P₀ (xz ++ win X i₀ (B' - A') ++ wz') S₀ :=
    ⟨hXz, hmax, r, hr, hfr, by rw [hrl]; simp only [List.length_append]; omega⟩
  have hoz : OccAt (RankR.ctxR T) (5 * τ + 3) X P₀.length (xz ++ win X i₀ (B' - A') ++ wz') :=
    ⟨P₀, S₀, hlong, rfl⟩
  have hWzl : (xz ++ win X i₀ (B' - A') ++ wz').length = xz.length + (B' - A') + wz'.length := by
    simp only [List.length_append, hYl]
  have hzj : (turnedX T X).getD g 0 < P₀.length := by
    by_contra hle
    push Not at hle
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · rw [he] at hoz
      have := OccAt.unique hoz hoj
      have := congrArg List.length this
      simp only [List.length_append, hYl] at this
      omega
    · have := OccAt.lt_end hC hθ1 hoz hoj hlt
      rw [hWzl] at this
      simp only [List.length_append] at this
      omega
  have hzj1 : P₀.length < (turnedX T X).getD (g + 1) 0 := by
    by_contra hge
    push Not at hge
    rcases Nat.eq_or_lt_of_le hge with he | hlt
    ·
      exfalso
      rw [he] at hoj'
      have eW := OccAt.unique hoz hoj'
      obtain ⟨a₃, hB3⟩ := hA.2.1 (g + 1) hg1
      obtain ⟨P0, x0, k0, y0, S0, b0, Pt, xt, vv, L', D₁, D₂, E₁, E₂, R', h03, ha3, hab3, hv3,
        -, -, -, -, -, -, -, hf3, -⟩ := hB3
      obtain ⟨e1', e2', e3', e4', e5', -⟩ := TState.occ_unique hC h0' h03
      subst e1' e2' e3' e4' e5'
      obtain ⟨-, hb0r, hfb0, hkb0⟩ := occAux_data _ _ _ h03
      have hYW : win X i₀ (B' - A') <:+: x' ++ k' ++ y' := by rw [← eW]; exact ⟨xz, wz', rfl⟩
      have hYb0 : FracPower b0 (win X i₀ (B' - A')) := S71.fracPower_infix hfb0 hYW
      have R1 := rot_of_frac hC hρ hb0r hYc hYb0 (by rw [hττ, hYl]; omega)
      obtain ⟨wv, hwv, -⟩ := hv3
      obtain ⟨K₀, s₀, t₀, hst⟩ := hfb0
      have r3 := hC.rotate_eq_of_common ha3 hb0r (X := xt) (Y := s₀ ++ x') (u'' := k')
        ⟨y' ++ wv, by rw [← hwv]; simp only [List.append_assoc]⟩
        ⟨y' ++ t₀, by rw [← hst]; simp only [List.append_assoc]⟩ (by rw [hab3]; exact hkb0)
      have hDl2 := B2.Dl
      have hvl2 := B2.vl
      have hl2 := B2.len
      rw [hττ, ← hba2, hbb'] at hDl2 hvl2
      have hvin : win (RankR.canRw T (RankR.tieCR T) X)
          ((CanAlt.altWord X q₀ Bk (g + 1)).length + (Bk (g + 1)).D.length)
            ((τ + 1) * ρ.length) <:+: (Bk (g + 1)).v := by
        rw [blk_win B2.word B2.hℓ (by omega)]
        exact win_in (show CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++ (Bk (g + 1)).v ++
            (Bk (g + 1)).E = (CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D) ++
            (Bk (g + 1)).v ++ (Bk (g + 1)).E by simp only [List.append_assoc])
          (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
      have hWv3 := S71.fracPower_infix hf3 hvin
      have hWvc : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X)
          ((CanAlt.altWord X q₀ Bk (g + 1)).length + (Bk (g + 1)).D.length)
            ((τ + 1) * ρ.length)) := by
        apply S71.fracPower_infix hfρ
        have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X)
          (i := E ((turnedX T X).getD (g + 1) 0)) (l := u.length)
          (j := (CanAlt.altWord X q₀ Bk (g + 1)).length + (Bk (g + 1)).D.length)
          (m := (τ + 1) * ρ.length) hle2 (by rw [hbb'] at hcov2; omega) hend2
        rw [ho2.win] at hsub
        exact hsub
      have R2 := rot_of_frac hC hρ (hC.root_inv a₃ ha3) hWvc hWv3
        (by rw [hττ, win_length (by omega)])
      have hb0p := (hC.root_primitive b0 hb0r).length_pos
      obtain ⟨i₁, j₁, e⟩ := rot_trans hb0p (rot_trans hρp R2 (rot_symm R1)) ⟨_, _, r3⟩
      exact S71c.rootNotInv_ctxR T (by omega) hC a₃ ha3 i₁ j₁ e
    · have ov := OccAt.overlap hC hoj' hoz hlt hb'r hfb' hr hfr
      rw [hrl, hbb', Nat.min_self, hττ] at ov
      simp only [List.length_append] at ov
      omega
  obtain ⟨hzlab, xz', kz, yz, bz, hWz, hoccz⟩ := TState.ofWord_occ_of_long hC HX hlong
  obtain ⟨-, hbz, hfbz, -⟩ := occAux_data _ _ _ hoccz
  have hbzl : bz.length = ρ.length := by
    have hYbz : FracPower bz (win X i₀ (B' - A')) :=
      S71.fracPower_infix hfbz (by rw [← hWz]; exact ⟨xz, wz', rfl⟩)
    exact hC.root_length_eq hρ hbz hYc hYbz (by rw [hττ, hYl]; omega)
  refine ⟨P₀, xz', kz, yz, S₀, bz, hoccz, hzlab, hbz, hbzl, hfbz, hzj, hzj1, by omega, ?_⟩
  rw [← hWz, hWzl]
  omega

set_option maxHeartbeats 4000000 in
theorem not_earlyB (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {Pre V u : Wd m} {Nw p s t : ℕ} (hp : Pre.length < p)
    (hend : p + t * V.length + u.length < Pre.length + Nw * V.length)
    (hocc : ∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u)
    (hall : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        Pre.length < c → c + w.length < Pre.length + Nw * V.length →
        c % V.length = p % V.length ∧ w = u) :
    ¬ EarlyB T X E q₀ Bk Pre.length p V.length s t u := by
  classical
  rintro ⟨N₁, N₁', N₂, j, g, ρ, h12, hN1, hN1', hN2, hj, hjl, hjr, hg1, -, hgN, -, hE1, -,
    huncut, hr, hN1Q, hN1'Q, hQ2, hreach', hρ, hfρ, hθρ, hdj⟩
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have HCw : (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) := HR.canR
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hlive : ∀ i, i < (turnedX T X).length → CertM.LiveT T X ((turnedX T X).getD i 0) :=
    fun i hi =>
      CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hi) _
  have hρp := (hC.root_primitive ρ hρ).length_pos
  have hN2' := hN2
  obtain ⟨⟨i₁, hi1, hi1', e1⟩, n1⟩ := hN1
  obtain ⟨⟨i₂, hi2, hi2', e2⟩, -⟩ := hN1'
  obtain ⟨⟨i₃, -, hi3', e3⟩, -⟩ := hN2
  have o1 := hocc i₁ hi1 hi1'
  rw [e1] at o1
  have o2 := hocc i₂ hi2 hi2'
  rw [e2] at o2
  have hpN1 : p ≤ N₁ := by rw [← e1]; exact Nat.le_add_right _ _
  have hlong := last_img_long T hτ hn hX hA hS HT hend hocc hall hN2' hj (by omega) hjr ρ hρ hfρ
  have hi2t : i₂ + 1 ≤ t := by
    by_contra hcon
    have : i₃ * V.length ≤ i₂ * V.length := Nat.mul_le_mul_right _ (by omega)
    omega
  have ho₁ := hocc (i₂ + 1) (by omega) hi2t
  rw [show p + (i₂ + 1) * V.length = N₁' + V.length by rw [← e2]; ring, ← hE1] at ho₁
  have e5 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
  have e6 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  have e7 : (7 * τ + 5) * ρ.length = 7 * (τ * ρ.length) + 5 * ρ.length := by ring
  have ov12 := OccAt.overlap hC o1 o2 h12 hρ hfρ hρ hfρ
  rw [Nat.min_self, hττ] at ov12
  have hgl : g < (turnedX T X).length := by omega
  obtain ⟨a, B, -, -, -, hpos, -⟩ := CorrT.blk_data T hC HX hX hA hgl
  have hlen1 := GapMid.altLen_succ X q₀ Bk g hpos
  obtain ⟨hℓ, hpq, hqX⟩ := hpos
  have hBl := B.len
  obtain ⟨W, hoW⟩ := OccAt.of_label hC HCw (HT.1.mem _ (hlive g hgl)).2
  obtain ⟨aW, haW, hfaW, -, -, hcovW⟩ := img_uncut_long T hτ hn hX hA hS HT hgl huncut hoW
  have ovW := OccAt.overlap hC hoW o1 hgN haW hfaW hρ hfρ
  have hmW : ((RankR.ctxR T).τ + 1) * min aW.length ρ.length ≤ (τ + 1) * ρ.length := by
    rw [hττ]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  unfold CertP.remPos at hcovW hr
  have hℓe := huncut
  simp only [List.length_append] at hℓe
  obtain ⟨M₀, hM₀⟩ : ∃ v, v = max N₁ ((CanAlt.altWord X q₀ Bk g).length + (Bk g).D.length +
      (Bk g).v.length) := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ v, v = min ((CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ)
      (N₁ + u.length) := ⟨_, rfl⟩
  have hend1 := o1.end_le
  have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: (Bk g).E := by
    rw [blk_win B.word B.hℓ (by omega)]
    exact win_in (show CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v ++ (Bk g).E =
        (CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v) ++ (Bk g).E ++ [] by
          simp only [List.append_assoc, List.append_nil])
      (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
  have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: u := by
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₁) (l := u.length)
      (j := M₀) (m := M₁ - M₀) (by omega) (by omega) hend1
    rwa [o1.win] at hsub
  have hfs := CanAlt.frac_in_side hC B.sE hρ (S71.fracPower_infix hfρ hMw) hMD
  rw [win_length (by omega), hSτ] at hfs
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk (g + 1)).length := ⟨_, rfl⟩
  rw [← hA₁] at hM₁ hN1Q hN1'Q hBl
  rw [← hQ₂] at hQ2 hreach' hdj hlen1
  have hA1N : A₁ < N₁ + u.length := by omega
  have e2' : (2 * τ + 1) * ρ.length = 2 * (τ * ρ.length) + ρ.length := by ring
  have hA1N' : A₁ < N₁ + (2 * τ + 1) * ρ.length := by omega
  have hNQ : N₁ + u.length < Q₂ := by omega
  have hY1 : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X) A₁ (N₁ + u.length - A₁)) := by
    apply S71.fracPower_infix hfρ
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₁) (l := u.length)
      (j := A₁) (m := N₁ + u.length - A₁) (by omega) (by omega) hend1
    rwa [o1.win] at hsub
  have hend2 := o2.end_le
  have hY2 : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X) N₁' (Q₂ - N₁')) := by
    apply S71.fracPower_infix hfρ
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₁') (l := u.length)
      (j := N₁') (m := Q₂ - N₁') le_rfl (by omega) hend2
    rwa [o2.win] at hsub
  have hA1' : (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ ≤ A₁ := by omega
  have hA1'' : (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ ≤ N₁' := by omega
  have hBQ1 : N₁ + u.length ≤ (CanAlt.altWord X q₀ Bk (g + 1)).length := by omega
  have hBQ2 : Q₂ ≤ (CanAlt.altWord X q₀ Bk (g + 1)).length := by omega
  obtain ⟨P₁, xz₁, kz₁, yz₁, S₁, bz₁, hoc₁, hlab₁, hbr₁, hbl₁, hfb₁, hz1a, hz1b, hz1s, hz1e⟩ :=
    stretch_lab T hτ hn hX hA hS HT hg1 hρ hfρ ho₁ hA1' hBQ1 (by omega) (by omega) hY1
  obtain ⟨P₂, xz₂, kz₂, yz₂, S₂, bz₂, hoc₂, hlab₂, -, -, -, hz2a, hz2b, -, hz2e⟩ :=
    stretch_lab T hτ hn hX hA hS HT hg1 hρ hfρ ho₁ hA1'' hBQ2 (by omega) (by omega) hY2
  rw [← hA₁] at hz1s hz1e hz2e
  have hne : P₁.length ≠ P₂.length := by
    intro heq
    rw [← heq] at hoc₂
    obtain ⟨e1', e2', e3', e4', -, -⟩ := TState.occ_unique hC hoc₁ hoc₂
    rw [← e1', ← e2', ← e3', ← e4'] at hz2e
    have hX1 := TState.occ_word hoc₁
    rw [TState.ofWord_word] at hX1
    have lX1 := congrArg List.length hX1
    simp only [List.length_append] at lX1 hz1e hz2e
    have hXW : win X (Bk g).p (Q₂ - A₁) <:+: xz₁ ++ kz₁ ++ yz₁ := by
      have hsub := win_sub X (i := P₁.length) (l := (xz₁ ++ kz₁ ++ yz₁).length)
        (j := (Bk g).p) (m := Q₂ - A₁) (by omega) (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      rwa [win_of_eq hX1] at hsub
    have hKl : (((Bk g).D ++ (Bk g).v ++ (Bk g).E).take (Bk g).ℓ).length = (Bk g).ℓ := by
      rw [List.length_take]; omega
    have hws := win_stretch B.word hpq hqX (i := A₁) (l := Q₂ - A₁) (by omega) (by omega)
    rw [hKl, ← hA₁, Nat.sub_self, Nat.add_zero] at hws
    have hv : FracPower bz₁ (win (RankR.canRw T (RankR.tieCR T) X) A₁ (Q₂ - A₁)) := by
      rw [hws]; exact S71.fracPower_infix hfb₁ hXW
    obtain ⟨-, hcv, -⟩ := TurnProp.occ_cover hC o1 hbr₁ hv (by omega)
      (by rw [hττ, hbl₁]; omega)
    omega
  have hlt₁ : ∀ c ∈ (turnedX T X).take (g + 1), c < P₁.length := fun c hc =>
    lt_of_le_of_lt (CorrT.mem_take_le hσs hgl hc) hz1a
  have hgt₁ : ∀ c ∈ (turnedX T X).drop (g + 1), P₁.length < c := fun c hc =>
    lt_of_lt_of_le hz1b (CorrT.mem_drop_ge hσs hg1 hc)
  have hzσ : P₁.length ∉ turnedX T X := by
    intro hm
    obtain ⟨i', hi', e⟩ := CertP.mem_getD hm
    rcases Nat.lt_or_ge g i' with h | h
    · rcases Nat.eq_or_lt_of_le (show g + 1 ≤ i' by omega) with h' | h'
      · subst h'; omega
      · have := CertP.getD_lt_getD hσs h' hi'; omega
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; omega
      · have := CertP.getD_lt_getD hσs h' hgl; omega
  obtain ⟨hside, P', x', y'', S'', b'', hof, hP'⟩ := final_pos T (by omega) (by omega) hX hA hS
    hgl huncut hoc₁ hlt₁ hgt₁ (A' := A₁) (B' := N₁ + u.length) hA1' hBQ1
    (by rw [hbl₁]; omega) (by omega) (by omega) o1 hN1Q le_rfl
  have hliv : CertM.LiveT T X P₁.length := by
    refine liveT_of_final_nb T (by omega) (by omega) hX hlab₁ hzσ hside (by rw [hbl₁]; exact hθρ)
      (nb_not_both T (by omega) (by omega) hX hg1 hz1a hz1b ?_)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨P₂.length, hlab₂, h, hz2b⟩
    · exact Or.inr ⟨P₂.length, hlab₂, hz2a, h⟩
  have HC := HT.1
  rw [List.take_length] at HC
  apply n1
  refine ⟨P₁.length, hliv, ?_⟩
  rw [HC.pos _ hliv hzσ _ _ _ _ _ _ hof, hP']

theorem earlyRes (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) : EarlyRes T := by
  intro X hX E HT q₀ Bk hAD hS _ Pre V Post Nw _ _ p s t u hp _ hend hocc hall _ _
  exact ⟨not_earlyA T hτ hn hX hAD hS HT hp hend hocc hall,
    not_earlyB T hτ hn hX hAD hS HT hp hend hocc hall⟩

end Tower

end BurnsideOdd.New6
