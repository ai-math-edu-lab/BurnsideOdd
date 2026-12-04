import BurnsideOdd.ZoneU

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp

section Gen

variable {α : Type*}

theorem win_app_drop {Pre X : List α} {p i L : ℕ} (hi : Pre.length ≤ i) :
    win (Pre ++ X.drop p) i L = win X (p + (i - Pre.length)) L := by
  unfold win
  rw [List.drop_append, List.drop_eq_nil_of_le hi, List.nil_append, List.drop_drop]

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem liveT_of_final (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {z : ℕ}
    (hzl : z ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels)
    (hz : z ∉ turnedX T X) {w : Wd m} {B : ℕ}
    (hw : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Side (RankR.ctxR T) (turnedX T X) z w B)
    (hbig : (9 * τ + 5) * B ≤ w.length) : CertM.LiveT T X z := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hY := HX.sysAx hC
  have hQ := HX.sysQuant hC
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hσnd : (turnedX T X).Nodup := hσs.imp (fun h => ne_of_lt h)
  refine ⟨hzl, fun i _ _ z' B' hz' => ?_⟩
  have hzi : z ∉ (turnedX T X).take i := fun h => hz (List.mem_of_mem_take h)
  have hnd : ((turnedX T X).take i).Nodup := hσnd.sublist (List.take_sublist _ _)
  have hlab : ∀ c ∈ (turnedX T X).take i,
      c ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels :=
    fun c hc => mem_labels_of_canCfg (List.mem_of_mem_take hc)
  have hlab' : ∀ c ∈ turnedX T X, c ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels :=
    fun c hc => mem_labels_of_canCfg hc
  have two := hQ.two hzl hσnd hnd hlab' hlab
    ⟨fun h => absurd h hz, fun h => absurd h hzi⟩ hw hz'
  have hB := (hY.root hzl hσnd hnd hw hz').1
  rw [RankR.ctxR_S, RankR.ctxR_τ] at two
  rw [← hB]
  have e1 : (9 * τ + 5) * B = 9 * (τ * B) + 5 * B := by ring
  have e2 : 2 * ((τ + τ + 1) * B) = 4 * (τ * B) + 2 * B := by ring
  have e3 : (5 * τ + 3) * B = 5 * (τ * B) + 3 * B := by ring
  omega

set_option maxHeartbeats 1000000 in
theorem final_side (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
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
      bz.length := by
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
  rw [TState.side_of_not_mem hzσ]
  exact ⟨P', x', kz, y'', S'', b'', hof, hu, by rw [hb'', hb']⟩

end Tower

end GapMid

end BurnsideOdd
