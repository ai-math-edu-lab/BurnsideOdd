import BurnsideOdd.Cnt15B

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt15

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 8000000 in
theorem newBefore_false (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {g : ℕ} (hg1 : g + 1 < (turnedX T X).length) {u : Wd m}
    (hoD : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD g 0)) u)
    {N₃ F : ℕ} (o3 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N₃ u)
    (hnew3 : ¬ ∃ y, CertM.LiveT T X y ∧ E y = N₃)
    (hoF : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) F u)
    (hDN3 : E ((turnedX T X).getD g 0) < N₃) (h3F : N₃ < F)
    (hFR : F < E ((turnedX T X).getD (g + 1) 0)) : False := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hgl : g < (turnedX T X).length := by omega
  have huncut : (Bk g).ℓ = ((Bk g).D ++ (Bk g).v ++ (Bk g).E).length := by
    rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hgl with hcut | hunc
    · exfalso
      exact FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hgl hcut o3 hDN3
        (fun _ => by omega)
    · exact hunc
  obtain ⟨ρ, hρ, hfρ, -, hρL, hcovD⟩ := New6.img_uncut_long T hτ hn hX hA hS HT hgl huncut hoD
  have hρp := (hC.root_primitive ρ hρ).length_pos
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hg1
  obtain ⟨w2, c2, ho2, hle2, hcov2, hc2, hfc2, hcl2⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hg1 h0'
  have ovD3 := OccAt.overlap hC hoD o3 hDN3 hρ hfρ hρ hfρ
  have ov3F := OccAt.overlap hC o3 hoF h3F hρ hfρ hρ hfρ
  have ovFR := OccAt.overlap hC hoF ho2 hFR hρ hfρ hc2 hfc2
  rw [Nat.min_self, hττ] at ovD3 ov3F
  have hmR : ((RankR.ctxR T).τ + 1) * min ρ.length c2.length ≤ (τ + 1) * ρ.length := by
    rw [hττ]; exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have e7 : (7 * τ + 5) * ρ.length = 7 * (τ * ρ.length) + 5 * ρ.length := by ring
  have e6 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  have e2' : (2 * τ + 1) * ρ.length = 2 * (τ * ρ.length) + ρ.length := by ring
  have e5 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
  have hend3 := o3.end_le
  have hendF := hoF.end_le
  obtain ⟨a, B, -, -, -, hpos, -⟩ := CorrT.blk_data T hC HX hX hA hgl
  have hlen1 := GapMid.altLen_succ X q₀ Bk g hpos
  have hBl := B.len
  unfold CertP.remPos at hcovD hle2 hcov2
  have hℓe := huncut
  simp only [List.length_append] at hℓe
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk (g + 1)).length := ⟨_, rfl⟩
  have hA1N : A₁ < N₃ + (2 * τ + 1) * ρ.length := by
    by_contra! hbig
    obtain ⟨M₀, hM₀⟩ : ∃ v, v = max N₃ ((CanAlt.altWord X q₀ Bk g).length + (Bk g).D.length +
        (Bk g).v.length) := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ v, v = min ((CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ)
        (N₃ + u.length) := ⟨_, rfl⟩
    have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: (Bk g).E := by
      rw [blk_win B.word B.hℓ (by omega)]
      exact win_in (show CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v ++ (Bk g).E =
          (CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v) ++ (Bk g).E ++ [] by
            simp only [List.append_assoc, List.append_nil])
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: u := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₃) (l := u.length)
        (j := M₀) (m := M₁ - M₀) (by omega) (by omega) hend3
      rwa [o3.win] at hsub
    have hfs := CanAlt.frac_in_side hC B.sE hρ (S71.fracPower_infix hfρ hMw) hMD
    rw [win_length (by omega), hSτ] at hfs
    omega
  obtain ⟨a2, B2, -, -, -, -, -⟩ := CorrT.blk_data T hC HX hX hA hg1
  have hDl2 := B2.Dl
  have hBl2 := B2.len
  rw [hττ] at hDl2
  have hQF : F + u.length < Q₂ + (2 * τ + 1) * ρ.length := by
    by_contra! hbig
    obtain ⟨M₀, hM₀⟩ : ∃ v, v = F + u.length - (2 * τ + 1) * ρ.length := ⟨_, rfl⟩
    have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (τ * ρ.length) <:+: (Bk (g + 1)).D := by
      rw [blk_win B2.word B2.hℓ (by omega)]
      exact win_in (show CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++ (Bk (g + 1)).v ++
          (Bk (g + 1)).E = CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++
            ((Bk (g + 1)).v ++ (Bk (g + 1)).E) by simp only [List.append_assoc])
        (by omega) (by omega)
    have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (τ * ρ.length) <:+: u := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := F) (l := u.length)
        (j := M₀) (m := τ * ρ.length) (by omega) (by omega) hendF
      rwa [hoF.win] at hsub
    have hfs := CanAlt.frac_in_side hC B2.sD hρ (S71.fracPower_infix hfρ hMw) hMD
    rw [win_length (by omega), hSτ] at hfs
    omega
  have hY3 : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X) (max A₁ N₃)
      (N₃ + u.length - max A₁ N₃)) := by
    apply S71.fracPower_infix hfρ
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₃) (l := u.length)
      (j := max A₁ N₃) (m := N₃ + u.length - max A₁ N₃) (le_max_right _ _) (by omega) hend3
    rwa [o3.win] at hsub
  obtain ⟨P₃, xz₃, kz₃, yz₃, S₃, bz₃, hoc₃, hlab₃, hbr₃, hbl₃, hfb₃, hz3a, hz3b, hz3s, hz3e⟩ :=
    CntLarge.copy_lab T hτ hn hX hA hg1 hρ hfρ (A' := max A₁ N₃) (B' := N₃ + u.length) (c := N₃)
      (by omega) (by omega) (by omega) (by omega) hY3 o3 (le_max_right _ _) rfl (by omega)
  rw [← hA₁] at hz3s hz3e
  have hlt₃ : ∀ c ∈ (turnedX T X).take (g + 1), c < P₃.length := fun c hc =>
    lt_of_le_of_lt (CorrT.mem_take_le hσs hgl hc) hz3a
  have hgt₃ : ∀ c ∈ (turnedX T X).drop (g + 1), P₃.length < c := fun c hc =>
    lt_of_lt_of_le hz3b (CorrT.mem_drop_ge hσs hg1 hc)
  have hzσ : P₃.length ∉ turnedX T X := by
    intro hm
    obtain ⟨i', hi', e⟩ := CertP.mem_getD hm
    rcases Nat.lt_or_ge g i' with h | h
    · rcases Nat.eq_or_lt_of_le (show g + 1 ≤ i' by omega) with h' | h'
      · subst h'; omega
      · have := CertP.getD_lt_getD hσs h' hi'; omega
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; omega
      · have := CertP.getD_lt_getD hσs h' hgl; omega
  obtain ⟨hside, P'', x'', y'', S'', b'', hof, hP''⟩ := New6.final_pos T (by omega) (by omega) hX hA
    hS hgl huncut hoc₃ hlt₃ hgt₃ (A' := max A₁ N₃) (B' := N₃ + u.length) (by omega) (by omega)
    (by rw [hbl₃]; omega) (by omega) (by omega) o3 (le_max_right _ _) le_rfl
  have hliv : CertM.LiveT T X P₃.length :=
    liveT_of_final_long T (by omega) (by omega) hX hlab₃ hzσ hside (by
      rw [hbl₃]
      have e : (7 * τ + 4) * ρ.length = 7 * (τ * ρ.length) + 4 * ρ.length := by ring
      omega)
  have HC := HT.1
  rw [List.take_length] at HC
  exact hnew3 ⟨P₃.length, hliv, by rw [HC.pos _ hliv hzσ _ _ _ _ _ _ hof, hP'']⟩

set_option maxHeartbeats 8000000 in
theorem newAfterImage_false (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {g : ℕ} (hg1 : g + 1 < (turnedX T X).length) {u wD : Wd m}
    (hoD : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD g 0)) wD)
    {F N₃ N₄ x : ℕ} (hoF : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) F u)
    (hxlive : CertM.LiveT T X x) (hxF : E x = F)
    (o3 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N₃ u)
    (hnew3 : ¬ ∃ y, CertM.LiveT T X y ∧ E y = N₃)
    (o4 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N₄ u)
    (hDF : E ((turnedX T X).getD g 0) < F) (hF3 : F < N₃) (h34 : N₃ < N₄)
    (h4R : N₄ < E ((turnedX T X).getD (g + 1) 0)) : False := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hgl : g < (turnedX T X).length := by omega
  have hDN3 : E ((turnedX T X).getD g 0) < N₃ := by omega
  have huncut : (Bk g).ℓ = ((Bk g).D ++ (Bk g).v ++ (Bk g).E).length := by
    rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hgl with hcut | hunc
    · exfalso
      exact FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hgl hcut o3 hDN3
        (fun _ => by omega)
    · exact hunc
  obtain ⟨ρD, hρD, hfρD, -, hρLD, hcovD⟩ := New6.img_uncut_long T hτ hn hX hA hS HT hgl huncut hoD
  obtain ⟨ρ, hρ, hfρ, hθρ⟩ := o3.root
  have hρp := (hC.root_primitive ρ hρ).length_pos
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hg1
  obtain ⟨w2, c2, ho2, hle2, hcov2, hc2, hfc2, hcl2⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hg1 h0'
  have ovDF := OccAt.overlap hC hoD hoF hDF hρD hfρD hρ hfρ
  have ovF3 := OccAt.overlap hC hoF o3 hF3 hρ hfρ hρ hfρ
  have ov34 := OccAt.overlap hC o3 o4 h34 hρ hfρ hρ hfρ
  have ov4R := OccAt.overlap hC o4 ho2 h4R hρ hfρ hc2 hfc2
  rw [Nat.min_self, hττ] at ovF3 ov34
  have hmD : ((RankR.ctxR T).τ + 1) * min ρD.length ρ.length ≤ (τ + 1) * ρ.length := by
    rw [hττ]; exact Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have hmR : ((RankR.ctxR T).τ + 1) * min ρ.length c2.length ≤ (τ + 1) * ρ.length := by
    rw [hττ]; exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have e6 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  have e2' : (2 * τ + 1) * ρ.length = 2 * (τ * ρ.length) + ρ.length := by ring
  have e5 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
  have hend3 := o3.end_le
  have hend4 := o4.end_le
  have hendF := hoF.end_le
  obtain ⟨a, B, -, -, -, hpos, -⟩ := CorrT.blk_data T hC HX hX hA hgl
  have hlen1 := GapMid.altLen_succ X q₀ Bk g hpos
  have hBl := B.len
  unfold CertP.remPos at hcovD hle2 hcov2
  have hℓe := huncut
  simp only [List.length_append] at hℓe
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk (g + 1)).length := ⟨_, rfl⟩
  have hA1F : A₁ < F + (2 * τ + 1) * ρ.length := by
    by_contra! hbig
    obtain ⟨M₀, hM₀⟩ : ∃ v, v = max F ((CanAlt.altWord X q₀ Bk g).length + (Bk g).D.length +
        (Bk g).v.length) := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ v, v = min ((CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ)
        (F + u.length) := ⟨_, rfl⟩
    have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: (Bk g).E := by
      rw [blk_win B.word B.hℓ (by omega)]
      exact win_in (show CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v ++ (Bk g).E =
          (CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v) ++ (Bk g).E ++ [] by
            simp only [List.append_assoc, List.append_nil])
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: u := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := F) (l := u.length)
        (j := M₀) (m := M₁ - M₀) (by omega) (by omega) hendF
      rwa [hoF.win] at hsub
    have hfs := CanAlt.frac_in_side hC B.sE hρ (S71.fracPower_infix hfρ hMw) hMD
    rw [win_length (by omega), hSτ] at hfs
    omega
  obtain ⟨a2, B2, -, -, -, -, -⟩ := CorrT.blk_data T hC HX hX hA hg1
  have hDl2 := B2.Dl
  have hBl2 := B2.len
  rw [hττ] at hDl2
  have hQ4 : N₄ + u.length < Q₂ + (2 * τ + 1) * ρ.length := by
    by_contra! hbig
    obtain ⟨M₀, hM₀⟩ : ∃ v, v = N₄ + u.length - (2 * τ + 1) * ρ.length := ⟨_, rfl⟩
    have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (τ * ρ.length) <:+: (Bk (g + 1)).D := by
      rw [blk_win B2.word B2.hℓ (by omega)]
      exact win_in (show CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++ (Bk (g + 1)).v ++
          (Bk (g + 1)).E = CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++
            ((Bk (g + 1)).v ++ (Bk (g + 1)).E) by simp only [List.append_assoc])
        (by omega) (by omega)
    have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (τ * ρ.length) <:+: u := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₄) (l := u.length)
        (j := M₀) (m := τ * ρ.length) (by omega) (by omega) hend4
      rwa [o4.win] at hsub
    have hfs := CanAlt.frac_in_side hC B2.sD hρ (S71.fracPower_infix hfρ hMw) hMD
    rw [win_length (by omega), hSτ] at hfs
    omega
  have hY3 : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X) N₃ (N₃ + u.length - N₃)) := by
    rw [Nat.add_sub_cancel_left, o3.win]; exact hfρ
  obtain ⟨P₃, xz₃, kz₃, yz₃, S₃, bz₃, hoc₃, hlab₃, hbr₃, hbl₃, hfb₃, hz3a, hz3b, hz3s, hz3e⟩ :=
    CntLarge.copy_lab T hτ hn hX hA hg1 hρ hfρ (A' := N₃) (B' := N₃ + u.length) (c := N₃)
      (by omega) (by omega) (by omega) (by omega) hY3 o3 le_rfl rfl (by omega)
  rw [← hA₁] at hz3s hz3e
  have hlt₃ : ∀ c ∈ (turnedX T X).take (g + 1), c < P₃.length := fun c hc =>
    lt_of_le_of_lt (CorrT.mem_take_le hσs hgl hc) hz3a
  have hgt₃ : ∀ c ∈ (turnedX T X).drop (g + 1), P₃.length < c := fun c hc =>
    lt_of_lt_of_le hz3b (CorrT.mem_drop_ge hσs hg1 hc)
  have hzσ : P₃.length ∉ turnedX T X := by
    intro hm
    obtain ⟨i', hi', e⟩ := CertP.mem_getD hm
    rcases Nat.lt_or_ge g i' with h | h
    · rcases Nat.eq_or_lt_of_le (show g + 1 ≤ i' by omega) with h' | h'
      · subst h'; omega
      · have := CertP.getD_lt_getD hσs h' hi'; omega
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; omega
      · have := CertP.getD_lt_getD hσs h' hgl; omega
  obtain ⟨hside, P'', x'', y'', S'', b'', hof, hP''⟩ := New6.final_pos T (by omega) (by omega) hX hA
    hS hgl huncut hoc₃ hlt₃ hgt₃ (A' := N₃) (B' := N₃ + u.length) (by omega) (by omega)
    (by rw [hbl₃]; omega) (by omega) (by omega) o3 le_rfl le_rfl
  have HC := HT.1
  rw [List.take_length] at HC
  have hlive : ∀ i, i < (turnedX T X).length → CertM.LiveT T X ((turnedX T X).getD i 0) :=
    fun i hi =>
      CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hi) _
  have hxl := (HC.mem x hxlive).1
  have hx1 : (turnedX T X).getD g 0 < x := by
    by_contra! hle
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · rw [he] at hxF; omega
    · have := HC.mono _ _ hxlive (hlive g hgl) hlt; omega
  have hx2 : x < (turnedX T X).getD (g + 1) 0 := by
    by_contra! hle
    rcases Nat.eq_or_lt_of_le hle with he | hlt
    · rw [← he] at hxF; omega
    · have := HC.mono _ _ (hlive (g + 1) hg1) hxlive hlt; omega
  have hxz : x ≠ P₃.length := by
    intro he
    rw [he] at hxlive hxF
    have := HC.pos _ hxlive hzσ _ _ _ _ _ _ hof
    omega
  have hor : (∃ z' ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels,
        P₃.length < z' ∧ z' < (turnedX T X).getD (g + 1) 0) ∨
      (∃ z' ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels,
        (turnedX T X).getD g 0 < z' ∧ z' < P₃.length) := by
    rcases Nat.lt_or_gt_of_ne hxz with h | h
    · exact Or.inr ⟨x, hxl, hx1, h⟩
    · exact Or.inl ⟨x, hxl, h, hx2⟩
  have hliv : CertM.LiveT T X P₃.length :=
    liveT_of_final_nb T (by omega) (by omega) hX hlab₃ hzσ hside (by rw [hbl₃]; omega)
      (nb_not_both T (by omega) (by omega) hX hg1 hz3a hz3b hor)
  exact hnew3 ⟨P₃.length, hliv, by rw [HC.pos _ hliv hzσ _ _ _ _ _ _ hof, hP'']⟩

set_option maxHeartbeats 8000000 in
theorem newLast_false (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {g : ℕ} (hg1 : g + 1 < (turnedX T X).length) {u : Wd m}
    (hoD : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD g 0)) u)
    (hoR : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD (g + 1) 0)) u)
    {N₃ : ℕ} (o3 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N₃ u)
    (hnew3 : ¬ ∃ y, CertM.LiveT T X y ∧ E y = N₃)
    (hDN3 : E ((turnedX T X).getD g 0) < N₃) (h3R : N₃ < E ((turnedX T X).getD (g + 1) 0)) :
    False := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hσs : (turnedX T X).Pairwise (· < ·) := S71c.canCfgW_sorted hC HX _ _ _
  have hgl : g < (turnedX T X).length := by omega
  have huncut : (Bk g).ℓ = ((Bk g).D ++ (Bk g).v ++ (Bk g).E).length := by
    rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hgl with hcut | hunc
    · exfalso
      exact FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hgl hcut o3 hDN3
        (fun _ => by omega)
    · exact hunc
  obtain ⟨ρ, hρ, hfρ, -, hρL, hcovD⟩ := New6.img_uncut_long T hτ hn hX hA hS HT hgl huncut hoD
  have hρp := (hC.root_primitive ρ hρ).length_pos
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hg1
  obtain ⟨w2, c2, ho2, hle2, hcov2, hc2, hfc2, hcl2⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hg1 h0'
  have ovD3 := S71c.OccAt.overlap_sameRoot hC hoD o3 hDN3 hρ hfρ hfρ rfl
  have ov3R := S71c.OccAt.overlap_sameRoot hC o3 hoR h3R hρ hfρ hfρ rfl
  have e7 : (7 * τ + 5) * ρ.length = 7 * (τ * ρ.length) + 5 * ρ.length := by ring
  have e6 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  have e5 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
  have hend3 := o3.end_le
  have hendR := hoR.end_le
  obtain ⟨a, B, -, -, -, hpos, -⟩ := CorrT.blk_data T hC HX hX hA hgl
  have hlen1 := GapMid.altLen_succ X q₀ Bk g hpos
  have hBl := B.len
  unfold CertP.remPos at hcovD hle2 hcov2
  have hℓe := huncut
  simp only [List.length_append] at hℓe
  obtain ⟨A₁, hA₁⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ v, v = (CanAlt.altWord X q₀ Bk (g + 1)).length := ⟨_, rfl⟩
  have hA1N : A₁ < N₃ + (τ + 1) * ρ.length := by
    by_contra! hbig
    obtain ⟨M₀, hM₀⟩ : ∃ v, v = max N₃ ((CanAlt.altWord X q₀ Bk g).length + (Bk g).D.length +
        (Bk g).v.length) := ⟨_, rfl⟩
    obtain ⟨M₁, hM₁⟩ : ∃ v, v = min ((CanAlt.altWord X q₀ Bk g).length + (Bk g).ℓ)
        (N₃ + u.length) := ⟨_, rfl⟩
    have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: (Bk g).E := by
      rw [blk_win B.word B.hℓ (by omega)]
      exact win_in (show CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v ++ (Bk g).E =
          (CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v) ++ (Bk g).E ++ [] by
            simp only [List.append_assoc, List.append_nil])
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: u := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₃) (l := u.length)
        (j := M₀) (m := M₁ - M₀) (by omega) (by omega) hend3
      rwa [o3.win] at hsub
    have hfs := CanAlt.frac_in_side hC B.sE hρ (S71.fracPower_infix hfρ hMw) hMD
    rw [win_length (by omega), hSτ] at hfs
    omega
  obtain ⟨a2, B2, -, -, -, -, -⟩ := CorrT.blk_data T hC HX hX hA hg1
  have hDl2 := B2.Dl
  have hBl2 := B2.len
  rw [hττ] at hDl2
  have hQN : N₃ + u.length < Q₂ + (τ + 1) * ρ.length := by
    by_contra! hbig
    obtain ⟨M₀, hM₀⟩ : ∃ v, v = N₃ + u.length - (τ + 1) * ρ.length := ⟨_, rfl⟩
    have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (τ * ρ.length) <:+: (Bk (g + 1)).D := by
      rw [blk_win B2.word B2.hℓ (by omega)]
      exact win_in (show CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++ (Bk (g + 1)).v ++
          (Bk (g + 1)).E = CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++
            ((Bk (g + 1)).v ++ (Bk (g + 1)).E) by simp only [List.append_assoc])
        (by omega) (by omega)
    have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (τ * ρ.length) <:+: u := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₃) (l := u.length)
        (j := M₀) (m := τ * ρ.length) (by omega) (by omega) hend3
      rwa [o3.win] at hsub
    have hfs := CanAlt.frac_in_side hC B2.sD hρ (S71.fracPower_infix hfρ hMw) hMD
    rw [win_length (by omega), hSτ] at hfs
    omega
  obtain ⟨A', hA'⟩ : ∃ v, v = max A₁ N₃ := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ v, v = min Q₂ (N₃ + u.length) := ⟨_, rfl⟩
  have hB'lo : N₃ + u.length < B' + (τ + 1) * ρ.length := by
    rw [hB']
    rcases le_total Q₂ (N₃ + u.length) with h2 | h2
    · rw [min_eq_left h2]; exact hQN
    · rw [min_eq_right h2]; omega
  have hA'1 : A₁ ≤ A' := by rw [hA']; exact le_max_left _ _
  have hA'N : N₃ ≤ A' := by rw [hA']; exact le_max_right _ _
  have hA'u : A' < N₃ + (τ + 1) * ρ.length := by rw [hA']; exact max_lt hA1N (by omega)
  have hB'Q : B' ≤ Q₂ := by rw [hB']; exact min_le_left _ _
  have hB'u : B' ≤ N₃ + u.length := by rw [hB']; exact min_le_right _ _
  clear hA' hB'
  have hY3 : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X) A' (B' - A')) := by
    apply S71.fracPower_infix hfρ
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₃) (l := u.length)
      (j := A') (m := B' - A') hA'N (by omega) hend3
    rwa [o3.win] at hsub
  have e2' : (2 * τ + 2) * ρ.length = 2 * (τ * ρ.length) + 2 * ρ.length := by ring
  obtain ⟨P₃, xz₃, kz₃, yz₃, S₃, bz₃, hoc₃, hlab₃, hbr₃, hbl₃, hfb₃, hz3a, hz3b, hz3s, hz3e⟩ :=
    New6.stretch_lab T hτ hn hX hA hS HT hg1 hρ hfρ hoR (A' := A') (B' := B')
      (by omega) (by omega) (by omega) (by omega) hY3
  rw [← hA₁] at hz3s hz3e
  have hlt₃ : ∀ c ∈ (turnedX T X).take (g + 1), c < P₃.length := fun c hc =>
    lt_of_le_of_lt (CorrT.mem_take_le hσs hgl hc) hz3a
  have hgt₃ : ∀ c ∈ (turnedX T X).drop (g + 1), P₃.length < c := fun c hc =>
    lt_of_lt_of_le hz3b (CorrT.mem_drop_ge hσs hg1 hc)
  have hzσ : P₃.length ∉ turnedX T X := by
    intro hm
    obtain ⟨i', hi', e⟩ := CertP.mem_getD hm
    rcases Nat.lt_or_ge g i' with h | h
    · rcases Nat.eq_or_lt_of_le (show g + 1 ≤ i' by omega) with h' | h'
      · subst h'; omega
      · have := CertP.getD_lt_getD hσs h' hi'; omega
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'; omega
      · have := CertP.getD_lt_getD hσs h' hgl; omega
  obtain ⟨hside, P'', x'', y'', S'', b'', hof, hP''⟩ := New6.final_pos T (by omega) (by omega) hX hA
    hS hgl huncut hoc₃ hlt₃ hgt₃ (A' := A') (B' := B') (by omega) (by omega)
    (by rw [hbl₃]; omega) (by omega) (by omega) o3 hA'N hB'u
  have hliv : CertM.LiveT T X P₃.length :=
    liveT_of_final_long T (by omega) (by omega) hX hlab₃ hzσ hside (by
      rw [hbl₃]
      have e : (7 * τ + 4) * ρ.length = 7 * (τ * ρ.length) + 4 * ρ.length := by ring
      omega)
  have HC := HT.1
  rw [List.take_length] at HC
  exact hnew3 ⟨P₃.length, hliv, by rw [HC.pos _ hliv hzσ _ _ _ _ _ _ hof, hP'']⟩

end Tower

end BurnsideOdd.Cnt15
