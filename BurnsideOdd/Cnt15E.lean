import BurnsideOdd.Cnt15D

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt15

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Gen

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem nonshift_copies (hC : C.Axioms) (hθ : C.τ + 1 ≤ θ) {A Pre V Post u w : List α}
    {N p s t c : ℕ} (hA : A = Pre ++ (List.replicate N V).flatten ++ Post)
    (hΛ : 0 < V.length) (hp : Pre.length < p + s * V.length)
    (hend : p + t * V.length + u.length < Pre.length + N * V.length) (hst : s ≤ t)
    (hocc : ∀ i, s ≤ i → i ≤ t → OccAt C θ A (p + i * V.length) u)
    (hc : OccAt C θ A c w) (hc1 : p + s * V.length ≤ c)
    (hc2 : c + w.length ≤ p + t * V.length + u.length)
    (hcm : c % V.length ≠ p % V.length) :
    ∃ r j, 0 < r ∧ r < V.length ∧ s ≤ j ∧ j < t ∧ c = p + j * V.length + r ∧
      r + w.length < V.length + u.length ∧
      ∀ i, s ≤ i → i < t → OccAt C θ A (p + i * V.length + r) w := by
  classical
  obtain ⟨Λ, hΛe⟩ : ∃ L, L = V.length := ⟨_, rfl⟩
  rw [← hΛe] at hΛ hp hend hocc hc1 hc2 hcm ⊢
  obtain ⟨j, hj⟩ : ∃ x, x = (c - p) / Λ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ x, x = (c - p) % Λ := ⟨_, rfl⟩
  have hrl : r < Λ := by rw [hr]; exact Nat.mod_lt _ hΛ
  have hdm : Λ * ((c - p) / Λ) + (c - p) % Λ = c - p := Nat.div_add_mod (c - p) Λ
  rw [← hj, ← hr] at hdm
  have hcomm : Λ * j = j * Λ := Nat.mul_comm _ _
  have hps : p ≤ p + s * Λ := Nat.le_add_right _ _
  have hcE : c = p + j * Λ + r := by omega
  have hmodr : ∀ i, (p + i * Λ + r) % Λ = (p + r) % Λ := by
    intro i
    rw [show p + i * Λ + r = (p + r) + i * Λ by ring, Nat.add_mul_mod_self_right]
  have hmodp : ∀ i, (p + i * Λ) % Λ = p % Λ := fun i => Nat.add_mul_mod_self_right _ _ _
  have hcr : (p + r) % Λ ≠ p % Λ := by
    intro h
    apply hcm
    rw [hcE, hmodr j, h]
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso; apply hcr; rw [h, Nat.add_zero]
    · exact h
  have hsj : s ≤ j := by
    by_contra h
    have := Nat.mul_le_mul_right Λ (show j + 1 ≤ s by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hjt : j + 1 ≤ t := by
    by_contra h
    have m := Nat.mul_le_mul_right Λ (show t ≤ j by omega)
    have := OccAt.lt_end hC hθ (hocc t hst le_rfl) hc (by omega)
    omega
  have hnext := OccAt.lt_end hC hθ hc (hocc (j + 1) (by omega) hjt)
    (by rw [Nat.add_mul, Nat.one_mul]; omega)
  rw [Nat.add_mul, Nat.one_mul] at hnext
  have hkey : r + w.length < Λ + u.length := by omega
  have hcΛ : c + w.length < Pre.length + N * Λ := by omega
  refine ⟨r, j, hr0, hrl, hsj, by omega, hcE, hkey, fun i hi1 hi2 => ?_⟩
  have m1 : s * Λ ≤ i * Λ := Nat.mul_le_mul_right _ hi1
  have m2 := Nat.mul_le_mul_right Λ (show i + 1 ≤ t by omega)
  rw [Nat.add_mul, Nat.one_mul] at m2
  have hA' : A = Pre ++ (List.replicate N V).flatten ++ Post := hA
  exact OccAt.shift (c' := p + i * Λ + r) hA' hc (by omega) (by rw [← hΛe]; omega)
    (by omega) (by rw [← hΛe]; omega) (by rw [← hΛe, hmodr i, hcE, hmodr j])

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 8000000 in
theorem mixedPair_false (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {g : ℕ} (hg1 : g + 1 < (turnedX T X).length) {wD u₁ u₂ : Wd m}
    (hoD : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD g 0)) wD)
    {N₃ N₄ : ℕ} (o3 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N₃ u₁)
    (hnew3 : ¬ ∃ y, CertM.LiveT T X y ∧ E y = N₃)
    {ρ : Wd m} (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ u₁)
    (hρL : (7 * τ + 5) * ρ.length < u₁.length)
    (o4 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N₄ u₂)
    (hDN3 : E ((turnedX T X).getD g 0) < N₃) (h34 : N₃ < N₄)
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
  have huncut : (Bk g).ℓ = ((Bk g).D ++ (Bk g).v ++ (Bk g).E).length := by
    rcases FloorWide.W.N37.W.GapMid.blk_cut_or_uncut T hτ hn hX hA hgl with hcut | hunc
    · exfalso
      exact FloorWide.W.N37.W.GapMid.cut_gap_empty T hτ hn hX hA hS HT hgl hcut o3 hDN3
        (fun _ => by omega)
    · exact hunc
  obtain ⟨ρD, hρD, hfρD, -, hρLD, hcovD⟩ := New6.img_uncut_long T hτ hn hX hA hS HT hgl huncut hoD
  obtain ⟨ρ₂, hρ₂, hfρ₂, hθ₂⟩ := o4.root
  have hρp := (hC.root_primitive ρ hρ).length_pos
  have hρp₂ := (hC.root_primitive ρ₂ hρ₂).length_pos
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hg1
  obtain ⟨w2, c2, ho2, hle2, hcov2, hc2, hfc2, hcl2⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hg1 h0'
  have ovD3 := OccAt.overlap hC hoD o3 hDN3 hρD hfρD hρ hfρ
  have ov34 := OccAt.overlap hC o3 o4 h34 hρ hfρ hρ₂ hfρ₂
  have ov4R := OccAt.overlap hC o4 ho2 h4R hρ₂ hfρ₂ hc2 hfc2
  rw [hττ] at ovD3 ov34 ov4R
  have hmD : (τ + 1) * min ρD.length ρ.length ≤ (τ + 1) * ρ.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have hm34 : (τ + 1) * min ρ.length ρ₂.length ≤ (τ + 1) * ρ₂.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have hmR : (τ + 1) * min ρ₂.length c2.length ≤ (τ + 1) * ρ₂.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have e7 : (7 * τ + 5) * ρ.length = 7 * (τ * ρ.length) + 5 * ρ.length := by ring
  have e6 : (τ + 1) * ρ.length = τ * ρ.length + ρ.length := by ring
  have e2' : (2 * τ + 1) * ρ.length = 2 * (τ * ρ.length) + ρ.length := by ring
  have e5 : (5 * τ + 3) * ρ.length = 5 * (τ * ρ.length) + 3 * ρ.length := by ring
  have f6 : (τ + 1) * ρ₂.length = τ * ρ₂.length + ρ₂.length := by ring
  have f2' : (2 * τ + 1) * ρ₂.length = 2 * (τ * ρ₂.length) + ρ₂.length := by ring
  have f5 : (5 * τ + 3) * ρ₂.length = 5 * (τ * ρ₂.length) + 3 * ρ₂.length := by ring
  have hend3 := o3.end_le
  have hend4 := o4.end_le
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
        (N₃ + u₁.length) := ⟨_, rfl⟩
    have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: (Bk g).E := by
      rw [blk_win B.word B.hℓ (by omega)]
      exact win_in (show CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v ++ (Bk g).E =
          (CanAlt.altWord X q₀ Bk g ++ (Bk g).D ++ (Bk g).v) ++ (Bk g).E ++ [] by
            simp only [List.append_assoc, List.append_nil])
        (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)
    have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (M₁ - M₀) <:+: u₁ := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₃) (l := u₁.length)
        (j := M₀) (m := M₁ - M₀) (by omega) (by omega) hend3
      rwa [o3.win] at hsub
    have hfs := CanAlt.frac_in_side hC B.sE hρ (S71.fracPower_infix hfρ hMw) hMD
    rw [win_length (by omega), hSτ] at hfs
    omega
  obtain ⟨a2, B2, -, -, -, -, -⟩ := CorrT.blk_data T hC HX hX hA hg1
  have hDl2 := B2.Dl
  have hBl2 := B2.len
  rw [hττ] at hDl2
  have hQ4 : N₄ + u₂.length < Q₂ + (2 * τ + 1) * ρ₂.length := by
    by_contra! hbig
    obtain ⟨M₀, hM₀⟩ : ∃ v, v = N₄ + u₂.length - (2 * τ + 1) * ρ₂.length := ⟨_, rfl⟩
    have hMD : win (RankR.canRw T (RankR.tieCR T) X) M₀ (τ * ρ₂.length) <:+: (Bk (g + 1)).D := by
      rw [blk_win B2.word B2.hℓ (by omega)]
      exact win_in (show CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++ (Bk (g + 1)).v ++
          (Bk (g + 1)).E = CanAlt.altWord X q₀ Bk (g + 1) ++ (Bk (g + 1)).D ++
            ((Bk (g + 1)).v ++ (Bk (g + 1)).E) by simp only [List.append_assoc])
        (by omega) (by omega)
    have hMw : win (RankR.canRw T (RankR.tieCR T) X) M₀ (τ * ρ₂.length) <:+: u₂ := by
      have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₄) (l := u₂.length)
        (j := M₀) (m := τ * ρ₂.length) (by omega) (by omega) hend4
      rwa [o4.win] at hsub
    have hfs := CanAlt.frac_in_side hC B2.sD hρ₂ (S71.fracPower_infix hfρ₂ hMw) hMD
    rw [win_length (by omega), hSτ] at hfs
    omega
  have hY3 : FracPower ρ (win (RankR.canRw T (RankR.tieCR T) X) (max A₁ N₃)
      (N₃ + u₁.length - max A₁ N₃)) := by
    apply S71.fracPower_infix hfρ
    have hsub := win_sub (RankR.canRw T (RankR.tieCR T) X) (i := N₃) (l := u₁.length)
      (j := max A₁ N₃) (m := N₃ + u₁.length - max A₁ N₃) (le_max_right _ _) (by omega) hend3
    rwa [o3.win] at hsub
  obtain ⟨P₃, xz₃, kz₃, yz₃, S₃, bz₃, hoc₃, hlab₃, hbr₃, hbl₃, hfb₃, hz3a, hz3b, hz3s, hz3e⟩ :=
    CntLarge.copy_lab T hτ hn hX hA hg1 hρ hfρ (A' := max A₁ N₃) (B' := N₃ + u₁.length) (c := N₃)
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
    hS hgl huncut hoc₃ hlt₃ hgt₃ (A' := max A₁ N₃) (B' := N₃ + u₁.length) (by omega) (by omega)
    (by rw [hbl₃]; omega) (by omega) (by omega) o3 (le_max_right _ _) le_rfl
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
