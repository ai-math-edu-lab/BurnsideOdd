import BurnsideOdd.ZoneX

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp

section Gen

variable {α : Type*} {C : RankCtx α}

theorem cross_left (hC : C.Axioms) {θ : ℕ} {X L₀ Rest A : List α} (hX : X = L₀ ++ Rest)
    (hL : L₀ <:+: A) {κ lam : ℚ} (hA : S47.Bounded C κ A)
    (hκ : κ + ((C.τ + 1 : ℕ) : ℚ) ≤ lam)
    {c c' : ℕ} {w w' a a' : List α} (ho : OccAt C θ X c w) (ho' : OccAt C θ X c' w')
    (ha : a ∈ C.Root) (hf : FracPower a w) (ha' : a' ∈ C.Root) (hf' : FracPower a' w')
    (hbig : lam * a.length < w.length) (hcc : c < c') (hc' : c' < L₀.length) : False := by
  have hap : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
  have hend := ho.end_le
  have hXl : X.length = L₀.length + Rest.length := by rw [hX, List.length_append]
  have hX' : X = [] ++ L₀ ++ Rest := by rw [hX, List.nil_append]
  have ov := ho.overlap hC ho' hcc ha hf ha' hf'
  have hmin : (C.τ + 1) * min a.length a'.length ≤ (C.τ + 1) * a.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  by_cases hin : c + w.length ≤ L₀.length
  · have hw : w <:+: L₀ := by
      have := TurnProp.win_in hX' (i := c) (L := w.length) (by simp) (by simpa using hin)
      rwa [ho.win] at this
    have hb := hA a ha w (hw.trans hL) hf
    have : κ * a.length ≤ lam * a.length := by
      apply mul_le_mul_of_nonneg_right _ hap
      have : (0 : ℚ) ≤ ((C.τ + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
    linarith
  · push Not at hin
    have hpL : win X c (L₀.length - c) <:+: L₀ :=
      TurnProp.win_in hX' (i := c) (L := L₀.length - c) (by simp) (by simp only [List.length_nil, Nat.zero_add]; omega)
    have hpw : win X c (L₀.length - c) <:+: w := by
      have := win_sub X (i := c) (l := w.length) (j := c) (m := L₀.length - c) le_rfl
        (by omega) hend
      rwa [ho.win] at this
    have hpl : (win X c (L₀.length - c)).length = L₀.length - c := win_length (by omega)
    have hb := hA a ha _ (hpL.trans hL) (S71.fracPower_infix hf hpw)
    rw [hpl] at hb
    have h1 : w.length < (L₀.length - c) + (C.τ + 1) * a.length := by omega
    have h2 : (w.length : ℚ) < ((L₀.length - c : ℕ) : ℚ) + ((C.τ + 1 : ℕ) : ℚ) * a.length := by
      exact_mod_cast h1
    have h3 : (κ + ((C.τ + 1 : ℕ) : ℚ)) * a.length ≤ lam * a.length :=
      mul_le_mul_of_nonneg_right hκ hap
    nlinarith

theorem cross_right (hC : C.Axioms) {θ : ℕ} {X Rest R₀ B : List α} (hX : X = Rest ++ R₀)
    (hR : R₀ <:+: B) {κ lam : ℚ} (hB : S47.Bounded C κ B) (hκ0 : 0 ≤ κ)
    (hκ : κ + ((C.τ + 1 : ℕ) : ℚ) ≤ lam)
    {c c' : ℕ} {w w' a a' : List α} (ho : OccAt C θ X c w) (ho' : OccAt C θ X c' w')
    (ha : a ∈ C.Root) (hf : FracPower a w) (ha' : a' ∈ C.Root) (hf' : FracPower a' w')
    (hbig' : lam * a'.length < w'.length) (hcc : c < c') (hcr : Rest.length < c + w.length) :
    False := by
  have hap : (0 : ℚ) ≤ a'.length := Nat.cast_nonneg _
  have hend := ho'.end_le
  have hXl : X.length = Rest.length + R₀.length := by rw [hX, List.length_append]
  have hX' : X = Rest ++ R₀ ++ [] := by rw [hX, List.append_nil]
  have ov := ho.overlap hC ho' hcc ha hf ha' hf'
  have hmin : (C.τ + 1) * min a.length a'.length ≤ (C.τ + 1) * a'.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have h3 : (κ + ((C.τ + 1 : ℕ) : ℚ)) * a'.length ≤ lam * a'.length :=
    mul_le_mul_of_nonneg_right hκ hap
  have h4 : (0 : ℚ) ≤ κ * a'.length := mul_nonneg hκ0 hap
  by_cases hin : Rest.length ≤ c'
  · have hw : w' <:+: R₀ := by
      have := TurnProp.win_in hX' (i := c') (L := w'.length) hin (by omega)
      rwa [ho'.win] at this
    have hb := hB a' ha' w' (hw.trans hR) hf'
    have : ((C.τ + 1 : ℕ) : ℚ) * a'.length ≥ 0 := by positivity
    nlinarith
  · push Not at hin
    by_cases hshort : c' + w'.length ≤ Rest.length
    · have h1 : w'.length < (C.τ + 1) * a'.length := by omega
      have h2 : (w'.length : ℚ) < ((C.τ + 1 : ℕ) : ℚ) * a'.length := by exact_mod_cast h1
      nlinarith
    · push Not at hshort
      have hpR : win X Rest.length (c' + w'.length - Rest.length) <:+: R₀ :=
        TurnProp.win_in hX' (i := Rest.length) (L := c' + w'.length - Rest.length) le_rfl
          (by omega)
      have hpw : win X Rest.length (c' + w'.length - Rest.length) <:+: w' := by
        have := win_sub X (i := c') (l := w'.length) (j := Rest.length)
          (m := c' + w'.length - Rest.length) (by omega) (by omega) hend
        rwa [ho'.win] at this
      have hpl : (win X Rest.length (c' + w'.length - Rest.length)).length =
          c' + w'.length - Rest.length := win_length (by omega)
      have hb := hB a' ha' _ (hpR.trans hR) (S71.fracPower_infix hf' hpw)
      rw [hpl] at hb
      have h1 : w'.length < (c' + w'.length - Rest.length) + (C.τ + 1) * a'.length := by omega
      have h2 : (w'.length : ℚ) <
          ((c' + w'.length - Rest.length : ℕ) : ℚ) + ((C.τ + 1 : ℕ) : ℚ) * a'.length := by
        exact_mod_cast h1
      nlinarith

theorem neartop_card (hC : C.Axioms) {θ : ℕ} {X L₀ M R₀ A B : List α}
    (hX : X = L₀ ++ M ++ R₀) (hL : L₀ <:+: A) (hR : R₀ <:+: B) {κ lam : ℚ}
    (hA : S47.Bounded C κ A) (hB : S47.Bounded C κ B) (hκ0 : 0 ≤ κ)
    (hκ : κ + ((C.τ + 1 : ℕ) : ℚ) ≤ lam)
    (hM : ∀ c w a, OccAt C θ X c w → a ∈ C.Root → FracPower a w → lam * a.length < w.length →
      L₀.length ≤ c → c + w.length ≤ L₀.length + M.length → False)
    (s : Finset ℕ) (hs : ∀ c ∈ s, ∃ w a, OccAt C θ X c w ∧ a ∈ C.Root ∧ FracPower a w ∧
      lam * a.length < w.length) : s.card ≤ 2 := by
  apply card_le_two_of
  intro c₁ h₁ c₂ h₂ c₃ h₃ h12 h23
  obtain ⟨w₁, a₁, o₁, r₁, f₁, b₁⟩ := hs c₁ h₁
  obtain ⟨w₂, a₂, o₂, r₂, f₂, b₂⟩ := hs c₂ h₂
  obtain ⟨w₃, a₃, o₃, r₃, f₃, b₃⟩ := hs c₃ h₃
  by_cases hc2 : c₂ < L₀.length
  · exact cross_left hC (Rest := M ++ R₀) (by rw [hX, List.append_assoc]) hL hA hκ o₁ o₂ r₁ f₁
      r₂ f₂ b₁ h12 hc2
  · push Not at hc2
    have hcr : (L₀ ++ M).length < c₂ + w₂.length := by
      by_contra hle
      push Not at hle
      exact hM c₂ w₂ a₂ o₂ r₂ f₂ b₂ hc2 (by simpa using hle)
    exact cross_right hC hX hR hB hκ0 hκ o₂ o₃ r₂ f₂ r₃ f₃ b₃ h23 hcr

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem blk_vsmall (hC : (RankR.ctxR T).Axioms) {X : Wd m} {lbl : ℕ} {a : Wd m}
    {b : CanAlt.Blk (Fin m × Bool)} (h : CanAlt.BlkA (RankR.ctxR T) (5 * τ + 3) X lbl a b)
    {P x k y S r : Wd m}
    (h0 : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) lbl P x k y S r) :
    r.length = a.length ∧
      n * a.length < (x ++ k ++ y).length + b.v.length + (4 * τ + 1) * a.length := by
  obtain ⟨P0, x0, k0, y0, S0, b0, Pt, xt, vv, L', D₁, D₂, E₁, E₂, R', h00, -, hab, hv, -, -, Ty,
    n1, -, hD, hE, -, -, -, -, -, -, -⟩ := h
  obtain ⟨-, ex, ek, ey, -, er⟩ := TState.occ_unique hC h00 h0
  subst ex ek ey
  obtain ⟨w, hw, hvw⟩ := hv
  have l1 := congrArg List.length hw
  have l2 := congrArg List.length Ty.hv
  rw [hvw, winv_length] at l2
  rw [List.length_append, length_flatten_replicate] at l1
  simp only [List.length_append] at l1 l2 n1 ⊢
  simp only [RankR.ctxR_S, RankR.ctxR_τ] at n1 hD hE
  rw [RankR.ctxR_n] at l1
  refine ⟨by omega, ?_⟩
  have e3 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  have e4 : (4 * τ + 1) * a.length = 4 * (τ * a.length) + a.length := by ring
  omega

set_option maxHeartbeats 1000000 in
theorem bad_near_top (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {j : ℕ} (hj1 : j + 1 < (turnedX T X).length) {u : Wd m}
    (hT1 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD j 0)) u)
    (hT2 : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)
      (E ((turnedX T X).getD (j + 1) 0)) u)
    {N : ℕ} (hN : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N u)
    (hN1 : E ((turnedX T X).getD j 0) < N) (hN2 : N < E ((turnedX T X).getD (j + 1) 0))
    {ρ : Wd m} (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ u)
    (hsmall : u.length < (9 * τ + 5) * ρ.length) :
    ∃ w r : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) w ∧
      r ∈ (RankR.ctxR T).Root ∧ FracPower r w ∧
      n * r.length < w.length + (13 * τ + 6) * r.length := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  have HX := HR.self
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hj : j < (turnedX T X).length := by omega
  obtain ⟨P, x, k, y, S, b, h0⟩ := CorrT.occ_turned T hC HX hj
  obtain ⟨a, B1, -, -, hcut1, hpos1, hf1⟩ := CorrT.blk_data T hC HX hX hA hj
  obtain ⟨hba, -⟩ := hf1 P x k y S b h0
  obtain ⟨w1, c1, ho1, hle1, hcov1, hc1, hfc1, hcl1⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj h0
  have ew1 : w1 = u := OccAt.unique ho1 hT1
  rw [ew1] at hcov1 hfc1
  obtain ⟨P', x', k', y', S', b', h0'⟩ := CorrT.occ_turned T hC HX hj1
  obtain ⟨a2, B2, -, -, -, -, -⟩ := CorrT.blk_data T hC HX hX hA hj1
  obtain ⟨w2, c2, -, hle2, -, -, -, -⟩ :=
    CorrT.img_turn T (by omega) (by omega) hX hA hS HT hj1 h0'
  have hc1p := (hC.root_primitive c1 hc1).length_pos
  simp only [CertP.remPos] at hle1 hcov1 hle2
  have hcQ : N < (CanAlt.altWord X q₀ Bk (j + 1)).length := by
    by_contra hge
    exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hj1 hN (by omega) hN2
  have sp := span_parts hC (by rw [hSτ]; omega) (by rw [hSτ, hττ]; omega) B1 B2 hc1 hfc1
    (by rw [hcl1, hba]) hT1 hT2 hN hle1 (by rw [hττ, ← hba]; exact hcov1) hle2 hN1 hN2 hcQ
  rw [hSτ, hττ] at sp
  obtain ⟨sp1, sp2, sp3, sp4⟩ := sp
  have hu1 : (τ + 1) * c1.length ≤ u.length := by
    have := hcov1; rw [hcl1]; omega
  obtain ⟨a0, ha0, hfa0, hθa0⟩ := hT1.root
  have ea0 : a0.length = c1.length := hC.root_length_eq hc1 ha0 hfc1 hfa0 (by rw [hττ]; exact hu1)
  have eρ : ρ.length = c1.length := hC.root_length_eq hc1 hρ hfc1 hfρ (by rw [hττ]; exact hu1)
  rw [ea0] at hθa0
  rw [eρ] at hsmall
  have hac : a.length = c1.length := by rw [hcl1, hba]
  have hQ2 := GapMid.altLen_succ X q₀ Bk j hpos1
  obtain ⟨hℓ1, hpq1, hqX1⟩ := hpos1
  obtain ⟨L, hL⟩ : ∃ v, v = c1.length := ⟨_, rfl⟩
  obtain ⟨tL, htL⟩ : ∃ v, v = τ * L := ⟨_, rfl⟩
  rw [← hL] at hθa0 hsmall hac
  have e2 : (τ + τ + 1) * L = 2 * tL + L := by rw [htL]; ring
  have e3 : (5 * τ + 3) * L = 5 * tL + 3 * L := by rw [htL]; ring
  have e4 : (9 * τ + 5) * L = 9 * tL + 5 * L := by rw [htL]; ring
  have e5 : (4 * τ + 1) * L = 4 * tL + L := by rw [htL]; ring
  have e6 : (13 * τ + 6) * L = 13 * tL + 6 * L := by rw [htL]; ring
  rw [hac, e2] at sp3 sp4
  rw [e3] at hθa0
  rw [e4] at hsmall
  by_cases hcut : (Bk j).ℓ < ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length
  · exfalso
    have hqp := hcut1 hcut
    rw [hqp, Nat.sub_self, Nat.add_zero] at hQ2
    omega
  have hℓeq : (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length := by omega
  simp only [List.length_append] at hℓeq
  have hmin : min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length = (Bk j).v.length := by omega
  rw [hmin] at sp2
  have hvu : (Bk j).v.length ≤ u.length := by omega
  obtain ⟨a₀', hB0⟩ := hA.2.1 j hj
  obtain ⟨er, hsm⟩ := blk_vsmall T hC hB0 h0
  obtain ⟨hPl, hlj⟩ := TState.ofWord_occ hC HX h0
  have hoj : OccAt (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) (x ++ k ++ y) :=
    ⟨P, S, hlj, hPl⟩
  obtain ⟨-, hbr, hfb, -⟩ := occAux_data _ _ _ h0
  have hbL : b.length = L := by rw [hba, hac]
  rw [← er, hbL, e5] at hsm
  refine ⟨x ++ k ++ y, b, hoj, hbr, hfb, ?_⟩
  rw [hbL, e6]
  omega

end Tower

end GapMid

end BurnsideOdd
