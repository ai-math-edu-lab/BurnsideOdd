import BurnsideOdd.Sp12EB

namespace BurnsideOdd.Sp12AZ

open Sp12E

open S47 S47h P719a AnchS

section Gen2

variable {α : Type*} {C : RankCtx α}

def TurnTypeR (C : RankCtx α) (P L₀ M R₀ w S a v : List α) : Prop :=
  (L₀ = P ∧ M = v ∧ R₀ = S ∧ (C.n + C.τ) * a.length ≤ w.length ∧ ComplHigh C a w v) ∨
  (∃ D₁ D₂ D₃ v' E₁ E₂ E₃, C.Type2 P S v L₀ D₁ D₂ D₃ v' E₁ E₂ E₃ R₀ ∧ M = D₃ ++ v' ++ E₃) ∨
  (∃ p Q₁ Q₂ ρ, P = L₀ ++ p ∧ M = Q₁ ++ Q₂ ++ ρ ∧ R₀ <:+ S ∧ (ρ = [] ∨ R₀ = S) ∧ ρ <:+ w ∧
    FracPower a ρ ∧ w.length < (C.n + C.τ) * a.length ∧ PieceT C a w S L₀ Q₁ Q₂ (ρ ++ R₀) p ∧
    C.n * a.length < w.length + 2 * C.τ * a.length)

theorem turn_formR (hC : C.Axioms) (hcl : ClassifE C) (hch : ClassifHighE C) (hτ1 : 1 ≤ C.τ)
    (hS : C.S ≤ C.τ)
    {Y X P w S a v : List α} (t : TurnG C Y X P w S a v) {q h : ℕ}
    (hq1 : C.τ + 1 ≤ q) (hq2 : 2 * C.τ ≤ q) (hhq : h ≤ 2 * C.S + q) (hh1 : C.τ + 1 ≤ h)
    (hlo : C.n * a.length < w.length + q * a.length) (hhi : w.length < (C.n + h) * a.length)
    (hτw : C.τ * a.length ≤ w.length) :
    ∃ L₀ M R₀, X = L₀ ++ M ++ R₀ ∧ L₀ <+: P ∧ R₀ <:+ S ∧ Short C (2 * C.S + q) M ∧
      MidForm C M ∧ FinWide.TurnShapeZ C P L₀ M w a ∧ TurnTypeR C P L₀ M R₀ w S a v := by
  have hYc : P ++ w ++ S ∈ C.Can := by rw [← t.hA]; exact t.can
  have ha := t.root
  have hap := root_pos hC ha
  have sideS : ∀ D, C.Side D → Short C C.S D := fun D hD => side_short hC hD
  have hfw : FracPower a w := compl_fracPower t.compl
  have hτq : C.τ * a.length ≤ q * a.length := Nat.mul_le_mul_right _ (by omega)
  have hSa : C.S * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hS
  have tpos : 0 < C.τ * a.length := Nat.mul_pos (by omega) hap
  have e2 : 2 * C.τ * a.length = C.τ * a.length + C.τ * a.length := by ring
  rcases t.compl with hv | hv
  · have hvl := hv.length
    have hb := hC.root_inv a ha
    have hbl : (winv C.inv a).length = a.length := winv_length _ _
    have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
    have hvf : FracPower (winv C.inv a) v := ⟨C.n, hvb.isInfix⟩
    have sv : Short C q v := short_of_frac hC hq1 hb hvf (by rw [hbl]; omega)
    by_cases small : w.length + 2 * (C.τ * a.length) ≤ C.n * a.length
    · obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ :=
        hC.lemma_4_25 a ha P w S v hYc t.max hv hτw small
      have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
      have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
      have sD1 : C.Side D₁ := ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
      have sD2 : C.Side D₂ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inl rfl)⟩
      have sE1 : C.Side E₁ := ⟨E₁, E₂, E₃, T2.triE, Or.inl rfl⟩
      have lD2 : D₂.length < C.S * a.length := by
        have := CanAlt.frac_in_side hC sD2 hb (frac_sub hvf ⟨[], v' ++ E₁, by
          rw [T2.hv]; simp only [List.nil_append, List.append_assoc]⟩) (List.infix_refl _)
        rwa [hbl] at this
      have lE1 : E₁.length < C.S * a.length := by
        have := CanAlt.frac_in_side hC sE1 hb (frac_sub hvf ⟨D₂ ++ v', [], by
          rw [T2.hv]; simp only [List.append_nil]⟩) (List.infix_refl _)
        rwa [hbl] at this
      have lv : v.length = D₂.length + v'.length + E₁.length := by
        rw [T2.hv]; simp only [List.length_append]
      refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_,
        Or.inl ⟨D₁, D₃, v', E₃, winv C.inv a, rfl, T2.hL, sD1, sD, sE, hb,
          frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩, hbl, by omega⟩,
        Or.inr (Or.inl ⟨D₁, D₂, D₃, v', E₁, E₂, E₃, T2, rfl⟩)⟩
      · rw [t.hB, T2.hres]; simp only [List.append_assoc]
      · have s2 : Short C q v' := sv.infix ⟨D₂, E₁, T2.hv.symm⟩
        exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
      · exact ⟨D₃, [], v', E₃, winv C.inv a, by simp, Or.inl rfl,
          Or.inr ⟨D₃, sD, List.infix_refl _⟩, Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, hb,
          frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
    · have big : C.n * a.length < w.length + 2 * C.τ * a.length := by omega
      rcases hcl a ha P w S v hYc t.max hv hτw with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ |
        ⟨L', Q₁, Q₂, s, R', hres, ⟨p, hpL, hpc, hpt⟩, hR', ⟨D, hD, hQ₁⟩, hQ₂, hs, hsl, hsR⟩
      ·
        have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        have sD1 : C.Side D₁ := ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
        refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_,
          Or.inr (Or.inl ⟨D₁, T2.hL, ((side_short hC sD1).mono hS).mono (by omega), big⟩),
          Or.inr (Or.inl ⟨D₁, D₂, D₃, v', E₁, E₂, E₃, T2, rfl⟩)⟩
        · rw [t.hB, T2.hres]; simp only [List.append_assoc]
        · have s2 : Short C q v' := sv.infix ⟨D₂, E₁, T2.hv.symm⟩
          exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
        · exact ⟨D₃, [], v', E₃, winv C.inv a, by simp, Or.inl rfl,
            Or.inr ⟨D₃, sD, List.infix_refl _⟩, Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, hb,
            frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
      · have hLP : L' <+: P := ⟨p, hpL.symm⟩
        refine ⟨L', Q₁ ++ Q₂ ++ s, R', by rw [t.hB, hres], hLP, hR', ?_, ?_,
          FinWide.shapeZ_of_piece hC hτ1 hS hpL hpc rfl (Or.inr ⟨D, hD, hQ₁⟩)
            (Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩) (frac_sub hfw hs.isInfix) id big,
          Or.inr (Or.inr ⟨p, Q₁, Q₂, s, hpL, rfl, hR', hsR, hs, frac_sub hfw hs.isInfix,
            by have := Nat.add_mul C.n C.τ a.length; omega, hpt, big⟩)⟩
        · have s1 := (sideS D hD).infix hQ₁
          have s2 := sideS Q₂ hQ₂
          have s3 : Short C (C.τ + 1) s := short_of_frac hC le_rfl ha (frac_sub hfw hs.isInfix)
            (lt_of_lt_of_le hsl (Nat.mul_le_mul_right _ (Nat.le_succ _)))
          exact (short_append (short_append s1 s2) s3).mono (by omega)
        · exact ⟨Q₁, Q₂, s, [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
            Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha, frac_sub hfw hs.isInfix⟩
  · have hvh := hv
    obtain ⟨hw, N, hN⟩ := hv
    have hvf : FracPower a v := ⟨N, hN.isInfix⟩
    have hwl : w.length = C.n * a.length + v.length := by
      rw [hw, List.length_append, length_flatten_replicate]
    have big : C.n * a.length < w.length + 2 * C.τ * a.length := by omega
    obtain ⟨h1, h2⟩ := hch a ha P w S v hYc t.max hvh
    have ehh := Nat.add_mul C.n h a.length
    by_cases hge : (C.n + C.τ) * a.length ≤ w.length
    · refine ⟨P, v, S, by rw [t.hB, h1 hge], List.prefix_refl _, List.suffix_refl _, ?_, ?_,
        Or.inr (Or.inl ⟨[], by simp, ?_, big⟩), Or.inl ⟨rfl, rfl, rfl, hge, hvh⟩⟩
      · exact (short_of_frac hC hh1 ha hvf (by omega)).mono hhq
      · exact ⟨[], [], v, [], a, by simp, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, ha, hvf⟩
      · exact (FinWide.sideBit_short hC hτ1 hS (Or.inl rfl)).mono (by omega)
    · have ehτ := Nat.add_mul C.n C.τ a.length
      have hvτ : v.length < (C.τ + 1) * a.length := by
        have := Nat.add_mul C.τ 1 a.length
        omega
      rcases h2 (Nat.lt_of_not_le hge) with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ |
        ⟨L', Q₁, Q₂, Rt, hres, ⟨p, hpL, hpc, hpt⟩, ⟨D, hD, hQ₁⟩, hQ₂, hTail⟩
      ·
        have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        have sD1 : C.Side D₁ := ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
        refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_,
          Or.inr (Or.inl ⟨D₁, T2.hL, ((side_short hC sD1).mono hS).mono (by omega), big⟩),
          Or.inr (Or.inl ⟨D₁, D₂, D₃, v', E₁, E₂, E₃, T2, rfl⟩)⟩
        · rw [t.hB, T2.hres]; simp only [List.append_assoc]
        · have s2 : Short C (C.τ + 1) v' :=
            (short_of_frac hC le_rfl ha hvf hvτ).infix ⟨D₂, E₁, T2.hv.symm⟩
          exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
        · exact ⟨D₃, [], v', E₃, a, by simp, Or.inl rfl, Or.inr ⟨D₃, sD, List.infix_refl _⟩,
            Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, ha, frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
      · have hLP : L' <+: P := ⟨p, hpL.symm⟩
        obtain ⟨s, hs, hsor, hRt⟩ := hTail
        have s1 := (sideS D hD).infix hQ₁
        have s2 := sideS Q₂ hQ₂
        rcases suffix_append_cases hRt with hR | ⟨s₀, hs₀, hRt'⟩
        · refine ⟨L', Q₁ ++ Q₂, Rt, by rw [t.hB, hres]; simp only [List.append_assoc],
            hLP, hR, (short_append s1 s2).mono (by omega), ?_,
            FinWide.shapeZ_of_piece hC hτ1 hS hpL hpc (by simp) (Or.inr ⟨D, hD, hQ₁⟩)
              (Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩) ⟨0, List.nil_infix⟩ (fun h => absurd rfl h)
              big,
            Or.inr (Or.inr ⟨p, Q₁, Q₂, [], hpL, by simp, hR, Or.inl rfl, List.nil_suffix,
              ⟨0, List.nil_infix⟩, Nat.lt_of_not_le hge, by simpa using hpt, big⟩)⟩
          exact ⟨Q₁, Q₂, [], [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
            Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha, ⟨0, List.nil_infix⟩⟩
        · refine ⟨L', Q₁ ++ Q₂ ++ s₀, S, by rw [t.hB, hres, hRt']; simp [List.append_assoc],
            hLP, List.suffix_refl _, ?_, ?_,
            FinWide.shapeZ_of_piece hC hτ1 hS hpL hpc rfl (Or.inr ⟨D, hD, hQ₁⟩)
              (Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩) (frac_sub hfw (hs₀.trans hs).isInfix)
              (fun h => ⟨s₀, hRt', h⟩) big,
            Or.inr (Or.inr ⟨p, Q₁, Q₂, s₀, hpL, rfl, List.suffix_refl _, Or.inr rfl, hs₀.trans hs,
              frac_sub hfw (hs₀.trans hs).isInfix, Nat.lt_of_not_le hge, by rw [← hRt']; exact hpt, big⟩)⟩
          · have hsl : s₀.length < q * a.length := by
              have l0 := hs₀.length_le
              rcases hsor with rfl | hlt
              · rw [List.length_nil] at l0
                have : 1 * 1 ≤ q * a.length := Nat.mul_le_mul (by omega) hap
                omega
              · have h2q := Nat.mul_le_mul_right a.length hq2
                omega
            have s3 : Short C q s₀ :=
              short_of_frac hC hq1 ha (frac_sub hfw (hs₀.trans hs).isInfix) hsl
            exact (short_append (short_append s1 s2) s3).mono (by omega)
          · exact ⟨Q₁, Q₂, s₀, [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
              Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha,
              frac_sub hfw (hs₀.trans hs).isInfix⟩

end Gen2

section SeamER

variable {m n τ k : ℕ}

open Ind RankR S71d Final BurnsideOdd.TwoWide

set_option maxHeartbeats 1600000 in
theorem seam_shapeR (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (d : ℕ) (hd : 9 * τ + 5 ≤ d)
    (hn : 2 * d + 14 * τ + 2 ≤ n) (hn2 : 36 * τ + 17 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k)
    {A B : Wd m} (hA : A ∈ (DF T).Can) (hB : B ∈ (DF T).Can) (hx : Through T A B ((n : ℚ) - d)) :
    ∃ X L₀ Mf R₀ P x t w S y u a v Y Q : Wd m,
      X ∈ S47.SCan (ctxR T) ((n : ℚ) - d) ∧ X = L₀ ++ Mf ++ R₀ ∧
      S47.Short (ctxR T) (2 * τ + d) Mf ∧ MidForm (ctxR T) Mf ∧
      (DF T).can (A ++ B) = canRw T (tieCR T) X ∧
      (T.dec k A B).A' = P ++ x ++ t ∧ (T.dec k A B).B' = u ++ y ++ S ∧
      (T.dec k A B).A' <+: A ∧ (T.dec k A B).B' <:+ B ∧ L₀ <+: P ∧ R₀ <:+ S ∧
      TurnG (ctxR T) Y X P w S a v ∧ a ∈ (ctxR T).Root ∧ FracPower a w ∧ x <+: w ∧ y <:+ w ∧
      (ctxR T).MaxOcc P w S ∧
      ((n : ℚ) - d - 4 * τ) * a.length < (x.length : ℚ) + y.length ∧
      (x.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length ∧
      (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length ∧
      ((t = [] ∧ u = [] ∧ ((n : ℚ) - d - τ) * a.length < (x.length : ℚ) + y.length) ∨
        (t ≠ [] ∧ u ≠ [] ∧ ((n : ℚ) / 2 + 7 * τ + 1) * a.length < (w.length : ℚ))) ∧
      w = x ++ Q ++ y ∧ S47.Short (ctxR T) (4 * τ) Q ∧ FinWide.TurnShapeZ (ctxR T) P L₀ Mf w a ∧
      TurnTypeR (ctxR T) P L₀ Mf R₀ w S a v := by
  unfold Through at hx
  have H := N37.hyp_tieCRB T hτ (by omega) hodd hT
  have hnq : (2 * (d : ℚ) + 14 * τ + 2) ≤ n := by exact_mod_cast hn
  have hdq : (9 * (τ : ℚ) + 5) ≤ d := by exact_mod_cast hd
  have t0 : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hlam := N37.S.P719.Can_sub_lam_H T (tieCR T) (T.dec k) H
  have hA' := hlam hA
  have hB' := hlam hB
  obtain ⟨hC0, hcl0, hS0⟩ := TowerFull.s47_hyps (setData T (D0 T)) (k + 1) (by omega)
    (sub_cast k) (by omega) (by omega) (by omega) (relSpec0 T)
  have hch0 := TowerFull.classifHigh_zero (setData T (D0 T)) (k + 1) τ (by omega) (sub_cast k)
    ((setData T (D0 T)).ih3At_of_relSpec (relSpec0 T) (sub_cast k) (by omega) (by omega))
    (by omega)
  have hC : (ctxR T).Axioms := hC0
  have hcl : S47.Classif (ctxR T) := hcl0
  have hS : (ctxR T).S ≤ (ctxR T).τ := hS0
  have hch : S47h.ClassifHigh (ctxR T) := hch0
  have hclS : ClassifE (ctxR T) := classif_zeroE (setData T (D0 T)) (k + 1) τ (by omega)
    (sub_cast k) ((setData T (D0 T)).ih3At_of_relSpec (relSpec0 T) (sub_cast k) (by omega)
      (by omega)) (by omega) (by omega)
  have hchS : ClassifHighE (ctxR T) := classifHigh_zeroE (setData T (D0 T)) (k + 1) τ (by omega)
    (sub_cast k) ((setData T (D0 T)).ih3At_of_relSpec (relSpec0 T) (sub_cast k) (by omega)
      (by omega)) (by omega)
  have i2 := comp_ih2 T (T.dec k) hτ (by omega)
  have hA0 : A ∈ (setData T (D0 T)).Can k := by rw [setData_Can_of_le T _ le_rfl]; exact i2 hA
  have hB0 : B ∈ (setData T (D0 T)).Can k := by rw [setData_Can_of_le T _ le_rfl]; exact i2 hB
  have hMid := (setData T (D0 T)).ih10 k (sub_cast k) A B hA0 hB0
  rw [setData_dec_of_le T _ le_rfl] at hMid
  obtain ⟨htri, eA, eB, -, ec⟩ := hMid
  have ec' : T.can k (A ++ B) = (T.dec k A B).A' ++ (T.dec k A B).D₃ ++ (T.dec k A B).B' := by
    rw [← ec, setData_can_of_le T _ le_rfl]
  have hZ : (ctxR T).can (A ++ B) = (T.dec k A B).A' ++ (T.dec k A B).D₃ ++ (T.dec k A B).B' := by
    rw [ctxR_can, ec']
  have hA₁ : (T.dec k A B).A' <+: A :=
    ⟨(T.dec k A B).D₁ ++ (T.dec k A B).X, by rw [← List.append_assoc]; exact eA.symm⟩
  have hC₁ : (T.dec k A B).B' <:+ B :=
    ⟨FreeGroup.invRev (T.dec k A B).X ++ (T.dec k A B).D₂, eB.symm⟩
  have hD : (ctxR T).Side (T.dec k A B).D₃ := ⟨_, _, _, htri, Or.inr (Or.inr rfl)⟩
  obtain ⟨hRS, -, -⟩ := S47h.lemma_4_70 hC hS (show 1 ≤ τ by omega) hcl hch (κ := (n : ℚ) / 2 + 3 * (τ : ℚ) + 1)
    (m := 4 * τ) (by show (n : ℚ) / 2 + τ ≤ _; linarith)
    (by show _ + ((4 * τ : ℕ) : ℚ) ≤ (n : ℚ); push_cast; linarith)
    (show 3 * τ + 1 ≤ 4 * τ by omega) (show 2 * τ + 2 * τ ≤ 4 * τ by omega) hA' hB' hZ hA₁ hC₁ hD
  generalize hdec : T.dec k A B = dd at *
  set κ₀ : ℚ := (n : ℚ) - d with hκ₀
  have hZnot : dd.A' ++ ([] ++ dd.D₃) ++ dd.B' ∉ S47.SCan (ctxR T) κ₀ := by
    intro hst
    obtain ⟨c, hc', xa, xb, hxa, hxb, hf, hlt⟩ := hx
    obtain ⟨sa, hsa⟩ := hxa
    obtain ⟨tb, htb⟩ := hxb
    have hin : xa ++ dd.D₃ ++ xb <:+: dd.A' ++ ([] ++ dd.D₃) ++ dd.B' :=
      ⟨sa, tb, by rw [← hsa, ← htb]; simp⟩
    have hb := hst.2 c hc' _ hin hf
    linarith
  have hθ : ∀ b, S47h.thr (ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) (4 * τ) b ≤ κ₀ := by
    intro b
    cases b <;> simp only [S47h.thr, S47.eps, ctxR_τ, Bool.false_eq_true, ↓reduceIte] <;>
      (push_cast; linarith)
  have hθ2 : (n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + S47.eps (ctxR T) ≤ κ₀ := by
    simp only [S47.eps, ctxR_τ]; linarith
  have hκ1 : ((ctxR T).τ : ℚ) + 1 ≤ κ₀ := by rw [ctxR_τ]; linarith
  have hQ0 : S47.Short (ctxR T) (4 * τ) ([] ++ dd.D₃) := by
    rw [List.nil_append]
    exact (S47.side_short hC hD).mono (by rw [ctxR_S]; omega)
  obtain ⟨Y, X, P, w, S, a, v, x, y, Q, L, R, t, -, hw, hL, hR, hLA, hRB, hQs, hbig, hX, hchain,
    hcase⟩ := navF hC hθ hθ2 hκ1 hRS hQ0 hZnot
  have ha := t.root
  have hap : (0 : ℚ) < a.length := by exact_mod_cast S47.root_pos hC ha
  have hfw : FracPower a w := S47h.compl_fracPower t.compl
  obtain ⟨hτa, hκa⟩ := S47h.big_root hC hκ1 hbig ha hfw
  have bA := (hlam hA).2.infix hA₁.isInfix
  have bB := (hlam hB).2.infix hC₁.isInfix
  have hxL : x <:+: L := ⟨P, [], by rw [hL]; simp⟩
  have hyR : y <:+: R := ⟨[], S, by rw [hR]; simp⟩
  have hxA : x <:+: dd.A' := hxL.trans hLA.isInfix
  have hyB : y <:+: dd.B' := hyR.trans hRB.isInfix
  have fx : FracPower a x := S47.frac_sub hfw ⟨[], Q ++ y, by rw [hw]; simp [List.append_assoc]⟩
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, by rw [hw]⟩
  have fy : FracPower a y := S47.frac_sub hfw ⟨x ++ Q, [], by rw [hw]; simp⟩
  have lx := bA a ha x hxA fx
  have ly := bB a ha y hyB fy
  have lQ : (Q.length : ℚ) < 4 * τ * a.length := by
    have := hQs a ha Q (List.infix_refl _) fQ
    exact_mod_cast this
  have hwl : (w.length : ℚ) = x.length + Q.length + y.length := by
    rw [hw]; simp only [List.length_append]; push_cast; ring
  have hlo : (ctxR T).n * a.length < w.length + d * a.length := by
    have h1 : (n : ℚ) * a.length < w.length + d * a.length := by nlinarith
    rw [ctxR_n]
    exact_mod_cast h1
  have hhi : w.length < ((ctxR T).n + (10 * τ + 2)) * a.length := by
    have h1 : (w.length : ℚ) < (n + (10 * τ + 2)) * a.length := by nlinarith
    rw [ctxR_n]
    exact_mod_cast h1
  have hτw : (ctxR T).τ * a.length ≤ w.length := by
    rw [ctxR_τ] at hτa ⊢
    have := Nat.add_mul τ 1 a.length
    omega
  obtain ⟨L₀, Mf, R₀, hXe, hL₀, hR₀, hMf, hForm, hshape, htype⟩ := turn_formR hC hclS hchS
    (by rw [ctxR_τ]; omega) hS t (q := d)
    (h := 10 * τ + 2) (by rw [ctxR_τ]; omega) (by rw [ctxR_τ]; omega) (by rw [ctxR_S]; omega)
    (by rw [ctxR_τ]; omega) hlo hhi hτw
  have hMf' : S47.Short (ctxR T) (2 * τ + d) Mf := by rw [ctxR_S] at hMf; exact hMf
  have hw0 : w ≠ [] := by
    intro h0
    rw [h0, List.length_nil] at hτa
    have := S47.root_pos hC ha
    rw [ctxR_τ] at hτa
    have : 1 * 1 ≤ (τ + 1) * a.length := Nat.mul_le_mul (by omega) this
    omega
  have hZX := steps_eqv T (hchain.tail ⟨P, w, S, a, v, t, hw0⟩)
  have e0 : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk (T.can k (A ++ B)) ∈ NR T :=
    relN_le_NR T (T.toTower.can_equiv le_rfl _)
  have e2 : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk X ∈ relN (setData T (DF T)).Rel (k + 1) := by
    rw [relN_rankData T (tieCR T) (T.dec k)]
    show _ ∈ NR T
    have e1 : Sec6.Eqv (NR T) (T.can k (A ++ B)) X := by
      rw [ec', show dd.A' ++ dd.D₃ ++ dd.B' = dd.A' ++ ([] ++ dd.D₃) ++ dd.B' by simp]
      exact hZX
    have e : (FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk X =
        ((FreeGroup.mk (A ++ B))⁻¹ * FreeGroup.mk (T.can k (A ++ B))) *
          ((FreeGroup.mk (T.can k (A ++ B)))⁻¹ * FreeGroup.mk X) := by group
    rw [e]
    exact Subgroup.mul_mem _ e0 e1
  have hκle : κ₀ ≤ (n : ℚ) - (9 * (τ : ℚ) + 5) := by linarith
  have hcan : (DF T).can (A ++ B) = canRw T (tieCR T) X := by
    rw [(R557.Floor.N37.W.N37.S.Final.comp_ih8 T (T.dec k) hτ (by omega) hodd hT _ _).mp e2]
    exact R557.Floor.N37.W.N37.S.P719a.canEqAt_ext T (T.dec k) hτ (by omega) hodd hT X
      (S47.scan_mono hκle hX)
  obtain ⟨t', ht'⟩ := hLA
  obtain ⟨u', hu'⟩ := hRB
  have hAe : dd.A' = P ++ x ++ t' := by rw [← ht', hL]
  have hBe : dd.B' = u' ++ y ++ S := by rw [← hu', hR]; simp only [List.append_assoc]
  have hsum : ((n : ℚ) - d - 4 * τ) * a.length < (x.length : ℚ) + y.length := by nlinarith
  refine ⟨X, L₀, Mf, R₀, P, x, t', w, S, y, u', a, v, Y, Q, hX, hXe, hMf', hForm, hcan, hAe, hBe,
    hA₁, hC₁, hL₀, hR₀, t, ha, hfw, ⟨Q ++ y, by rw [hw]; simp only [List.append_assoc]⟩,
    ⟨x ++ Q, by rw [hw]⟩, t.max, hsum, lx, ly, ?_, hw, hQs, hshape, htype⟩
  rcases hcase with ⟨-, e1, e2, e3⟩ | ⟨hth, hl1, hl2⟩
  · left
    have ht0 : t' = [] := by
      have := congrArg List.length ht'
      rw [List.length_append, ← e1] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hu0 : u' = [] := by
      have := congrArg List.length hu'
      rw [List.length_append, ← e2] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨ht0, hu0, ?_⟩
    have hQD : S47.Short (ctxR T) τ Q := by
      rw [e3, List.nil_append]
      have := S47.side_short hC hD
      rwa [ctxR_S] at this
    have lQ' : (Q.length : ℚ) < τ * a.length := by
      have := hQD a ha Q (List.infix_refl _) fQ
      exact_mod_cast this
    nlinarith
  · right
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have := congrArg List.length ht'
      rw [List.length_append, List.length_nil] at this
      omega
    · rintro rfl
      have := congrArg List.length hu'
      rw [List.length_append, List.length_nil] at this
      omega
    · simp only [S47h.thr, Bool.false_eq_true, ↓reduceIte] at hth
      have hth' : ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1 + ((4 * τ : ℕ) : ℚ)) * a.length < w.length := hth
      push_cast at hth'
      linarith

end SeamER

section AnchorE

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

open Ind RankR S71d Final GapMid

def SeamEWR (A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q : Wd m) : Prop :=
    A₀ ∈ (DF T).Can ∧ B₀ ∈ (DF T).Can ∧ (T.dec k A₀ B₀).A' = A'' ∧ (T.dec k A₀ B₀).D₃ = E ∧
    (T.dec k A₀ B₀).B' = B'' ∧ A'' <+: A₀ ∧ B'' <:+ B₀ ∧
    Z = L ++ M ++ R ∧ TurnG (ctxR T) Y Z P w S a v ∧ A'' = P ++ x ++ t ∧ B'' = u ++ y ++ S ∧
    L <+: P ∧ R <:+ S ∧
    a ∈ (ctxR T).Root ∧ FracPower a w ∧ (ctxR T).MaxOcc P w S ∧ w = x ++ Q ++ y ∧
    S47.Short (ctxR T) (4 * τ) Q ∧
    ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ) - 4 * τ) * a.length < (x.length : ℚ) + y.length ∧
    (x.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length ∧
    (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) * a.length ∧
    ((t = [] ∧ u = [] ∧ ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ) - τ) * a.length < (x.length : ℚ) + y.length) ∨
      (t ≠ [] ∧ u ≠ [] ∧ ((n : ℚ) / 2 + 7 * τ + 1) * a.length < (w.length : ℚ))) ∧
    FinWide.TurnShapeZ (ctxR T) P L M w a ∧ TurnTypeR (ctxR T) P L M R w S a v

def SeamER (A'' E B'' Z L M R : Wd m) : Prop :=
  ∃ (A₀ B₀ P x t w S y u a v Y Q : Wd m), SeamEWR T A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q

set_option maxHeartbeats 1600000 in
theorem seamDataR_holds (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) (hodd : n % 2 = 1)
    (hT : T.toTower.RelSpecUpTo k) {A B A'' E B'' : Wd m}
    (hI : Inst T (RankR.tieCR T) dec A B A'' E B'')
    (hZ : A'' ++ E ++ B'' ∉ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ))) :
    ∃ X L₀ Mm R₀ : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ)) ∧
      cZ T (RankR.tieCR T) dec A'' E B'' = RankR.canRw T (RankR.tieCR T) X ∧
      AnchorD T (11*τ+5) A'' E B'' X L₀ Mm R₀ ∧ SeamER T A'' E B'' X L₀ Mm R₀ := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have H := N37.hyp_tieCRB T hτ (by omega) hodd hT
  obtain ⟨hH, hAct, -⟩ := hI
  obtain ⟨c, hc, xa, xb, hxa, hxb, hf, hlt, -, hlb⟩ :=
    N37.S.GapMid.seamThrough_d T (RankR.tieCR T) dec H hτ (by omega) (11*τ+5) (by omega) hH hZ
  rcases hAct with ⟨A0, B0, hA0, hB0, e1, e2, e3⟩ | ⟨rfl, -⟩
  · subst e1 e2 e3
    obtain ⟨X, L₀, Mf, R₀, P, x, t, w, S, y, u, a, v, Y, Q, hX, hXe, hMf, hForm, hcan, hAe, hBe,
      hA₁, hC₁, hL₀, hR₀, tg, ha, hfw, hxw, hyw, hmax, hsum, lx, ly, htu, hw, hQs, hshape, htype⟩ :=
      seam_shapeR T hτ (11*τ+5) (by omega) (by omega) hn hodd hT hA0 hB0
        ⟨c, hc, xa, xb, hxa, hxb, hf, hlt⟩
    subst hXe
    have i2 := Final.comp_ih2 T (T.dec k) hτ (by omega)
    obtain ⟨-, -, -, -, ec⟩ := T.ih10 k le_rfl A0 B0 (i2 hA0) (i2 hB0)
    have hcZ : cZ T (RankR.tieCR T) dec (T.dec k A0 B0).A' (T.dec k A0 B0).D₃ (T.dec k A0 B0).B' =
        RankR.canRw T (RankR.tieCR T) (L₀ ++ Mf ++ R₀) := by
      rw [← hcan]
      show (RankR.rankData T (RankR.tieCR T) dec).can _ = (Final.DF T).can _
      rw [Final.comp_can_ext T (T.dec k) (A0 ++ B0), ec]
      rfl
    have hL₀' := hL₀
    have hR₀' := hR₀
    obtain ⟨p₀, hp₀⟩ := hL₀'
    obtain ⟨s₀, hs₀⟩ := hR₀'
    have hfx : FracPower a x := S47.frac_sub hfw hxw.isInfix
    have hfy : FracPower a y := S47.frac_sub hfw hyw.isInfix
    have hAr : (T.dec k A0 B0).A' = L₀ ++ (p₀ ++ x ++ t) := by
      rw [hAe, ← hp₀]; simp only [List.append_assoc]
    have hBr : (T.dec k A0 B0).B' = (u ++ y ++ s₀) ++ R₀ := by
      rw [hBe, ← hs₀]; simp only [List.append_assoc]
    have hsum' : ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ) - 4 * τ) * a.length < (x.length : ℚ) + y.length := by
      push_cast at hsum ⊢; linarith
    have htu' : ((t = [] ∧ u = [] ∧ ((n : ℚ) - ((11*τ+5 : ℕ) : ℚ) - τ) * a.length <
        (x.length : ℚ) + y.length) ∨
        (t ≠ [] ∧ u ≠ [] ∧ ((n : ℚ) / 2 + 7 * τ + 1) * a.length < (w.length : ℚ))) := htu
    refine ⟨_, L₀, Mf, R₀, hX, hcZ, ⟨rfl, ⟨_, hAr.symm⟩, ⟨_, hBr.symm⟩,
      Or.inr ⟨hZ, p₀ ++ x ++ t, u ++ y ++ s₀, x, y, a, hAr, hBr, ⟨p₀, t, rfl⟩, ⟨u, s₀, rfl⟩, ha,
        hfx, hfy, hsum', hMf, hForm⟩⟩,
      A0, B0, P, x, t, w, S, y, u, a, v, Y, Q, hA0, hB0, rfl, rfl, rfl, hA₁, hC₁, rfl, tg, hAe,
      hBe, hL₀, hR₀, ha, hfw, hmax, hw, hQs, hsum', lx, ly, htu', hshape, htype⟩
  · exfalso
    rw [List.prefix_nil.mp hxb, List.length_nil, Nat.cast_zero] at hlb
    have c0 : (0 : ℚ) < c.length := by exact_mod_cast S47.root_pos hC hc
    have hnq : (36 * (τ : ℚ) + 17) ≤ n := by exact_mod_cast hn
    have : 0 ≤ ((n : ℚ) / 2 - ((11*τ+5 : ℕ) : ℚ) - 4 * (τ : ℚ) - 1) * c.length :=
      mul_nonneg (by push_cast; linarith) c0.le
    linarith

end AnchorE

theorem turnTypeR_E {α : Type*} {C : RankCtx α} {P L₀ M R₀ w S a v : List α}
    (h : TurnTypeR C P L₀ M R₀ w S a v) : Sp12E.TurnTypeE C P L₀ M R₀ w S a v := by
  rcases h with h | h | ⟨p, Q₁, Q₂, ρ, h1, h2, h3, h4, h5, h6, h7, h8, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨p, Q₁, Q₂, ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩)

section Conv

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem seamEW_of_R {A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q : Wd m}
    (h : SeamEWR T A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q) :
    Sp12E.SeamEW T A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hBase, hMid, h11, h12, hUpper, hTop, h15, hLarge, hWide, hWider, hBroad, hBroader,
    h21, h22, h23, h24⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hBase, hMid, h11, h12, hUpper, hTop, h15, hLarge, hWide, hWider, hBroad, hBroader,
    h21, h22, h23, turnTypeR_E h24⟩

theorem seamE_of_R {A'' E B'' Z L M R : Wd m} (h : SeamER T A'' E B'' Z L M R) :
    Sp12E.SeamE T A'' E B'' Z L M R := by
  obtain ⟨A₀, B₀, P, x, t, w, S, y, u, a, v, Y, Q, h⟩ := h
  exact ⟨A₀, B₀, P, x, t, w, S, y, u, a, v, Y, Q, seamEW_of_R T h⟩

end Conv

end BurnsideOdd.Sp12AZ
