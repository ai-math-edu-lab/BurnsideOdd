import BurnsideOdd.Tau11.LossStage
import BurnsideOdd.Sp12EF

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLB3

open S47 S47h P719a AnchS Sp12E

section Gen

variable {α : Type*} {C : RankCtx α}

def RTC (C : RankCtx α) (a u R Rt : List α) : Prop :=
  ∃ D₁ D₂ D₃ E₁ E₂ E₃ K s : List α, C.Tri D₁ D₂ D₃ ∧ C.Tri E₁ E₂ E₃ ∧ K <:+ D₃ ∧
    s ++ R = winv C.inv K ++ E₂ ++ Rt ∧
    s.take (s.length - (u.length - C.n * a.length)) <+: winv C.inv D₂

def ClassifET (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → C.IsCompl a u v →
    C.τ * a.length ≤ u.length →
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' Q₁ Q₂ s R', C.can (L ++ v ++ R) = L' ++ (Q₁ ++ Q₂ ++ s) ++ R' ∧
      (∃ p, L = L' ++ p ∧ FinWide.PieceZ C a (s ≠ []) p ∧ PieceT C a u R L' Q₁ Q₂ (s ++ R') p) ∧
      R' <:+ R ∧ (∃ D, C.Side D ∧ Q₁ <:+: D) ∧
      C.Side Q₂ ∧ s <:+ u ∧ s.length < C.τ * a.length ∧ (s = [] ∨ R' = R) ∧
      (s = [] → Q₁ ≠ [] → RTC C a u R R'))

def ClassifHighET (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → ComplHigh C a u v →
    ((C.n + C.τ) * a.length ≤ u.length → C.can (L ++ v ++ R) = L ++ v ++ R) ∧
    (u.length < (C.n + C.τ) * a.length →
      (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
      (∃ L' Q₁ Q₂ Rt, C.can (L ++ v ++ R) = L' ++ Q₁ ++ Q₂ ++ Rt ∧
        (∃ p, L = L' ++ p ∧ FinWide.PieceZ C a (∃ ρ, Rt = ρ ++ R ∧ ρ ≠ []) p ∧
          PieceT C a u R L' Q₁ Q₂ Rt p) ∧
        (∃ D, C.Side D ∧ Q₁ <:+: D) ∧ C.Side Q₂ ∧ TailC C a u R Rt ∧
        (Q₁ ≠ [] → RTC C a u R Rt)))

def TurnTypeET (C : RankCtx α) (P L₀ M R₀ w S a v : List α) : Prop :=
  (L₀ = P ∧ M = v ∧ R₀ = S ∧ (C.n + C.τ) * a.length ≤ w.length ∧ ComplHigh C a w v) ∨
  (∃ D₁ D₂ D₃ v' E₁ E₂ E₃, C.Type2 P S v L₀ D₁ D₂ D₃ v' E₁ E₂ E₃ R₀ ∧ M = D₃ ++ v' ++ E₃) ∨
  (∃ p Q₁ Q₂ ρ, P = L₀ ++ p ∧ M = Q₁ ++ Q₂ ++ ρ ∧ R₀ <:+ S ∧ (ρ = [] ∨ R₀ = S) ∧ ρ <:+ w ∧
    FracPower a ρ ∧ w.length < (C.n + C.τ) * a.length ∧ PieceT C a w S L₀ Q₁ Q₂ (ρ ++ R₀) p ∧
    (ρ = [] → Q₁ ≠ [] → RTC C a w S R₀) ∧ C.n * a.length < w.length + 2 * C.τ * a.length)

theorem typeE_of_T {P L₀ M R₀ w S a v : List α} (h : TurnTypeET C P L₀ M R₀ w S a v) :
    TurnTypeE C P L₀ M R₀ w S a v := by
  rcases h with h | h | ⟨p, Q₁, Q₂, ρ, e1, e2, e3, e4, e5, e6, e7, e8, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨p, Q₁, Q₂, ρ, e1, e2, e3, e4, e5, e6, e7, e8⟩)

theorem turn_formET (hC : C.Axioms) (hcl : ClassifET C) (hch : ClassifHighET C) (hτ1 : 1 ≤ C.τ)
    (hS : C.S ≤ C.τ)
    {Y X P w S a v : List α} (t : TurnG C Y X P w S a v) {q h : ℕ}
    (hq1 : C.τ + 1 ≤ q) (hq2 : 2 * C.τ ≤ q) (hhq : h ≤ 2 * C.S + q) (hh1 : C.τ + 1 ≤ h)
    (hlo : C.n * a.length < w.length + q * a.length) (hhi : w.length < (C.n + h) * a.length)
    (hτw : C.τ * a.length ≤ w.length) :
    ∃ L₀ M R₀, X = L₀ ++ M ++ R₀ ∧ L₀ <+: P ∧ R₀ <:+ S ∧ Short C (2 * C.S + q) M ∧
      MidForm C M ∧ FinWide.TurnShapeZ C P L₀ M w a ∧ TurnTypeET C P L₀ M R₀ w S a v := by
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
        ⟨L', Q₁, Q₂, s, R', hres, ⟨p, hpL, hpc, hpt⟩, hR', ⟨D, hD, hQ₁⟩, hQ₂, hs, hsl, hsR, htr⟩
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
            by have := Nat.add_mul C.n C.τ a.length; omega, hpt, htr, big⟩)⟩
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
        ⟨L', Q₁, Q₂, Rt, hres, ⟨p, hpL, hpc, hpt⟩, ⟨D, hD, hQ₁⟩, hQ₂, hTail, htrH⟩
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
              ⟨0, List.nil_infix⟩, Nat.lt_of_not_le hge, by simpa using hpt, fun _ hq => htrH hq, big⟩)⟩
          exact ⟨Q₁, Q₂, [], [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
            Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha, ⟨0, List.nil_infix⟩⟩
        · refine ⟨L', Q₁ ++ Q₂ ++ s₀, S, by rw [t.hB, hres, hRt']; simp [List.append_assoc],
            hLP, List.suffix_refl _, ?_, ?_,
            FinWide.shapeZ_of_piece hC hτ1 hS hpL hpc rfl (Or.inr ⟨D, hD, hQ₁⟩)
              (Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩) (frac_sub hfw (hs₀.trans hs).isInfix)
              (fun h => ⟨s₀, hRt', h⟩) big,
            Or.inr (Or.inr ⟨p, Q₁, Q₂, s₀, hpL, rfl, List.suffix_refl _, Or.inr rfl, hs₀.trans hs,
              frac_sub hfw (hs₀.trans hs).isInfix, Nat.lt_of_not_le hge, by rw [← hRt']; exact hpt,
              fun h0 hq => by have := htrH hq; rw [hRt', h0, List.nil_append] at this; exact this, big⟩)⟩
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

end Gen

section Tower

variable {m n τ : ℕ} {R : ℕ∞}

open TowerFull

theorem rtc_of (T : TowerFull m n τ 0 R) {i S : ℕ} {a u Rr Rt : Wd m}
    (h : LossStageNs.RightTrace T i a u Rr Rt) : RTC (T.toTower.ctxS (i + 1) S) a u Rr Rt := by
  obtain ⟨D₁, D₂, D₃, E₁, E₂, E₃, K, s, t1, t2, hK, hs, hp⟩ := h
  refine ⟨D₁, D₂, D₃, E₁, E₂, E₃, K, s, t1, t2, hK, ?_, ?_⟩
  · show s ++ Rr = winv TowerGlue.linv K ++ E₂ ++ Rt
    rw [TowerGlue.winv_linv]; exact hs
  · show s.take (s.length - (u.length - n * a.length)) <+: winv TowerGlue.linv D₂
    rw [TowerGlue.winv_linv]; exact hp

theorem classif_zeroET (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) (hτ : 1 ≤ τ) :
    ClassifET (T.toTower.ctxS r S) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  intro a ha L u R v hA hmax hv hτu
  have ha' : (List.replicate n a).flatten ∈ T.Rel (i + 1) := ha
  obtain ⟨hal, -⟩ := T.toTower.root_facts h3 ha'
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  obtain ⟨w, hw, hvw⟩ := hv
  have hu : u <+: (List.replicate n a).flatten := ⟨w, hw⟩
  have hun : u.length ≤ n * a.length := by
    have := hu.length_le
    rwa [length_flatten_replicate] at this
  have hvw' : v = FreeGroup.invRev w := hvw.trans (TowerGlue.winv_linv w)
  have hcompl : TurnCompl n a u v := by
    left
    rw [hvw', FreeGroup.invRev_invRev]
    exact hw
  have hA' : L ++ u ++ R ∈ T.Can i := hA
  have hτpos : 0 < τ * a.length := Nat.mul_pos (by omega) hal
  rcases LossStageNs.classify_with_right_trace T hi h3 hS hτn (N := n) ha' hA' hmL hmR hu hτu hcompl with
    ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h⟩ | ⟨L', D₁, D₃', E₃, Rt, h, htr⟩ | ⟨L', E₃, Rt, h, h4⟩
  · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨h.hL, h.hR, h.hv, h.hres, h.hne, h.triD,
      h.triE⟩⟩
  · right
    obtain ⟨D₂, D₃, t, triD, hD₃⟩ := h.triD
    obtain ⟨E₁, E₂, triE⟩ := h.triE
    have sD : (T.toTower.ctxS (i + 1) S).Side D₃ := ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩
    have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
    have iD : D₃' <:+: D₃ := ⟨[], t, by rw [hD₃, List.nil_append]⟩
    have sD1 : P719a.SideBitC (T.toTower.ctxS (i + 1) S) D₁ :=
      Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩
    have pt : ∀ Rt', PieceT (T.toTower.ctxS (i + 1) S) a u R L' D₃' E₃ Rt' D₁ :=
      fun Rt' => Or.inl ⟨D₂, D₃, t, E₁, E₂, triD, hD₃, h.hne, triE⟩
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · exact ⟨L', D₃', E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc],
        ⟨D₁, h.hL, Or.inl sD1, pt _⟩, hs, ⟨D₃, sD, iD⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos, Or.inl rfl,
          fun _ _ => rtc_of T htr⟩
    · exact ⟨L', D₃', E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        ⟨D₁, h.hL, Or.inl sD1, pt _⟩, List.suffix_refl _, ⟨D₃, sD, iD⟩, sE, hs'u, hs'l,
        Or.inr rfl, fun h0 _ => by
          have := rtc_of (S := S) T htr; rw [hRt, h0, List.nil_append] at this; exact this⟩
  · right
    obtain ⟨E₁, E₂, triE⟩ := h.triE
    have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · obtain ⟨p', hp', hpz⟩ := FinWide.pieceZ_of T (S := S) (c := ([] : Wd m) ≠ [])
        (piece4_of_E h4) (fun hne => absurd rfl hne)
      refine ⟨L', [], E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc],
        ⟨p', hp', hpz, Or.inr ⟨rfl, by simpa using piece4C_of T (S := S) h4 hp'⟩⟩, hs,
        ⟨E₃, sE, List.nil_infix⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos, Or.inl rfl,
          fun _ h => absurd rfl h⟩
    · obtain ⟨p', hp', hpz⟩ := FinWide.pieceZ_of T (S := S) (c := s' ≠ []) (piece4_of_E h4) (by
        intro _ x s E₂' hsu hsR x₁ hx₁
        rw [hRt] at hsR
        exact FinWide.inv_frac hu hsu hsR hx₁)
      refine ⟨L', [], E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        ⟨p', hp', hpz, Or.inr ⟨rfl, ?_⟩⟩, List.suffix_refl _, ⟨E₃, sE, List.nil_infix⟩, sE, hs'u,
        hs'l, Or.inr rfl, fun _ h => absurd rfl h⟩
      rw [← hRt]; exact piece4C_of T (S := S) h4 hp'

theorem classifHigh_zeroET (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) :
    ClassifHighET (T.toTower.ctxS r S) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  intro a ha L u R v hA hmax hv
  have ha' : (List.replicate n a).flatten ∈ T.Rel (i + 1) := ha
  obtain ⟨hal, -⟩ := T.toTower.root_facts h3 ha'
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  obtain ⟨N, hpre⟩ := hv.prefix
  have hul : u.length = n * a.length + v.length := hv.length
  obtain ⟨hu, N', hvN⟩ := hv
  have hA' : L ++ u ++ R ∈ T.Can i := hA
  constructor
  · intro hbig
    have hbig' : (n + τ) * a.length ≤ u.length := hbig
    have e1 : (n + τ) * a.length = n * a.length + τ * a.length := by ring
    have hvl2 : v.length ≤ N' * a.length := by
      have h := hvN.length_le
      rw [length_flatten_replicate] at h
      exact h
    have hτN : τ ≤ N' := Nat.le_of_mul_le_mul_right (by omega) hal
    have hτv : (List.replicate τ a).flatten <+: v :=
      List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hvN
        (by rw [length_flatten_replicate]; omega)
    have hu' : u = (List.replicate n a).flatten ++ v := hu
    have hA'' : L ++ ((List.replicate n a).flatten ++ v) ++ R ∈ T.Can i := by
      rw [← hu']; exact hA'
    exact (T.lemma_4_25_type1 hi h3 ha' hA'' hτv).2
  · intro _
    have hτu : τ * a.length ≤ u.length := by
      have : τ * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hτn
      omega
    have hcompl : TurnCompl n a u v := Or.inr hu
    rcases LossStageNs.classify_with_right_trace T hi h3 hS hτn (N := N) ha' hA' hmL hmR hpre hτu hcompl with
      ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h⟩ | ⟨L', D₁, D₃', E₃, Rt, h, htr⟩ | ⟨L', E₃, Rt, h, h4⟩
    · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨h.hL, h.hR, h.hv, h.hres, h.hne, h.triD,
        h.triE⟩⟩
    · right
      obtain ⟨D₂, D₃, t, triD, hD₃⟩ := h.triD
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sD : (T.toTower.ctxS (i + 1) S).Side D₃ := ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      have iD : D₃' <:+: D₃ := ⟨[], t, by rw [hD₃, List.nil_append]⟩
      exact ⟨L', D₃', E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres],
        ⟨D₁, h.hL, Or.inl (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩),
          Or.inl ⟨D₂, D₃, t, E₁, E₂, triD, hD₃, h.hne, triE⟩⟩,
        ⟨D₃, sD, iD⟩, sE, h.tail, fun _ => rtc_of T htr⟩
    · right
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      obtain ⟨p, hp, hpz⟩ := FinWide.pieceZ_of T (S := S) (piece4_of_E h4)
        (c := ∃ ρ, Rt = ρ ++ R ∧ ρ ≠ []) (by
          rintro ⟨ρ, hρ, -⟩ x s E₂' hsu hsR x₁ hx₁
          rw [hρ] at hsR
          exact FinWide.inv_frac hpre hsu hsR hx₁)
      refine ⟨L', [], E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp,
        ⟨p, hp, hpz, Or.inr ⟨rfl, piece4C_of T (S := S) h4 hp⟩⟩, ⟨E₃, sE, List.nil_infix⟩, sE, h.tail,
        fun h => absurd rfl h⟩

end Tower

end BurnsideOdd.CLB3
