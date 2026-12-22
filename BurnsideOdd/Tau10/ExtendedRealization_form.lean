import BurnsideOdd.Tau10.RowConstruction_form
import BurnsideOdd.Tau10.RowAssembly_rowX

namespace BurnsideOdd.TenRows.ExtendedRealization

open RowConstruction

open S47 S47h P719a AnchS Sp12E CLB3

abbrev Loss (α : Type*) := List α → List α → List α → List α → List α → List α → List α → Prop

variable {α : Type*} {C : RankCtx α}

def LowClassX (ord : Ordinary α) (fwd : Forward α) (loss : Loss α) (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → C.IsCompl a u v →
    C.τ * a.length ≤ u.length →
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      ord a L L' D₁ D₂ D₃ ∧ u.length < C.n*a.length) ∨
    (∃ L' Q₁ Q₂ s R', C.can (L ++ v ++ R) = L' ++ (Q₁ ++ Q₂ ++ s) ++ R' ∧
      (∃ p, L = L' ++ p ∧ FinWide.PieceZ C a (s ≠ []) p ∧ PieceT C a u R L' Q₁ Q₂ (s ++ R') p ∧ fwd a u L R L' p Q₁ Q₂ s) ∧
      R' <:+ R ∧ (∃ D, C.Side D ∧ Q₁ <:+: D) ∧
      C.Side Q₂ ∧ s <:+ u ∧ s.length < C.τ * a.length ∧ (s = [] ∨ R' = R) ∧
      (s = [] → Q₁ ≠ [] → RTC C a u R R') ∧
      (s = [] → Q₁ = [] → loss a u L R L' Q₂ R'))

def HighClassX (ord : Ordinary α) (fwd : Forward α) (loss : Loss α) (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → ComplHigh C a u v →
    ((C.n + C.τ) * a.length ≤ u.length → C.can (L ++ v ++ R) = L ++ v ++ R) ∧
    (u.length < (C.n + C.τ) * a.length →
      (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      ord a L L' D₁ D₂ D₃ ∧ u.length < C.n*a.length) ∨
      (∃ L' Q₁ Q₂ Rt, C.can (L ++ v ++ R) = L' ++ Q₁ ++ Q₂ ++ Rt ∧
        (∃ p, L = L' ++ p ∧ FinWide.PieceZ C a (∃ ρ, Rt = ρ ++ R ∧ ρ ≠ []) p ∧
          PieceT C a u R L' Q₁ Q₂ Rt p ∧
          ∀ ρ, Rt=ρ++R → fwd a u L R L' p Q₁ Q₂ ρ) ∧
        (∃ D, C.Side D ∧ Q₁ <:+: D) ∧ C.Side Q₂ ∧ TailC C a u R Rt ∧
        (Q₁ ≠ [] → RTC C a u R Rt) ∧ (Q₁ = [] → loss a u L R L' Q₂ Rt)))

def ChosenTypeX (ord : Ordinary α) (fwd : Forward α) (loss : Loss α) (C : RankCtx α) (P L₀ M R₀ w S a v : List α) : Prop :=
  (L₀ = P ∧ M = v ∧ R₀ = S ∧ (C.n + C.τ) * a.length ≤ w.length ∧ ComplHigh C a w v) ∨
  (∃ D₁ D₂ D₃ v' E₁ E₂ E₃, C.Type2 P S v L₀ D₁ D₂ D₃ v' E₁ E₂ E₃ R₀ ∧ M = D₃ ++ v' ++ E₃ ∧ ord a P L₀ D₁ D₂ D₃ ∧ w.length < C.n*a.length) ∨
  (∃ p Q₁ Q₂ ρ, P = L₀ ++ p ∧ M = Q₁ ++ Q₂ ++ ρ ∧ R₀ <:+ S ∧ (ρ = [] ∨ R₀ = S) ∧ ρ <:+ w ∧
    FracPower a ρ ∧ w.length < (C.n + C.τ) * a.length ∧ PieceT C a w S L₀ Q₁ Q₂ (ρ ++ R₀) p ∧
    (ρ = [] → Q₁ ≠ [] → RTC C a w S R₀) ∧ C.n * a.length < w.length + 2 * C.τ * a.length ∧ fwd a w P S L₀ p Q₁ Q₂ ρ ∧
    (ρ = [] → Q₁ = [] → loss a w P S L₀ Q₂ R₀))

theorem chosen_formX {ord : Ordinary α} {fwd : Forward α} {loss : Loss α}
    (nilF : ∀ a u L R l p d e, fwd a u L R l p d e [])
    (smallForm : SmallClass ord C) (hC : C.Axioms) (hcl : LowClassX ord fwd loss C) (hch : HighClassX ord fwd loss C) (hτ1 : 1 ≤ C.τ)
    (hS : C.S ≤ C.τ)
    {Y X P w S a v : List α} (t : TurnG C Y X P w S a v) {q h : ℕ}
    (hq1 : C.τ + 1 ≤ q) (hq2 : 2 * C.τ ≤ q) (hhq : h ≤ 2 * C.S + q) (hh1 : C.τ + 1 ≤ h)
    (hlo : C.n * a.length < w.length + q * a.length) (hhi : w.length < (C.n + h) * a.length)
    (hτw : C.τ * a.length ≤ w.length) :
    ∃ L₀ M R₀, X = L₀ ++ M ++ R₀ ∧ L₀ <+: P ∧ R₀ <:+ S ∧ Short C (2 * C.S + q) M ∧
      MidForm C M ∧ FinWide.TurnShapeZ C P L₀ M w a ∧ ChosenTypeX ord fwd loss C P L₀ M R₀ w S a v := by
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
    · obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2, first, below⟩ :=
        smallForm a ha P w S v hYc t.max hv hτw small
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
        Or.inr (Or.inl ⟨D₁, D₂, D₃, v', E₁, E₂, E₃, T2, rfl, first, below⟩)⟩
      · rw [t.hB, T2.hres]; simp only [List.append_assoc]
      · have s2 : Short C q v' := sv.infix ⟨D₂, E₁, T2.hv.symm⟩
        exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
      · exact ⟨D₃, [], v', E₃, winv C.inv a, by simp, Or.inl rfl,
          Or.inr ⟨D₃, sD, List.infix_refl _⟩, Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, hb,
          frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
    · have big : C.n * a.length < w.length + 2 * C.τ * a.length := by omega
      rcases hcl a ha P w S v hYc t.max hv hτw with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2, first, below⟩ |
        ⟨L', Q₁, Q₂, s, R', hres, ⟨p, hpL, hpc, hpt, forward⟩, hR', ⟨D, hD, hQ₁⟩, hQ₂, hs, hsl, hsR, htr, loss4⟩
      ·
        have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        have sD1 : C.Side D₁ := ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
        refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_,
          Or.inr (Or.inl ⟨D₁, T2.hL, ((side_short hC sD1).mono hS).mono (by omega), big⟩),
          Or.inr (Or.inl ⟨D₁, D₂, D₃, v', E₁, E₂, E₃, T2, rfl, first, below⟩)⟩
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
            by have := Nat.add_mul C.n C.τ a.length; omega, hpt, htr, big, forward, loss4⟩)⟩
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
      rcases h2 (Nat.lt_of_not_le hge) with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2, first, below⟩ |
        ⟨L', Q₁, Q₂, Rt, hres, ⟨p, hpL, hpc, hpt, forward⟩, ⟨D, hD, hQ₁⟩, hQ₂, hTail, htrH, loss4⟩
      ·
        have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        have sD1 : C.Side D₁ := ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
        refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_,
          Or.inr (Or.inl ⟨D₁, T2.hL, ((side_short hC sD1).mono hS).mono (by omega), big⟩),
          Or.inr (Or.inl ⟨D₁, D₂, D₃, v', E₁, E₂, E₃, T2, rfl, first, below⟩)⟩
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
              ⟨0, List.nil_infix⟩, Nat.lt_of_not_le hge, by simpa using hpt, fun _ hq => htrH hq, big, nilF .., fun _ => loss4⟩)⟩
          exact ⟨Q₁, Q₂, [], [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
            Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha, ⟨0, List.nil_infix⟩⟩
        · refine ⟨L', Q₁ ++ Q₂ ++ s₀, S, by rw [t.hB, hres, hRt']; simp [List.append_assoc],
            hLP, List.suffix_refl _, ?_, ?_,
            FinWide.shapeZ_of_piece hC hτ1 hS hpL hpc rfl (Or.inr ⟨D, hD, hQ₁⟩)
              (Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩) (frac_sub hfw (hs₀.trans hs).isInfix)
              (fun h => ⟨s₀, hRt', h⟩) big,
            Or.inr (Or.inr ⟨p, Q₁, Q₂, s₀, hpL, rfl, List.suffix_refl _, Or.inr rfl, hs₀.trans hs,
              frac_sub hfw (hs₀.trans hs).isInfix, Nat.lt_of_not_le hge, by rw [← hRt']; exact hpt,
              fun h0 hq => by have := htrH hq; rw [hRt', h0, List.nil_append] at this; exact this, big, forward s₀ hRt', fun nil hd => by
                simpa only [hRt',nil,List.nil_append] using loss4 hd⟩)⟩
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

end BurnsideOdd.TenRows.ExtendedRealization
