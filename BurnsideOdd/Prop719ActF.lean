import BurnsideOdd.Prop719ActE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719a

open S47 S47h

section Form

variable {α : Type*} {C : RankCtx α}

def SideBitC (C : RankCtx α) (S : List α) : Prop := S = [] ∨ ∃ D, C.Side D ∧ S <:+: D

def MidForm (C : RankCtx α) (M : List α) : Prop :=
  ∃ s₁ s₂ ρ s₃ r, M = s₁ ++ s₂ ++ ρ ++ s₃ ∧ (s₂ = [] ∨ s₃ = []) ∧ SideBitC C s₁ ∧
    SideBitC C s₂ ∧ SideBitC C s₃ ∧ r ∈ C.Root ∧ FracPower r ρ

theorem turn_form (hC : C.Axioms) (hcl : Classif C) (hch : ClassifHigh C)
    {Y X P w S a v : List α} (t : TurnG C Y X P w S a v) {q h : ℕ}
    (hq1 : C.τ + 1 ≤ q) (hq2 : 2 * C.τ ≤ q) (hhq : h ≤ 2 * C.S + q) (hh1 : C.τ + 1 ≤ h)
    (hlo : C.n * a.length < w.length + q * a.length) (hhi : w.length < (C.n + h) * a.length)
    (hτw : C.τ * a.length ≤ w.length) :
    ∃ L₀ M R₀, X = L₀ ++ M ++ R₀ ∧ L₀ <+: P ∧ R₀ <:+ S ∧ Short C (2 * C.S + q) M ∧
      MidForm C M := by
  have hYc : P ++ w ++ S ∈ C.Can := by rw [← t.hA]; exact t.can
  have ha := t.root
  have hap := root_pos hC ha
  have sideS : ∀ D, C.Side D → Short C C.S D := fun D hD => side_short hC hD
  have hfw : FracPower a w := compl_fracPower t.compl
  have hτq : C.τ * a.length ≤ q * a.length := Nat.mul_le_mul_right _ (by omega)
  rcases t.compl with hv | hv
  · have hvl := hv.length
    have hb := hC.root_inv a ha
    have hbl : (winv C.inv a).length = a.length := winv_length _ _
    have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
    have hvf : FracPower (winv C.inv a) v := ⟨C.n, hvb.isInfix⟩
    have sv : Short C q v := short_of_frac hC hq1 hb hvf (by rw [hbl]; omega)
    rcases hcl a ha P w S v hYc t.max hv hτw with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ |
      ⟨L', Q₁, Q₂, s, R', hres, hL', hR', ⟨D, hD, hQ₁⟩, hQ₂, hs, hsl⟩
    · have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
      have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
      refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_⟩
      · rw [t.hB, T2.hres]; simp only [List.append_assoc]
      · have s2 : Short C q v' := sv.infix ⟨D₂, E₁, T2.hv.symm⟩
        exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
      · exact ⟨D₃, [], v', E₃, winv C.inv a, by simp, Or.inl rfl,
          Or.inr ⟨D₃, sD, List.infix_refl _⟩, Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, hb,
          frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
    · refine ⟨L', Q₁ ++ Q₂ ++ s, R', by rw [t.hB, hres], hL', hR', ?_, ?_⟩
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
    obtain ⟨h1, h2⟩ := hch a ha P w S v hYc t.max hvh
    have ehh := Nat.add_mul C.n h a.length
    by_cases hge : (C.n + C.τ) * a.length ≤ w.length
    · refine ⟨P, v, S, by rw [t.hB, h1 hge], List.prefix_refl _, List.suffix_refl _, ?_, ?_⟩
      · exact (short_of_frac hC hh1 ha hvf (by omega)).mono hhq
      · exact ⟨[], [], v, [], a, by simp, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, ha, hvf⟩
    · have ehτ := Nat.add_mul C.n C.τ a.length
      have hvτ : v.length < (C.τ + 1) * a.length := by
        have := Nat.add_mul C.τ 1 a.length
        omega
      rcases h2 (Nat.lt_of_not_le hge) with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ |
        ⟨L', Q₁, Q₂, Rt, hres, hL', ⟨D, hD, hQ₁⟩, hQ₂, s, hs, hsor, hRt⟩
      · have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_⟩
        · rw [t.hB, T2.hres]; simp only [List.append_assoc]
        · have s2 : Short C (C.τ + 1) v' :=
            (short_of_frac hC le_rfl ha hvf hvτ).infix ⟨D₂, E₁, T2.hv.symm⟩
          exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
        · exact ⟨D₃, [], v', E₃, a, by simp, Or.inl rfl, Or.inr ⟨D₃, sD, List.infix_refl _⟩,
            Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, ha, frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
      · have s1 := (sideS D hD).infix hQ₁
        have s2 := sideS Q₂ hQ₂
        rcases suffix_append_cases hRt with hR | ⟨s₀, hs₀, hRt'⟩
        · refine ⟨L', Q₁ ++ Q₂, Rt, by rw [t.hB, hres]; simp only [List.append_assoc], hL', hR,
            (short_append s1 s2).mono (by omega), ?_⟩
          exact ⟨Q₁, Q₂, [], [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
            Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha, ⟨0, List.nil_infix⟩⟩
        · refine ⟨L', Q₁ ++ Q₂ ++ s₀, S, by rw [t.hB, hres, hRt']; simp [List.append_assoc],
            hL', List.suffix_refl _, ?_, ?_⟩
          · have hsl : s₀.length < q * a.length := by
              have l0 := hs₀.length_le
              rcases hsor with rfl | hlt
              · rw [List.length_nil] at l0
                have : 1 * 1 ≤ q * a.length := Nat.mul_le_mul (by omega) hap
                omega
              · have h2q := Nat.mul_le_mul_right a.length hq2
                have e2 : 2 * C.τ * a.length = C.τ * a.length + C.τ * a.length := by ring
                omega
            have s3 : Short C q s₀ :=
              short_of_frac hC hq1 ha (frac_sub hfw (hs₀.trans hs).isInfix) hsl
            exact (short_append (short_append s1 s2) s3).mono (by omega)
          · exact ⟨Q₁, Q₂, s₀, [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
              Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha,
              frac_sub hfw (hs₀.trans hs).isInfix⟩

end Form

open Ind RankR S71d Final

variable {m n τ k : ℕ}

end P719a

end BurnsideOdd
