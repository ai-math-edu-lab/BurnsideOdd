import BurnsideOdd.Sp12WProtect

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12W

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12E Sp12U Sp12P

theorem left24_or_K {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)} (ax : (ctxR T).Axioms)
    {P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : Wd m}
    (h : ShapeA (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨ ShapeB3 (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) :
    (∃ p, P = L₀ ++ p ∧ S47.Short (ctxR T) 24 p) ∨
    (∃ p e' D₁ D₂ D₃ E₁ E₂ K s, P = L₀ ++ p ∧ W₁ = [] ∧ W₂ = [] ∧ W₄ ≠ [] ∧ R₀ = S ∧
      (ctxR T).Tri D₁ D₂ D₃ ∧ (ctxR T).Tri E₁ E₂ W₃ ∧ p = e' ++ D₁ ∧ e' ++ D₃ = E₁ ++ K ∧
      s <:+ w ∧ s ++ S = winv (ctxR T).inv K ++ E₂ ++ (W₄ ++ R₀)) := by
  have side (p : Wd m) (D₂ D₃ : Wd m) (tri : (ctxR T).Tri p D₂ D₃) : S47.Short (ctxR T) 24 p :=
    Sp12Q.short_mono (by change 12 ≤ 24; norm_num)
      (FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨p, ⟨p, D₂, D₃, tri, Or.inl rfl⟩, List.infix_refl _⟩))
  have four {e' D₁ D₂ D₃ E₁ E₂ : Wd m} (triD : (ctxR T).Tri D₁ D₂ D₃) (triE : (ctxR T).Tri E₁ E₂ W₃)
      (he' : e' <+: E₁) : S47.Short (ctxR T) 24 (e' ++ D₁) := by
    have se : S47.Short (ctxR T) 12 e' :=
      FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨E₁, ⟨E₁, E₂, W₃, triE, Or.inl rfl⟩, he'.isInfix⟩)
    have sD : S47.Short (ctxR T) 12 D₁ :=
      FinWide.sideBit_short ax (by change 1 ≤ 12; decide) le_rfl
        (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩)
    exact se.append sD
  rcases h with hA | hB3 | hB4
  · rcases hA with ⟨hL, -⟩ | ⟨D₁, D₂, E₁, E₂, T2, -⟩ | ⟨p, hP, hM, hW2, hR, hW4, -, -, -, hpt⟩
    · exact Or.inl ⟨[], by rw [hL, List.append_nil], S47.short_nil ax (by decide)⟩
    · exact Or.inl ⟨D₁, T2.hL, side D₁ D₂ W₁ T2.triD⟩
    · rcases hpt with ⟨D₂, D₃, t, E₁, E₂, triD, -, -, -⟩ |
        ⟨hQ1, e', D₁, D₂, D₃, E₁, E₂, triD, triE, hpe, he' | ⟨K, s, hK, hs, hsS, -, -⟩⟩
      · exact Or.inl ⟨p, hP, side p D₂ D₃ triD⟩
      · exact Or.inl ⟨p, hP, by rw [hpe]; exact four triD triE he'⟩
      · exact Or.inr ⟨p, e', D₁, D₂, D₃, E₁, E₂, K, s, hP, hQ1, hW2, hW4, hR, triD, triE, hpe, hK, hs, hsS⟩
  · obtain ⟨p, D₂, D₃, t, E₁, E₂, hP, -, -, -, -, -, triD, -⟩ := hB3
    exact Or.inl ⟨p, hP, side p D₂ D₃ triD⟩
  · obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP, -, -, -, -, -, -, triD, triE, hp, he'⟩ := hB4
    exact Or.inl ⟨p, hP, by rw [hp]; exact four triD triE he'⟩

theorem disj_of_imp {a b : Prop} (h : a → b) : ¬ a ∨ b := by
  by_cases ha : a
  · exact Or.inr (h ha)
  · exact Or.inl ha

section Vis

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def VisL (A'' E B'' V L L₀ : Wd m) (s₀ pp qq : ℕ) (S₀ : Wd m) : Prop :=
  cw T dec A'' E B'' V L (s₀ + S₀.length) <
    cw T dec A'' E B'' V L (s₀ + (S₀.length + (WinLow.cut1 L₀ pp qq - pp)))

def VisR (A'' E B'' V L L₀ M : Wd m) (s₀ pp qq : ℕ) (S₀ : Wd m) : Prop :=
  cw T dec A'' E B'' V L (s₀ + S₀.length + (WinLow.cut2 L₀ M pp qq - pp)) <
    cw T dec A'' E B'' V L (s₀ + S₀.length + (qq - pp))

end Vis

theorem inside_zero {z : ℕ → ℕ} {ℓ N a b : ℕ} (hℓ : 0 < ℓ) (hab : b ≤ a) :
    (inside z ℓ N a b).card = 0 := by
  unfold inside
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ h
  omega

theorem armL_zero {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)} {dec : Wd m → Wd m → Dec10 m}
    {A'' E B'' V a₀ a₁ L L₀ : Wd m} {kr mm s₀ pp qq : ℕ} {S₀ : Wd m}
    (hℓ : 0 < (w0 a₀ a₁ mm).length) (h : ¬ VisL T dec A'' E B'' V L L₀ s₀ pp qq S₀) :
    armL T dec A'' E B'' V a₀ a₁ L L₀ kr mm s₀ pp qq S₀ = 0 :=
  inside_zero hℓ (Nat.le_of_not_lt h)

theorem armR_zero {m n k : ℕ} {T : TowerFull m n 12 0 (k : ℕ∞)} {dec : Wd m → Wd m → Dec10 m}
    {A'' E B'' V a₀ a₁ L L₀ M : Wd m} {kr mm s₀ pp qq : ℕ} {S₀ : Wd m}
    (hℓ : 0 < (w0 a₀ a₁ mm).length) (h : ¬ VisR T dec A'' E B'' V L L₀ M s₀ pp qq S₀) :
    armR T dec A'' E B'' V a₀ a₁ L L₀ M kr mm s₀ pp qq S₀ = 0 :=
  inside_zero hℓ (Nat.le_of_not_lt h)

end BurnsideOdd.Sp12W
