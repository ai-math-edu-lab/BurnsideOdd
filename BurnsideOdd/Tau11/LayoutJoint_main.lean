import BurnsideOdd.Tau11.LayoutJoint_seam

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLJOINT

open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry CLPREP

theorem long_B4 {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞)) (hn : 413 ≤ n)
    {A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q W₁ W₂ W₃ W₄ : Wd m}
    (seam : SeamEW T A'' E B'' X L₀ M R₀ A₀ B₀ P x t w S y u a v Y Q)
    (hB : ShapeB4 (ctxR T) P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) : 12 * a.length ≤ x.length := by
  have ax : (ctxR T).Axioms := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, ha, hfw, -, hw, hQ, -, lx, ly, -, hsh, -⟩ := seam
  obtain ⟨p, e', D₁, D₂, D₃, E₁, E₂, hP, hM, h1, h2, h4, hR, hwl, triD, triE, hp, he'⟩ := hB
  have sW₃ : S47.Short (ctxR T) 11 W₃ :=
    FinWide.sideBit_short ax (by change 1 ≤ 11; decide) le_rfl
      (Or.inr ⟨W₃, ⟨E₁, E₂, W₃, triE, Or.inr (Or.inr rfl)⟩, List.infix_refl _⟩)
  have hal := (ax.root_primitive a ha).length_pos
  have hw33 : n * a.length < w.length + 33 * a.length := by
    rcases hsh with ⟨D₁', D₃', v', E₃', b, hM', -, -, -, -, hb, fb, hbl, hlo⟩ | ⟨p', -, -, hlo⟩ |
        ⟨E₁', x₁, D₁'', t₁, t₂, ρ, -, -, -, -, -, -, -, -, hlo⟩
    · have vin : v' <:+: W₃ := ⟨D₃', E₃', by rw [← hM']; exact hM⟩
      have := sW₃ b hb v' vin fb
      rw [hbl] at this
      change n * a.length < w.length + v'.length + 2 * 11 * a.length at hlo
      omega
    · change n * a.length < w.length + 2 * 11 * a.length at hlo
      omega
    · change n * a.length < w.length + 2 * 11 * a.length at hlo
      omega
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 44 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have hwl' : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have qw : (n : ℚ) * a.length < (w.length : ℚ) + 33 * a.length := by exact_mod_cast hw33
  have qwl : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl'
  have qQ : (Q.length : ℚ) < 44 * a.length := by exact_mod_cast hQl
  have h413 : (413 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
  push_cast at ly
  by_contra h
  push Not at h
  have hq : (x.length : ℚ) < 12 * a.length := by exact_mod_cast h
  nlinarith

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

end BurnsideOdd.CLJOINT
