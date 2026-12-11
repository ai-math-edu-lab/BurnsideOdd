import BurnsideOdd.Tau11.LayoutBlock_main
import BurnsideOdd.Tau11.LayoutPrepared_threemarks
import BurnsideOdd.Tau11.LayoutProtected_main
import BurnsideOdd.Tau11.LayoutKernel_joint
import BurnsideOdd.Tau11.LayoutOneCore_main

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLB3

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C Sp12D Sp12E AssemblyGeometry CLPREP CLPROT CLK7

theorem seam12_of_bound {m n k : ℕ} {T : TowerFull m n 11 0 (k : ℕ∞)} (hn : 413 ≤ n)
    {A'' E B'' Z L M R P w S a v A₀ B₀ x t y u Y Q : Wd m}
    (seam : SeamEW T A'' E B'' Z L M R A₀ B₀ P x t w S y u a v Y Q)
    (hw82 : n * a.length < w.length + 82 * a.length) :
    12 * a.length ≤ x.length ∧ 12 * a.length ≤ y.length := by
  have ax : (ctxR T).Axioms := (hyps T (by omega) (by decide) (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, eZ, -, -, -, -, -, ha, hfw, -, hw, hQ, -, lx, ly, -, -, -⟩ := seam
  have hal := (ax.root_primitive a ha).length_pos
  have fQ : FracPower a Q := S47.frac_sub hfw ⟨x, y, hw.symm⟩
  have hQl : Q.length < 4 * 11 * a.length := hQ a ha Q (List.infix_refl _) fQ
  have hwl : w.length = x.length + Q.length + y.length := by
    rw [hw, List.length_append, List.length_append]
  have qw : ((n * a.length : ℕ) : ℚ) < (w.length : ℚ) + 82 * a.length := by exact_mod_cast hw82
  have qQ : (Q.length : ℚ) < 44 * a.length := by exact_mod_cast (by omega : Q.length < 44 * a.length)
  have qwl : (w.length : ℚ) = x.length + Q.length + y.length := by exact_mod_cast hwl
  have h413 : (413 : ℚ) * a.length ≤ (n : ℚ) * a.length :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have a0 : (0 : ℚ) < a.length := by exact_mod_cast hal
  push_cast at lx ly qw
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have h' : (x.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith
  · by_contra h
    push Not at h
    have h' : (y.length : ℚ) < 12 * a.length := by exact_mod_cast h
    nlinarith

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem seamS2L_of_bound (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    {P wd S a v W₁ W₂ W₃ W₄ : Wd m} (bd : RemBound (n := n) a wd W₄) :
    CLONE.SeamS2L w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro oc aL h2 f4 hs
  have v4 := CLONE.per_W4 w g h2 (CLONE.per_pos w g oc)
  have h4 : W₄ ≠ [] := by
    rintro rfl
    simp only [c3, c4, List.length_nil, Nat.add_zero, lt_irrefl] at v4
  intro A₀ B₀ x t y u Y Q seam
  have := bd h4
  exact seam12_of_bound floor seam (by omega)

end BurnsideOdd.CLB3
