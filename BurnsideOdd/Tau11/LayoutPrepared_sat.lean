import BurnsideOdd.Tau11.LayoutPrepared_leaves
import BurnsideOdd.Tau11.LayoutPrepared_unres

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind GapMid RunCls Sp12C S71 Sp12D Sp12E AssemblyGeometry

section
variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

def Saturated (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ = 2 ∧ natFlanks w g + natClips w g W₁ W₂ W₃ W₄ = 2 ∧
    natSides w g W₁ W₂ W₃ = 2 ∧ natPeriodic w g W₁ W₂ W₃ W₄ = 1 ∧
    natMarks w g W₁ W₂ W₃ W₄ = 2 * natClips w g W₁ W₂ W₃ W₄

def SatType2 (Sat : SatP m n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  ∀ D₁ D₂ E₁ E₂, (ctxR s.val).Type2 P S v g.left D₁ D₂ W₁ W₂ E₁ E₂ W₃ g.right →
    g.middle = W₁ ++ W₂ ++ W₃ → W₄ = [] → W₁ ≠ [] → W₃ ≠ [] →
    Saturated w g W₁ W₂ W₃ W₄ → Sat k s w g

def SatType3 (Sat : SatP m n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  ∀ p D₂ D₃ t E₁ E₂, P = g.left ++ p → g.middle = W₁ ++ W₃ ++ W₄ → W₂ = [] → g.right = S →
    W₄ ≠ [] → W₄ <:+ wd → FracPower a W₄ →
    wd.length < ((ctxR s.val).n + (ctxR s.val).τ) * a.length →
    (ctxR s.val).Tri p D₂ D₃ → D₃ = W₁ ++ t → W₁ ≠ [] → (ctxR s.val).Tri E₁ E₂ W₃ → W₃ ≠ [] →
    Saturated w g W₁ W₂ W₃ W₄ → Sat k s w g

theorem saturation_of_split {Sat : SatP m n} {w : AssemblyGeometry.Window s} {g : AssemblyGeometry.ProductCuts w}
    {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (h2 : SatType2 Sat w g P wd S a v W₁ W₂ W₃ W₄) (h3 : SatType3 Sat w g P wd S a v W₁ W₂ W₃ W₄) :
    Saturation Sat w g P wd S a v W₁ W₂ W₃ W₄ := by
  intro sh w1 w3 two fe s2 j1 m2
  have sat : Saturated w g W₁ W₂ W₃ W₄ := ⟨two, fe, s2, j1, m2⟩
  rcases sh with ⟨_, _, _, _, _, h1, _⟩ | ⟨D₁, D₂, E₁, E₂, ty, hM, h4⟩ |
      ⟨p, hp, hM, h2', hr, h4, suf, fr, len, piece⟩
  · exact absurd h1 w1
  · exact h2 D₁ D₂ E₁ E₂ ty hM h4 w1 w3 sat
  · rcases piece with ⟨D₂, D₃, t, E₁, E₂, tri, hD, ne, tri'⟩ | ⟨q1, _⟩
    · exact h3 p D₂ D₃ t E₁ E₂ hp hM h2' hr h4 suf fr len tri hD ne tri' w3 sat
    · exact absurd q1 w1

end

end BurnsideOdd.CLPREP
