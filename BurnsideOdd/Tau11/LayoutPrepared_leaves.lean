import BurnsideOdd.Tau11.LayoutPrepared_reduce

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry

section Defs

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

def ArmL (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) : Prop :=
  max w.q g.raw < min (w.q + 11*w.V.length) (c0 g)
def ArmR (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  max w.q (c4 g W₁ W₂ W₃ W₄) < min (w.q + 11*w.V.length) g.rawEnd

def UnresCaps (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ ≤ 1 →
  (ArmL w g → ¬ ClipL w g → cntL w g ≤ 2) ∧
  (ClipL w g → cntL w g ≤ 5 ∧ (cntL w g = 5 → LE w)) ∧
  (ArmR w g W₁ W₂ W₃ W₄ → ¬ ClipR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ ≤ 2) ∧
  (ClipR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ ≤ 5 ∧ (cntR w g W₁ W₂ W₃ W₄ = 5 → REx w g W₁ W₂ W₃ W₄))

def ProtL (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) : Prop :=
  (ArmL w g → ¬ ClipL w g → cntL w g = 0) ∧
  (ClipL w g → cntL w g ≤ 3 ∧ (cntL w g = 3 → LE w))

def ProtR (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  (ArmR w g W₁ W₂ W₃ W₄ → ¬ ClipR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ = 0) ∧
  (ClipR w g W₁ W₂ W₃ W₄ → cntR w g W₁ W₂ W₃ W₄ ≤ 3 ∧ (cntR w g W₁ W₂ W₃ W₄ = 3 → REx w g W₁ W₂ W₃ W₄))

def OneArmProtect (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ ≤ 1 →
    ((natFlanks w g + natClips w g W₁ W₂ W₃ W₄ = 2 ∧ 0 < natPeriodic w g W₁ W₂ W₃ W₄ ∧
        0 < natSides w g W₁ W₂ W₃) ∨
      (natSides w g W₁ W₂ W₃ = 2 ∧ natPeriodic w g W₁ W₂ W₃ W₄ = 1)) →
    natMarks w g W₁ W₂ W₃ W₄ ≤ 2 * natClips w g W₁ W₂ W₃ W₄

def TwoArmProtect (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ = 2 →
    (ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) →
    natMarks w g W₁ W₂ W₃ W₄ ≤ 2 * natClips w g W₁ W₂ W₃ W₄

def TwoArmJoint (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  natArms w g W₁ W₂ W₃ W₄ = 2 →
    (ShapeB4 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ ∨
      ShapeC (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄) →
    natMarks w g W₁ W₂ W₃ W₄ ≤ 2 + 2 * natClips w g W₁ W₂ W₃ W₄

def Saturation (Sat : SatP m n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  ShapeA (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ → W₁ ≠ [] → W₃ ≠ [] →
  natArms w g W₁ W₂ W₃ W₄ = 2 → natFlanks w g + natClips w g W₁ W₂ W₃ W₄ = 2 →
    natSides w g W₁ W₂ W₃ = 2 → natPeriodic w g W₁ W₂ W₃ W₄ = 1 →
    natMarks w g W₁ W₂ W₃ W₄ = 2 * natClips w g W₁ W₂ W₃ W₄ →
    Sat k s w g

end Defs

end BurnsideOdd.CLPREP
