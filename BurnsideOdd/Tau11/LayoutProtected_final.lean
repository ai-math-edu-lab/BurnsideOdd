import BurnsideOdd.Tau11.LayoutProtected_protR
import BurnsideOdd.Tau11.LayoutKernel_final

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind GapMid RunCls Sp12C Sp12D Sp12E
open CLPREP (natArms Slot TwoArmProtect)

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}

theorem twoArmProtect_final (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s)
    (g : AssemblyGeometry.ProductCuts w) {P wd S a v W₁ W₂ W₃ W₄ : Wd m}
    (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (trace : natArms w g W₁ W₂ W₃ W₄ = 2 →
      ShapeB3 (ctxR s.val) P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄ →
      LossStageNs.RightTrace s.val (k+1+1) a wd S g.right) :
    TwoArmProtect w g P wd S a v W₁ W₂ W₃ W₄ :=
  twoArmProtect_of w g odd floor slot (CLK7.anchZero11_of odd floor w g slot trace)
    (fun two hB _ => trace two hB)

end BurnsideOdd.CLPROT
