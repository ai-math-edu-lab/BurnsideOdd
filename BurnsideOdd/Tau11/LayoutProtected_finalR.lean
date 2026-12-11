import BurnsideOdd.Tau11.LayoutProtected_protR2
import BurnsideOdd.Tau11.LayoutKernel_recut

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open CLPREP (natArms Slot)

theorem twoArmProtectR_final {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1+1)}
    (odd : n % 2 = 1) (floor : 413 ≤ n) (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w)
    {P wd S a v W₁ W₂ W₃ W₄ : Wd m} (slot : Slot w g P wd S a v W₁ W₂ W₃ W₄)
    (two0 : natArms w g W₁ W₂ W₃ W₄ = 2) :
    CLPREP.TwoArmProtectR w g P wd S a v W₁ W₂ W₃ W₄ :=
  twoArmProtectR_of2 w g odd floor slot two0 (CLK7.anchZeroR11_of odd floor w g slot two0)

end BurnsideOdd.CLPROT
