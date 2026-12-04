import BurnsideOdd.ZoneR
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

theorem scan_mono {α : Type*} {C : RankCtx α} {κ κ' : ℚ} (h : κ ≤ κ') {X : List α}
    (hX : X ∈ S47.SCan C κ) : X ∈ S47.SCan C κ' := by
  refine ⟨hX.1, fun c hc x hx hf => ?_⟩
  have h1 := hX.2 c hc x hx hf
  have h2 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  nlinarith

end GapMid

end BurnsideOdd
