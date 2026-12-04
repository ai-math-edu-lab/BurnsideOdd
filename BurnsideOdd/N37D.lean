import BurnsideOdd.N37C
import BurnsideOdd.N37S
import BurnsideOdd.Flank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import BurnsideOdd.ZoneL
import BurnsideOdd.CertPos
import BurnsideOdd.P719Count
import BurnsideOdd.Cnt11
import BurnsideOdd.N38
import BurnsideOdd.RunClsB
import BurnsideOdd.ToggleD
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.RunClsI
import BurnsideOdd.NLow2C

set_option maxHeartbeats 0

namespace BurnsideOdd

namespace N37

open RankR Ind

variable {m n τ k : ℕ}

theorem hyp_tieCRBWider (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo k) : Sec6.Hyp (ctx6B T (tieCR T)) :=
  hyp_tieCRB T hτ (by omega) hodd hT

end N37

end BurnsideOdd

#n37subst BurnsideOdd.Flank.burnside_infinite_n38_11
  with BurnsideOdd.RankR.ctx6 => BurnsideOdd.N37.ctx6B, BurnsideOdd.Final.hyp_tieCR => BurnsideOdd.N37.hyp_tieCRBWider,
    BurnsideOdd.P719a.seamProd_holdsW_at => BurnsideOdd.N37.seamProd_holdsW_atB,
    BurnsideOdd.Letter6.seam_data2' => BurnsideOdd.N37.seam_data2'B
