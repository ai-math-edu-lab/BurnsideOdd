import BurnsideOdd.Cnt8
import BurnsideOdd.CntBaseF
import BurnsideOdd.CntBaseFB
import BurnsideOdd.AlignC
import BurnsideOdd.RunClsI
import BurnsideOdd.N38
import BurnsideOdd.RunClsB
import BurnsideOdd.ToggleD
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.NLow2C
import BurnsideOdd.CntMid
import BurnsideOdd.CertPos
import BurnsideOdd.P719Count
import BurnsideOdd.Cnt11
import BurnsideOdd.CntMidE
import BurnsideOdd.N37D
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Qify
import BurnsideOdd.P725B
import BurnsideOdd.TwoPowB
import BurnsideOdd.LetterY6C
import BurnsideOdd.RightXD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Seam3

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 Flank CntBaseF Cnt8

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def ResW (W : Wd m) (E : ℕ ≃ ℕ) (lo hi Λ : ℕ) (s : Finset ℕ) : Prop :=
  ∃ (w' : Wd m) (c' : ℕ), ∀ x ∈ s, ∀ w : Wd m, OccAt (RankR.ctxR T) (5 * τ + 3) W (E x) w →
    lo < E x → E x + w.length < hi → w = w' ∧ E x % Λ = c' % Λ

theorem resW_of_all {W : Wd m} {E : ℕ ≃ ℕ} {lo hi Λ : ℕ} {u : Wd m} {p : ℕ}
    (h : ∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) W c w → lo < c → c + w.length < hi →
      c % Λ = p % Λ ∧ w = u) (s : Finset ℕ) : ResW T W E lo hi Λ s :=
  ⟨u, p, fun _ _ w ho h1 h2 => ⟨(h _ w ho h1 h2).2, (h _ w ho h1 h2).1⟩⟩

end Defs

end Seam3

end BurnsideOdd
