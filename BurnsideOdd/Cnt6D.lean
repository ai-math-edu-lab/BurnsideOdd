import BurnsideOdd.Cnt6C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt6

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 Flank CntBaseF Cnt8 Seam3 Sh719 RunCls

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def NewShift6 : Prop :=
  ∀ X : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) →
  ∀ E : ℕ ≃ ℕ, CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X) →
  ∀ (Pre V Post : Wd m) (Nw : ℕ),
    RankR.canRw T (RankR.tieCR T) X = Pre ++ (List.replicate Nw V).flatten ++ Post →
    0 < V.length →
  ∀ (p s t : ℕ) (u : Wd m), Pre.length < p → s ≤ t →
    p + t * V.length + u.length < Pre.length + Nw * V.length →
    (∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u) →
    ((∀ c w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
        Pre.length < c → c + w.length < Pre.length + Nw * V.length →
        c % V.length = p % V.length ∧ w = u) →
      s + 3 ≤ t →
      (∃ ρ ∈ (RankR.ctxR T).Root, FracPower ρ u ∧ u.length < (9 * τ + 5) * ρ.length) →
      ¬ EarlyNew T X E Pre.length p V.length s t) ∧
    (∀ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      p + s * V.length ≤ c → c + w.length ≤ p + t * V.length + u.length →
      ρ ∈ (RankR.ctxR T).Root → FracPower ρ w → (9 * τ + 5) * ρ.length ≤ w.length →
      c % V.length ≠ p % V.length → ∃ x, CertM.LiveT T X x ∧ E x = c)

end Defs

end BurnsideOdd.Cnt6
