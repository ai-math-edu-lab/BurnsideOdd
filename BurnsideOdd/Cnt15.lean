import BurnsideOdd.Lay15

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Cnt15

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp Cnt11 Flank CntBaseF Cnt8 Seam3 Sh719 RunCls
open Cnt6 Cnt3

section NTX

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def NonshiftNT4 (d : ℕ) : Prop :=
  ∀ {A B A'' E B'' : Wd m}, Inst T (RankR.tieCR T) dec A B A'' E B'' →
    ∀ {X L₀ Mm R₀ : Wd m}, AnchorD T d A'' E B'' X L₀ Mm R₀ →
    X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) →
    ∀ {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}, CertP.AltDecFull T X q₀ Bk →
    CertP.AltStage' T X q₀ Bk → CertQ.TurnPosQ T X q₀ Bk →
    ∀ {E : ℕ ≃ ℕ}, CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X) →
    ∀ {eA f : ℕ},
    (∀ s : Finset ℕ, (∀ x ∈ s, CertM.LiveT T X x ∧ eA < E x ∧
      ∃ w, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (E x) w ∧
        E x + w.length < f) → s.card ≤ 4) →
    (∃ j, j < (turnedX T X).length ∧ E ((turnedX T X).getD j 0) ≤ eA) →
    (∃ j, j < (turnedX T X).length ∧ ∃ wj, OccAt (RankR.ctxR T) (5 * τ + 3)
      (RankR.canRw T (RankR.tieCR T) X) (E ((turnedX T X).getD j 0)) wj ∧
      f ≤ E ((turnedX T X).getD j 0) + wj.length) →
    ∀ {Pre V Post u : Wd m} {N p s t : ℕ},
    RankR.canRw T (RankR.tieCR T) X = Pre ++ (List.replicate N V).flatten ++ Post →
    0 < V.length → Pre.length < p + s * V.length →
    p + t * V.length + u.length < Pre.length + N * V.length → s ≤ t →
    (∀ i, s ≤ i → i ≤ t →
      OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) (p + i * V.length) u) →
    eA < p + s * V.length → p + t * V.length + u.length < f →
    (∀ c w ρ, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
      p + s * V.length ≤ c → c + w.length ≤ p + t * V.length + u.length →
      ρ ∈ (RankR.ctxR T).Root → FracPower ρ w → w.length < (9 * τ + 5) * ρ.length) →
    ∀ {c : ℕ} {w : Wd m}, OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w →
    p + s * V.length ≤ c → c + w.length ≤ p + t * V.length + u.length →
    c % V.length ≠ p % V.length → t - s ≤ 3

end NTX

def NonshiftNT4At (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
    Final5.Inv3 T → ∀ dec : Wd m → Wd m → Dec10 m, NonshiftNT4 T dec (11 * τ + 6)

end BurnsideOdd.Cnt15
