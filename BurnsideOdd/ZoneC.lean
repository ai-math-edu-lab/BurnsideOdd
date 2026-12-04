import BurnsideOdd.GapLongI
import BurnsideOdd.CandGap
import BurnsideOdd.CertQ
import BurnsideOdd.NewLongB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Zone

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem canRw_GD (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) (hX : X ∈ S47.SCan (RankR.ctxR T)
      ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hA : CertP.AltDecFull T X q₀ Bk) (ht : 0 < (turnedX T X).length) :
    ∃ Rest, RankR.canRw T (RankR.tieCR T) X = X.take q₀ ++ (Bk 0).D ++ Rest ∧
      (RankR.ctxR T).Side (Bk 0).D := by
  obtain ⟨a, B, -, -⟩ := TurnProp.blkF_of T hC H hX (by push_cast; linarith)
    (CertP.AltDecFull.toAltDec T hA) ht
  have h0 : CanAlt.altWord X q₀ Bk 0 = X.take q₀ := by simp [CanAlt.altWord]
  have hDl := B.Dl
  refine ⟨((Bk 0).v ++ (Bk 0).E).take ((Bk 0).ℓ - (Bk 0).D.length) ++
    (CanAlt.wseg X (Bk 0).p (Bk 0).q ++ ((List.range ((turnedX T X).length - (0 + 1))).map
        (fun r => (Bk (0 + 1 + r)).word X)).flatten), ?_, B.sD⟩
  rw [B.word, h0]
  have e : ((Bk 0).D ++ (Bk 0).v ++ (Bk 0).E).take (Bk 0).ℓ =
      (Bk 0).D ++ ((Bk 0).v ++ (Bk 0).E).take ((Bk 0).ℓ - (Bk 0).D.length) := by
    rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
  rw [e]
  simp only [List.append_assoc]

theorem le_off_of_prefix {A'' E B'' L₀ Y : Wd m} (hL : L₀ <+: A'') (hY : Y <+: L₀)
    (hYC : Y <+: cZ T (RankR.tieCR T) dec A'' E B'') :
    Y.length ≤ off T (RankR.tieCR T) dec A'' E B'' := by
  have := P719.prefix_lcp _ _ _ hYC (hY.trans hL)
  exact this.length_le

end Zone

end GapMid

end BurnsideOdd
