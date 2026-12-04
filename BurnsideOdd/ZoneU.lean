import BurnsideOdd.ZoneT

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem no_after (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {i : ℕ} (hi : i < (turnedX T X).length) {c : ℕ} {w : Wd m}
    (hc : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (h1 : E ((turnedX T X).getD i 0) < c) (h2 : c ≤ CertP.remPos X q₀ Bk i) : False := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  obtain ⟨P, x, k', y, S, b, h0⟩ := CorrT.occ_turned T hC HX hi
  obtain ⟨w', c', ho, -, hcov, hc', hfc', hcl⟩ := CorrT.img_turn T hτ hn hX hA hS HT hi h0
  obtain ⟨ρ, hρ, hfρ, -⟩ := hc.root
  have ov := ho.overlap hC hc h1 hc' hfc' hρ hfρ
  have hm : ((RankR.ctxR T).τ + 1) * min c'.length ρ.length ≤ (τ + 1) * b.length := by
    rw [RankR.ctxR_τ, ← hcl]; exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  omega

end Tower

end GapMid

end BurnsideOdd
