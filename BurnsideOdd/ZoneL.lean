import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section SideG

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def TransportG (X : Wd m) (E : ℕ ≃ ℕ) (Lv : ℕ → Prop) : Prop :=
  0 < (turnedX T X).length →
    ∀ (kind : Bool) (seq σ : List ℕ),
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
        kind seq σ →
      seq[0]? = some ((turnedX T X).getD 0 0) →
      (2 < seq.length ∨ Lv (pt seq 1)) →
      ∃ (kind' : Bool) (seq' σ' : List ℕ),
        (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) ∧
        (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)).Cand
          (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq kind' seq' σ' ∧
        ((seq.map E <+: seq' ∧ ∀ a ∈ seq, Lv a) ∨
          (seq.dropLast.map E <+: seq' ∧ (∀ a ∈ seq.dropLast, Lv a) ∧ 3 ≤ seq.length ∧
            ¬ Lv (pt seq (seq.length - 1))))

theorem transportG_of_E {X : Wd m} {E : ℕ ≃ ℕ} (h : CertM.TransportE T X E) :
    TransportG T X E (CertM.LiveT T X) := h

theorem transportG_of_EA {X : Wd m} {E : ℕ ≃ ℕ} (h : CertM.TransportEA T X E) :
    TransportG T X E (CertM.LiveAT T X) := h

end SideG

end GapMid

namespace CorrT

open TC CertM CertP GapMid S71 S71b S71c TurnProp

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem lab_before_img (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X))
    {j : ℕ} (hj : j < (turnedX T X).length) {c : ℕ} {w : Wd m}
    (hw : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) c w)
    (hc : (CanAlt.altWord X q₀ Bk j).length ≤ c) (hlt : c < E ((turnedX T X).getD j 0)) :
    False := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hSτ : (RankR.ctxR T).S = τ := RankR.ctxR_S T
  have hττ : (RankR.ctxR T).τ = τ := RankR.ctxR_τ T
  have hS1 : 1 ≤ (RankR.ctxR T).S := by rw [hSτ]; omega
  have hθ : (RankR.ctxR T).S + 2 * ((RankR.ctxR T).τ + 1) ≤ 5 * τ + 3 := by
    rw [hSτ, hττ]; omega
  obtain ⟨P, x, k', y, S, b, h0⟩ := occ_turned T hC HX hj
  obtain ⟨a, B, hvb, hDl, -, hpos, hfacts⟩ := blk_data T hC HX hX hA hj
  obtain ⟨hba, -⟩ := hfacts P x k' y S b h0
  have hlen := altLen_succ X q₀ Bk j hpos
  have hBℓ := B.hℓ
  simp only [List.length_append] at hBℓ
  have e2 : (3 * τ + 2) * a.length = 2 * (τ * a.length) + (τ + 1) * a.length + a.length := by
    ring
  obtain ⟨_, _, -, h1, -, -, -, -⟩ := img_turn T hτ hn hX hA hS HT hj h0
  simp only [remPos] at h1
  have hcov := cover_from_D hC hS1 B hθ hw hc (by omega)
  have := eq_img_turn T hτ hn hX hA hS HT hj h0 hw (by simp only [remPos]; omega)
    (Or.inr (by simp only [remPos]; rw [hba]; omega))
  omega

end Tower

end CorrT

end BurnsideOdd
