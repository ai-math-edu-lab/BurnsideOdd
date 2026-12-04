import BurnsideOdd.ZoneH
import BurnsideOdd.NewLabC
import BurnsideOdd.CanRwInv
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Img

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

open CertM in
theorem img_prefix_all (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hA : CertP.AltDecFull T X q₀ Bk) {E : ℕ ≃ ℕ}
    (H : CertM.Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X)
      E (CertM.LiveT T X)) {a : ℕ} (hl : CertM.LiveT T X a) (ha : a < q₀) : E a = a := by
  rcases Nat.eq_zero_or_pos (turnedX T X).length with h0 | ht
  · have K : TC.Std (RankR.ctxR T) := ⟨hC, HX.S_pos, HX.S_le, HX.τ_le⟩
    have hs := TState.ofWord_invG hC HX
    have hnd := TState.ofWord_nodup hC HX
    have hsort := TState.ofWord_sorted hC HX
    have hall : ∀ c ∈ turnedX T X, a < c := by
      intro c hc
      rw [List.length_eq_zero_iff.mp h0] at hc
      simp at hc
    have haσ : a ∉ turnedX T X := fun h => absurd (hall a h) (lt_irrefl a)
    obtain ⟨P0, x0, k0, y0, S0, b0, ho0⟩ := TState.occ_exists hs (H.mem a hl).1
    obtain ⟨hP0, -⟩ := TState.ofWord_occ hC HX ho0
    obtain ⟨y', S', b', hf, -⟩ := run_keep_left_occ K (turnedX T X) _ hs hnd hsort hall ho0
    rw [H.pos a hl haσ _ _ _ _ _ _ hf, hP0]
  · exact CertP.img_prefix T hC HX hA ht H hl ha

end Img

end GapMid

end BurnsideOdd
