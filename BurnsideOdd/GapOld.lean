import BurnsideOdd.GapMidB
import BurnsideOdd.Thin
import BurnsideOdd.BlockG

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Words

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {X : List α}

theorem rot_back (l : List α) (k : ℕ) : ∃ j, (l.rotate k).rotate j = l := by
  rcases Nat.eq_zero_or_pos l.length with h | h
  · exact ⟨0, by rw [List.length_eq_zero_iff.mp h]; simp⟩
  · refine ⟨l.length * (k + 1) - k, ?_⟩
    rw [List.rotate_rotate]
    have : k ≤ l.length * (k + 1) := by
      have : 1 * (k + 1) ≤ l.length * (k + 1) := Nat.mul_le_mul_right _ h
      omega
    rw [Nat.add_sub_cancel' this, List.rotate_length_mul]

theorem pat_window {Z Y w : List α} {g₀ g₁ : ℕ} (hY : 0 < Y.length) (hg : g₁ ≤ Z.length)
    (h : Y ++ w <:+: S71d.seg Z g₀ g₁) :
    ∃ x, g₀ ≤ x ∧ x + Y.length ≤ g₁ ∧ Z = Z.take x ++ Y ++ Z.drop (x + Y.length) := by
  obtain ⟨s, t, hst⟩ := h
  have hseg : S71d.seg Z g₀ g₁ = (Z.take g₁).drop g₀ := rfl
  rw [hseg] at hst
  have hl := congrArg List.length hst
  simp only [List.length_append, List.length_drop, List.length_take] at hl
  have hg01 : g₀ ≤ g₁ := by omega
  have e0 : Z.take g₁ = Z.take g₀ ++ (Z.take g₁).drop g₀ := by
    conv_lhs => rw [← List.take_append_drop g₀ (Z.take g₁)]
    rw [List.take_take, Nat.min_eq_left hg01]
  have e1 : Z.take g₁ = Z.take g₀ ++ (s ++ (Y ++ w) ++ t) := by
    rw [e0, hst]
  have e2 : Z = (Z.take g₀ ++ s) ++ Y ++ (w ++ t ++ Z.drop g₁) := by
    conv_lhs => rw [← List.take_append_drop g₁ Z, e1]
    simp only [List.append_assoc]
  have hx : (Z.take g₀ ++ s).length = g₀ + s.length := by
    rw [List.length_append, List.length_take]; omega
  refine ⟨g₀ + s.length, by omega, by omega, ?_⟩
  have t1 : Z.take (g₀ + s.length) = Z.take g₀ ++ s := by
    conv_lhs => rw [e2]
    rw [List.append_assoc, List.take_left' hx]
  have t2 : Z.drop (g₀ + s.length + Y.length) = w ++ t ++ Z.drop g₁ := by
    conv_lhs => rw [e2]
    rw [show g₀ + s.length + Y.length = (Z.take g₀ ++ s ++ Y).length by
      simp only [List.length_append, List.length_take]; omega, List.drop_left]
  rw [t1, t2]
  exact e2

end Words

section Old

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

theorem canon_data (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 38 * τ + 18 ≤ n) {W : Wd m} (hW : W ∈ (RankR.rankData T (RankR.tieCR T) dec).Can) :
    (RankR.ctxR T).WordHyp (5 * τ + 3) W ∧
      (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (RankR.tieCR T W) W = [] := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have H6 := Final.hyp_tieCR T hτ hn hodd hT
  have hSτ : (RankR.ctxR T).S = (RankR.ctxR T).τ := by rw [RankR.ctxR_S, RankR.ctxR_τ]
  rw [memCan_iff_H T (RankR.tieCR T) dec H6 (by omega) (by omega) hT] at hW
  obtain ⟨hs, hf⟩ := hW
  have hκ' : ((n : ℚ) - (8 * (τ : ℚ) + 5) - (2 * (τ : ℚ) + 1)) +
      ((7 * (RankR.ctxR T).τ + 4 : ℕ) : ℚ) ≤ ((RankR.ctxR T).n : ℚ) := by
    rw [RankR.ctxR_τ, RankR.ctxR_n]; push_cast
    have : (0 : ℚ) ≤ τ := by positivity
    linarith
  have HW := wordHyp_of_scan hSτ (by rw [RankR.ctxR_τ]; omega) hκ' hs
  rw [RankR.ctxR_τ] at HW
  exact ⟨HW, L510.noTurnOfFixed hC (rootNotInv_ctxR T (by omega) hC) W HW hf⟩

theorem wordHyp_Z (hτ : 5 ≤ τ) {κ : ℚ}
    (hκ : κ + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ)) {Z : Wd m} (hZ : Z ∈ S47.SCan (RankR.ctxR T) κ) :
    (RankR.ctxR T).WordHyp (5 * τ + 3) Z := by
  have hSτ : (RankR.ctxR T).S = (RankR.ctxR T).τ := by rw [RankR.ctxR_S, RankR.ctxR_τ]
  have := wordHyp_of_scan hSτ (by rw [RankR.ctxR_τ]; omega)
    (by rw [RankR.ctxR_τ, RankR.ctxR_n]; exact hκ) hZ
  rwa [RankR.ctxR_τ] at this

end Old

end GapMid

end BurnsideOdd
