import BurnsideOdd.ZoneL
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TurnProp

open S71 S71b S71c L510

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem blk_vbig7 (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {κ : ℚ} (hX : X ∈ S47.SCan (RankR.ctxR T) κ)
    (hκ : κ + ((11 * τ + 6 : ℕ) : ℚ) ≤ (n : ℚ)) {lbl : ℕ} {a : Wd m}
    {b : CanAlt.Blk (Fin m × Bool)} (h : CanAlt.BlkA (RankR.ctxR T) (5 * τ + 3) X lbl a b) :
    (7 * τ + 5) * a.length < b.v.length := by
  obtain ⟨P0, x0, k, y, S, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', h0, ha, hab, hv, h1, h2, Ty,
    n1, n2, hD, hE, hf, -, -, -, -, -, -⟩ := h
  obtain ⟨-, hb0r, hfb0, hkb0⟩ := occAux_data _ _ _ h0
  obtain ⟨hl0, hlong⟩ := TState.ofWord_occ hC H h0
  obtain ⟨a₀, ha₀, hfa₀, hθa₀⟩ := hlong.2.2
  have ea₀ : a₀.length = b0.length := hC.root_length_eq hb0r ha₀ hfb0 hfa₀
    (by simp only [List.length_append]; omega)
  have hb := hX.2 a₀ ha₀ (x0 ++ k ++ y) (by rw [hlong.1]; exact ⟨P0, S, rfl⟩) hfa₀
  have h3 := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℚ) a₀.length)
  have h4 : (((x0 ++ k ++ y).length + (11 * τ + 6) * a₀.length : ℕ) : ℚ) ≤
      ((n * a₀.length : ℕ) : ℚ) := by
    push_cast at h3 ⊢
    linarith
  have h5 : (x0 ++ k ++ y).length + (11 * τ + 6) * a₀.length ≤ n * a₀.length := by
    exact_mod_cast h4
  rw [ea₀, ← hab] at h5
  obtain ⟨w, hw, hvw⟩ := hv
  have l1 := congrArg List.length hw
  have l2 := congrArg List.length Ty.hv
  rw [hvw, winv_length] at l2
  rw [List.length_append, length_flatten_replicate] at l1
  simp only [List.length_append] at l1 l2 h5 n1 h2
  simp only [RankR.ctxR_S, RankR.ctxR_τ] at n1 hD hE
  rw [RankR.ctxR_n] at l1
  have e1 : (11 * τ + 6) * a.length = 11 * (τ * a.length) + 6 * a.length := by ring
  have e2 : (7 * τ + 5) * a.length = 7 * (τ * a.length) + 5 * a.length := by ring
  have e3 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  omega

theorem blk_kept {X : Wd m} {lbl : ℕ} {a : Wd m} {b : CanAlt.Blk (Fin m × Bool)}
    (h : CanAlt.BlkA (RankR.ctxR T) (5 * τ + 3) X lbl a b) :
    b.D.length + b.v.length < b.ℓ + (2 * τ + 1) * a.length + 1 ∧
      (b.ℓ < (b.D ++ b.v ++ b.E).length → b.q = b.p) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -,
    h3, -⟩ := h
  rw [RankR.ctxR_S, RankR.ctxR_τ] at h1
  have e : (τ + τ + 1) * a.length = (2 * τ + 1) * a.length := by ring
  exact ⟨by omega, h3⟩

end Tower

end TurnProp

end BurnsideOdd
