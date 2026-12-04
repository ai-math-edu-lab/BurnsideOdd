import BurnsideOdd.ZoneE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

theorem card_le_two_of (s : Finset ℕ)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a < b → b < c → False) : s.card ≤ 2 := by
  by_contra h3
  push Not at h3
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp h3
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hyz with h4 | h4 <;>
    first
    | exact h x hx y hy z hz (by omega) (by omega)
    | exact h x hx z hz y hy (by omega) (by omega)
    | exact h y hy x hx z hz (by omega) (by omega)
    | exact h y hy z hz x hx (by omega) (by omega)
    | exact h z hz x hx y hy (by omega) (by omega)
    | exact h z hz y hy x hx (by omega) (by omega)

section Seam

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem side_piece (hC : (RankR.ctxR T).Axioms) {W P' S Q' w a : Wd m} {c i : ℕ}
    (hW : W = P' ++ S ++ Q') (hS : P719a.SideBitC (RankR.ctxR T) S)
    (o : OccAt (RankR.ctxR T) (5 * τ + 3) W c w) (ha : a ∈ (RankR.ctxR T).Root)
    (hf : FracPower a w) (hal : 0 < a.length) (hτ : 1 ≤ τ)
    (h1 : c ≤ i) (h2 : P'.length ≤ i) (h3 : i + τ * a.length ≤ c + w.length)
    (h4 : i + τ * a.length ≤ P'.length + S.length) : False := by
  have hτa : 0 < τ * a.length := Nat.mul_pos (by omega) hal
  rcases hS with rfl | ⟨D, hD, hSD⟩
  · simp only [List.length_nil] at h4; omega
  obtain ⟨P₀, S₀, hl, hP₀⟩ := o
  have hWl : (P' ++ S ++ Q').length = P'.length + S.length + Q'.length := by
    simp only [List.length_append]
  have hx1 : win W i (τ * a.length) <:+: S := TurnProp.win_in hW h2 h4
  have hx2 : win W i (τ * a.length) <:+: w := TurnProp.win_in hl.1 (by omega) (by omega)
  have hlen : (win W i (τ * a.length)).length = τ * a.length :=
    win_length (by rw [hW, hWl]; omega)
  have := CanAlt.frac_in_side hC hD ha (S71.fracPower_infix hf hx2) (hx1.trans hSD)
  rw [hlen, RankR.ctxR_S] at this
  omega

end Seam

end GapMid

end BurnsideOdd
