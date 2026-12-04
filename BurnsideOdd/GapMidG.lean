import BurnsideOdd.GapMidE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open Ind S71d

section FlankP

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def LongInP (Good : Wd m → Prop) (C : Wd m) (q₀ q₁ : ℕ) : Prop :=
  ∃ L u R a : Wd m, C = L ++ u ++ R ∧ (RankR.ctxR T).MaxOcc L u R ∧ a ∈ (RankR.ctxR T).Root ∧
    FracPower a u ∧ (5 * τ + 3) * a.length ≤ u.length ∧ q₀ < L.length ∧
    L.length + u.length < q₁ ∧ Good a

theorem flankP (hC : (RankR.ctxR T).Axioms) {Good : Wd m → Prop} {C V a c : Wd m}
    {kr N q s e : ℕ}
    (hVp : Primitive V) (hVR : V ∉ (RankR.ctxR T).Root) (ha : a ∈ (RankR.ctxR T).Root)
    (hak : pw a τ <:+: V.rotate kr) (hN : 2 ≤ N) (hτa : τ * a.length ≤ V.length)
    (hW : seg C q (q + N * V.length) = pw V N) (hq₁ : q + N * V.length ≤ C.length)
    (hL : ¬ LongInP T Good C q (q + N * V.length))
    (hc : c ∈ (RankR.ctxR T).Root) (hgood : Good c) (hse : s ≤ e) (he : e ≤ C.length)
    (hf : FracPower c (seg C s e)) (hlong : (5 * τ + 3) * c.length ≤ e - s)
    (hm1 : s < q + N * V.length) (hm2 : q < e) :
    (e < q + (V.length + τ * a.length) ∧ FracPower c (seg C q e)) ∨
      (q + N * V.length < s + (V.length + τ * a.length) ∧
        FracPower c (seg C s (q + N * V.length))) := by
  have hVl := hVp.length_pos
  obtain ⟨i', j', hi', hj', hij', hjC, hmax⟩ := maxOcc_ext (RankR.ctxR T) C hse he ⟨c, hc, hf⟩
  obtain ⟨c', hc', hfc'⟩ := hmax.1
  have hsub : seg C s e <:+: seg C i' j' := seg_sub C hi' hj'
  have hlen : (seg C s e).length = e - s := length_seg C hse he
  have h52 : (τ + 2) * c.length ≤ (5 * τ + 3) * c.length := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨kk, hkk⟩ := root_ident hC hc hc' hf (S71.fracPower_infix hfc' hsub)
    (by rw [hlen]; show (τ + 2) * c.length ≤ e - s; omega)
  have hfy : FracPower c (seg C i' j') := frac_rotate kk (hkk ▸ hfc')
  have hwin : ∀ x y, q ≤ x → y ≤ q + N * V.length → FracPower V (seg C x y) :=
    fun x y h1 h3 => ⟨N, by have := seg_sub C h1 h3; rw [hW] at this; exact this⟩
  have hfw : ∀ x y, q ≤ x → x ≤ y → y ≤ q + N * V.length → i' ≤ x → y ≤ j' →
      y - x < V.length + τ * a.length := by
    intro x y h1 h2 h3 h4 h5
    have := S71b.frac_window_lt hC hVp hVR ha hak hc (hwin x y h1 h3)
      (S71.fracPower_infix hfy (seg_sub C h4 h5))
    rwa [length_seg C h2 (by omega)] at this
  have hNV : 2 * V.length ≤ N * V.length := Nat.mul_le_mul_right _ hN
  by_cases h1 : q < i'
  · by_cases h2 : j' < q + N * V.length
    · exfalso
      apply hL
      refine ⟨C.take i', seg C i' j', C.drop j', c, split3 C hij' hjC, hmax, hc, hfy, ?_, ?_, ?_,
        hgood⟩
      · rw [length_seg C hij' hjC]; omega
      · rw [List.length_take]; omega
      · rw [List.length_take, length_seg C hij' hjC]; omega
    · right
      have := hfw i' (q + N * V.length) (by omega) (by omega) le_rfl le_rfl (by omega)
      exact ⟨by omega, S71.fracPower_infix hfy (seg_sub C hi' (by omega))⟩
  · by_cases h2 : j' < q + N * V.length
    · left
      have := hfw q j' le_rfl (by omega) (by omega) (by omega) le_rfl
      exact ⟨by omega, S71.fracPower_infix hfy (seg_sub C (by omega) hj')⟩
    · exfalso
      have := hfw q (q + N * V.length) le_rfl (by omega) le_rfl (by omega) (by omega)
      omega

end FlankP

end GapMid

end BurnsideOdd
