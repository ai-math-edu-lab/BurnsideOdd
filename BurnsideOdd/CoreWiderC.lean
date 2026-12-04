import BurnsideOdd.CoreWiderB
import BurnsideOdd.CoreWiderA

namespace BurnsideOdd.CoreWider

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem thick_max_right (hC : (ctxR T).Axioms) (hτ : 2 ≤ τ)
    {V a₀ a₁ G c : Wd m} {kr mm : ℕ} (data : R78Data T V a₀ a₁ G kr mm) (thick : τ+1 ≤ mm)
    (hG : G ≠ []) (hc : c ∈ (ctxR T).Root) (hp : FracPower c (w0 a₀ a₁ mm ++ G.take 1)) :
    False := by
  have hpow : GapMid.pw (a₀++a₁) ((ctxR T).τ + 1) <:+: w0 a₀ a₁ mm ++ G.take 1 := by
    rw [ctxR_τ]
    exact (pw_infix_of_le (a₀++a₁) thick a₀).trans (List.prefix_append _ _).isInfix
  obtain ⟨k', hk⟩ := LeftEntry.root_of_pow_succ hC (by rw [ctxR_τ]; exact hτ) data.1 hc hp hpow
  have hpa : FracPower (a₀++a₁) (w0 a₀ a₁ mm ++ G.take 1) := by
    rw [hk]; exact S71b.fracPower_rotate (hC.root_primitive _ hc).length_pos hp k'
  rcases data.2.2.2.2 with h0 | hmax
  · exact hG h0
  · have := (hmax.2 [] (G.take 1) List.nil_suffix (List.take_prefix _ _)
      (by simpa using hpa)).2
    cases G with
    | nil => exact hG rfl
    | cons x t => simp at this

theorem thick_max_left (hC : (ctxR T).Axioms) (hτ : 2 ≤ τ)
    {V a₀ a₁ G c : Wd m} {kr mm : ℕ} (data : R78Data T V a₀ a₁ G kr mm) (thick : τ+1 ≤ mm)
    (hG : G ≠ []) (hc : c ∈ (ctxR T).Root)
    (hp : FracPower c (G.drop (G.length - 1) ++ w0 a₀ a₁ mm)) : False := by
  have hpow : GapMid.pw (a₀++a₁) ((ctxR T).τ + 1) <:+: G.drop (G.length - 1) ++ w0 a₀ a₁ mm := by
    rw [ctxR_τ]
    exact (pw_infix_of_le (a₀++a₁) thick a₀).trans (List.suffix_append _ _).isInfix
  obtain ⟨k', hk⟩ := LeftEntry.root_of_pow_succ hC (by rw [ctxR_τ]; exact hτ) data.1 hc hp hpow
  have hpa : FracPower (a₀++a₁) (G.drop (G.length - 1) ++ w0 a₀ a₁ mm) := by
    rw [hk]; exact S71b.fracPower_rotate (hC.root_primitive _ hc).length_pos hp k'
  rcases data.2.2.2.2 with h0 | hmax
  · exact hG h0
  · have := (hmax.2 (G.drop (G.length - 1)) [] (List.drop_suffix _ _) (List.nil_prefix)
      (by simpa using hpa)).1
    have l := congrArg List.length this
    rw [List.length_drop, List.length_nil] at l
    have : 0 < G.length := List.length_pos_of_ne_nil hG
    omega

end BurnsideOdd.CoreWider
