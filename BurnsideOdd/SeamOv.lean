import BurnsideOdd.RightXD
import Batteries.Tactic.OpenPrivate

namespace BurnsideOdd.SeamOv

open RankCtx Ind GapMid S71 S71b S71c L718 RunCls

private theorem no_left_tail {m n τ k : ℕ} {T : TowerFull m n τ 0 (k : ℕ∞)}
    (hC : (RankR.ctxR T).Axioms) (hτ : 4 ≤ τ) {V a₀ a₁ X c ρ : Wd m} {kr : ℕ}
    (hV : Primitive V) (hR : R78Data T V a₀ a₁ X kr τ)
    (hc : c ∈ (RankR.ctxR T).Root) (hρ : FracPower c ρ) :
    ¬ ((a₁ ++ a₀) ++ (a₁ ++ a₀) ++ X ++ w0 a₀ a₁ τ <:+: ρ) := by
  have hp := hC.root_primitive _ hR.1
  have hY := S71.primitive_rotate hV kr
  rw [hR.2.2.2.1] at hY
  have noPow (b : Wd m) (hb : b ∈ (RankR.ctxR T).Root) (j : ℕ) :
      ¬ (List.replicate τ b).flatten <:+: c.rotate j := by
    simpa only [RankR.ctxR_τ] using hC.cor_4_6 _ hb _ (hC.root_rotate _ hc j)
  by_cases hx : X = []
  · subst X
    simp only [List.append_nil] at hY ⊢
    have hb := hC.root_rotate _ hR.1 a₀.length
    rw [List.rotate_append_length_eq] at hb
    exact tail_left hp hR.2.1 hY hτ le_rfl (hC.root_primitive _ hc) (noPow _ hb) hρ
  · exact lemma_7_6_3_list hp hR.2.1 (by omega) le_rfl hx (hR.2.2.2.2.resolve_left hx)
      hY (noPow _ hR.1) hρ

end BurnsideOdd.SeamOv
