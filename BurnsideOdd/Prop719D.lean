import BurnsideOdd.Prop719C

namespace BurnsideOdd

namespace P719

set_option linter.unusedSectionVars false

section Concrete

open Ind S71d

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

def CanEqAt (κ : ℚ) : Prop :=
  ∀ Z : Wd m, Z ∈ S47.SCan (RankR.ctxR T) κ →
    (RankR.rankData T tieW dec).can Z = RankR.canRw T tieW Z

theorem gapClause_at (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) {κ : ℚ}
    (hκ : κ + 7 * (τ : ℚ) + 4 ≤ n) (hEq : CanEqAt T tieW dec κ) {A'' E B'' M : Wd m}
    (hE : FreeMod n T.Rel τ k E) (hZ : A'' ++ E ++ B'' ∈ S47.SCan (RankR.ctxR T) κ)
    (hc : (RankR.rankData T tieW dec).can (A'' ++ E ++ B'') = A'' ++ M ++ B'') :
    (RankR.rankData T tieW dec).can (A'' ++ E ++ B'') = A'' ++ E ++ B'' := by
  have hC := (RankR.hyps T (by omega) (by omega) (by omega)).1
  rw [hEq _ hZ] at hc ⊢
  unfold RankR.canRw at hc ⊢
  exact gapClause_canR hC (S71c.rootNotInv_ctxR T (by omega) hC)
    (RankR.wordHyp_of_bounded T (by omega) hκ hZ) rfl (short_of_freeMod T (by omega) (by omega) hE)
    (by show 1 ≤ τ; omega) (by show 2 * (τ + τ + 1) + τ ≤ 5 * τ + 3; omega) _ hc

theorem Can_sub_lam_H (H : Sec6.Hyp (RankR.ctx6 T tieW)) :
    (RankR.rankData T tieW dec).Can ⊆ S47.SCan (RankR.ctxR T) ((n : ℚ) / 2 + 3 * (τ : ℚ) + 1) := by
  rw [RankR.Can_eq_range T tieW dec H]
  rintro _ ⟨X, rfl⟩
  obtain ⟨hX1, -⟩ := H.lamForm_spec X
  exact H.lem519 _ (H.lam_mu hX1)

end Concrete

end P719

end BurnsideOdd
