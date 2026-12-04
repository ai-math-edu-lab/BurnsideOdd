import BurnsideOdd.Prop719
import BurnsideOdd.CtxDecideB

namespace BurnsideOdd

namespace P719

set_option linter.unusedSectionVars false

section CanR

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {A : List α}

theorem canR_self_of_nil (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tie : ℕ → Bool) (A : List α)
    (h : C.canCfgW θ lam m tie A = []) : C.canR θ lam m tie A = A := by
  rw [RankCtx.canR_eq, h]
  exact TState.ofWord_word C θ A

end CanR

end P719

end BurnsideOdd
