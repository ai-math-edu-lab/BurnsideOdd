import BurnsideOdd.CertH

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

variable {α : Type*} {C : RankCtx α}

abbrev LiveR (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (tie : ℕ → Bool) (X : List α) : ℕ → Prop :=
  Live C θ X (C.canCfgW θ lam m tie X) (C.canCfgW θ lam m tie X).length

end CertM

end BurnsideOdd
