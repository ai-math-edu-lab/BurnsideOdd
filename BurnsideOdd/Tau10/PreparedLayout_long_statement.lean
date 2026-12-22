import BurnsideOdd.Tau10.WindowLayout_branches

namespace BurnsideOdd.PreparedLayout

open RankR

def Short32 {α : Type*} (C : RankCtx α) (V : List α) : Prop :=
  ∀ W, FracPower V W → S47.Short C 32 W

def LongExcluded (m n : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 10 (k+2)) (w : WindowBranches.Window s),
    WindowBranches.ProductCuts w → w.passing → ¬ Short32 (ctxR s.val) w.V → False

def LongTarget : Prop :=
  ∀ {m n : ℕ}, n % 2 = 1 → 377 ≤ n → LongExcluded m n

end BurnsideOdd.PreparedLayout
