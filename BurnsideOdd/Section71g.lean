import BurnsideOdd.Section71f

namespace BurnsideOdd

namespace S71c

variable {α : Type*}

open S71 S71b

section Named7

variable {C : RankCtx α}

def Left712At (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (lo hi : ℕ) (X : List α) (N₀ : ℕ) :
    Prop :=
  ∀ (L M u R Suf : List α), C.WordHyp θ (L ++ M ++ u ++ R) →
    C.LongOcc θ (L ++ M ++ u ++ R) (L ++ M) u R →
    (∃ a ∈ C.Root, FracPower a u ∧ lo * a.length < 2 * u.length ∧ 2 * u.length < hi * a.length) →
    (List.replicate N₀ X).flatten ++ Suf = M ++ u → LeftContext C θ lam m lo hi L M u R

end Named7

section Decide7

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool}

def LeftEnd7 (X W : List α) (s a l : ℕ) : Prop :=
  ∃ Suf, (List.replicate 7 X).flatten ++ Suf = win W s (a + l - s)

def RightEnd7 (X W : List α) (s a e : ℕ) : Prop :=
  ∃ x0, a ≤ x0 ∧ s ≤ x0 ∧ x0 + 7 * X.length = e ∧
    win W x0 (7 * X.length) = (List.replicate 7 X).flatten

end Decide7

end S71c

end BurnsideOdd
