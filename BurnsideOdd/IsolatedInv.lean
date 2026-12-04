import BurnsideOdd.Isolated

namespace BurnsideOdd

variable {α ι : Type*}

theorem flat_cons_assoc (pre g u G : List α) (ℓ : ι) (t : List (ι × List α × List α)) :
    (pre ++ g) ++ u ++ (G ++ flat t) = pre ++ g ++ flat ((ℓ, u, G) :: t) := by
  simp [flat, List.append_assoc]

theorem flat_cons_assoc' (pre g u G : List α) (ℓ : ι) (t : List (ι × List α × List α)) :
    (pre ++ g ++ u) ++ G ++ flat t = pre ++ g ++ flat ((ℓ, u, G) :: t) := by
  simp [flat, List.append_assoc]

end BurnsideOdd
