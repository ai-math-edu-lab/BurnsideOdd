import BurnsideOdd.Threshold
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.EquivFin

namespace BurnsideOdd

def CubeFree {α : Type*} (w : List α) : Prop :=
  ∀ u : List α, u ≠ [] → ¬ (u ++ u ++ u) <:+: w

def tmWord (n : ℕ) : List Bool := (List.range n).map tm

theorem tmWord_length (n : ℕ) : (tmWord n).length = n := by
  simp [tmWord]

theorem tmWord_getElem? {n k : ℕ} (hk : k < n) : (tmWord n)[k]? = some (tm k) := by
  simp [tmWord, List.getElem?_range hk]

theorem getElem?_cube {α : Type*} (u : List α) (j : ℕ) (hj : j < 2 * u.length) :
    (u ++ u ++ u)[j]? = (u ++ u ++ u)[j + u.length]? := by
  have h1 : (u ++ u ++ u)[j]? = (u ++ u)[j]? := by
    rw [List.getElem?_append_left (by simp; omega)]
  have h2 : (u ++ u ++ u)[j + u.length]? = (u ++ u)[j]? := by
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp
  rw [h1, h2]

theorem tmWord_cubeFree (n : ℕ) : CubeFree (tmWord n) := by
  rintro u hu ⟨s, t, hst⟩
  have hp : 0 < u.length := List.length_pos_iff.mpr hu
  apply tm_overlapFree u.length s.length
  refine ⟨hp, fun j hj => ?_⟩
  have hn : s.length + 3 * u.length + t.length = n := by
    have := congrArg List.length hst
    simp [tmWord_length] at this
    omega
  have key : ∀ k, k < 3 * u.length →
      (tmWord n)[s.length + k]? = (u ++ u ++ u)[k]? := by
    intro k hk
    rw [← hst, List.append_assoc, List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp; omega)]
  have a := key j (by omega)
  have b := key (j + u.length) (by omega)
  rw [tmWord_getElem? (by omega)] at a
  rw [show s.length + (j + u.length) = s.length + j + u.length by omega,
    tmWord_getElem? (by omega)] at b
  rw [getElem?_cube u j (by omega), ← b] at a
  exact Option.some.inj a

end BurnsideOdd
