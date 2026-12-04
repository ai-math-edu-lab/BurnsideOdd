import BurnsideOdd.CertK

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

open GapMid S71c

theorem le_pt_last {l : List ℕ} (hs : l.Pairwise (· < ·)) {x : ℕ} (hx : x ∈ l) :
    x ≤ pt l (l.length - 1) := by
  have hne : 0 < l.length := List.length_pos_of_mem hx
  have h : l.getLast? = some (pt l (l.length - 1)) := by
    rw [List.getLast?_eq_getElem?]
    simp only [pt]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  exact le_last_of_sorted hs h hx

theorem pt_zero_of_prefix {M l : List ℕ} {E : ℕ ≃ ℕ} {a : ℕ} (hM : M[0]? = some a)
    (hp : M.map E <+: l) : pt l 0 = E a := by
  obtain ⟨t, rfl⟩ := hp
  have hlen : 0 < (M.map E).length := by
    simpa using (List.getElem?_eq_some_iff.mp hM).1
  simp only [pt]
  rw [List.getElem?_append_left hlen]
  simp [List.getElem?_map, hM]

end CertM

end BurnsideOdd
