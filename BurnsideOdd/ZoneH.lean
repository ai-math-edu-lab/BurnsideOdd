import BurnsideOdd.ZoneG
import BurnsideOdd.CertT
import BurnsideOdd.CertRegB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

theorem pt_le_pt {l : List ℕ} (hs : l.Pairwise (· < ·)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < l.length) : pt l i ≤ pt l j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · rw [S71c.pt_eq (by omega), S71c.pt_eq hj]
    exact (List.pairwise_iff_getElem.mp hs i j (by omega) hj h).le

section SideE

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem endIn_of_occ {X L : Wd m} {x : ℕ} {o : Wd m}
    (ho : OccAt (RankR.ctxR T) (5 * τ + 3) X x o) (h : x + o.length < L.length) :
    EndIn (RankR.ctxR T) (5 * τ + 3) X L x := by
  obtain ⟨P, S, hl, hP⟩ := ho
  have e : X.take x = P := by
    rw [← hP, hl.1, List.append_assoc]; exact List.take_left
  exact ⟨o, S, by rw [e]; exact hl, h⟩

end SideE

end GapMid

end BurnsideOdd
