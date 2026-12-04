import BurnsideOdd.CertI

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

open GapMid S71c

section Tower3

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

abbrev LiveT (X : Wd m) : ℕ → Prop :=
  LiveR (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X) X

theorem pt_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : pt l i ∈ l := by
  simp only [pt, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

end Tower3

end CertM

end BurnsideOdd
