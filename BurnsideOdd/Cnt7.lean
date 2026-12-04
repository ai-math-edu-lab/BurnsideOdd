import BurnsideOdd.SideQD
import BurnsideOdd.FloorWideB
import BurnsideOdd.Sh719

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Cnt7

open RankCtx Ind S71 S71b S71c S71d L510 GapMid

section Left

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

theorem noY (hT : T.toTower.RelSpecUpTo k) (hodd : n % 2 = 1) (hτ : 5 ≤ τ)
    (hn : 36 * τ + 17 ≤ n) {L R R' : Wd m}
    (hX : L ++ R ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    (hA : L ++ R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can)
    (ht : 0 < (turnedX T (L ++ R)).length)
    (hu : ∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) (L ++ R) ((turnedX T (L ++ R)).getD 0 0) o ∧
      (turnedX T (L ++ R)).getD 0 0 + o.length < L.length)
    (transfer : ∀ (kind : Bool) (seq σ : List ℕ),
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L ++ R)).Cand (RankR.ctxR T) (RankR.thr n τ)
        RankR.mSeq kind seq σ → seq[0]? = some ((turnedX T (L ++ R)).getD 0 0) →
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (L ++ R')).Cand (RankR.ctxR T)
        (RankR.thr n τ) RankR.mSeq kind seq σ)
    {y : ℕ} (hy : succOf ((turnedX T (L ++ R)).getD 0 0) (labsX T (L ++ R)) = some y)
    (hend : EndIn (RankR.ctxR T) (5 * τ + 3) (L ++ R) L y) : False := by
  classical
  let _ := RankR.fbOrd m
  have hκ : ((n : ℚ) - ((11*τ+6 : ℕ) : ℚ)) + ((7*τ+4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  have HX := wordHyp_Z T hτ hκ hX
  obtain ⟨HA, fixed⟩ := FloorWide.W.N37.W.N37.S.GapMid.canon_data T dec hT hodd hτ hn hA
  have turned : (turnedX T (L ++ R)).getD 0 0 ∈ turnedX T (L ++ R) := by
    rw [CanAlt.getD_lt _ ht]; exact List.getElem_mem ht
  obtain ⟨u,⟨P,S,occ,pos⟩,lt⟩ := hu
  obtain ⟨S',occ'⟩ := L519.longOcc_common_prefix (R' := R') occ (by omega)
  have K := RankR.ctxR_std T (by omega) (by omega)
  obtain ⟨bound,-,-⟩ := RankR.thr_ok (by omega : 4 ≤ τ) (by omega : 32*τ+14 ≤ n)
  have eq := SideQ.decision_prefix (lam := RankR.thr n τ) (μ := RankR.mSeq) K
    (by rw [RankR.ctxR_S,RankR.ctxR_τ]) HX HA hy hend
    (by rw [RankR.ctxR_n,RankR.ctxR_S,RankR.ctxR_τ]; exact bound) transfer occ occ' pos
  have contra : (turnedX T (L ++ R)).getD 0 0 ∈ turnedX T (L ++ R') := eq.mp turned
  change turnedX T (L ++ R') = [] at fixed
  rw [fixed] at contra
  exact List.not_mem_nil contra

end Left

end Cnt7

end BurnsideOdd
