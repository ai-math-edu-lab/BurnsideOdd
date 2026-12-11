import BurnsideOdd.Tau11.SpliceEleven
import BurnsideOdd.LemH12XG

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid Shifts12
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

theorem four_head_outside (hn : 412 ≤ n) {W Pre V Post u G D Rest : Wd m}
    {p M : ℕ} {kind : Bool} {seq σ : List ℕ}
    (hW : W = Pre ++ GapMid.pw V 11 ++ Post) (prim : Primitive V)
    (fam : Fam T W Pre.length (Pre.length+11*V.length) V.length p M u) (size : 5 ≤ M)
    (all : AllSh T W Pre.length 11 V.length p M) (wg : W = G++D++Rest) (free : (C).Side D)
    (cut : G.length ≤ Pre.length) (H : (C).WordHyp 58 W)
    (cand : (TState.ofWord C 58 W).Cand C (RankR.thr n 11) RankR.mSeq kind seq σ)
    (start : pt seq 0 ≤ G.length+D.length) (covers : p+3*V.length ≤ pt seq (seq.length-1)) :
    pt seq 0 ≤ Pre.length := by
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have head := get_pt (l := seq) (show 0 < seq.length by have := cand.common.two; omega)
  have last := get_pt (l := seq) (show seq.length-1 < seq.length by have := cand.common.two; omega)
  have eLast : seq.getLast? = some (pt seq (seq.length-1)) := by
    rwa [List.getLast?_eq_getElem?]
  have o : OccAt C 58 W p u := by simpa using fam.2.2 0 (by omega)
  obtain ⟨w,ow⟩ := OccAt.of_label ax H (cand.common.consecutive.subset (List.mem_of_getElem? head))
  have before := first_le_shift T ax wg free (cut.trans fam.1.le) start o ow
  have μ := Nat.mul_le_mul_right V.length (show 4 ≤ M-1 by omega)
  have endp := fam.2.1
  by_contra! inside
  have eq : pt seq 0 = p := by
    by_contra ne
    have edge := ow.lt_end ax (show (C).τ+1 ≤ 58 by change 12 ≤ 58; decide) o (lt_of_le_of_ne before ne)
    obtain ⟨j,_,hj⟩ := all _ _ ow inside (by omega)
    omega
  have no := Splice11.noReach3_ctxR T (by decide) hn prim W Pre Post u 11 p kind seq σ hW
    H o fam.1 (by omega) cand (eq ▸ head) _ eLast
  omega

end BurnsideOdd.CountEleven
