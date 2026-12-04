import BurnsideOdd.GapLongE
import BurnsideOdd.GapStructD
import BurnsideOdd.GapLongC
import BurnsideOdd.Final5
import BurnsideOdd.Prop719ActF
import BurnsideOdd.Rank2V

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section CoverDef

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def Cover (W Y u : Wd m) (p K : ℕ) : Prop :=
  ∃ (Pre Post : Wd m) (Nw : ℕ) (kind : Bool) (seq σ : List ℕ),
    W = Pre ++ pw Y Nw ++ Post ∧ Primitive Y ∧ Y ∉ (RankR.ctxR T).Root ∧
    Pre.length < p ∧ p + K * Y.length + u.length < Pre.length + Nw * Y.length ∧
    (∀ s, s ≤ K → OccAt (RankR.ctxR T) (5 * τ + 3) W (p + s * Y.length) u) ∧
    (RankR.ctxR T).WordHyp (5 * τ + 3) W ∧
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) W).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
      kind seq σ ∧
    pt seq 0 ≤ p ∧ p + K * Y.length ≤ pt seq (seq.length - 1) ∧
    (Pre.length < pt seq 0 →
      (RankR.ctxR T).TauFree ((W.drop Pre.length).take (pt seq 0 - Pre.length)))

end CoverDef

end GapMid

end BurnsideOdd
