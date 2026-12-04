import BurnsideOdd.GapLongE

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section Span

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem cand_contig {C : Wd m} (hC : (RankR.ctxR T).Axioms)
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) C) {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) C).Cand (RankR.ctxR T) (RankR.thr n τ)
      RankR.mSeq kind seq σ)
    {x i j : ℕ} (hx : x ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) C).labels)
    (hi : i < seq.length) (hj : j < seq.length) (hix : pt seq i ≤ x) (hxj : x ≤ pt seq j) :
    ∃ l, l < seq.length ∧ pt seq l = x := by
  have hs := TState.ofWord_sorted hC H
  obtain ⟨A, B, hAB⟩ := hc.common.consecutive
  rw [← hAB] at hs hx
  rw [List.pairwise_append, List.pairwise_append] at hs
  obtain ⟨⟨-, -, hAs⟩, -, hASB⟩ := hs
  have hpi : pt seq i ∈ seq := pt_mem hi
  have hpj : pt seq j ∈ seq := pt_mem hj
  rcases List.mem_append.mp hx with hx' | hxB
  · rcases List.mem_append.mp hx' with hxA | hxs
    · exfalso
      have := hAs x hxA (pt seq i) hpi
      omega
    · obtain ⟨l, hl, hle⟩ := List.mem_iff_getElem.mp hxs
      exact ⟨l, hl, by rw [pt_eq hl]; exact hle⟩
  · exfalso
    have := hASB (pt seq j) (List.mem_append_right _ hpj) x hxB
    omega

end Span

end GapMid

end BurnsideOdd
