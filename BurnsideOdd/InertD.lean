import BurnsideOdd.InertC
import BurnsideOdd.NoFarB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace Inert

open RankCtx Ind S71 S71b S71c L510 GapMid L718 RunCls

section Ctx

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem inertOcc_ctxR (hn : 32 * τ + 14 ≤ n) {v : Wd m}
    (h : ∀ c ∈ (RankR.ctxR T).Root, FracPower c v → v.length ≤ (7 * τ + 4) * c.length) :
    InertOcc (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq v := by
  intro c hc hfc j
  have hv := h c hc hfc
  rw [RankR.ctxR_S, RankR.ctxR_τ, RankR.ctxR_n]
  have hthr : RankR.thr n τ (RankR.mSeq j) ≤ 2 * n - (22 * τ + 10) := by
    unfold RankR.thr; split_ifs <;> omega
  obtain ⟨d, hd⟩ : ∃ d, 2 * n = 22 * τ + 10 + d := ⟨2 * n - (22 * τ + 10), by omega⟩
  have h1 : RankR.thr n τ (RankR.mSeq j) * c.length ≤ d * c.length :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * (n * c.length) = 22 * (τ * c.length) + 10 * c.length + d * c.length := by
    have e : 2 * (n * c.length) = (2 * n) * c.length := by ring
    rw [e, hd]; ring
  have h4 : (3 * τ + τ + 1) * c.length = 4 * (τ * c.length) + c.length := by ring
  have h5 : (7 * τ + 4) * c.length = 7 * (τ * c.length) + 4 * c.length := by ring
  omega

end Ctx

end Inert

end BurnsideOdd
