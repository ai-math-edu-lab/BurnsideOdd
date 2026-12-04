import BurnsideOdd.NoFar

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.style.haveILetI false

namespace BurnsideOdd

namespace RunCls

open RankCtx Ind S71 S71b S71c L510 GapMid L718

section Lists

variable {α : Type*}

theorem pat_at {C U W Y w₀ X₁ : List α} (hY : Y = w₀ ++ X₁) {K i j : ℕ} (hij : i + j ≤ K)
    (hC : C = U ++ Pat Y w₀ K ++ W) :
    S71d.seg C (U.length + i * Y.length) (U.length + i * Y.length + (Pat Y w₀ j).length) =
      Pat Y w₀ j := by
  have e : ∃ T', C = (U ++ GapMid.pw Y i) ++ Pat Y w₀ j ++ T' := by
    rw [pat_suf Y w₀ (show i ≤ K by omega)] at hC
    rcases Nat.lt_or_ge j (K - i) with h | h
    · rw [pat_pre hY h] at hC
      exact ⟨X₁ ++ Pat Y w₀ (K - i - j - 1) ++ W, by rw [hC]; simp only [List.append_assoc]⟩
    · have h' : K - i = j := by omega
      rw [h'] at hC
      exact ⟨W, by rw [hC]; simp only [List.append_assoc]⟩
  obtain ⟨T', hT'⟩ := e
  have := GapMid.seg_eq hT'
  rwa [List.length_append, GapMid.length_pw] at this

theorem seg_pre_eq {A X L₀ : List α} (hA : L₀ <+: A) (hX : L₀ <+: X) {i j : ℕ}
    (hj : j ≤ L₀.length) : S71d.seg A i j = S71d.seg X i j := by
  obtain ⟨A₁, rfl⟩ := hA
  obtain ⟨X₁, rfl⟩ := hX
  unfold S71d.seg
  rw [List.take_append_of_le_length hj, List.take_append_of_le_length hj]

end Lists

end RunCls

end BurnsideOdd
