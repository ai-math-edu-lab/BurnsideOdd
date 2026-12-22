import BurnsideOdd.Prop520WordB

namespace BurnsideOdd

variable {α ι : Type*}

section Words

variable {C : RankCtx α} {θ : ℕ} {A : List α}

theorem RankCtx.side_nil_of_long (hC : C.Axioms) (H : C.WordHyp θ A) {P u S : List α}
    (h : C.LongOcc θ A P u S) : ∃ B, (TState.ofWord C θ A).Side C [] P.length u B := by
  obtain ⟨-, x, k, y, b, hu, ho⟩ := TState.ofWord_occ_of_long hC H h
  refine ⟨b.length, ?_⟩
  rw [TState.side_of_not_mem (by simp)]
  exact ⟨P, x, k, y, S, b, ho, hu, rfl⟩

end Words

end BurnsideOdd
