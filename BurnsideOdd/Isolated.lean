import BurnsideOdd.Between

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α}

def Sep (C : RankCtx α) (G : List α) : Prop :=
  ∃ w b, b ∈ C.Root ∧ FracPower b w ∧ w <:+: G ∧ C.S * b.length ≤ w.length

theorem Axioms.sep_ne_nil (hC : C.Axioms) (hS1 : 1 ≤ C.S) {G : List α} (h : C.Sep G) :
    G ≠ [] := by
  obtain ⟨w, b, hb, -, hwG, hlen⟩ := h
  have hbl := (hC.root_primitive b hb).length_pos
  intro hG
  rw [hG] at hwG
  have h1 := hwG.length_le
  rw [List.length_nil] at h1
  have h2 : b.length ≤ C.S * b.length := Nat.le_mul_of_pos_left _ hS1
  omega

end RankCtx

end BurnsideOdd
