import BurnsideOdd.Cnt7

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Cnt7

open RankCtx Ind S71 S71b S71c S71d L510 GapMid Flank

section SideH5

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (dec : Wd m → Wd m → Dec10 m)

def CntB (X L : Wd m) (F : ℕ ≃ ℕ) (Lv : ℕ → Prop) (e y : ℕ) : Prop :=
  (∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) X y o ∧ y + o.length < L.length) ∧
    ((∃ a, Lv a ∧ e < F a ∧ a ≤ y) ∨ (¬ Lv y ∧ ∃ q ∈ turnedX T X, q ≤ y))

def SideB5 (X L : Wd m) (F : ℕ ≃ ℕ) (Lv : ℕ → Prop) (e : ℕ) : Prop :=
  ((∀ s : Finset ℕ, (∀ y ∈ s, CntB T X L F Lv e y) → s.card ≤ 1) ∧
    (∀ s : Finset ℕ, (∀ y ∈ s, CntB T X L F Lv e y ∧ ∃ q ∈ turnedX T X, q < y) → s.card = 0)) ∨
  (0 < (turnedX T X).length ∧ ∃ y, (turnedX T X).getD 0 0 < y ∧ ¬ Lv y ∧ y ∈ labsX T X ∧
    (∀ z, CntB T X L F Lv e z → z = (turnedX T X).getD 0 0 ∨ z = y) ∧
    ∀ x ∈ labsX T X, (∃ o, OccAt (RankR.ctxR T) (5 * τ + 3) X x o ∧ x + o.length < L.length) →
      x ≤ y)

theorem sideH5_le (hτ : 5 ≤ τ) (hn : 36 * τ + 17 ≤ n) {X L : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {F : ℕ ≃ ℕ} {Lv : ℕ → Prop} {e : ℕ} (h : SideB5 T X L F Lv e) :
    (∀ s : Finset ℕ, (∀ y ∈ s, CntB T X L F Lv e y) → s.card ≤ 2) ∧
      (∀ s : Finset ℕ, (∀ y ∈ s, CntB T X L F Lv e y ∧ ∃ q ∈ turnedX T X, q < y) →
        s.card ≤ 1) := by
  classical
  rcases h with ⟨h1, h0⟩ | ⟨ht, y, hy0, -, -, hall, -⟩
  · exact ⟨fun s hs => by have := h1 s hs; omega, fun s hs => by have := h0 s hs; omega⟩
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hκ : ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) + ((7 * τ + 4 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  have HX := wordHyp_Z T hτ hκ hX
  have hsortT : (turnedX T X).Pairwise (· < ·) :=
    canCfgW_sorted hC HX (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X)
  have first_le : ∀ q ∈ turnedX T X, (turnedX T X).getD 0 0 ≤ q := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [CanAlt.getD_lt _ hi]
    · have := CertP.getD_lt_getD (σ := turnedX T X) hsortT h hi
      rw [CanAlt.getD_lt _ hi] at this
      exact this.le
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hsub : s ⊆ {(turnedX T X).getD 0 0, y} := by
      intro z hz
      rcases hall z (hs z hz) with h | h <;> simp [h]
    have := Finset.card_le_card hsub
    have h2c : ({(turnedX T X).getD 0 0, y} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  · have hsub : s ⊆ {y} := by
      intro z hz
      rw [Finset.mem_singleton]
      obtain ⟨hz1, q, hq, hqz⟩ := hs z hz
      rcases hall z hz1 with h | h
      · have := first_le q hq; omega
      · exact h
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    exact this

end SideH5

end Cnt7

end BurnsideOdd
