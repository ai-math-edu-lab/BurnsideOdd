import BurnsideOdd.GapStruct

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 CanAlt

theorem wseg_eq_seg {α : Type*} (W : List α) {p q : ℕ} (h : p ≤ q) : wseg W p q = seg W p q := by
  unfold wseg seg
  rw [List.drop_take]

section Gap

variable {α : Type*}

def keptR (b : Blk α) : ℕ := min (b.ℓ - b.D.length) b.v.length

theorem kept_split' (b : Blk α) (h : b.D.length ≤ b.ℓ) :
    (b.D ++ b.v ++ b.E).take b.ℓ = b.D ++ b.v.take (keptR b) ++
      b.E.take (b.ℓ - b.D.length - b.v.length) := kept_split b.D b.v b.E h

theorem wseg_zero (X : List α) (q₀ : ℕ) : wseg X 0 q₀ = X.take q₀ := by
  simp [wseg]

theorem alt_gap (X : List α) (q₀ : ℕ) (Bk : ℕ → Blk α) {t J : ℕ} (hJ : J ≤ t)
    (hD : ∀ j, j < t → (Bk j).D.length ≤ (Bk j).ℓ) :
    ∃ (U Sx Dx Rest : List α) (pp qq : ℕ),
      altWord X q₀ Bk t = U ++ (Sx ++ wseg X pp qq ++ Dx) ++ Rest ∧
      (J = 0 → U = [] ∧ Sx = [] ∧ pp = 0 ∧ qq = q₀) ∧
      (0 < J → U = altWord X q₀ Bk (J - 1) ++ (Bk (J - 1)).D ++
          (Bk (J - 1)).v.take (keptR (Bk (J - 1))) ∧
        Sx = (Bk (J - 1)).E.take ((Bk (J - 1)).ℓ - (Bk (J - 1)).D.length - (Bk (J - 1)).v.length) ∧
        pp = (Bk (J - 1)).p ∧ qq = (Bk (J - 1)).q) ∧
      (J < t → Dx = (Bk J).D ∧
        (U ++ (Sx ++ wseg X pp qq ++ Dx)).length = (altWord X q₀ Bk J).length + (Bk J).D.length ∧
        ∃ Rest', Rest = (Bk J).v.take (keptR (Bk J)) ++ Rest') ∧
      (J = t → Dx = [] ∧ Rest = []) := by
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
  · subst hJ0
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      refine ⟨[], [], [], [], 0, q₀, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => ⟨rfl, rfl⟩⟩
      simp [altWord, wseg_zero]
    · have hs := altWord_split X q₀ Bk ht
      rw [show (altWord X q₀ Bk 0) = X.take q₀ by simp [altWord]] at hs
      have hk := kept_split' (Bk 0) (hD 0 ht)
      refine ⟨[], [], (Bk 0).D, (Bk 0).v.take (keptR (Bk 0)) ++
        ((Bk 0).E.take ((Bk 0).ℓ - (Bk 0).D.length - (Bk 0).v.length) ++ wseg X (Bk 0).p (Bk 0).q ++
          ((List.range (t - (0 + 1))).map (fun r => (Bk (0 + 1 + r)).word X)).flatten), 0, q₀,
        ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => absurd h (lt_irrefl 0), fun _ => ⟨rfl, ?_,
        _, rfl⟩, fun h => by omega⟩
      · rw [hs, Blk.word, hk, wseg_zero]; simp only [List.append_assoc, List.nil_append]
      · simp [altWord, wseg_zero]
  · obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 := ⟨J - 1, by omega⟩
    have hi : i < t := by omega
    have hk := kept_split' (Bk i) (hD i hi)
    simp only [Nat.add_sub_cancel]
    rcases Nat.lt_or_ge (i + 1) t with hlt | hge
    · obtain ⟨rest, hrest⟩ := altWord_two X q₀ Bk hlt
      have hk2 := kept_split' (Bk (i + 1)) (hD (i + 1) hlt)
      refine ⟨altWord X q₀ Bk i ++ (Bk i).D ++ (Bk i).v.take (keptR (Bk i)),
        (Bk i).E.take ((Bk i).ℓ - (Bk i).D.length - (Bk i).v.length), (Bk (i + 1)).D,
        (Bk (i + 1)).v.take (keptR (Bk (i + 1))) ++
          ((Bk (i + 1)).E.take ((Bk (i + 1)).ℓ - (Bk (i + 1)).D.length - (Bk (i + 1)).v.length) ++
            wseg X (Bk (i + 1)).p (Bk (i + 1)).q ++ rest), (Bk i).p, (Bk i).q, ?_,
        fun h => by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, ?_, _, rfl⟩,
        fun h => by omega⟩
      · rw [hrest, hk, hk2]; simp only [List.append_assoc]
      · rw [altWord_succ, Blk.word, hk]; simp only [List.length_append]; omega
    · have ht : i + 1 = t := by omega
      subst ht
      have hs := altWord_split X q₀ Bk (show i < i + 1 by omega)
      rw [show i + 1 - (i + 1) = 0 by omega] at hs
      refine ⟨altWord X q₀ Bk i ++ (Bk i).D ++ (Bk i).v.take (keptR (Bk i)),
        (Bk i).E.take ((Bk i).ℓ - (Bk i).D.length - (Bk i).v.length), [], [], (Bk i).p, (Bk i).q,
        ?_, fun h => by omega, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun h => by omega,
        fun _ => ⟨rfl, rfl⟩⟩
      rw [hs, Blk.word, hk]; simp

end Gap

end GapMid

end BurnsideOdd
