import BurnsideOdd.RankR
import BurnsideOdd.Seam69

namespace BurnsideOdd

namespace Seam69

open RankR Ind Classical S47 S47h S47i

variable {m n τ k : ℕ}

theorem kapEQ_eq (n τ : ℕ) : kapEQ n τ = (n : ℚ) / 2 + 6 * (τ : ℚ) + 2 := by
  unfold kapEQ; ring

theorem pathBase_of_pBase (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) {E F : Wd m}
    (h : PBase (ctxR T) E F) : (ctx6 T tieW).PathBase E F := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨q, hq, ht⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨trivial, trivial, q, hq, ht⟩

theorem desc_of_descG (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool) {E F : Wd m}
    (h : DescG (ctxR T) E F) : Sec6.Desc (ctx6 T tieW) E F := by
  obtain ⟨V, hV, h1, h2⟩ := h
  exact ⟨V, hV, pathBase_of_pBase T tieW h1, pathBase_of_pBase T tieW h2⟩

theorem srun_prod (T : TowerFull m n τ 0 (k : ℕ∞)) (hτ : 2 ≤ τ) (hn : 34 * τ + 14 ≤ n)
    {A D : Wd m} (hA : A ∈ S47.SCan (ctxR T) (kapEQ n τ))
    (hD : D ∈ S47.SCan (ctxR T) (kapEQ n τ)) :
    ∃ kr, SRun (ctxR T) (kapEQ n τ) (4 * τ) true (T.can k (A ++ D)) (prodR T A D) kr := by
  have hn' : (34 * (τ : ℚ) + 14) ≤ n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  obtain ⟨A₁, D₃, C₁, h1, -, -, -, hR, -, -⟩ := (setData T (D0 T)).lemma_4_70_tower (k + 1)
    (by omega) (sub_cast k) hτ (by omega) (relSpec0 T) (κ := kapEQ n τ)
    (by unfold kapEQ; linarith) (by unfold kapEQ; push_cast; linarith) hA hD
  obtain ⟨kr, hkr⟩ := SRun.ofRunS (C := ctxR T) (show 2 * τ + 1 ≤ 4 * τ by omega) hR
  refine ⟨kr, ?_⟩
  have e : A₁ ++ ([] ++ D₃) ++ C₁ = T.can k (A ++ D) := by
    rw [List.nil_append, ← h1]
    show (setData T (D0 T)).can (k + 1 - 1) (A ++ D) = T.can k (A ++ D)
    rw [Nat.add_sub_cancel, setData_can_of_le T (D0 T) le_rfl]
  rw [e] at hkr
  exact hkr

end Seam69

end BurnsideOdd
