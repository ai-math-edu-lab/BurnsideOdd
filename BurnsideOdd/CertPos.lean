import BurnsideOdd.CertJ

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertP

open GapMid CertM S71c

section Defs

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def AltDecFull (X : Wd m) (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) : Prop :=
  RankR.canRw T (RankR.tieCR T) X = CanAlt.altWord X q₀ Bk (turnedX T X).length ∧
  (∀ j, j < (turnedX T X).length →
    CanAlt.BlkOK (RankR.ctxR T) (5 * τ + 3) X ((turnedX T X).getD j 0) (Bk j)) ∧
  (∀ j, j + 1 < (turnedX T X).length → ∀ P x k y S b,
    (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T)
      ((turnedX T X).getD (j + 1) 0) P x k y S b → (Bk j).q ≤ (P ++ x).length) ∧
  ((turnedX T X).length = 0 → q₀ = X.length) ∧
  (0 < (turnedX T X).length →
    (Bk ((turnedX T X).length - 1)).q = X.length ∧
    ∀ P x k y S b,
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) ((turnedX T X).getD 0 0)
        P x k y S b →
      q₀ ≤ (P ++ x).length ∧ ∃ D₁, (RankR.ctxR T).Side D₁ ∧ X.take q₀ ++ D₁ = P)

def remPos (X : Wd m) (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) (j : ℕ) : ℕ :=
  (CanAlt.altWord X q₀ Bk j).length + (Bk j).D.length

end Defs

section Basic

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem AltDecFull.toAltDec {X : Wd m} {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (h : AltDecFull T X q₀ Bk) : AltDec T X q₀ Bk := ⟨h.1, h.2.1⟩

theorem getD_lt_getD {σ : List ℕ} (hs : σ.Pairwise (· < ·)) {i i' : ℕ} (h : i < i')
    (h' : i' < σ.length) : σ.getD i 0 < σ.getD i' 0 := by
  rw [CanAlt.getD_lt σ (by omega), CanAlt.getD_lt σ h']
  exact List.pairwise_iff_getElem.mp hs i i' (by omega) h' h

theorem getD_mem {σ : List ℕ} {i : ℕ} (h : i < σ.length) : σ.getD i 0 ∈ σ := by
  rw [CanAlt.getD_lt σ h]; exact List.getElem_mem h

theorem mem_getD {σ : List ℕ} {c : ℕ} (h : c ∈ σ) : ∃ i, i < σ.length ∧ σ.getD i 0 = c := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, hi, by rw [CanAlt.getD_lt σ hi, e]⟩

end Basic

section Pos

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem img_prefix (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)}
    (hA : AltDecFull T X q₀ Bk) (ht : 0 < (turnedX T X).length) {E : ℕ ≃ ℕ}
    (H : Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X) E
      (LiveT T X)) {a : ℕ} (hl : LiveT T X a) (ha : a < q₀) : E a = a := by
  have K : TC.Std (RankR.ctxR T) := ⟨hC, HX.S_pos, HX.S_le, HX.τ_le⟩
  have hs := TState.ofWord_invG hC HX
  have hnd := TState.ofWord_nodup hC HX
  have hsort := TState.ofWord_sorted hC HX
  have hσs : (turnedX T X).Pairwise (· < ·) := canCfgW_sorted hC HX _ _ _
  have hu0l : (turnedX T X).getD 0 0 ∈ (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels :=
    mem_labels_of_canCfg (getD_mem ht)
  obtain ⟨P, x, k, y, S, b, ho⟩ := TState.occ_exists hs hu0l
  obtain ⟨hPl, -⟩ := TState.ofWord_occ hC HX ho
  obtain ⟨-, hq⟩ := hA.2.2.2.2 ht
  obtain ⟨hq1, D₁, -, hD⟩ := hq P x k y S b ho
  have hX := TState.occ_word ho
  rw [TState.ofWord_word] at hX
  have lX := congrArg List.length hX
  have lD := congrArg List.length hD
  simp only [List.length_append, List.length_take] at lX lD hq1
  have hq0 : q₀ ≤ P.length := by omega
  have hall : ∀ c ∈ turnedX T X, a < c := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_getD hc
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; omega
    · have := getD_lt_getD hσs h0 hi; omega
  have haσ : a ∉ turnedX T X := fun h => absurd (hall a h) (lt_irrefl a)
  obtain ⟨P0, x0, k0, y0, S0, b0, ho0⟩ := TState.occ_exists hs (H.mem a hl).1
  obtain ⟨hP0, -⟩ := TState.ofWord_occ hC HX ho0
  obtain ⟨y', S', b', hf, -⟩ := run_keep_left_occ K (turnedX T X) _ hs hnd hsort hall ho0
  rw [H.pos a hl haσ _ _ _ _ _ _ hf, hP0]

end Pos

end CertP

end BurnsideOdd
