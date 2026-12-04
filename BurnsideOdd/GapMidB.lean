import BurnsideOdd.GapMid

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open Ind S71d

section Budgets

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem side_noPow (hC : (RankR.ctxR T).Axioms) {D S a : Wd m} (hD : (RankR.ctxR T).Side D)
    (hS : S <:+: D) (ha : a ∈ (RankR.ctxR T).Root) : ¬ pw a τ <:+: S :=
  fun h => hC.side_runs D hD a ha (h.trans hS)

theorem root_cycl {a : Wd m} (ha : a ∈ (RankR.ctxR T).Root) :
    (List.replicate n a).flatten ∈ T.toTower.Cycl k := by
  rw [RankR.mem_root] at ha
  unfold RankR.relDef at ha
  split_ifs at ha
  · obtain ⟨x, -, hc, -⟩ := ha; exact hc
  · obtain ⟨x, -, hc, -⟩ := ha; exact hc
  · obtain ⟨x, -, hc, -⟩ := ha; exact hc

theorem E_noPow (hk : 1 ≤ k) (hn : 1 ≤ n) (hC : (RankR.ctxR T).Axioms) {E a : Wd m}
    (hE : FreeMod n T.Rel τ k E) (ha : a ∈ (RankR.ctxR T).Root) : ¬ pw a τ <:+: E := by
  refine hE.2 a (hC.root_primitive a ha) (fun j _ hj => ?_)
  have hc := root_cycl T ha
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  exact Tower.cycl_not_rel T.toTower hn le_rfl hc hj

theorem pw_nil_free {a : Wd m} (ha : a ≠ []) (hτ : 1 ≤ τ) : ¬ pw a τ <:+: ([] : Wd m) := by
  intro h
  have h' := h.length_le
  rw [length_pw] at h'
  have : 0 < a.length := List.length_pos_of_ne_nil ha
  have : 1 * a.length ≤ τ * a.length := Nat.mul_le_mul_right _ hτ
  simp only [List.length_nil] at h'
  omega

theorem seg_empty {α : Type*} (Z : List α) {g₀ g₁ : ℕ} (h : g₁ ≤ g₀) : seg Z g₀ g₁ = [] := by
  unfold seg
  exact List.drop_eq_nil_of_le (by simp; omega)

end Budgets

section Named

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
  (dec : Wd m → Wd m → Dec10 m)

def Turned (Z P u S : Wd m) : Prop :=
  (RankR.ctxR T).LongOcc (5 * τ + 3) Z P u S ∧
    P.length ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW Z) Z

def Pre (A B A'' E B'' V a₀ a₁ X₁ : Wd m) (kr mm N : ℕ) (L₁ R₁ : Wd m) : Prop :=
  Inst T tieW dec A B A'' E B'' ∧ NonRoot T V ∧ R78Data T V a₀ a₁ X₁ kr mm ∧
    P719.mid (RankR.rankData T tieW dec) A'' E B'' = L₁ ++ pw V N ++ R₁ ∧
    ¬ LongIn T (cZ T tieW dec A'' E B'') (off T tieW dec A'' E B'' + L₁.length)
      (off T tieW dec A'' E B'' + L₁.length + N * V.length)

def SideBit (S : Wd m) : Prop := S = [] ∨ ∃ D, (RankR.ctxR T).Side D ∧ S <:+: D

end Named

end GapMid

end BurnsideOdd
