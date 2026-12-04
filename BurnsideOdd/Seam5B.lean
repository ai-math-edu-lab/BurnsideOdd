import BurnsideOdd.Seam5
import BurnsideOdd.TieAgree

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Seam5

open L510 RankCtx

section Uniq

variable {α ι : Type*} {C : RankCtx α} [DecidableEq ι]

theorem side_unique (K : TC.Std C) {s : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hBs : s.Bounded C) {ρ : List ι} (hρ : ρ.Nodup) {i : ι} (hi : i ∈ s.labels)
    {z z' : List α} {B B' : ℕ} (h₁ : s.Side C ρ i z B) (h₂ : s.Side C ρ i z' B') :
    z = z' ∧ B = B' := by
  by_cases hiρ : i ∈ ρ
  · rw [TState.side_of_mem hiρ] at h₁ h₂
    obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := h₁
    obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, Q', T', ho₂, hH₂, hB₂⟩ := h₂
    obtain ⟨eQ, ex, ek, ey, eS, eb⟩ := TState.occ_unique K.ax ho ho₂
    subst eQ ex ek ey eS
    have hγ := hρ.erase i
    have hiγ : i ∉ ρ.erase i := not_mem_erase_self hρ i
    obtain ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho₀⟩ := TState.occ_exists hs hi
    obtain ⟨hbl, hlen, -, -⟩ := TState.occ_run_len K.ax K.S1 K.Sle K.τS hs hnd hγ hiγ ho₀ ho
    have hBd := hBs i hi P₀ x₀ k₀ y₀ S₀ b₀ ho₀
    have hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length := by
      rw [hbl]
      have e1 : (2 * C.S + C.τ + 1) * b₀.length =
          2 * (C.S * b₀.length) + C.τ * b₀.length + 1 * b₀.length := by ring
      have e2 : (4 * C.S + 3 * C.τ + 3) * b₀.length =
          4 * (C.S * b₀.length) + 3 * (C.τ * b₀.length) + 3 * b₀.length := by ring
      have e3 : 2 * (C.S * b₀.length + (C.τ + 1) * b₀.length) =
          2 * (C.S * b₀.length) + 2 * (C.τ * b₀.length) + 2 * b₀.length := by ring
      rw [e1]
      rw [e2] at hBd
      rw [e3] at hlen
      omega
    obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
    have hu1 : (C.τ + 1) * b.length ≤ (x ++ k ++ y).length := by
      simp only [List.length_append]; omega
    exact ⟨K.ax.hatOcc_unique hbr hfb hu1 hμ hH hH₂, by rw [hB, hB₂, eb]⟩
  · rw [TState.side_of_not_mem hiρ] at h₁ h₂
    obtain ⟨P, x, k, y, S, b, ho, rfl, rfl⟩ := h₁
    obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, ho₂, rfl, rfl⟩ := h₂
    obtain ⟨eQ, ex, ek, ey, eS, eb⟩ := TState.occ_unique K.ax ho ho₂
    subst eQ ex ek ey eS
    exact ⟨rfl, eb.symm⟩

end Uniq

end Seam5

end BurnsideOdd
