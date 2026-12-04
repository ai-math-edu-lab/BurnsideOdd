import BurnsideOdd.Seam5B
import BurnsideOdd.Seam3

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Seam5

open L510 RankCtx

section Prefix

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem prefix_loc_agree (hC : C.Axioms) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) {a q : ℕ}
    (hq : succOf a (TState.ofWord C θ (X ++ R)).labels = some q)
    (hqX : EndIn C θ (X ++ R) X q)
    (hside : ∀ ρ : List ℕ, ρ.Nodup → (∀ c ∈ ρ, c ∈ (TState.ofWord C θ (X ++ R)).labels ∧ c ≤ q) →
      ∀ i, i ∈ (TState.ofWord C θ (X ++ R)).labels → i ≤ q → ∀ (z : List α) (B : ℕ),
        ((TState.ofWord C θ (X ++ R)).Side C ρ i z B ↔ (TState.ofWord C θ (X ++ R')).Side C ρ i z B)) :
    ∃ W T₁ T₂, LocAt ((TState.ofWord C θ (X ++ R)).sys C) ((TState.ofWord C θ (X ++ R')).sys C)
      W T₁ T₂ a q := by
  obtain ⟨W₀, T₁, T₂, e₁, e₂, hW⟩ := longStarts_split (R' := R') hqX
  have l₁' : (TState.ofWord C θ (X ++ R)).labels = W₀ ++ q :: T₁ := by
    rw [TState.ofWord_labels hC H, e₁]
  have l₁ : (TState.ofWord C θ (X ++ R)).labels = (W₀ ++ [q]) ++ T₁ := by
    rw [l₁']; simp
  have l₂ : (TState.ofWord C θ (X ++ R')).labels = (W₀ ++ [q]) ++ T₂ := by
    rw [TState.ofWord_labels hC H', e₂]; simp
  have hsort := TState.ofWord_sorted hC H
  have haq : a < q := ofWord_succOf_lt _ hsort hq
  have hT : ∀ x ∈ T₁, q < x := by
    have hs' := hsort
    rw [l₁', List.pairwise_append] at hs'
    exact (List.pairwise_cons.mp hs'.2.1).1
  have hWlt : ∀ c ∈ W₀ ++ [q], c ≤ q := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact ((hW c h).1).le
    · rw [List.mem_singleton.mp h]
  have hWL : ∀ c ∈ W₀ ++ [q], c ∈ (TState.ofWord C θ (X ++ R)).labels := by
    intro c hc; rw [l₁]; exact List.mem_append_left _ hc
  have aW : a ∈ W₀ ++ [q] := by
    have haL : a ∈ (TState.ofWord C θ (X ++ R)).labels := succOf_mem_self _ hq
    rw [l₁] at haL
    rcases List.mem_append.mp haL with h | h
    · exact h
    · have := hT a h; omega
  have hnd₁ : ((W₀ ++ [q]) ++ T₁).Nodup := by rw [← l₁]; exact TState.ofWord_nodup hC H
  have hqW : succOf a (W₀ ++ [q]) = some q :=
    (succOf_append_iff (W₀ ++ [q]) T₁ hnd₁ (by simp)).mp (by rw [← l₁]; exact hq)
  refine ⟨W₀ ++ [q], T₁, T₂, ⟨H.sysAx hC, H'.sysAx hC, l₁, l₂, ?_, aW, hqW⟩⟩
  intro ρ nρ hρ i hi z B
  exact hside ρ nρ (fun c hc => ⟨hWL c (hρ c hc), hWlt c (hρ c hc)⟩) i (hWL i hi) (hWlt i hi) z B

theorem canCfgW_of_loc (hC : C.Axioms) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) {a q : ℕ} {W T₁ T₂ : List ℕ}
    (h : LocAt ((TState.ofWord C θ (X ++ R)).sys C) ((TState.ofWord C θ (X ++ R')).sys C)
      W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hR : ∀ kind seq σ, (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some a → (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ)
    {tie tie' : ℕ → Bool} (htie : tie' a = tie a) :
    a ∈ C.canCfgW θ lam m tie (X ++ R) ↔ a ∈ C.canCfgW θ lam m tie' (X ++ R') := by
  have ha₁ : a ∈ (TState.ofWord C θ (X ++ R)).labels := by
    have := h.e₁; show a ∈ ((TState.ofWord C θ (X ++ R)).sys C).labels
    rw [this]; exact List.mem_append_left _ h.ha
  have ha₂ : a ∈ (TState.ofWord C θ (X ++ R')).labels := by
    have := h.e₂; show a ∈ ((TState.ofWord C θ (X ++ R')).sys C).labels
    rw [this]; exact List.mem_append_left _ h.ha
  rw [mem_canCfgW_iff hC H tie ha₁, mem_canCfgW_iff hC H' tie' ha₂, htie]
  exact h.winsV (h.certR_iff (fun kind seq σ c h0 =>
    TState.cand_sys_iff.mp (hR kind seq σ (TState.cand_sys_iff.mpr c) h0))) _

theorem tieC_of_loc [LinearOrder α] (hC : C.Axioms) {X R R' : List α}
    (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R')) {a q : ℕ} {W T₁ T₂ : List ℕ}
    (h : LocAt ((TState.ofWord C θ (X ++ R)).sys C) ((TState.ofWord C θ (X ++ R')).sys C)
      W T₁ T₂ a q) {lam m : ℕ → ℕ}
    (hlam : C.n + 2 * C.S + 4 * (C.S + C.τ + 1) ≤ lam (m 1))
    (hR : ∀ kind seq σ, (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ →
      seq[0]? = some a → (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ)
    {P u S S' : List α} (hl : C.LongOcc θ (X ++ R) P u S) (hl' : C.LongOcc θ (X ++ R') P u S')
    (hP : P.length = a) :
    C.tieC θ lam m (X ++ R') a = C.tieC θ lam m (X ++ R) a := by
  have hcert := h.certR_iff (fun kind seq σ c h0 =>
    TState.cand_sys_iff.mp (hR kind seq σ (TState.cand_sys_iff.mpr c) h0))
  unfold RankCtx.tieC
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨r, p, NU, NV, hd, hw⟩
    exact ⟨r, p, NU, NV, tieData_loc hC H' H h.symm (fun f => (hcert f).symm) hlam hl' hl hP hd, hw⟩
  · rintro ⟨r, p, NU, NV, hd, hw⟩
    exact ⟨r, p, NU, NV, tieData_loc hC H H' h hcert hlam hl hl' hP hd, hw⟩

end Prefix

end Seam5

end BurnsideOdd
