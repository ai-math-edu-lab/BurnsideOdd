import BurnsideOdd.Seam5E

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Seam5

open L510 RankCtx

section Sim

variable {α ι : Type*} {C : RankCtx α} [DecidableEq ι]

theorem side_transfer_nm (K : TC.Std C) {s t : TState ι α} (hs : s.InvG C) (hnd : s.labels.Nodup)
    (ht : t.InvG C) (hndt : t.labels.Nodup) {D : ι → Prop} {Z : List α} (h : PSim C s t D Z)
    {ρ : List ι} (hρ : ρ.Nodup) (hρD : ∀ a ∈ ρ, D a) {j : ι} (hj : WB C s Z j) (hjρ : j ∉ ρ)
    (hρj : ∀ a ∈ ρ, Before a j s.labels) {i : ι} (hi : D i) (hiρ : i ∉ ρ) {z : List α} {B : ℕ}
    (hz : s.Side C ρ i z B) : t.Side C ρ i z B := by
  rw [TState.side_of_not_mem hiρ] at hz
  obtain ⟨P, x, k, y, S, b, ho, rfl, hB⟩ := hz
  obtain ⟨Z', h', -⟩ := psim_run_w K ρ hs hnd ht hndt h hj hρ hρD hρj hjρ
  obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hi, hiρ⟩ P x k y S b ho
  obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
  obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
  have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb (by rw [hu]; exact hfb')
    (by simp only [List.length_append]; omega)
  rw [TState.side_of_not_mem hiρ]
  exact ⟨P, x', k', y', S₂, b', ho', hu, by rw [hB, hbb]⟩

end Sim

section Prefix

variable {α : Type*} {C : RankCtx α} {θ : ℕ}

theorem side_agree_noturn (K : TC.Std C) {X R R' : List α} (H : C.WordHyp θ (X ++ R))
    (H' : C.WordHyp θ (X ++ R')) {y : ℕ} (hyX : EndIn C θ (X ++ R) X y) {ρ : List ℕ}
    (nρ : ρ.Nodup) (hρ : ∀ c ∈ ρ, c ∈ (TState.ofWord C θ (X ++ R)).labels ∧ c ≤ y)
    (hyρ : y ∉ ρ) {i : ℕ} (hi : i ∈ (TState.ofWord C θ (X ++ R)).labels) (hiy : i ≤ y)
    (z : List α) (B : ℕ) :
    (TState.ofWord C θ (X ++ R)).Side C ρ i z B ↔ (TState.ofWord C θ (X ++ R')).Side C ρ i z B := by
  have hC := K.ax
  have hsort := TState.ofWord_sorted hC H
  have hyL : y ∈ (TState.ofWord C θ (X ++ R)).labels := by
    rw [TState.ofWord_labels hC H]; exact hyX.mem
  have hInX : ∀ c, c ∈ (TState.ofWord C θ (X ++ R)).labels → c ≤ y → InX C θ (X ++ R) X c := by
    intro c hc hcy
    rcases Nat.eq_or_lt_of_le hcy with e | e
    · rw [e]; exact inX_of_endIn hC H hyX
    · rw [TState.ofWord_labels hC H, RankCtx.mem_longStarts] at hc
      obtain ⟨-, u, S, hl⟩ := hc
      exact inX_of_endIn hC H (hyX.of_lt e hl)
  have hP := psim_ofWord hC H H'
  have hyW : WB C (TState.ofWord C θ (X ++ R)) X y := wb_of_psim hP (hInX y hyL le_rfl)
  have hne : ∀ c ∈ ρ, c < y := fun c hc => by
    rcases Nat.eq_or_lt_of_le (hρ c hc).2 with e | e
    · exact absurd (e ▸ hc) hyρ
    · exact e
  have hbef : ∀ c ∈ ρ, Before c y (TState.ofWord C θ (X ++ R)).labels := fun c hc =>
    TC.before_of_lt _ hsort (hρ c hc).1 hyL (hne c hc)
  have fwd : ∀ z B, (TState.ofWord C θ (X ++ R)).Side C ρ i z B →
      (TState.ofWord C θ (X ++ R')).Side C ρ i z B := by
    intro z B hz
    by_cases hiρ : i ∈ ρ
    · exact side_transfer_w K (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
        (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H') (TState.ofWord_bounded hC H)
        (TState.ofWord_bounded hC H') hP nρ (fun c hc => hInX c (hρ c hc).1 (hρ c hc).2) hyW
        hyρ hbef (hInX i hi hiy) (hbef i hiρ) hz
    · exact side_transfer_nm K (TState.ofWord_invG hC H) (TState.ofWord_nodup hC H)
        (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H') hP nρ
        (fun c hc => hInX c (hρ c hc).1 (hρ c hc).2) hyW hyρ hbef (hInX i hi hiy) hiρ hz
  constructor
  · exact fwd z B
  · intro hz
    have hil₂ : i ∈ (TState.ofWord C θ (X ++ R')).labels := (hP.mem i (hInX i hi hiy)).2
    obtain ⟨z₀, B₀, hz₀⟩ := TState.side_exists hC K.S1 K.Sle K.τS (TState.ofWord_invG hC H)
      (TState.ofWord_nodup hC H) (TState.ofWord_bounded hC H) hi nρ
    obtain ⟨e1, e2⟩ := side_unique K (TState.ofWord_invG hC H') (TState.ofWord_nodup hC H')
      (TState.ofWord_bounded hC H') nρ hil₂ hz (fwd z₀ B₀ hz₀)
    rw [e1, e2]
    exact hz₀

end Prefix

end Seam5

end BurnsideOdd
