import BurnsideOdd.Seam5F
import BurnsideOdd.BlockC

namespace BurnsideOdd.SideQ

open RankCtx L510 S71c

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {L R R' : List α}

theorem side_before (K : TC.Std C) (hS : C.S ≤ C.τ)
    (H : C.WordHyp θ (L ++ R)) (H' : C.WordHyp θ (L ++ R'))
    {y : ℕ} (hy : EndIn C θ (L ++ R) L y) {ρ : List ℕ}
    (hn : ρ.Nodup) (hl : ∀ a ∈ ρ, a ∈ (TState.ofWord C θ (L ++ R)).labels ∧ a ≤ y)
    {i : ℕ} (hi : i ∈ (TState.ofWord C θ (L ++ R)).labels) (hlt : i < y)
    (z : List α) (B : ℕ) :
    (TState.ofWord C θ (L ++ R)).Side C ρ i z B ↔ (TState.ofWord C θ (L ++ R')).Side C ρ i z B := by
  by_cases hm : y ∈ ρ
  · have fwd {U V : List α} (HU : C.WordHyp θ (L ++ U)) (HV : C.WordHyp θ (L ++ V))
        (hyU : EndIn C θ (L ++ U) L y)
        (hlU : ∀ a ∈ ρ, a ∈ (TState.ofWord C θ (L ++ U)).labels ∧ a ≤ y)
        (hiU : i ∈ (TState.ofWord C θ (L ++ U)).labels) :=
      let hY := inX_of_endIn K.ax HU hyU
      let bef := fun a (ha : a ∈ (TState.ofWord C θ (L ++ U)).labels) (lt : a < y) =>
        TC.before_of_lt _ (TState.ofWord_sorted K.ax HU) ha hY.1 lt
      Blk.side_transfer_last K hS (TState.ofWord_invG K.ax HU) (TState.ofWord_nodup K.ax HU)
        (TState.ofWord_invG K.ax HV) (TState.ofWord_nodup K.ax HV) (TState.ofWord_bounded K.ax HU)
        (TState.ofWord_bounded K.ax HV) (psim_ofWord K.ax HU HV) hn
        (fun a ha => inX_of_le K.ax HU (hlU a ha).1 hY (hlU a ha).2) hm
        (fun a ha hne => bef a (hlU a ha).1 (lt_of_le_of_ne (hlU a ha).2 hne))
        (inX_of_le K.ax HU hiU hY hlt.le) (bef i hiU hlt) (z := z) (B := B)
    have mem := fun a (le : a ≤ y) =>
      labels_le_iff K.ax H H' (inX_of_endIn K.ax H hy) (c := a) le
    exact ⟨fwd H H' hy hl hi, fwd H' H hy.transfer
      (fun a ha => ⟨(mem a (hl a ha).2).mp (hl a ha).1, (hl a ha).2⟩) ((mem i hlt.le).mp hi)⟩
  · exact Seam5.side_agree_noturn K H H' hy hn hl hm hi hlt.le z B

end BurnsideOdd.SideQ
