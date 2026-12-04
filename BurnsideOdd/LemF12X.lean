import BurnsideOdd.LemF12B
import BurnsideOdd.BlockB
import BurnsideOdd.Section72g

namespace BurnsideOdd.LemF12X

open RankCtx S71 S71b S71c

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {W Pre Y Post : List α} {N : ℕ}

abbrev seg (W : List α) (i j : ℕ) := win W i (j-i)

theorem join (W : List α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    seg W i j ++ seg W j k = seg W i k := by
  unfold seg
  rw [show k-i = (j-i)+(k-j) by omega, win_add, show i+(j-i) = j by omega]

theorem shift (hW : W = Pre ++ (List.replicate N Y).flatten ++ Post)
    {i j : ℕ} (hi : Pre.length ≤ i) (hij : i ≤ j) (hj : j + Y.length ≤ Pre.length + N * Y.length) :
    seg W i j = seg W (i + Y.length) (j + Y.length) := by
  unfold seg
  rw [show j + Y.length - (i + Y.length) = j-i by omega]
  exact h71_per_win hW hi (by omega)

theorem seg_occ {i : ℕ} {u : List α} (o : OccAt C θ W i u) : seg W i (i + u.length) = u := by
  simpa [seg] using o.win

theorem split_occ {i j l endCut : ℕ} {u : List α} (H : C.WordHyp θ W)
    (o : OccAt C θ W i u) (hij : i ≤ j) (hjl : j ≤ l) (hle : l ≤ i+u.length)
    (he : i+u.length ≤ endCut) :
    C.MaxOcc (W.take i) (seg W i j ++ seg W j l ++ seg W l (i+u.length))
      (seg W (i+u.length) endCut) := by
  rw [join W hij hjl, join W (by omega) hle, seg_occ o]
  apply S72e.maxOcc_restrR (S₂ := W.drop endCut)
  have e := h71_drop_split W (i+u.length) (endCut-(i+u.length))
  rw [show i+u.length+(endCut-(i+u.length)) = endCut by omega] at e
  rw [show seg W (i+u.length) endCut ++ W.drop endCut = W.drop (i+u.length) from e]
  exact (h71_occ_norm H o).2.1

theorem predecessor_reaches (hC : C.Axioms) (H : C.WordHyp θ W) (hS : C.S ≤ C.τ)
    (hW : W = Pre ++ (List.replicate N Y).flatten ++ Post)
    {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ W).Cand C lam m kind seq σ)
    {r p : ℕ} {v u a : List α} (hr : r+1 < seq.length) (ep : pt seq (r+1) = p)
    (ow : OccAt C θ W (pt seq r) v) (op : OccAt C θ W p u)
    (ha : a ∈ C.Root) (hf : FracPower a u)
    (hp : p ≤ Pre.length + Y.length)
    (hend : p + Y.length + u.length ≤ Pre.length + N * Y.length)
    (hv : Pre.length + (Y.length-u.length) + (4*C.τ+1)*a.length ≤ p) :
    Pre.length + (C.τ+1)*a.length < pt seq r + v.length := by
  by_contra! h
  let j := Pre.length + (C.τ+1)*a.length
  let len := 3*(C.τ*a.length)
  have e : (C.τ+1)*a.length + len = (4*C.τ+1)*a.length := by dsimp [len]; ring
  have hj : j + len + (Y.length-u.length) ≤ p := by dsimp [j]; omega
  have hjp : pt seq r + v.length ≤ j := h
  have hj0 : Pre.length ≤ j := Nat.le_add_right _ _
  have hlen := op.end_le
  have hsub : win W j len <:+: u := by
    rw [h71_per_win hW hj0 (by omega), ← op.win]
    exact win_sub W (by omega) (by omega) hlen
  have iso := strongIso_of_frac hC ha (S71.fracPower_infix hf hsub)
    (show 3*(C.τ*a.length) ≤ (win W j len).length by rw [win_length (by omega)])
  have hgap := Blk.noIso_holds hC H hS hc r hr v ow
  rw [ep] at hgap
  exact hgap (strongIso_mono iso (win_sub W hjp (by omega) (by omega)))

theorem clipped_end (hC : C.Axioms) (H : C.WordHyp θ W)
    (hW : W = Pre ++ (List.replicate N Y).flatten ++ Post)
    {w p : ℕ} {v u a : List α} (ow : OccAt C θ W w v) (op : OccAt C θ W p u)
    (ha : a ∈ C.Root) (hf : FracPower a u) (hw : w ≤ Pre.length) (hp : Pre.length < p)
    (hpv : p ≤ Pre.length + Y.length) (hend : p + Y.length + u.length ≤ Pre.length + N * Y.length)
    (hv : Pre.length + (Y.length-u.length) + (4*C.τ+1)*a.length ≤ p)
    (hreach : Pre.length + (C.τ+1)*a.length ≤ w+v.length) :
    w + v.length + Y.length = p + u.length := by
  let j := Pre.length + (C.τ+1)*a.length
  let t := p+u.length
  have hθ := θ_ge H
  have hwt : w+v.length ≤ t := (ow.lt_end hC (by omega) op (by omega)).le
  have hmul := Nat.mul_le_mul_right a.length (show C.τ+1 ≤ 4*C.τ+1 by omega)
  have hji : Pre.length ≤ j := Nat.le_add_right _ _
  have hje : j ≤ w+v.length := hreach
  have hjv : j + Y.length ≤ p+u.length := by dsimp [j]; omega
  have hs := shift hW le_rfl (by omega : Pre.length ≤ j) (by omega : j+Y.length ≤ Pre.length+N*Y.length)
  have hM₁ := split_occ H ow hw hji hje hwt
  have hM₂ := split_occ H op hpv (by omega : Pre.length+Y.length ≤ j+Y.length) hjv
    (by dsimp [t]; omega : p+u.length ≤ t+Y.length)
  rw [← hs] at hM₂
  have hseg : seg W Pre.length j <:+: u := by
    rw [hs, ← op.win]
    exact win_sub W hpv (by omega) op.end_le
  have hml : (C.τ+1)*a.length ≤ (seg W Pre.length j).length := by
    unfold seg
    rw [win_length (by have := op.end_le; omega)]
    dsimp [j]; omega
  have eq := hC.maxOcc_right_unique hM₁ hM₂
    (by rw [join W hje hwt, join W hjv (by dsimp [t]; omega), ← shift hW hji
          (by omega : j ≤ t) (by dsimp [t]; omega)] <;> rfl)
    ha (S71.fracPower_infix hf hseg) hml
  have el := congrArg List.length eq
  simp only [seg, win_length (show j+(w+v.length-j) ≤ W.length by have := ow.end_le; omega),
    win_length (show j+Y.length+(p+u.length-(j+Y.length)) ≤ W.length by have := op.end_le; omega)] at el
  omega

end BurnsideOdd.LemF12X
