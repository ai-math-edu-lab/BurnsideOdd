import BurnsideOdd.TwoPow
import BurnsideOdd.DyingB

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace TwoPow

open RankCtx L510 S71 S71b S71c Blk Inert Loc4

variable {α : Type*}

def ResT (C : RankCtx α) (θ : ℕ) (lam m : ℕ → ℕ) (A A' : List α) (a₀ x e₁ f₁ : ℕ) : Prop :=
  ∀ kind seq σ, (TState.ofWord C θ A).Cand C lam m kind seq σ → seq[0]? = some a₀ →
    ∀ ut v, seq.getLast? = some ut → ut ∈ σ → OccAt C θ A ut v → ut ≤ x →
      e₁ < ut + v.length → ¬ Dying.InertAt C lam m (seq.length - 1) v →
      ∀ q, succOf ut (TState.ofWord C θ A').labels = some q → x < q → q < f₁ →
      ∀ z B, (TState.ofWord C θ A').Side C σ ut z B →
        Cmp kind (2 * z.length) (lam (m (seq.length - 1)) * B) →
        NearT kind (2 * z.length) (lam (m (seq.length - 1)) * B) (8 * (C.S * B)) →
        ∃ z' B', (TState.ofWord C θ A').Side C (q :: σ) ut z' B' ∧
          Cmp kind (2 * z'.length) (lam (m (seq.length - 1)) * B')

section Word

variable {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {Y w₀ X₁ a : List α}

theorem resD_of_resT (hC : C.Axioms) (hSτ : C.S ≤ C.τ) (D : PatD C Y w₀ X₁ a)
    {Q R R' Pre : List α} (hreg : Pre ++ GapMid.Pat Y w₀ 5 = Q)
    (H : C.WordHyp θ (Q ++ R)) (H' : C.WordHyp θ (Q ++ R'))
    (hno : ∀ b v, OccAt C θ (Q ++ R) b v → Pre.length < b → b + v.length < Q.length → False)
    (hre : ∀ b v, OccAt C θ (Q ++ R) b v → Pre.length < b →
      b < Pre.length + (4 * Y.length + w₀.length) → Q.length ≤ b + v.length → False)
    {a₀ : ℕ} (ha₀ : a₀ ≤ Pre.length)
    (hres : ResT C θ lam m (Q ++ R) (Q ++ R') a₀ Pre.length (Pre.length + Y.length)
      (Pre.length + (4 * Y.length + w₀.length))) :
    Dying.ResD C θ lam m Q R R' a₀ Pre.length := by
  intro kind seq σ hc h0 ut vt hlast hσ hot hutP h1 hni
  have hW : Q ++ R = Pre ++ GapMid.Pat Y w₀ 5 ++ R := by rw [hreg]
  have hW' : Q ++ R' = Pre ++ GapMid.Pat Y w₀ 5 ++ R' := by rw [hreg]
  have hQl : Q.length = Pre.length + (5 * Y.length + w₀.length) := by
    rw [← hreg, List.length_append, GapMid.length_pat]
  have ht := D.t_le
  have hwy := D.w_le
  have hy := D.ypos
  have hends := Dying.membersD hC hSτ D hreg H hno hre hc h0 ha₀
  have hRl : (Q ++ R).length = Q.length + R.length := List.length_append
  have hsort := TState.ofWord_sorted hC H
  have hsort' := TState.ofWord_sorted hC H'
  have hseqs : seq.Pairwise (· < ·) := hsort.sublist hc.common.consecutive.sublist
  have hut1 := occ_leftK hC D (by omega : 1 ≤ 5) hW hot hutP
  refine cand_transfer_two hC hSτ H H' hc hlast
    (et := Pre.length + Y.length + C.τ * a.length)
    (fun i hi => by
      obtain ⟨v, hov, -, hlt⟩ := hends i hi
      exact ⟨v, hov, by omega⟩)
    (by omega)
    (Inert.strongIso_win D (K := 5) (i := 2) (by omega) hW (by omega) (by omega) (by omega)) ?_
  intro q' hq' hqX v hov
  have hql : q' ∈ (TState.ofWord C θ (Q ++ R')).labels := succOf_mem _ hq'
  obtain ⟨vq, hovq⟩ := OccAt.of_label hC H' hql
  have hut' := occ_leftK hC D (by omega : 1 ≤ 5) hW' hov hutP
  have hvv : v = vt := (Inert.occAt_back hov (by omega)).unique hot
  subst hvv
  have hq'end : Q.length ≤ q' + vq.length := by
    by_contra hcon
    exact hqX (Blk.inX_of_occAt hC H' hovq (by omega))
  have hq'P : Pre.length < q' := by
    by_contra hcon
    have := occ_leftK hC D (by omega : 1 ≤ 5) hW' hovq (by omega)
    omega
  have hfar := Inert.occ_rightK hC D hW' hovq (by omega) (by omega)
  have hqW := hovq.end_le
  by_cases hA : ut + v.length ≤ Pre.length + Y.length
  · left
    exact Inert.strongIso_win D (K := 5) (i := 1) (by omega) hW' (by omega) (by omega) (by omega)
  by_cases hB : Pre.length + (4 * Y.length + w₀.length) ≤ q'
  · left
    exact Inert.strongIso_win D (K := 5) (i := 2) (by omega) hW' (by omega) (by omega) (by omega)
  right; right
  intro z B hz hcmp
  have hsep : C.Sep (win (Q ++ R') (ut + v.length) (q' - (ut + v.length))) :=
    Inert.sep_win hSτ D (K := 5) (i := 2) (by omega) hW' (by omega) (by omega) (by omega)
  have hlt : ut < q' := ofWord_succOf_lt _ hsort' hq'
  have hqσ : q' ∉ σ := fun hm => by
    have := le_of_getLast hseqs hlast (hc.common.sub q' hm)
    omega
  by_cases hnear : NearT kind (2 * z.length) (lam (m (seq.length - 1)) * B) (8 * (C.S * B))
  · exact hres kind seq σ hc h0 ut v hlast hσ hot hutP (by omega) hni q' hq' hq'P (by omega)
      z B hz hcmp hnear
  · exact c5At_of_far hC H' hq' hov hsep hc.common.nodup hσ hqσ hz hcmp hnear

end Word

end TwoPow

end BurnsideOdd
