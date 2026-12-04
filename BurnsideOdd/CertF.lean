import BurnsideOdd.CertE
import BurnsideOdd.TurnPropB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

variable {α : Type*} {C : RankCtx α}

theorem not_short_inner {Y : SideSys ℕ α} (hY : Y.Ax) {lam m : ℕ → ℕ} {kind : Bool}
    {seq σ : List ℕ} (h : Y.Cand lam m kind seq σ) {p c : ℕ} (hp : 1 ≤ p)
    (hpt : p + 1 < seq.length) (hc : seq[p]? = some c) : ¬ Y.Short lam m c := by
  intro hS
  have hcons := h.common.consecutive
  have hσ : Y.Cfg σ := ⟨h.common.nodup, fun x hx => hcons.subset (h.common.sub x hx)⟩
  obtain ⟨a, ha⟩ : ∃ a, seq[p + 1]? = some a := ⟨seq[p + 1], List.getElem?_eq_getElem hpt⟩
  obtain ⟨d, hd⟩ := getElem?_of_infix hcons
  have hca : c ≠ a := succOf_ne _ hY.nodup (seq_succ hY.nodup hd hc ha)
  have haY : a ∈ Y.labels := hcons.subset (List.mem_of_getElem? ha)
  obtain ⟨z, B, s1, s2⟩ := h.c2 p c hp hpt hc
  obtain ⟨z', B', s3, s4⟩ := h.common.c4 (p + 1) a c (by omega) ha (by simpa using hc)
  simp only [Nat.add_sub_cancel] at s4
  by_cases hcσ : c ∈ σ
  · have := (hS σ z B hσ s1).2 hcσ p
    omega
  · have hct : c ∉ toggle a σ := by rw [mem_toggle_of_ne hca]; exact hcσ
    have := (hS (toggle a σ) z' B' (hσ.tog haY) s3).1 hct p
    omega

theorem live_inner (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X) {σ : List ℕ}
    (hσ : σ.Nodup) (hσX : ∀ x ∈ σ, x ∈ (TState.ofWord C θ X).labels) {lam m : ℕ → ℕ}
    (hlo : ∀ p, 2 * θ + 4 * (C.S + C.τ + 1) ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * (2 * C.S) + 4 * (C.S + C.τ + 1) + 2 * θ ≤ 2 * C.n)
    {kind : Bool} {seq σ' : List ℕ} (h : (TState.ofWord C θ X).Cand C lam m kind seq σ')
    {p c : ℕ} (hp : 1 ≤ p) (hpt : p + 1 < seq.length) (hc : seq[p]? = some c) (hcσ : c ∉ σ) :
    Live C θ X σ σ.length c := by
  have hY := HX.sysAx hC
  have h' := TState.cand_sys_iff.mp h
  have hcX : c ∈ (TState.ofWord C θ X).labels :=
    h.common.consecutive.subset (List.mem_of_getElem? hc)
  refine ⟨hcX, fun i _ _ z b hz => ?_⟩
  by_contra hsm
  have hci : ((TState.ofWord C θ X).sys C).Cfg (σ.take i) :=
    ⟨hσ.sublist (List.take_sublist _ _), fun x hx => hσX x (List.mem_of_mem_take hx)⟩
  have hS := SideSys.short_of_small hY (HX.sysQuant hC) hlo hhi hcX hci
    (fun hm => hcσ (List.mem_of_mem_take hm)) hz (by omega)
  exact not_short_inner hY h' hp hpt hc hS

end CertM

end BurnsideOdd
