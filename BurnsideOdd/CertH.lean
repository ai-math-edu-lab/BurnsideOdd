import BurnsideOdd.CertF
import BurnsideOdd.GapLongH

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

variable {α : Type*} {C : RankCtx α}

def BigCompl (C : RankCtx α) (θ : ℕ) (X : List α) : Prop :=
  ∀ c ∈ (TState.ofWord C θ X).labels, ∀ (z : List α) (b : ℕ),
    (TState.ofWord C θ X).Side C [] c z b →
      z.length + (θ + 2 * (C.S + C.τ + 1) + 2 * C.S) * b ≤ C.n * b

theorem side_turned_long (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X)
    (hbig : BigCompl C θ X) {c : ℕ} (hc : c ∈ (TState.ofWord C θ X).labels) {ρ : List ℕ}
    (hρ : ((TState.ofWord C θ X).sys C).Cfg ρ) (hcρ : c ∈ ρ) {z : List α} {b : ℕ}
    (hz : (TState.ofWord C θ X).Side C ρ c z b) : θ * b ≤ z.length := by
  have hY := HX.sysAx hC
  have hQ := HX.sysQuant hC
  obtain ⟨u, Bu, hu⟩ := hY.exists_side hc (hρ.1.erase c)
  obtain ⟨z0, B0, h0⟩ := hY.exists_side hc List.nodup_nil
  have e1 : Bu = b := (hY.root hc (hρ.1.erase c) hρ.1 hu hz).1
  have e2 : B0 = b := (hY.root hc List.nodup_nil hρ.1 h0 hz).1
  rw [e1] at hu
  rw [e2] at h0
  obtain ⟨hcomp, -⟩ := hQ.compl hc hρ.1 hρ.2 hcρ hz hu
  have htwo := hQ.two hc (hρ.1.erase c) List.nodup_nil
    (fun x hx => hρ.2 x (List.mem_of_mem_erase hx)) (by simp)
    ⟨fun h => absurd h (not_mem_erase_self hρ.1 c), fun h => absurd h (by simp)⟩ hu h0
  have hb := hbig c hc z0 b h0
  have q1 : (θ + 2 * (C.S + C.τ + 1) + 2 * C.S) * b =
      θ * b + 2 * ((C.S + C.τ + 1) * b) + 2 * (C.S * b) := by ring
  have q2 : 2 * C.S * b = 2 * (C.S * b) := by ring
  rw [q1] at hb
  rw [q2] at hcomp
  omega

theorem live_canCfg_full (hC : C.Axioms) {θ : ℕ} {lam m : ℕ → ℕ} {tie : ℕ → Bool} {X : List α}
    (HX : C.WordHyp θ X)
    (hlo : ∀ p, 2 * θ + 4 * (C.S + C.τ + 1) ≤ lam (m p))
    (hhi : ∀ p, lam (m p) + 2 * (2 * C.S) + 4 * (C.S + C.τ + 1) + 2 * θ ≤ 2 * C.n)
    (hbig : BigCompl C θ X) {c : ℕ} (hcm : c ∈ C.canCfgW θ lam m tie X) (j : ℕ) :
    Live C θ X (C.canCfgW θ lam m tie X) j c := by
  have hY := HX.sysAx hC
  have hcfg := SideSys.canCfg_cfg hY lam m tie
  have hcX : c ∈ (TState.ofWord C θ X).labels := hcfg.2 c hcm
  refine ⟨hcX, fun i _ _ z bb hz => ?_⟩
  have hci : ((TState.ofWord C θ X).sys C).Cfg ((C.canCfgW θ lam m tie X).take i) :=
    ⟨hcfg.1.sublist (List.take_sublist _ _),
      fun x hx => hcfg.2 x (List.mem_of_mem_take hx)⟩
  by_cases hct : c ∈ (C.canCfgW θ lam m tie X).take i
  · exact side_turned_long hC HX hbig hcX hci hct hz
  · by_contra hsm
    have hS := SideSys.short_of_small hY (HX.sysQuant hC) hlo hhi hcX hci hct hz (by omega)
    exact SideSys.short_not_mem_canCfg hY hS tie hcm

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem bigCompl_of_scan {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) :
    BigCompl (RankR.ctxR T) (5 * τ + 3) X := by
  intro c _ z b hz
  rw [TState.side_of_not_mem (by simp)] at hz
  obtain ⟨P, x, k', y, S, bb, ho, rfl, rfl⟩ := hz
  obtain ⟨-, hb, hfb, -⟩ := occAux_data _ _ _ ho
  have hw := TState.occ_word ho
  change (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).word = _ at hw
  rw [TState.ofWord_word] at hw
  have hinf : x ++ k' ++ y <:+: X := by rw [hw]; exact ⟨P, S, rfl⟩
  have h1 := hX.2 bb hb (x ++ k' ++ y) hinf hfb
  have h2 : (((x ++ k' ++ y).length + (11 * τ + 6) * bb.length : ℕ) : ℚ) ≤
      ((n * bb.length : ℕ) : ℚ) := by
    push_cast at h1 ⊢
    linarith
  have h3 : (x ++ k' ++ y).length + (11 * τ + 6) * bb.length ≤ n * bb.length := by
    exact_mod_cast h2
  rw [RankR.ctxR_S, RankR.ctxR_τ, RankR.ctxR_n]
  have : (5 * τ + 3 + 2 * (τ + τ + 1) + 2 * τ) * bb.length ≤ (11 * τ + 6) * bb.length :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem live_turned_tower (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) (tieW : Wd m → ℕ → Bool) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {c : ℕ}
    (hc : c ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X) (j : ℕ) :
    Live (RankR.ctxR T) (5 * τ + 3) X
      ((RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X) j c := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn tieW hX
  have HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X := HR.self
  obtain ⟨-, hlo, hhi⟩ := RankR.thr_ok (n := n) (τ := τ) hτ (by omega)
  exact live_canCfg_full hC HX (by rw [RankR.ctxR_S, RankR.ctxR_τ]; exact hlo)
    (by rw [RankR.ctxR_S, RankR.ctxR_τ, RankR.ctxR_n]; exact hhi) (bigCompl_of_scan T hX) hc j

end Tower

end CertM

end BurnsideOdd
