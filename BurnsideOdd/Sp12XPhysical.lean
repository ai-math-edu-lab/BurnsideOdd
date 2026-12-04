import BurnsideOdd.Sp12XRankTwo
import BurnsideOdd.GapMid2G

namespace BurnsideOdd.Sp12X

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR GapMid2 CanAlt

def PhysicalTurnData {m : ℕ} (C : RankCtx (Fin m × Bool)) : Prop :=
  ∀ (s : TState ℕ (Fin m × Bool)), s.InvG C → ∀ {j : ℕ} {P x k y S b}, s.Occ C j P x k y S b →
    ∃ a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', a ∈ C.Root ∧ C.IsCompl a (x ++ k ++ y) v ∧
      C.τ * a.length ≤ (x ++ k ++ y).length ∧ (x ++ k ++ y).length < C.n * a.length ∧
      C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧ (C.τ + 1) * a.length ≤ v'.length ∧
      P719a.Lr D₁ ∧ P719a.Lr E₂ ∧ P719a.Lr D₃ ∧ P719a.Lr E₃

variable {m n τ : ℕ} (T : TowerFull m n τ 0 (1 : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem physicalTurn_rankTwo (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) :
    PhysicalTurnData (ctxR T) := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  intro s hs m' P x k y S b h
  obtain ⟨hw, yp, cl, hi⟩ := hs
  obtain ⟨c0, hcore⟩ := occAux_coreG hC s.tail [] s.head yp cl hi h
  have hA : (P ++ x) ++ k ++ (y ++ S) ∈ (ctxR T).Can := by
    have e : (P ++ x) ++ k ++ (y ++ S) = s.word := by
      rw [TState.occ_word h]
      simp [List.append_assoc]
    rw [e]
    exact hw
  obtain ⟨P₁, S₁, a, v, eP, eS, hmax, ha, hv, hk, hineq⟩ := hcore
  have hP₁ : P₁ = P := (List.append_cancel_right eP).symm
  have hS₁ : S₁ = S := (List.append_cancel_left eS).symm
  rw [hP₁, hS₁] at hmax
  have hal := (hC.root_primitive a ha).length_pos
  obtain ⟨w, hw', hvw⟩ := id hv
  have l1 := congrArg List.length hw'
  rw [List.length_append, length_flatten_replicate] at l1
  have l2 : v.length = w.length := by rw [hvw, winv_length]
  change (x ++ k ++ y).length + w.length = n * a.length at l1
  change (τ + 1) * a.length ≤ k.length at hk
  change (x ++ k ++ y).length + c0 * (τ * a.length + (τ + 1) * a.length) +
    (2 * (τ * a.length) + (τ + 2) * a.length) ≤ n * a.length at hineq
  have hta : τ ≤ τ * a.length := by
    have := Nat.mul_le_mul_left τ hal; simpa using this
  have e1 : (τ + 2) * a.length = τ * a.length + 2 * a.length := by ring
  have e2 : (τ + 1) * a.length = τ * a.length + a.length := by ring
  rw [e1] at hineq
  rw [e2] at hk
  have hul : (x ++ k ++ y).length + 3 * (τ * a.length) + 2 * a.length ≤ n * a.length := by
    have : 0 ≤ c0 * (τ * a.length + (τ + 1) * a.length) := Nat.zero_le _
    omega
  have hku : k.length ≤ (x ++ k ++ y).length := by simp only [List.length_append]; omega
  have hNF : Low.NF n (P ++ (x ++ k ++ y) ++ S) := by
    have e : P ++ (x ++ k ++ y) ++ S = (P ++ x) ++ k ++ (y ++ S) := by simp [List.append_assoc]
    rw [e]
    exact (Rank2.mem_Can_ctxR1 T hcan1 hodd (by omega)).mp hA
  obtain ⟨L₀, V, S₀, c, c₁, d₁, d, e, f, h', g, hP, hv', hS, hL₀, hS₀, -, -, hf1, hh1, hfτ, hhτ,
    he, hg, -, -, hcan⟩ := Rank2.turn_shape T hT hcan1 hodd (by omega) (by omega) (by omega) ha hNF
      hmax hv (by omega) (by omega)
  have nP : Low.NF n (L₀ ++ List.replicate e c) := by
    rw [← hP]; exact hNF.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS : Low.NF n (List.replicate g d ++ S₀) := by
    rw [← hS]; exact hNF.infix List.infix_append_right
  have hres0 := hcan L₀ S₀ nP hL₀ nS hS₀
  have hleft : ∃ L' D₁ D₃ : Wd m, P = L' ++ D₁ ∧
      L₀ ++ Low.can1 n (List.replicate e c ++ List.replicate f c₁) = L' ++ D₃ ∧
      (ctxR T).Tri D₁ (List.replicate f c₁) D₃ ∧ P719a.Lr D₁ ∧ P719a.Lr D₃ := by
    by_cases hcc : c.1 = c₁.1
    · have hLr : P719a.Lr (Low.can1 n (List.replicate e c ++ List.replicate f c₁)) := by
        apply lr_can1 (g := c.1) (by omega) hodd
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.eq_of_mem_replicate hz]
        · rw [List.eq_of_mem_replicate hz, hcc]
      exact ⟨L₀, List.replicate e c, _, hP, rfl,
        tri_can1 T hT hodd (by omega) (P719a.lr_rep e c) (P719a.lr_rep f c₁) hLr, P719a.lr_rep e c, hLr⟩
    · refine ⟨L₀ ++ List.replicate e c, [], List.replicate f c₁, by rw [hP, List.append_nil], ?_,
        tri_left_nil T hT (by omega) (P719a.lr_rep f c₁), P719a.lr_nil, P719a.lr_rep f c₁⟩
      rw [can1_two_diff hodd hcc (by omega) e he, List.append_assoc]
  have hright : ∃ E₂ E₃ R' : Wd m, S = E₂ ++ R' ∧
      Low.can1 n (List.replicate h' d₁ ++ List.replicate g d) ++ S₀ = E₃ ++ R' ∧
      (ctxR T).Tri (List.replicate h' d₁) E₂ E₃ ∧ P719a.Lr E₂ ∧ P719a.Lr E₃ := by
    by_cases hdd : d₁.1 = d.1
    · have hLr : P719a.Lr (Low.can1 n (List.replicate h' d₁ ++ List.replicate g d)) := by
        apply lr_can1 (g := d₁.1) (by omega) hodd
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.eq_of_mem_replicate hz]
        · rw [List.eq_of_mem_replicate hz, hdd]
      exact ⟨List.replicate g d, _, S₀, hS, rfl,
        tri_can1 T hT hodd (by omega) (P719a.lr_rep h' d₁) (P719a.lr_rep g d) hLr, P719a.lr_rep g d, hLr⟩
    · refine ⟨[], List.replicate h' d₁, List.replicate g d ++ S₀, by rw [hS, List.nil_append], ?_,
        tri_mid_nil T hT (by omega) (P719a.lr_rep h' d₁), P719a.lr_nil, P719a.lr_rep h' d₁⟩
      rw [can1_two_diff hodd hdd hg h' (by omega), List.append_assoc]
  obtain ⟨L', D₁, D₃, hPL, hJ1, htriD, hD₁, hLD⟩ := hleft
  obtain ⟨E₂, E₃, R', hSR, hJ2, htriE, hE₂, hLE⟩ := hright
  have hvl := congrArg List.length hv'
  simp only [List.length_append, List.length_replicate] at hvl
  have hVl : (τ + 1) * a.length ≤ V.length := by
    rw [e2]; omega
  refine ⟨a, v, L', D₁, List.replicate f c₁, D₃, V, List.replicate h' d₁, E₂, E₃, R', ha, hv,
    by change τ * a.length ≤ _; omega, by change _ < n * a.length; omega,
    ⟨hPL, hSR, by rw [hv'], ?_, ?_, htriD, htriE⟩, hVl, hD₁, hE₂, hLD, hLE⟩
  · rw [hP, hS, hres0, show L₀ ++ Low.can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
      Low.can1 n (List.replicate h' d₁ ++ List.replicate g d) ++ S₀ =
      (L₀ ++ Low.can1 n (List.replicate e c ++ List.replicate f c₁)) ++ V ++
      (Low.can1 n (List.replicate h' d₁ ++ List.replicate g d) ++ S₀) by
        simp only [List.append_assoc], hJ1, hJ2]
    simp only [List.append_assoc]
  · intro hV0
    rw [hV0] at hVl
    simp only [List.length_nil] at hVl
    have : 1 ≤ (τ + 1) * a.length := Nat.mul_pos (by omega) hal
    omega

end BurnsideOdd.Sp12X
