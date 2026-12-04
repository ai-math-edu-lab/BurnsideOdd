import BurnsideOdd.GapMid2F
import BurnsideOdd.GapMid2D
import BurnsideOdd.GapStructD
import BurnsideOdd.GapLongC
import BurnsideOdd.Final5
import BurnsideOdd.Prop719ActF
import BurnsideOdd.Rank2V
import BurnsideOdd.Rank2E

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid2

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RankR

section Runs

variable {m : ℕ}

theorem gen_push {n : ℕ} {g : Fin m} (c : Fin m × Bool) (hc : c.1 = g) :
    ∀ L : Wd m, (∀ z ∈ L, z.1 = g) → ∀ z ∈ Low.push n c L, z.1 = g
  | [], _, z, hz => by
    simp only [Low.push, List.mem_singleton] at hz
    rw [hz]; exact hc
  | d :: L, hL, z, hz => by
    simp only [Low.push] at hz
    split_ifs at hz with h1 h2
    · exact hL z (List.mem_cons_of_mem _ hz)
    · rcases List.mem_append.1 hz with h | h
      · rw [List.eq_of_mem_replicate h]; exact hc
      · exact hL z ((List.drop_subset _ _) h)
    · rcases List.mem_cons.1 hz with rfl | h
      · exact hc
      · exact hL z h

theorem gen_can1 {n : ℕ} {g : Fin m} :
    ∀ X : Wd m, (∀ z ∈ X, z.1 = g) → ∀ z ∈ Low.can1 n X, z.1 = g
  | [], _, z, hz => by simp [Low.can1] at hz
  | c :: X, hX, z, hz => by
    rw [Low.can1_cons] at hz
    exact gen_push c (hX c (List.mem_cons_self ..)) _
      (gen_can1 X (fun z hz => hX z (List.mem_cons_of_mem _ hz))) z hz

theorem lr_of_red_gen {g : Fin m} :
    ∀ w : Wd m, FreeGroup.IsReduced w → (∀ z ∈ w, z.1 = g) → P719a.Lr w
  | [], _, _ => P719a.lr_nil
  | [a], _, _ => P719a.lr_single a
  | a :: b :: l, hr, hg => by
    have hr' : (a.1 = b.1 → a.2 = b.2) ∧ FreeGroup.IsReduced (b :: l) := by
      have := hr
      unfold FreeGroup.IsReduced at this ⊢
      exact List.isChain_cons_cons.1 this
    have hab : a = b := Prod.ext ((hg a (by simp)).trans (hg b (by simp)).symm)
      (hr'.1 ((hg a (by simp)).trans (hg b (by simp)).symm))
    have ih := lr_of_red_gen (b :: l) hr'.2 (fun z hz => hg z (List.mem_cons_of_mem _ hz))
    subst hab
    intro x hx y hy
    have hx' : x ∈ a :: l := by
      rcases List.mem_cons.1 hx with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact h
    have hy' : y ∈ a :: l := by
      rcases List.mem_cons.1 hy with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact h
    exact ih x hx' y hy'

theorem red_of_lr {w : Wd m} (h : P719a.Lr w) : FreeGroup.IsReduced w := by
  show List.IsChain _ w
  exact (List.pairwise_of_forall_mem_list (fun a ha b hb _ => by rw [h a ha b hb])).isChain

theorem lr_can1 {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) {g : Fin m} {X : Wd m}
    (hX : ∀ z ∈ X, z.1 = g) : P719a.Lr (Low.can1 n X) :=
  lr_of_red_gen _ (Low.nf_can1 hn hodd X).1 (gen_can1 X hX)

theorem can1_two_diff {n : ℕ} (hodd : n % 2 = 1) {c c' : Fin m × Bool} (hcc : c.1 ≠ c'.1)
    {f : ℕ} (hf : 2 * f < n) : ∀ e : ℕ, 2 * e < n →
    Low.can1 n (List.replicate e c ++ List.replicate f c') =
      List.replicate e c ++ List.replicate f c'
  | 0, _ => by simp [Rank2.can1_nf hodd (Low.nf_rep c' hf)]
  | e + 1, he => by
    have ih := can1_two_diff hodd hcc hf e (by omega)
    rw [List.replicate_succ, List.cons_append, Low.can1_cons, ih]
    have hne : c ≠ c' := fun h => hcc (by rw [h])
    have hcnt : List.count c (List.replicate e c ++ List.replicate f c') = e := by
      simp [List.count_replicate, hne.symm]
    cases hL : List.replicate e c ++ List.replicate f c' with
    | nil => simp [Low.push]
    | cons d L =>
      have hd : d ≠ Low.li c := by
        have hdm : d ∈ List.replicate e c ++ List.replicate f c' := by rw [hL]; exact List.mem_cons_self ..
        rcases List.mem_append.1 hdm with h | h
        · rw [List.eq_of_mem_replicate h]
          intro h'; have := congrArg Prod.snd h'; simp at this
        · rw [List.eq_of_mem_replicate h]
          intro h'; exact hcc (congrArg Prod.fst h').symm
      have hpre : ¬ List.replicate (n / 2) c <+: d :: L := by
        intro hp
        have h1 := hp.sublist.count_le c
        rw [← hL, hcnt, List.count_replicate_self] at h1
        omega
      simp only [Low.push, hd, hpre, ite_false]

end Runs

section Tri

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)

include hT in
theorem freeMod_lr1 (hτ : 1 ≤ τ) {D : Wd m} (hD : P719a.Lr D) : FreeMod n T.Rel τ (1 + 0) D := by
  refine ⟨red_of_lr hD, fun a ha hrel h => ?_⟩
  have ha0 : a ≠ [] := by
    rintro rfl
    have := ha [] 0 rfl
    omega
  obtain ⟨x, hxa⟩ : ∃ x, x ∈ a := List.exists_mem_of_ne_nil a ha0
  have hsub : ∀ z ∈ a, z ∈ D := by
    intro z hz
    apply h.subset
    obtain ⟨t, rfl⟩ : ∃ t, τ = t + 1 := ⟨τ - 1, by omega⟩
    rw [List.replicate_succ, List.flatten_cons]
    exact List.mem_append_left _ hz
  have hax : ∀ z ∈ a, z = x := fun z hz => hD z (hsub z hz) x (hsub x hxa)
  have hae : a = (List.replicate a.length [x]).flatten := by
    rw [List.flatten_replicate_singleton, List.eq_replicate_iff]
    exact ⟨rfl, hax⟩
  have h1 := ha [x] a.length hae
  rw [h1] at hae
  simp only [List.replicate_one, List.flatten_cons, List.flatten_nil, List.append_nil] at hae
  apply hrel 1 le_rfl (by omega)
  rw [(hT 1 le_rfl).1 rfl, hae]
  refine ⟨[x], rfl, ?_, rfl⟩
  show FreeGroup.IsReduced _
  rw [List.flatten_replicate_singleton, ← List.replicate_add]
  exact Low.isReduced_rep _ x

include hT in
theorem tri_can1 (hodd : n % 2 = 1) (hτ : 1 ≤ τ) {D₁ D₂ : Wd m} (h1 : P719a.Lr D₁)
    (h2 : P719a.Lr D₂) (h3 : P719a.Lr (Low.can1 n (D₁ ++ D₂))) :
    (ctxR T).Tri D₁ D₂ (Low.can1 n (D₁ ++ D₂)) := by
  rw [ctxR_Tri]
  refine ⟨freeMod_lr1 T hT hτ h1, freeMod_lr1 T hT hτ h2, freeMod_lr1 T hT hτ h3, ?_⟩
  have hcl := Rank2.cl_can1 T hT hodd (D₁ ++ D₂)
  have : QuotientGroup.mk' (Rank2.N1 T)
      (FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk (Low.can1 n (D₁ ++ D₂)))⁻¹) = 1 := by
    rw [map_mul, map_inv, FreeGroup.mul_mk]
    show Rank2.cl T (D₁ ++ D₂) * (Rank2.cl T (Low.can1 n (D₁ ++ D₂)))⁻¹ = 1
    rw [hcl, mul_inv_cancel]
  exact (QuotientGroup.eq_one_iff _).1 this

include hT in
theorem tri_left_nil (hτ : 1 ≤ τ) {D : Wd m} (h : P719a.Lr D) : (ctxR T).Tri [] D D := by
  rw [ctxR_Tri]
  refine ⟨freeMod_lr1 T hT hτ P719a.lr_nil, freeMod_lr1 T hT hτ h, freeMod_lr1 T hT hτ h, ?_⟩
  simp only [mul_inv_cancel_right]
  exact one_mem _

include hT in
theorem tri_mid_nil (hτ : 1 ≤ τ) {D : Wd m} (h : P719a.Lr D) : (ctxR T).Tri D [] D := by
  rw [ctxR_Tri]
  refine ⟨freeMod_lr1 T hT hτ h, freeMod_lr1 T hT hτ P719a.lr_nil, freeMod_lr1 T hT hτ h, ?_⟩
  have e : FreeGroup.mk ([] : Wd m) = 1 := rfl
  rw [e, mul_one, mul_inv_cancel]
  exact one_mem _

end Tri

section Data

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

include hT hcan1 in
theorem turnDataG_rank2 (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 36 * τ + 14 ≤ n) :
    TurnDataG (ctxR T) P719a.Lr := by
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
      (ctxR T).Tri D₁ (List.replicate f c₁) D₃ ∧ P719a.Lr D₃ := by
    by_cases hcc : c.1 = c₁.1
    · have hLr : P719a.Lr (Low.can1 n (List.replicate e c ++ List.replicate f c₁)) := by
        apply lr_can1 (g := c.1) (by omega) hodd
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.eq_of_mem_replicate hz]
        · rw [List.eq_of_mem_replicate hz, hcc]
      exact ⟨L₀, List.replicate e c, _, hP, rfl,
        tri_can1 T hT hodd (by omega) (P719a.lr_rep e c) (P719a.lr_rep f c₁) hLr, hLr⟩
    · refine ⟨L₀ ++ List.replicate e c, [], List.replicate f c₁, by rw [hP, List.append_nil], ?_,
        tri_left_nil T hT (by omega) (P719a.lr_rep f c₁), P719a.lr_rep f c₁⟩
      rw [can1_two_diff hodd hcc (by omega) e he, List.append_assoc]
  have hright : ∃ E₂ E₃ R' : Wd m, S = E₂ ++ R' ∧
      Low.can1 n (List.replicate h' d₁ ++ List.replicate g d) ++ S₀ = E₃ ++ R' ∧
      (ctxR T).Tri (List.replicate h' d₁) E₂ E₃ ∧ P719a.Lr E₃ := by
    by_cases hdd : d₁.1 = d.1
    · have hLr : P719a.Lr (Low.can1 n (List.replicate h' d₁ ++ List.replicate g d)) := by
        apply lr_can1 (g := d₁.1) (by omega) hodd
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · rw [List.eq_of_mem_replicate hz]
        · rw [List.eq_of_mem_replicate hz, hdd]
      exact ⟨List.replicate g d, _, S₀, hS, rfl,
        tri_can1 T hT hodd (by omega) (P719a.lr_rep h' d₁) (P719a.lr_rep g d) hLr, hLr⟩
    · refine ⟨[], List.replicate h' d₁, List.replicate g d ++ S₀, by rw [hS, List.nil_append], ?_,
        tri_mid_nil T hT (by omega) (P719a.lr_rep h' d₁), P719a.lr_rep h' d₁⟩
      rw [can1_two_diff hodd hdd hg h' (by omega), List.append_assoc]
  obtain ⟨L', D₁, D₃, hPL, hJ1, htriD, hLD⟩ := hleft
  obtain ⟨E₂, E₃, R', hSR, hJ2, htriE, hLE⟩ := hright
  have hvl := congrArg List.length hv'
  simp only [List.length_append, List.length_replicate] at hvl
  have hVl : (τ + 1) * a.length ≤ V.length := by
    rw [e2]; omega
  refine ⟨a, v, L', D₁, List.replicate f c₁, D₃, V, List.replicate h' d₁, E₂, E₃, R', ha, hv,
    by change τ * a.length ≤ _; omega, by change _ < n * a.length; omega,
    ⟨hPL, hSR, by rw [hv'], ?_, ?_, htriD, htriE⟩, hVl, hLD, hLE⟩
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

end Data

section Blocks

open CanAlt

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem blk_factsBase (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {κ : ℚ} (hBd : S47.Bounded (RankR.ctxR T) κ X)
    (hκ : κ + ((9 * τ + 5 : ℕ) : ℚ) ≤ (n : ℚ)) {lbl : ℕ}
    (hlab : lbl ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X)
    {b : Blk (Fin m × Bool)} (hb : BlkOK (RankR.ctxR T) (5 * τ + 3) X lbl b) :
    ∃ c : Wd m, c ∈ (RankR.ctxR T).Root ∧ GoodX T tieW X c ∧ b.D.length ≤ b.ℓ ∧
      (3 * τ + 3) * c.length < min (b.ℓ - b.D.length) b.v.length ∧ FracPower c b.v ∧
      (RankR.ctxR T).Side b.D ∧ (RankR.ctxR T).Side b.E ∧
      (∃ P u S, Turned T tieW X P u S ∧ P.length + u.length ≤ b.p) ∧
      b.ℓ ≤ (b.D ++ b.v ++ b.E).length ∧ (b.ℓ < (b.D ++ b.v ++ b.E).length → b.q = b.p) ∧
      b.p ≤ b.q ∧ b.q ≤ X.length := by
  obtain ⟨a, hA⟩ := hb
  have hA' := hA
  have hR := blkA_right hA
  have hF := blkA_facts hA
  obtain ⟨P0, x0, k0, y0, S0, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', ho, ha, hab, hv, h1, h2, T2,
    n1, -, hD₂, hE₁, hfv, hkept, hℓ, hcut, -, hpq, hqX⟩ := hA'
  obtain ⟨-, -, -, -, hSD, hSE, -, -⟩ := hF
  have hww := winv_winv hC.inv_inv
  have hci : winv (RankR.ctxR T).inv a ∈ (RankR.ctxR T).Root := hC.root_inv a ha
  obtain ⟨hMx, hb0, hfb0, hkb0⟩ := occAux_data _ _ _ ho
  have hwX : X = P0 ++ (x0 ++ k0 ++ y0) ++ S0 := by
    have := TState.occ_word ho; rwa [TState.ofWord_word] at this
  have hfa : FracPower a (x0 ++ k0 ++ y0) := by
    have hfxa : FracPower a (x ++ k0 ++ y0) := hv.fracPower
    have hky : k0 ++ y0 <:+: x ++ k0 ++ y0 := ⟨x, [], by simp [List.append_assoc]⟩
    have hky0 : k0 ++ y0 <:+: x0 ++ k0 ++ y0 := ⟨x0, [], by simp [List.append_assoc]⟩
    have hb0l := (hC.root_primitive b0 hb0).length_pos
    have hτ1 : 1 ≤ (RankR.ctxR T).τ + 1 := by omega
    have : b0.length ≤ (k0 ++ y0).length := by
      simp only [List.length_append]
      have : 1 * b0.length ≤ ((RankR.ctxR T).τ + 1) * b0.length := Nat.mul_le_mul_right _ hτ1
      omega
    exact frac_of_same_len (hC.root_primitive a ha) (hC.root_primitive b0 hb0) hab
      (S71.fracPower_infix hfxa hky) (S71.fracPower_infix hfb0 hky0) (by omega) hfb0
  obtain ⟨hTu, hPl⟩ := turned_of_occ T tieW hC H hlab ho
  have hgood : GoodX T tieW X (winv (RankR.ctxR T).inv a) :=
    ⟨P0, x0 ++ k0 ++ y0, S0, hTu, Or.inr (by rw [hww]; exact hfa)⟩
  have hal : (winv (RankR.ctxR T).inv a).length = a.length := winv_length _ _
  have hBx : ((x0 ++ k0 ++ y0).length : ℚ) ≤ κ * b0.length :=
    hBd b0 hb0 _ ⟨P0, S0, by rw [hwX]⟩ hfb0
  obtain ⟨w, hw, hvw⟩ := hv
  have l1 := congrArg List.length hw
  have l2 := congrArg List.length T2.hv
  rw [hvw, winv_length] at l2
  rw [List.length_append, length_flatten_replicate] at l1
  simp only [List.length_append] at l2 l1
  change x.length < x0.length + (τ * a.length + (τ + 1) * a.length) at n1
  change D₂.length < τ * a.length at hD₂
  change E₁.length < τ * a.length at hE₁
  change _ = n * a.length at l1
  change b.D.length + b.v.length ≤ b.ℓ + (τ + τ + 1) * a.length at hkept
  have key : ((3 * τ + 3) * a.length : ℚ) + (2 * τ + 1) * a.length < b.v.length := by
    have hκ' : (κ + (9 * τ + 5)) * (a.length : ℚ) ≤ n * a.length :=
      mul_le_mul_of_nonneg_right (by push_cast at hκ; linarith) (by positivity)
    have e1 : ((n * a.length : ℕ) : ℚ) = (x.length : ℚ) + k0.length + y0.length + w.length := by
      rw [← l1]; push_cast; ring
    have e2 : (w.length : ℚ) = D₂.length + b.v.length + E₁.length := by exact_mod_cast l2
    have e3 : (x.length : ℚ) < x0.length + (τ * a.length + (τ + 1) * a.length) := by
      exact_mod_cast n1
    have e4 : (D₂.length : ℚ) < τ * a.length := by exact_mod_cast hD₂
    have e5 : (E₁.length : ℚ) < τ * a.length := by exact_mod_cast hE₁
    rw [← hab] at hBx
    simp only [List.length_append, Nat.cast_add] at hBx
    push_cast at e1
    nlinarith
  have hvl : (3 * τ + 3) * a.length + (2 * τ + 1) * a.length < b.v.length := by exact_mod_cast key
  have hDℓ : b.D.length ≤ b.ℓ := by
    have : (τ + τ + 1) * a.length = (2 * τ + 1) * a.length := by ring
    omega
  refine ⟨winv (RankR.ctxR T).inv a, hci, hgood, hDℓ, ?_, hfv, hSD, hSE, ?_, hℓ, hcut, hpq, hqX⟩
  · rw [hal]
    have : (τ + τ + 1) * a.length = (2 * τ + 1) * a.length := by ring
    omega
  · obtain ⟨P0', x0', k0', y0', S0', b0', E₂', ho', -, hS'⟩ := hR
    obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique hC ho ho'
    subst eP ex ek ey eS
    refine ⟨P0, x0 ++ k0 ++ y0, S0, hTu, ?_⟩
    have l3 := congrArg List.length hwX
    have l4 := congrArg List.length hS'
    simp only [List.length_append, List.length_drop] at l3 l4
    simp only [List.length_append]
    omega

end Blocks

section Alt

open CanAlt

variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = Low.can1 n X)

theorem altWord_congr_word {α : Type*} (W : List α) (q₀ : ℕ) {Bk Bk' : ℕ → Blk α} {i : ℕ}
    (h : ∀ j, j < i → (Bk j).word W = (Bk' j).word W) : altWord W q₀ Bk i = altWord W q₀ Bk' i := by
  unfold altWord
  rw [range_flatten_congr h]

include hT hcan1 in
theorem altLetter2_holds (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) :
    AltLetter2 T ((n : ℚ) - (9 * (τ : ℚ) + 5)) := by
  intro X hX
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have H := wordHyp_Z T hτ kappa0_ok hX
  have hBd := hX.2
  have hκBase : ((n : ℚ) - (9 * (τ : ℚ) + 5)) + ((9 * τ + 5 : ℕ) : ℚ) ≤ (n : ℚ) := by
    push_cast; linarith
  obtain ⟨q₀, Bk, hcan, hok, hG, hcl, h0, hlast⟩ :=
    canR_altG hC (turnDataG_rank2 T hT hcan1 hodd hτ (by omega)) H (thr n τ) mSeq (tieCR T X)
  set σ := (ctxR T).canCfgW (5 * τ + 3) (thr n τ) mSeq (tieCR T X) X with hσ
  have hs := TState.ofWord_invG hC H
  have hlab : ∀ j, j < σ.length → σ.getD j 0 ∈ σ := fun j hj => by
    rw [getD_lt σ hj]; exact List.getElem_mem hj
  have hocc : ∀ j, j < σ.length → ∃ P x k y S b,
      (TState.ofWord (ctxR T) (5 * τ + 3) X).Occ (ctxR T) (σ.getD j 0) P x k y S b := fun j hj =>
    TState.occ_exists hs (mem_labels_of_canCfg (hlab j hj))
  have hturned : ∀ j, j < σ.length → ∀ P x k y S b,
      (TState.ofWord (ctxR T) (5 * τ + 3) X).Occ (ctxR T) (σ.getD j 0) P x k y S b →
      Turned T (tieCR T) X P (x ++ k ++ y) S ∧ (P ++ x).length ≤ P.length + (x ++ k ++ y).length ∧
        P.length + (x ++ k ++ y).length ≤ X.length := by
    intro j hj P x k y S b ho
    refine ⟨(turned_of_occ T (tieCR T) hC H (hlab j hj) ho).1, by simp only [List.length_append]; omega, ?_⟩
    have hw := TState.occ_word ho
    rw [TState.ofWord_word] at hw
    have := congrArg List.length hw
    simp only [List.length_append] at this ⊢
    omega
  let r : ℕ → ℕ := fun j => min ((Bk j).ℓ - (Bk j).D.length) (Bk j).v.length
  let s : ℕ → ℕ := fun j => (Bk j).ℓ - (Bk j).D.length - (Bk j).v.length
  let Bk2 : ℕ → Blk (Fin m × Bool) := fun j =>
    ⟨(Bk j).D, (Bk j).v.take (r j), (Bk j).E.take (s j),
      ((Bk j).D ++ (Bk j).v.take (r j) ++ (Bk j).E.take (s j)).length, (Bk j).p, (Bk j).q⟩
  have hfacts : ∀ j, j < σ.length → ∃ c : Wd m, c ∈ (ctxR T).Root ∧ (Bk j).D.length ≤ (Bk j).ℓ ∧
      (3 * τ + 3) * c.length < r j ∧ FracPower c (Bk j).v ∧
      (∃ P u S, Turned T (tieCR T) X P u S ∧ P.length + u.length ≤ (Bk j).p) ∧
      (Bk j).p ≤ (Bk j).q ∧ (Bk j).q ≤ X.length := by
    intro j hj
    obtain ⟨c, hc, -, hDℓ, hr, hfv, -, -, hgd, -, -, hpq, hqX⟩ :=
      blk_factsBase T (tieCR T) hC H hBd hκBase (hlab j hj) (hok j hj)
    exact ⟨c, hc, hDℓ, hr, hfv, hgd, hpq, hqX⟩
  have hword : ∀ j, j < σ.length → (Bk2 j).word X = (Bk j).word X := by
    intro j hj
    obtain ⟨c, -, hDℓ, -⟩ := hfacts j hj
    show ((Bk j).D ++ (Bk j).v.take (r j) ++ (Bk j).E.take (s j)).take
        ((Bk j).D ++ (Bk j).v.take (r j) ++ (Bk j).E.take (s j)).length ++
        wseg X (Bk j).p (Bk j).q = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).take (Bk j).ℓ ++
        wseg X (Bk j).p (Bk j).q
    rw [List.take_length, GapMid.kept_split _ _ _ hDℓ]
  refine ⟨q₀, σ.length, Bk2, ?_, ?_, h0, ?_, ?_⟩
  · rw [show canRw T (tieCR T) X = (ctxR T).canR (5 * τ + 3) (thr n τ) mSeq (tieCR T X) X from rfl,
      hcan, altWord_congr_word X q₀ (fun j hj => (hword j hj).symm)]
  · rcases Nat.eq_zero_or_pos σ.length with ht | ht
    · rw [h0 ht]
    · obtain ⟨P, x, k, y, S, b, ho⟩ := hocc 0 ht
      have := (hlast ht).2 P x k y S b ho
      have := hturned 0 ht P x k y S b ho
      omega
  · intro ht
    obtain ⟨P, x, k, y, S, b, ho⟩ := hocc 0 ht
    have h1 := ((hlast ht).2 P x k y S b ho).1
    obtain ⟨hTu, h2, -⟩ := hturned 0 ht P x k y S b ho
    exact ⟨P, x ++ k ++ y, S, hTu, by omega⟩
  · intro j hj
    obtain ⟨c, hc, hDℓ, hr, hfv, hgd, hpq, hqX⟩ := hfacts j hj
    obtain ⟨hLD, hLE⟩ := hG j hj
    refine ⟨rfl, hLD, P719a.lr_infix hLE (List.take_prefix _ _).isInfix,
      ⟨c, hc, S71.fracPower_infix hfv (List.take_prefix _ _).isInfix, ?_⟩, hpq, hqX, hgd, ?_, ?_⟩
    · show (2 * τ + 2) * c.length ≤ ((Bk j).v.take (r j)).length
      rw [List.length_take]
      have : (2 * τ + 2) * c.length ≤ (3 * τ + 3) * c.length := Nat.mul_le_mul_right _ (by omega)
      have : r j ≤ (Bk j).v.length := Nat.min_le_right _ _
      omega
    · intro hj1
      obtain ⟨P, x, k, y, S, b, ho⟩ := hocc (j + 1) hj1
      have h1 := hcl j hj1 P x k y S b ho
      obtain ⟨hTu, h2, -⟩ := hturned (j + 1) hj1 P x k y S b ho
      exact ⟨P, x ++ k ++ y, S, hTu, by show (Bk j).q ≤ _; omega⟩
    · intro hj1
      have := (hlast (by omega)).1
      rw [show σ.length - 1 = j by omega] at this
      exact this

end Alt

end GapMid2

end BurnsideOdd
