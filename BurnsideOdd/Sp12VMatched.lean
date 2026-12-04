import BurnsideOdd.Sp12VSmall
import BurnsideOdd.Sp12YMarkedVertex

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12V

open RankCtx RankR Ind S71 S71b S71c GapMid Sp12C Sp12X Sp12Y Sp12R Low

variable {m n : ℕ}

theorem periodic_mul {α : Type*} {F : ℕ → Option α} {p : ℕ} (hF : ∀ i, F (i + p) = F i) :
    ∀ k i, F (i + k * p) = F i := by
  intro k
  induction k with
  | zero => intro i; simp
  | succ k ih => intro i; rw [Nat.succ_mul, ← Nat.add_assoc, hF, ih]

theorem agree_all {α : Type*} {F G : ℕ → Option α} {p : ℕ} (hF : ∀ i, F (i + p) = F i)
    (hG : ∀ i, G (i + p) = G i) (hp : 0 < p) (p₀ : ℕ)
    (h : ∀ t, t < p → F (p₀ + t) = G (p₀ + t)) (i : ℕ) : F i = G i := by
  have hF' : ∀ t, F (p₀ + (t + p)) = F (p₀ + t) := fun t => by rw [← Nat.add_assoc, hF]
  have hG' : ∀ t, G (p₀ + (t + p)) = G (p₀ + t) := fun t => by rw [← Nat.add_assoc, hG]
  have all := per_agree (F := fun t => F (p₀ + t)) (G := fun t => G (p₀ + t)) hF' hG' hp h
  have le : p₀ ≤ p₀ * p := Nat.le_mul_of_pos_right _ hp
  have e : i + p₀ * p = p₀ + (i + p₀ * p - p₀) := by omega
  rw [← periodic_mul hF p₀ i, ← periodic_mul hG p₀ i, e]
  exact all _

theorem pw_add_mul {α : Type*} (w : List α) (i k : ℕ) : pw w (i + w.length * k) = pw w i := by
  unfold pw
  rw [Nat.add_mul_mod_self_left]

theorem isFrac_of_letters {C : RankCtx (Fin m × Bool)} (hC : C.Axioms) {c Q : Wd m}
    (hc : c ∈ C.Root) (ρ : ℕ) (h : ∀ i, i < Q.length → Q[i]? = pw c (ρ + i)) : C.IsFrac Q := by
  have hcl := (hC.root_primitive c hc).length_pos
  have hl' : (c.rotate ρ).length = c.length := List.length_rotate _ _
  refine ⟨c.rotate ρ, hC.root_rotate c hc ρ, Q.length, ?_⟩
  exact (prefix_pow_of_letters (by rw [hl']; exact hcl)
    (fun i hi => by rw [h i hi, pw_rotate hcl])).isInfix

theorem hatMatched (odd : n % 2 = 1) (hn : 449 ≤ n) : HatMatched m n := by
  intro s P u S P' w S' b hA hmax hb hfb h1 h2 Hh
  classical
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hC : (ctxR s.val).Axioms := (hyps s.val (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  rw [ctxR_τ, ctxR_S, ctxR_n] at h2
  have h1' := h1
  rw [ctxR_τ] at h1
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, Tt, hLh, hRh, hweq, hMw⟩ := Hh
  have hbl := (hC.root_primitive b hb).length_pos
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1'
  have hlen := hv.length
  rw [ctxR_n, hal] at hlen
  obtain ⟨hcsD, hcsE, hvsum⟩ := hC.cost_sides ha hv Tt
  rw [ctxR_S, hal] at hcsD hcsE
  have nA : NF n (P ++ u ++ S) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp hA
  have hun : u.length < n * a.length := by rw [hal]; omega
  have hvl : 12 ≤ v.length := by omega
  obtain ⟨L₀, V, S₀, c, c₁, d₁, d, e, f, h, g, hL, hvf, hS, hP₀, hS₀, -, -, hf, hh, -, -, -, -,
    hlenW, -, hres⟩ := Rank2.turn_shape s.val hT hcan1 odd hn3 (by omega) (by omega) ha nA hmax hv
      hun hvl
  have hb' := hC.root_inv a ha
  rw [ctxR_winv] at hb'
  have hline : v ++ FreeGroup.invRev u = (List.replicate n (FreeGroup.invRev a)).flatten := by
    have r := hv.append_winv
    rw [ctxR_winv, ctxR_n, ctxR_winv] at r
    exact r
  have fp : FracPower (FreeGroup.invRev a) v :=
    ⟨n, (show v <+: (List.replicate n (FreeGroup.invRev a)).flatten from ⟨_, hline⟩).isInfix⟩
  have lf := (line_run_lengths s hn hb' fp (show List.replicate f c₁ <:+: v by
    rw [hvf, List.append_assoc]; exact List.infix_append_left)).2
  have rf := (line_run_lengths s hn hb' fp (show List.replicate h d₁ <:+: v by
    rw [hvf]; exact List.infix_append_right)).2
  rw [FreeGroup.invRev_length] at lf rf
  have hia : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have hVlen : v.length = f + V.length + h := by rw [hvf]; simp; omega
  have hvL : ∀ j, j < v.length → v[j]? = pw (FreeGroup.invRev a) j := by
    intro j hj
    have e1 : v[j]? = (v ++ FreeGroup.invRev u)[j]? := (List.getElem?_append_left hj).symm
    rw [e1, hline]
    apply flat_letter
    rw [← hline]; simp only [List.length_append]; omega
  obtain ⟨cL, hcL⟩ : ∃ cL, cL = can1 n (List.replicate e c ++ List.replicate f c₁) := ⟨_, rfl⟩
  obtain ⟨Rest, hRest⟩ : ∃ Rest, Rest = can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀ :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (ctxR s.val).can (P ++ v ++ S) := ⟨_, rfl⟩
  have nL0 : NF n (L₀ ++ List.replicate e c) := by
    rw [← hL]; exact nA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS0 : NF n (List.replicate g d ++ S₀) := by
    rw [← hS]; exact nA.infix List.infix_append_right
  have hRB : R = (L₀ ++ cL) ++ (V ++ Rest) := by
    have := hres L₀ S₀ nL0 hP₀ nS0 hS₀
    rw [← hL, ← hS] at this
    rw [hR, this, hcL, hRest]; simp [List.append_assoc]
  have hRA : R = P' ++ w ++ S' := by
    rw [hR, Tt.hres, hweq]
    have e1 : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e1, hLh, hRh]; simp [List.append_assoc]
  have nR : NF n R := by rw [hR]; exact (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp (hC.can_mem _)
  obtain ⟨j, hjf, hjD, hjmax⟩ : ∃ j, f ≤ j ∧ D₂.length ≤ j ∧ (j = f ∨ j = D₂.length) :=
    ⟨max f D₂.length, le_max_left _ _, le_max_right _ _, by omega⟩
  have hj1 : j ≤ f + V.length := by omega
  have hj2 : j ≤ D₂.length + v'.length := by omega
  have vtA := type2_vertex s odd hn Tt hjD hj2
  have vtB : can1 n (P ++ v.take j) = L₀ ++ cL ++ V.take (j - f) := by
    have hvt : v.take j = List.replicate f c₁ ++ V.take (j - f) := by
      rw [hvf, List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega),
        List.take_append_of_le_length (by simp; omega)]
      simp
    apply Rank2.can1_eq_of s.val hT hcan1 odd hn3
    · apply nR.infix
      refine ⟨[], V.drop (j - f) ++ Rest, ?_⟩
      rw [hRB]
      simp only [List.nil_append, List.append_assoc]
      congr 1
      congr 1
      rw [← List.append_assoc, List.take_append_drop]
    · rw [hvt, hL, hcL]
      simp only [Rank2.cl_append, Rank2.cl_can1 s.val hT odd, mul_assoc]
  have hO : L'.length + D₃.length + f = L₀.length + cL.length + D₂.length := by
    have := congrArg List.length (vtA.symm.trans vtB)
    simp only [List.length_append, List.length_take] at this
    omega
  obtain ⟨Lq, hLq⟩ : ∃ Lq, Lq = (L₀ ++ cL).length := ⟨_, rfl⟩
  have hLq' : Lq = L₀.length + cL.length := by rw [hLq, List.length_append]
  have hPx : P'.length + x₁.length = L'.length + D₃.length := by
    have := congrArg List.length hLh
    simp only [List.length_append] at this
    omega
  have hwl : w.length = x₁.length + v'.length + y₁.length := by rw [hweq]; simp; omega
  have hRl : R.length = Lq + V.length + Rest.length := by
    rw [hRB, hLq]; simp only [List.length_append]; omega
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = a.length * Lq := ⟨_, rfl⟩
  have hK₁l : Lq ≤ K₁ := by rw [hK₁]; exact Nat.le_mul_of_pos_left _ (by omega)
  let ℓf : ℕ → Option (Fin m × Bool) := fun p => pw (FreeGroup.invRev a) (f + p + K₁ - Lq)
  have hℓper : ∀ p, ℓf (p + a.length) = ℓf p := by
    intro p
    show pw (FreeGroup.invRev a) (f + (p + a.length) + K₁ - Lq) =
      pw (FreeGroup.invRev a) (f + p + K₁ - Lq)
    rw [show f + (p + a.length) + K₁ - Lq = (f + p + K₁ - Lq) + (FreeGroup.invRev a).length by
      rw [hia]; omega, pw_add_length]
  have hRV : ∀ p, Lq ≤ p → p < Lq + V.length → R[p]? = ℓf p := by
    intro p hp1 hp2
    obtain ⟨t, rfl⟩ : ∃ t, p = Lq + t := ⟨p - Lq, by omega⟩
    rw [hRB, hLq, get_right, List.getElem?_append_left (by omega)]
    have e1 : V[t]? = v[f + t]? := by
      rw [hvf, List.append_assoc]
      have := get_right (List.replicate f c₁) (V ++ List.replicate h d₁) t
      simp only [List.length_replicate] at this
      rw [this, List.getElem?_append_left (by omega)]
    rw [e1, hvL _ (by omega)]
    show pw (FreeGroup.invRev a) (f + t) = pw (FreeGroup.invRev a) (f + ((L₀ ++ cL).length + t) + K₁ - Lq)
    rw [show f + ((L₀ ++ cL).length + t) + K₁ - Lq = (f + t) + (FreeGroup.invRev a).length * Lq by
      rw [hia, ← hK₁, ← hLq]; omega, pw_add_mul]
  obtain ⟨cw, hcw, hcwf⟩ := hMw.1
  have hv'v : v' <:+: v := ⟨D₂, E₁, Tt.hv.symm⟩
  have hfv' : FracPower (FreeGroup.invRev a) v' := S47.frac_sub fp hv'v
  have hcv' : FracPower cw v' := S47.frac_sub hcwf ⟨x₁, y₁, by rw [hweq]⟩
  have hv'big : 13 * a.length < v'.length := by omega
  have hlenc : cw.length = (FreeGroup.invRev a).length :=
    hC.root_length_eq hb' hcw hfv' hcv' (by rw [ctxR_τ, hia]; omega)
  rw [hia] at hlenc
  obtain ⟨r, hr⟩ := hcwf.letters
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = a.length * P'.length := ⟨_, rfl⟩
  have hK₂l : P'.length ≤ K₂ := by rw [hK₂]; exact Nat.le_mul_of_pos_left _ (by omega)
  let hf : ℕ → Option (Fin m × Bool) := fun p => pw cw (r + p + K₂ - P'.length)
  have hfper : ∀ p, hf (p + a.length) = hf p := by
    intro p
    show pw cw (r + (p + a.length) + K₂ - P'.length) = pw cw (r + p + K₂ - P'.length)
    rw [show r + (p + a.length) + K₂ - P'.length = (r + p + K₂ - P'.length) + cw.length by
      rw [hlenc]; omega, pw_add_length]
  have hRw : ∀ p, P'.length ≤ p → p < P'.length + w.length → R[p]? = hf p := by
    intro p hp1 hp2
    obtain ⟨t, rfl⟩ : ∃ t, p = P'.length + t := ⟨p - P'.length, by omega⟩
    rw [hRA, List.append_assoc, get_right, List.getElem?_append_left (by omega), hr t (by omega)]
    show pw cw (r + t) = pw cw (r + (P'.length + t) + K₂ - P'.length)
    rw [show r + (P'.length + t) + K₂ - P'.length = (r + t) + cw.length * P'.length by
      rw [hlenc, ← hK₂]; omega, pw_add_mul]
  have hpos : 0 < a.length := by omega
  have agree : ∀ p, hf p = ℓf p := by
    apply agree_all hfper hℓper hpos (max P'.length Lq)
    intro t ht
    rw [← hRw _ (by omega) (by omega), hRV _ (by omega) (by omega)]
  have hleft : P'.length ≤ Lq := by
    by_contra hgt
    push_neg at hgt
    have hne : P' ≠ [] := by intro e; rw [e] at hgt; simp at hgt
    have hP'd := List.dropLast_append_getLast hne
    have hdl : P'.dropLast.length = P'.length - 1 := by simp
    have hR2 : R = P'.dropLast ++ ([P'.getLast hne] ++ w ++ []) ++ S' := by
      rw [hRA]; conv_lhs => rw [← hP'd]
      simp [List.append_assoc]
    have hfr : (ctxR s.val).IsFrac ([P'.getLast hne] ++ w ++ []) := by
      apply isFrac_of_letters hC hb' (f + (P'.length - 1) + K₁ - Lq)
      intro i hi
      have hRi : R[P'.length - 1 + i]? = ([P'.getLast hne] ++ w ++ [])[i]? := by
        rw [hR2, List.append_assoc, ← hdl, get_right, List.getElem?_append_left hi]
      rw [← hRi]
      have hl : R[P'.length - 1 + i]? = ℓf (P'.length - 1 + i) := by
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact hRV _ (by omega) (by omega)
        · rw [hRw _ (by omega) (by simp at hi; omega), agree]
      rw [hl]
      show pw (FreeGroup.invRev a) (f + (P'.length - 1 + i) + K₁ - Lq) =
        pw (FreeGroup.invRev a) (f + (P'.length - 1) + K₁ - Lq + i)
      congr 1
      omega
    have := (hMw.2 [P'.getLast hne] [] P'.dropLast S' hP'd.symm rfl hfr).1
    simp at this
  have hright : Lq + V.length ≤ P'.length + w.length := by
    by_contra hlt
    push_neg at hlt
    have hne : S' ≠ [] := by
      intro e
      have := congrArg List.length hRA
      rw [e, hRl] at this
      simp only [List.length_append, List.length_nil] at this
      omega
    have hS'd : S' = [S'.head hne] ++ S'.tail := by simp
    have hR2 : R = P' ++ ([] ++ w ++ [S'.head hne]) ++ S'.tail := by
      rw [hRA]; conv_lhs => rw [hS'd]
      simp [List.append_assoc]
    have hfr : (ctxR s.val).IsFrac ([] ++ w ++ [S'.head hne]) := by
      apply isFrac_of_letters hC hb' (f + P'.length + K₁ - Lq)
      intro i hi
      have hRi : R[P'.length + i]? = ([] ++ w ++ [S'.head hne])[i]? := by
        rw [hR2, List.append_assoc, get_right, List.getElem?_append_left hi]
      rw [← hRi]
      have hl : R[P'.length + i]? = ℓf (P'.length + i) := by
        simp only [List.nil_append, List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_ge i w.length with hi1 | hi1
        · rw [hRw _ (by omega) (by omega), agree]
        · exact hRV _ (by omega) (by omega)
      rw [hl]
      show pw (FreeGroup.invRev a) (f + (P'.length + i) + K₁ - Lq) =
        pw (FreeGroup.invRev a) (f + P'.length + K₁ - Lq + i)
      congr 1
      omega
    have := (hMw.2 [] [S'.head hne] P' S'.tail (by simp) hS'd hfr).2
    simp at this
  rw [hal] at lf rf
  omega

theorem rankTwoProduct_of_smallAdjRun (odd : n % 2 = 1) (hn : 449 ≤ n) (sa : SmallAdjRun m n) :
    RankTwoProduct m n 12 :=
  rankTwoProduct_of_matched odd hn (hatMatched odd hn) sa

end BurnsideOdd.Sp12V
