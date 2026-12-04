import BurnsideOdd.Sp12VMatched

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AH

open RankCtx RankR Ind S71 S71b S71c GapMid Sp12C Sp12X Sp12Y Sp12R Sp12V Low

variable {m n : ℕ}

set_option maxHeartbeats 1000000 in
theorem hat_cover (s : Final5.Stage3 m n 12 1) (odd : n % 2 = 1) (hn : 449 ≤ n)
    {P u S P' w S' b a v L₀ V S₀ : Wd m} {c c₁ d₁ d : Fin m × Bool} {e f h g : ℕ}
    (hA : P ++ u ++ S ∈ (ctxR s.val).Can) (hmax : (ctxR s.val).MaxOcc P u S)
    (hb : b ∈ (ctxR s.val).Root) (hfb : FracPower b u)
    (h1 : ((ctxR s.val).τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * (ctxR s.val).S + (ctxR s.val).τ + 1) * b.length ≤ (ctxR s.val).n * b.length)
    (ha : a ∈ (ctxR s.val).Root) (hv : (ctxR s.val).IsCompl a u v)
    (Hh : (ctxR s.val).HatOcc P u S P' w S')
    (hL : P = L₀ ++ List.replicate e c) (hP₀ : L₀ = [] ∨ (1 ≤ e ∧ ∀ z ∈ L₀.getLast?, z.1 ≠ c.1))
    (hvf : v = List.replicate f c₁ ++ V ++ List.replicate h d₁) (hf : 1 ≤ f) (hh : 1 ≤ h)
    (hV : (∀ z ∈ V.head?, z.1 ≠ c₁.1) ∧ (∀ z ∈ V.getLast?, z.1 ≠ d₁.1) ∧ V ≠ [])
    (hS : S = List.replicate g d ++ S₀) (hS₀ : S₀ = [] ∨ (1 ≤ g ∧ ∀ z ∈ S₀.head?, z.1 ≠ d.1)) :
    P' ++ w ++ S' = L₀ ++ can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
        (can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀) ∧
      P'.length ≤ L₀.length + (can1 n (List.replicate e c ++ List.replicate f c₁)).length ∧
      L₀.length + (can1 n (List.replicate e c ++ List.replicate f c₁)).length + V.length ≤
        P'.length + w.length := by
  classical
  have hT : s.val.toTower.RelSpecUpTo 1 := s.property.1
  have hcan1 : ∀ X, s.val.can 1 X = can1 n X := s.property.2.2 rfl
  have hC : (ctxR s.val).Axioms := (hyps s.val (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  rw [ctxR_τ, ctxR_S, ctxR_n] at h2
  have h1' := h1
  rw [ctxR_τ] at h1
  obtain ⟨a₂, v₂, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha₂, hv₂, Tt, hLh, hRh, hweq, hMw⟩ :=
    Hh
  have hbl := (hC.root_primitive b hb).length_pos
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1'
  have hal₂ : a₂.length = b.length := hC.root_length_eq hb ha₂ hfb (IsCompl.fracPower hv₂) h1'
  have haa : a₂ = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hv₂
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [hal₂, hal])
      (by rw [hal]; nlinarith)
  rw [haa] at hv₂
  have hvv : v₂ = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hv₂
    have e' : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e']
  rw [hvv] at Tt
  have hlen := hv.length
  rw [ctxR_n, hal] at hlen
  obtain ⟨hcsD, hcsE, hvsum⟩ := hC.cost_sides ha hv Tt
  rw [ctxR_S, hal] at hcsD hcsE
  have nA : NF n (P ++ u ++ S) := (Rank2.mem_Can_ctxR1 s.val hcan1 odd hn3).mp hA
  have hun : u.length < n * a.length := by rw [hal]; omega
  have hvl : 12 ≤ v.length := by omega
  have nP : NF n P := nA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nSS : NF n S := nA.infix List.infix_append_right
  have nv : NF n v := Rank2.compl_nf s.val hT odd (by omega) (by omega) (by omega) ha hv
  have hvh : v.head? = some c₁ := by
    rw [hvf]
    obtain ⟨f₀, rfl⟩ : ∃ f₀, f = f₀ + 1 := ⟨f - 1, by omega⟩
    simp [List.replicate_succ]
  have hvl' : v.getLast? = some d₁ := by
    rw [hvf]
    obtain ⟨h₀, rfl⟩ : ∃ h₀, h = h₀ + 1 := ⟨h - 1, by omega⟩
    rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append]
    simp
  have hc : 1 ≤ e → c ≠ li c₁ := by
    intro he1 e'
    have hLl : P.getLast? = some c := by
      obtain ⟨e₀, rfl⟩ : ∃ e₀, e = e₀ + 1 := ⟨e - 1, by omega⟩
      rw [hL, List.replicate_succ', ← List.append_assoc, List.getLast?_append]
      simp
    apply Rank2.compl_first s.val ha hmax hv hun c hLl c₁ hvh
    rw [e', li_li]
  have hd : 1 ≤ g → d₁ ≠ li d := by
    intro hg1 e'
    have hSh : S.head? = some d := by
      obtain ⟨g₀, rfl⟩ : ∃ g₀, g = g₀ + 1 := ⟨g - 1, by omega⟩
      rw [hS]
      simp [List.replicate_succ]
    exact Rank2.compl_last s.val ha hmax hv hun d₁ hvl' d hSh e'
  have hres0 : (ctxR s.val).can (P ++ v ++ S) = L₀ ++ can1 n (List.replicate e c ++ List.replicate f c₁) ++ V ++
      can1 n (List.replicate h d₁ ++ List.replicate g d) ++ S₀ := by
    rw [Rank2.can_ctxR1 s.val hcan1]
    have nP' : NF n (L₀ ++ List.replicate e c) := by rw [← hL]; exact nP
    have nv' : NF n (List.replicate f c₁ ++ V ++ List.replicate h d₁) := by rw [← hvf]; exact nv
    have nS' : NF n (List.replicate g d ++ S₀) := by rw [← hS]; exact nSS
    have := Rank2.turn_explicit s.val hT hcan1 odd hn3 nP' nv' nS' hf hh hP₀ hS₀ (Or.inr hV) hc hd
    rw [hL, hvf, hS, this]
  have hb' := hC.root_inv a ha
  rw [ctxR_winv] at hb'
  have hline : v ++ FreeGroup.invRev u = (List.replicate n (FreeGroup.invRev a)).flatten := by
    have r := hv.append_winv
    rw [ctxR_winv, ctxR_n, ctxR_winv] at r
    exact r
  have fp : FracPower (FreeGroup.invRev a) v :=
    ⟨n, (show v <+: (List.replicate n (FreeGroup.invRev a)).flatten from ⟨_, hline⟩).isInfix⟩
  have hia : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have hVlen : v.length = f + V.length + h := by rw [hvf]; simp; omega
  have lf := (line_run_lengths s hn hb' fp (show List.replicate f c₁ <:+: v by
    rw [hvf, List.append_assoc]; exact List.infix_append_left)).2
  have rf := (line_run_lengths s hn hb' fp (show List.replicate h d₁ <:+: v by
    rw [hvf]; exact List.infix_append_right)).2
  rw [hia] at lf rf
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
  have hRB : R = (L₀ ++ cL) ++ (V ++ Rest) := by
    rw [hR, hres0, hcL, hRest]; simp [List.append_assoc]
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
      rw [hia, ← hK₁, ← hLq]; omega, Sp12V.pw_add_mul]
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
  let hfw : ℕ → Option (Fin m × Bool) := fun p => pw cw (r + p + K₂ - P'.length)
  have hfper : ∀ p, hfw (p + a.length) = hfw p := by
    intro p
    show pw cw (r + (p + a.length) + K₂ - P'.length) = pw cw (r + p + K₂ - P'.length)
    rw [show r + (p + a.length) + K₂ - P'.length = (r + p + K₂ - P'.length) + cw.length by
      rw [hlenc]; omega, pw_add_length]
  have hRw : ∀ p, P'.length ≤ p → p < P'.length + w.length → R[p]? = hfw p := by
    intro p hp1 hp2
    obtain ⟨t, rfl⟩ : ∃ t, p = P'.length + t := ⟨p - P'.length, by omega⟩
    rw [hRA, List.append_assoc, get_right, List.getElem?_append_left (by omega), hr t (by omega)]
    show pw cw (r + t) = pw cw (r + (P'.length + t) + K₂ - P'.length)
    rw [show r + (P'.length + t) + K₂ - P'.length = (r + t) + cw.length * P'.length by
      rw [hlenc, ← hK₂]; omega, Sp12V.pw_add_mul]
  have hpos : 0 < a.length := by omega
  have agree : ∀ p, hfw p = ℓf p := by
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
  refine ⟨?_, ?_, ?_⟩
  · rw [← hRA, hRB, hcL, hRest]; simp [List.append_assoc]
  · rw [← hcL]; omega
  · rw [← hcL]; omega

end BurnsideOdd.Sp12AH
