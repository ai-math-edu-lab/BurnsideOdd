import BurnsideOdd.Sp12CC

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12D

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Sp12C

section Words

variable {m : ℕ}

theorem w0_eq (a₀ a₁ : Wd m) (mm : ℕ) :
    w0 a₀ a₁ mm = (List.replicate mm (a₀ ++ a₁)).flatten ++ a₀ := rfl

theorem w0_prefix (a₀ a₁ : Wd m) (mm : ℕ) :
    w0 a₀ a₁ mm <+: (List.replicate (mm+1) (a₀ ++ a₁)).flatten := by
  rw [w0_eq, flatten_replicate_succ']
  exact (List.prefix_append_right_inj _).mpr (List.prefix_append _ _)

theorem w0_length (a₀ a₁ : Wd m) (mm : ℕ) :
    (w0 a₀ a₁ mm).length = mm * (a₀ ++ a₁).length + a₀.length := by
  rw [w0_eq, List.length_append, length_flatten_replicate]

theorem intrusion_word {a₀ a₁ G c : Wd m} {τ mm ι : ℕ}
    (ha : Primitive (a₀ ++ a₁)) (ha₁ : a₁ ≠ []) (hτ : 2 ≤ τ) (hmm : τ ≤ mm) (hG : G ≠ [])
    (hfirst : G.head? ≠ (a₀ ++ a₁)[a₀.length]?)
    (hlast : G.getLast? ≠ (a₀ ++ a₁).getLast?)
    (hprim : Primitive (w0 a₀ a₁ mm ++ G))
    (hc : c.length < τ * (a₀ ++ a₁).length)
    (hf : FracPower c (w0 a₀ a₁ mm ++ G ++ (w0 a₀ a₁ mm).take ι)) :
    ι ≤ (a₀ ++ a₁).length + a₀.length := by
  by_contra hι
  push Not at hι
  have hp := ha.length_pos
  have h1 : 0 < a₁.length := List.length_pos_iff.mpr ha₁
  have hal : (a₀ ++ a₁).length = a₀.length + a₁.length := List.length_append
  have wl := w0_length a₀ a₁ mm
  have h2p : 2 * (a₀ ++ a₁).length ≤ mm * (a₀ ++ a₁).length := Nat.mul_le_mul_right _ (by omega)
  apply intrusion_list (a := a₀ ++ a₁) (a₀ := a₀) (B := c) (M := G)
    (y := (w0 a₀ a₁ mm).take ι) (u := w0 a₀ a₁ mm ++ G ++ (w0 a₀ a₁ mm).take ι)
    (τ := τ) (m := mm) (N := mm+1) ha (List.prefix_append _ _) (by omega) hτ hmm hG hfirst hlast
    (by rw [← w0_eq]; exact hprim) hc
    ((List.take_prefix _ _).trans (w0_prefix a₀ a₁ mm))
    (by rw [List.length_take]; omega) hf
  rw [← w0_eq]

theorem intrusion_word_left {a₀ a₁ G c : Wd m} {τ mm ι : ℕ}
    (ha : Primitive (a₀ ++ a₁)) (ha₁ : a₁ ≠ []) (hτ : 2 ≤ τ) (hmm : τ ≤ mm) (hG : G ≠ [])
    (hfirst : G.head? ≠ (a₀ ++ a₁)[a₀.length]?)
    (hlast : G.getLast? ≠ (a₀ ++ a₁).getLast?)
    (hprim : Primitive (w0 a₀ a₁ mm ++ G))
    (hc : c.length < τ * (a₀ ++ a₁).length)
    (hf : FracPower c ((w0 a₀ a₁ mm).drop ((w0 a₀ a₁ mm).length - ι) ++ G ++ w0 a₀ a₁ mm)) :
    ι ≤ (a₀ ++ a₁).length + a₀.length := by
  have h1 : 0 < a₁.length := List.length_pos_iff.mpr ha₁
  have wrev : (w0 a₀ a₁ mm).reverse = w0 a₀.reverse a₁.reverse mm := by
    rw [w0_eq, pow_append_comm, List.reverse_append, S71.reverse_pow, List.reverse_append, w0_eq]
  have ha' : Primitive (a₀.reverse ++ a₁.reverse) := by
    have h := primitive_reverse (primitive_append_comm ha)
    rwa [List.reverse_append] at h
  have ha₁' : a₁.reverse ≠ [] := fun h => ha₁ (List.reverse_eq_nil_iff.mp h)
  have hG' : G.reverse ≠ [] := fun h => hG (List.reverse_eq_nil_iff.mp h)
  have l0 : (a₀.reverse ++ a₁.reverse)[a₀.reverse.length]? = a₁.reverse.head? := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.head?_eq_getElem?]
  have ll : (a₀ ++ a₁).getLast? = a₁.getLast? := by
    rw [List.getLast?_append]
    cases h : a₁.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) ha₁
    | some x => simp
  have l1 : (a₀.reverse ++ a₁.reverse).getLast? = a₁.reverse.getLast? := by
    rw [List.getLast?_append]
    cases h : a₁.reverse.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) ha₁'
    | some x => simp
  have f0 : (a₀ ++ a₁)[a₀.length]? = a₁.head? := by
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.head?_eq_getElem?]
  have hfirst' : G.reverse.head? ≠ (a₀.reverse ++ a₁.reverse)[a₀.reverse.length]? := by
    rw [l0, List.head?_reverse, List.head?_reverse, ← ll]; exact hlast
  have hlast' : G.reverse.getLast? ≠ (a₀.reverse ++ a₁.reverse).getLast? := by
    rw [l1, List.getLast?_reverse, List.getLast?_reverse, ← f0]; exact hfirst
  have hprim' : Primitive (w0 a₀.reverse a₁.reverse mm ++ G.reverse) := by
    have h := primitive_reverse (primitive_append_comm hprim)
    rwa [List.reverse_append, wrev] at h
  have hc' : c.reverse.length < τ * (a₀.reverse ++ a₁.reverse).length := by
    simp only [List.length_reverse, List.length_append] at hc ⊢; omega
  have hf' : FracPower c.reverse
      (w0 a₀.reverse a₁.reverse mm ++ G.reverse ++ (w0 a₀.reverse a₁.reverse mm).take ι) := by
    have h := fracPower_reverse hf
    have e : ∀ W : Wd m, (W.drop (W.length - ι) ++ G ++ W).reverse =
        W.reverse ++ G.reverse ++ W.reverse.take ι := by
      intro W
      rw [List.reverse_append, List.reverse_append, List.take_reverse, List.append_assoc]
    rwa [e, wrev] at h
  have := intrusion_word ha' ha₁' hτ hmm hG' hfirst' hlast' hprim' hc' hf'
  simp only [List.length_append, List.length_reverse] at this ⊢
  omega

end Words

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem blocked_first {V a₀ a₁ G : Wd m} {kr mm : ℕ} (data : R78Data T V a₀ a₁ G kr mm)
    (hG : G ≠ []) : G.head? ≠ (a₀ ++ a₁)[a₀.length]? := by
  intro h
  obtain ⟨g, G', rfl⟩ := List.exists_cons_of_ne_nil hG
  obtain ⟨x, a₁', rfl⟩ := List.exists_cons_of_ne_nil data.2.1
  have hx : g = x := by
    simp only [List.head?_cons, List.getElem?_append_right (le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  subst hx
  have hpa : FracPower (a₀ ++ g :: a₁') ([] ++ w0 a₀ (g :: a₁') mm ++ [g]) := by
    rw [List.nil_append, w0_eq, List.append_assoc]
    exact fracPower_block mm ⟨a₁', by simp⟩
  rcases data.2.2.2.2 with h0 | hmax
  · exact hG h0
  · have := (hmax.2 [] [g] List.nil_suffix ⟨G', rfl⟩ hpa).2
    simp at this

theorem blocked_last {V a₀ a₁ G : Wd m} {kr mm : ℕ} (data : R78Data T V a₀ a₁ G kr mm)
    (hG : G ≠ []) : G.getLast? ≠ (a₀ ++ a₁).getLast? := by
  intro h
  obtain ⟨G', g, rfl⟩ : ∃ G' g, G = G' ++ [g] :=
    ⟨G.dropLast, G.getLast hG, (List.dropLast_append_getLast hG).symm⟩
  obtain ⟨a₁', x, ea⟩ : ∃ a₁' x, a₁ = a₁' ++ [x] :=
    ⟨a₁.dropLast, a₁.getLast data.2.1, (List.dropLast_append_getLast data.2.1).symm⟩
  have hx : g = x := by
    rw [ea, ← List.append_assoc] at h
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at h
    exact h
  subst hx
  have hpa : FracPower (a₀ ++ a₁) ([g] ++ w0 a₀ a₁ mm ++ []) := by
    subst ea
    refine ⟨mm + 2, a₀ ++ a₁', a₁' ++ [g], ?_⟩
    rw [List.append_nil, w0_eq, flatten_replicate_succ', List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc]
  rcases data.2.2.2.2 with h0 | hmax
  · exact hG h0
  · have := (hmax.2 [g] [] ⟨G', rfl⟩ List.nil_prefix hpa).1
    simp at this

theorem root_short (hC : (ctxR T).Axioms) {V a₀ a₁ G c : Wd m} {kr mm : ℕ}
    (data : R78Data T V a₀ a₁ G kr mm) (hc : c ∈ (ctxR T).Root) {u : Wd m}
    (hu : w0 a₀ a₁ mm <:+: u) (hf : FracPower c u) : c.length < τ * (a₀ ++ a₁).length := by
  have h46 : ∀ k', ¬ (List.replicate τ (a₀ ++ a₁)).flatten <:+: c.rotate k' := fun k' h =>
    hC.cor_4_6 (a₀ ++ a₁) data.1 (c.rotate k') (hC.root_rotate c hc k') (by rw [ctxR_τ]; exact h)
  exact length_lt_of_cor_4_6 h46
    (S71.fracPower_infix hf ((pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀).trans hu))

theorem prim_wG {V a₀ a₁ G : Wd m} {kr mm : ℕ} (nr : NonRoot T V)
    (data : R78Data T V a₀ a₁ G kr mm) : Primitive (w0 a₀ a₁ mm ++ G) := by
  have h := S71.primitive_rotate nr.1 kr
  rwa [data.2.2.2.1] at h

theorem intrusionR_holds (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) : IntrusionR T := by
  intro V a₀ a₁ G kr mm nr data hG c hc ι hf
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have ha : Primitive (a₀ ++ a₁) := hC.root_primitive _ data.1
  exact intrusion_word ha data.2.1 (by omega) data.2.2.1 hG (blocked_first T data hG)
    (blocked_last T data hG) (prim_wG T nr data)
    (root_short T hC data hc ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
      hf) hf

theorem intrusionL_holds (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) : IntrusionL T := by
  intro V a₀ a₁ G kr mm nr data hG c hc ι hf
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have ha : Primitive (a₀ ++ a₁) := hC.root_primitive _ data.1
  exact intrusion_word_left ha data.2.1 (by omega) data.2.2.1 hG (blocked_first T data hG)
    (blocked_last T data hG) (prim_wG T nr data)
    (root_short T hC data hc (List.suffix_append _ _).isInfix hf) hf

theorem twoEnd_contra (hτ : 5 ≤ τ) (hn : 36*τ+17 ≤ n) {V a₀ a₁ G : Wd m} {kr mm : ℕ}
    (nr : NonRoot T V) (data : R78Data T V a₀ a₁ G kr mm) {C : Wd m} {q x y N : ℕ}
    (hN : 2 ≤ N)
    (win : S71d.seg C q (q + N * V.length) = GapMid.pw V N) (hlen : q + N * V.length ≤ C.length)
    (hl : q + kr % V.length + (w0 a₀ a₁ mm).length ≤ x) (hx : x ≤ q + N * V.length)
    (fl : ∃ b ∈ (ctxR T).Root, FracPower b (S71d.seg C q x))
    (hy : y ≤ q + kr % V.length + (N-2) * V.length)
    (fr : ∃ b ∈ (ctxR T).Root, FracPower b (S71d.seg C y (q + N * V.length))) : False := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have hVl : 0 < V.length := nr.1.length_pos
  have hap : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ data.1).length_pos
  have h1 : 0 < a₁.length := List.length_pos_iff.mpr data.2.1
  have hal : (a₀ ++ a₁).length = a₀.length + a₁.length := List.length_append
  have wl := w0_length a₀ a₁ mm
  have hτp : τ * (a₀ ++ a₁).length ≤ mm * (a₀ ++ a₁).length :=
    Nat.mul_le_mul_right _ data.2.2.1
  have h5p : 5 * (a₀ ++ a₁).length ≤ τ * (a₀ ++ a₁).length := Nat.mul_le_mul_right _ hτ
  have hGl : (w0 a₀ a₁ mm).length + G.length = V.length := by
    have := congrArg List.length eqY
    rw [yl, List.length_append] at this
    omega
  by_cases hG : G = []
  · subst hG
    exact nogap_contra T hC (by omega) nr data hN win hlen
      (by simp only [List.length_nil, Nat.add_zero] at hGl; omega) hx fl hy fr
  obtain ⟨d, hd⟩ : ∃ d, d = kr % V.length := ⟨_, rfl⟩
  rw [← hd] at hl hy
  have hdv : d < V.length := by rw [hd]; exact Nat.mod_lt _ hVl
  have hw : GapMid.pw V N = V.take d ++ GapMid.pw (V.rotate kr) (N-1) ++ V.drop d := by
    have := GapMid.pw_rotate V kr (N-1)
    rwa [Nat.sub_add_cancel (by omega), ← hd] at this
  have hYdt : V.rotate kr = V.drop d ++ V.take d := by
    rw [hd]; exact List.rotate_eq_drop_append_take_mod
  have tl : (V.take d).length = d := by rw [List.length_take]; omega
  have hN1 : (N-1) * V.length = (N-2) * V.length + V.length := by
    rw [show N - 1 = (N-2) + 1 by omega, Nat.add_mul, Nat.one_mul]
  have hN2 : (N-2) * V.length + 2 * V.length = N * V.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hN]
  by_cases hdG : d ≤ G.length
  ·
    have h := frac_short T hC nr data win (t := q + d + (N-2) * V.length)
      (t' := q + d + (N-1) * V.length + (w0 a₀ a₁ mm).length) (by omega) (by omega)
      (by omega) hlen (by
        obtain ⟨b, hb, hfb⟩ := fr
        exact ⟨b, hb, S71.fracPower_infix hfb (S71d.seg_sub C hy (by omega))⟩)
    omega
  push Not at hdG
  have hsplit : V.drop d ++ V.take d = w0 a₀ a₁ mm ++ G := hYdt.symm.trans eqY
  have hdl : (V.drop d).length = V.length - d := List.length_drop
  have hdrop : V.drop d = (w0 a₀ a₁ mm).take (V.length - d) := by
    have := congrArg (List.take (V.length - d)) hsplit
    rwa [List.take_left' hdl, List.take_append_of_le_length (by omega)] at this
  have htake : V.take d = (w0 a₀ a₁ mm).drop (V.length - d) ++ G := by
    have := congrArg (List.drop (V.length - d)) hsplit
    rwa [List.drop_left' hdl, List.drop_append_of_le_length (by omega)] at this
  have hwin1 : S71d.seg C q (q + N * V.length) =
      (V.take d ++ w0 a₀ a₁ mm) ++ (G ++ GapMid.pw (V.rotate kr) (N-2) ++ V.drop d) := by
    have e1 : GapMid.pw V N = V.take d ++ (w0 a₀ a₁ mm ++ G) ++
        (GapMid.pw (V.rotate kr) (N-2) ++ V.drop d) := by
      rw [hw, show N - 1 = (N-2) + 1 by omega, GapMid.pw_succ, ← eqY]
      simp only [List.append_assoc]
    rw [win, e1]; simp only [List.append_assoc]
  obtain ⟨left1, -⟩ := GapMid.seg_split C (V.take d ++ w0 a₀ a₁ mm) _ (Nat.le_add_right _ _)
    hlen hwin1
  rw [List.length_append, tl] at left1
  obtain ⟨b, hb, hfb⟩ := fl
  have fb1 : FracPower b (V.take d ++ w0 a₀ a₁ mm) := by
    rw [← left1]; exact S71.fracPower_infix hfb (S71d.seg_sub C le_rfl (by omega))
  rw [htake] at fb1
  have i1 := intrusionL_holds T hτ hn nr data hG b hb (d - G.length) (by
    rw [show (w0 a₀ a₁ mm).length - (d - G.length) = V.length - d by omega]; exact fb1)
  have hwin2 : S71d.seg C q (q + N * V.length) =
      (V.take d ++ GapMid.pw (V.rotate kr) (N-2)) ++ (w0 a₀ a₁ mm ++ G ++ V.drop d) := by
    have e2 : GapMid.pw V N = V.take d ++ GapMid.pw (V.rotate kr) (N-2) ++
        (w0 a₀ a₁ mm ++ G) ++ V.drop d := by
      rw [hw, show N - 1 = (N-2) + 1 by omega, GapMid.pw_succ', ← eqY]
      simp only [List.append_assoc]
    rw [win, e2]; simp only [List.append_assoc]
  obtain ⟨-, right1⟩ := GapMid.seg_split C _ (w0 a₀ a₁ mm ++ G ++ V.drop d)
    (Nat.le_add_right _ _) hlen hwin2
  rw [List.length_append, tl, GapMid.length_pw, yl] at right1
  obtain ⟨b', hb', hfb'⟩ := fr
  have fb2 : FracPower b' (w0 a₀ a₁ mm ++ G ++ V.drop d) := by
    rw [← right1]; exact S71.fracPower_infix hfb' (S71d.seg_sub C (by omega) le_rfl)
  rw [hdrop] at fb2
  have i2 := intrusionR_holds T hτ hn nr data hG b' hb' (V.length - d) fb2
  omega

end Tower

end BurnsideOdd.Sp12D
