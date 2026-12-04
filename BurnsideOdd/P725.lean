import BurnsideOdd.N36

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P725

open S72 S72c S72e N36

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem pairBd_of_short3 (T : Tower m n τ δ R) {i : ℕ} {U Y D : Wd m} {kU kY kD : ℕ}
    (hU : S47.Short (T.ctxS (i + 1) τ) kU U) (hY : S47.Short (T.ctxS (i + 1) τ) kY Y)
    (hD : S47.Short (T.ctxS (i + 1) τ) kD D) (h1 : kU ≤ kY) (h2 : kD ≤ kY) :
    PairBd T (i + 1) (kU + 2 * kY + kD) (U ++ Y ++ D) := by
  refine pairBd_of_split fun c hc w₁ w₂ x₁ x₂ hw f1 f2 g1 g2 => ?_
  have hUYD := (hU.append hY).append hD
  have m1 : kU * c.length ≤ kY * c.length := Nat.mul_le_mul_right _ h1
  have m2 : kD * c.length ≤ kY * c.length := Nat.mul_le_mul_right _ h2
  have e : (kU + 2 * kY + kD) * c.length =
      kU * c.length + 2 * (kY * c.length) + kD * c.length := by ring
  have e3 : (kU + kY + kD) * c.length = kU * c.length + kY * c.length + kD * c.length := by ring
  have e2 : (kU + kY) * c.length = kU * c.length + kY * c.length := by ring
  have e2' : (kY + kD) * c.length = kY * c.length + kD * c.length := by ring
  have hw' : w₁ ++ w₂ = U ++ (Y ++ D) := by rw [hw, List.append_assoc]
  rcases List.append_eq_append_iff.mp hw' with ⟨a', hU', -⟩ | ⟨c', hw1, hX'⟩
  ·
    have a1 := hU c hc x₁ (f1.trans ⟨[], a', by rw [hU']; simp⟩) g1
    have a2 := hUYD c hc x₂ (f2.trans ⟨w₁, [], by rw [List.append_nil, hw]⟩) g2
    omega
  rcases List.append_eq_append_iff.mp hX' with ⟨a'', -, hDe⟩ | ⟨c'', hYe, hw2⟩
  ·
    have a1 := hUYD c hc x₁ (f1.trans ⟨[], w₂, by rw [List.nil_append, hw]⟩) g1
    have a2 := hD c hc x₂ (f2.trans ⟨a'', [], by rw [hDe]; simp⟩) g2
    omega
  ·
    have i1 : c' <:+: Y := ⟨[], c'', by rw [hYe]; simp⟩
    have i2 : c'' <:+: Y := ⟨c', [], by rw [hYe]; simp⟩
    have a1 := (hU.append (hY.infix i1)) c hc x₁ (by rw [← hw1]; exact f1) g1
    have a2 := ((hY.infix i2).append hD) c hc x₂ (by rw [← hw2]; exact f2) g2
    omega

theorem pairBd_of_short_infix (T : Tower m n τ δ R) {i : ℕ} {U V Y D : Wd m} {kU kY kD : ℕ}
    (hU : S47.Short (T.ctxS (i + 1) τ) kU U) (hY : S47.Short (T.ctxS (i + 1) τ) kY Y)
    (hD : S47.Short (T.ctxS (i + 1) τ) kD D) (h1 : kU ≤ kY) (h2 : kD ≤ kY)
    (hV : V <:+: Y ++ D) : PairBd T (i + 1) (kU + 2 * kY + kD) (U ++ V) := by
  obtain ⟨Y₁, D₁, hVe, hY₁, hD₁⟩ : ∃ Y₁ D₁ : Wd m, V = Y₁ ++ D₁ ∧ Y₁ <:+: Y ∧ D₁ <:+: D := by
    rcases S47.infix2_cases hV with h | h | ⟨x₁, x₂, rfl, h1, h2⟩
    · exact ⟨V, [], by simp, h, List.nil_infix⟩
    · exact ⟨[], V, by simp, List.nil_infix, h⟩
    · exact ⟨x₁, x₂, rfl, h1.isInfix, h2.isInfix⟩
  have H := pairBd_of_short3 T hU (hY.infix hY₁) (hD.infix hD₁) h1 h2
  rw [hVe, ← List.append_assoc]
  exact H

theorem coreP5 (T : Tower m n τ 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    (hτ : 1 ≤ τ) (hn : 14 * τ + 7 ≤ n)
    {P Q u Rw a : Wd m} (hW : P ++ (u ++ Rw) ++ Q ∈ T.Can i)
    (ha : a ∈ Rt T (i + 1)) (hfu : FracPower a u)
    (hlo : (n - (10 * τ + 6)) * a.length < u.length)
    (hup : u.length + 2 * (τ * a.length) ≤ n * a.length)
    (hmaxR : ∀ x : Wd m, x <+: Rw → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (u ++ x))
    (hRw : S72c.Bounded T (i + 1) (10 * τ + 4) Rw) :
    ∃ B : Wd m, B ∈ T.Can i ∧ cl1 T i B = cl1 T i (u ++ Rw) ∧
      S72c.Bounded T (i + 1) (15 * τ + 6) B ∧ PairBd T (i + 1) (25 * τ + 11) B := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS : T.SideFree i := T.sideFree_zero i h3
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  have e1 : (n - (10 * τ + 6)) * a.length + (10 * τ + 6) * a.length = n * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e2 : (10 * τ + 6) * a.length = 10 * (τ * a.length) + 6 * a.length := by ring
  have e3 : (14 * τ + 7) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hn
  have e4 : (14 * τ + 7) * a.length = 14 * (τ * a.length) + 7 * a.length := by ring
  have hτa : a.length ≤ τ * a.length := Nat.le_mul_of_pos_left _ hτ
  have hu3 : 3 * (τ * a.length) + a.length < u.length := by omega
  have hfree : ∀ {D x c : Wd m}, T.Free i D → x <:+: D → c ∈ Rt T (i + 1) → FracPower c x →
      x.length < τ * c.length :=
    fun hD hx hc hf => short_of_tfree T hC hD _ hc _ hx hf
  obtain ⟨G', D₁, D₃, tri, eG, ecan⟩ := h12 i hi _ (P ++ (u ++ Rw)) hW (List.prefix_append _ _)
  obtain ⟨fD₁, -, fD₃⟩ := hS D₁ [] D₃ tri
  obtain ⟨u₀, u₃, Rw', hu, hu₃, hG', hRw', hA', hor⟩ : ∃ u₀ u₃ Rw' : Wd m, u = u₀ ++ u₃ ∧
      u₃.length < τ * a.length ∧ G' = P ++ (u₀ ++ Rw') ∧ Rw' <+: Rw ∧
      u ++ Rw = u₀ ++ Rw' ++ D₁ ∧ (Rw' = [] ∨ u₃ = []) := by
    rcases List.append_eq_append_iff.mp eG with ⟨a', hG, hx⟩ | ⟨c', -, hD⟩
    · rcases List.append_eq_append_iff.mp hx with ⟨a'', ha', hR⟩ | ⟨c'', hu', hD⟩
      · refine ⟨u, [], a'', by simp, by simp only [List.length_nil]; omega, by rw [hG, ha'],
          ⟨D₁, hR.symm⟩, by rw [hR]; simp, Or.inr rfl⟩
      · have hc'' : c''.length < τ * a.length :=
          hfree fD₁ ⟨[], Rw, by rw [hD]; simp⟩ ha (S47.frac_sub hfu ⟨a', [], by rw [hu']; simp⟩)
        exact ⟨a', c'', [], hu', hc'', by rw [hG]; simp, List.nil_prefix, by rw [hu', hD]; simp,
          Or.inl rfl⟩
    · exfalso
      have := hfree fD₁ ⟨c', Rw, by rw [hD]; simp⟩ ha hfu
      omega
  have hGmem : P ++ (u₀ ++ Rw' ++ D₃) ∈ T.Can i := by
    have := T.can_mem i hi (P ++ (u ++ Rw))
    rw [ecan, hG'] at this
    simpa only [List.append_assoc] using this
  obtain ⟨E₂, E₃, S'', tri2, e5, e6⟩ := T.ih12_suffix h7 h12 (i := i)
    (by rw [Nat.add_zero]; exact hi) hGmem (List.suffix_append _ _)
  obtain ⟨-, fE₂, fE₃⟩ := hS [] E₂ E₃ tri2
  have hu₀l : u₀.length + u₃.length = u.length := by rw [hu, List.length_append]
  obtain ⟨u₂, hu₀, hS''⟩ : ∃ u₂ : Wd m, u₀ = E₂ ++ u₂ ∧ S'' = u₂ ++ (Rw' ++ D₃) := by
    have e5' : u₀ ++ (Rw' ++ D₃) = E₂ ++ S'' := by rw [← List.append_assoc]; exact e5
    rcases List.append_eq_append_iff.mp e5' with ⟨a', hE, -⟩ | ⟨c', hu', hS'⟩
    · exfalso
      have := hfree (x := u₀) fE₂ ⟨[], a', by rw [hE]; simp⟩ ha
        (S47.frac_sub hfu ⟨[], u₃, by rw [hu]; simp⟩)
      omega
    · exact ⟨c', hu', hS'⟩
  have hE₂ : E₂.length < τ * a.length :=
    hfree fE₂ (List.infix_refl _) ha (S47.frac_sub hfu ⟨[], u₂ ++ u₃, by rw [hu, hu₀]; simp⟩)
  have hu₂l : E₂.length + u₂.length = u₀.length := by rw [hu₀, List.length_append]
  have hD₁D₃ : T.cls i D₁ = T.cls i D₃ := by
    have hc := T.triAt_cls tri
    rw [T.cls_nil, mul_one] at hc
    exact hc
  have hX : T.can i (u ++ Rw) = E₃ ++ (u₂ ++ (Rw' ++ D₃)) := by
    have hcls : T.cls i (u ++ Rw) = T.cls i (u₀ ++ Rw' ++ D₃) := by
      rw [hA', T.cls_append, T.cls_append _ _ D₃, hD₁D₃]
    rw [(T.cls_eq_iff hi).mp hcls, e6, hS'']
  have hfu₂ : FracPower a u₂ := S47.frac_sub hfu ⟨E₂, u₃, by rw [hu, hu₀]⟩
  have hu₂big : (τ + 1) * a.length ≤ u₂.length := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  obtain ⟨P₀, x, w, S₀, hE₃, hRD, hM⟩ :=
    (T.ctxS (i + 1) τ).exists_maxOcc ⟨a, ha, hfu₂⟩ E₃ (Rw' ++ D₃)
  obtain ⟨c, hc, hfc⟩ := hM.1
  have hca : c.length = a.length :=
    hC.root_length_eq ha hc hfu₂ (S47.frac_sub hfc ⟨x, w, rfl⟩) hu₂big
  have hx : x.length < τ * a.length := by
    rw [← hca]
    exact hfree fE₃ ⟨P₀, [], by rw [hE₃]; simp⟩ hc
      (S47.frac_sub hfc ⟨[], u₂ ++ w, by simp [List.append_assoc]⟩)
  have hw : w.length < τ * a.length := by
    by_cases hR0 : Rw' = []
    · rw [hR0, List.nil_append] at hRD
      rw [← hca]
      exact hfree fD₃ ⟨[], S₀, by rw [hRD]; simp⟩ hc
        (S47.frac_sub hfc ⟨x ++ u₂, [], by simp [List.append_assoc]⟩)
    · have hu₃0 : u₃ = [] := hor.resolve_left hR0
      rcases w with _ | ⟨y, w'⟩
      · simp only [List.length_nil]
        exact Nat.mul_pos (by omega) hal
      · exfalso
        obtain ⟨y', r', hr⟩ := List.exists_cons_of_ne_nil hR0
        have hy : y' = y := by
          rw [hr] at hRD
          simp only [List.cons_append, List.cons.injEq] at hRD
          exact hRD.1
        apply hmaxR [y] (List.IsPrefix.trans (⟨r', by rw [hr, hy]; rfl⟩ : [y] <+: Rw') hRw')
          (List.cons_ne_nil _ _)
        refine ⟨a, ha, ?_⟩
        have g := S47.frac_glue (c := a) (d := c) (x₁ := E₂) (x₂ := u₂) (y := [y]) hal hca.symm
          (S47.frac_sub hfu ⟨[], u₃, by rw [hu, hu₀]; simp⟩)
          (S47.frac_sub hfc ⟨x, w', by simp [List.append_assoc]⟩) (by omega)
        rw [hu, hu₃0, hu₀, List.append_nil]
        exact g
  have hXeq : T.can i (u ++ Rw) = P₀ ++ (x ++ u₂ ++ w) ++ S₀ := by
    rw [hX, hE₃, hRD]; simp only [List.append_assoc]
  have hũl : (x ++ u₂ ++ w).length < n * c.length := by
    rw [hca]
    simp only [List.length_append]
    omega
  obtain ⟨c', hc', hc'l, v, hv⟩ := hC.exists_compl hc hfc hũl.le
  have hXmem : P₀ ++ (x ++ u₂ ++ w) ++ S₀ ∈ (T.ctxS (i + 1) τ).Can := by
    rw [← hXeq]; exact T.can_mem i hi _
  have hτu : (T.ctxS (i + 1) τ).τ * c'.length ≤ (x ++ u₂ ++ w).length := by
    show τ * c'.length ≤ _
    rw [hc'l, hca]; simp only [List.length_append]; omega
  have hhi' : (x ++ u₂ ++ w).length < (T.ctxS (i + 1) τ).n * c'.length := by
    rw [hc'l]; exact hũl
  have sP₀ : S47.Short (T.ctxS (i + 1) τ) τ P₀ :=
    (short_of_tfree T hC fE₃).infix ⟨[], x, by rw [hE₃]; simp⟩
  have sS₀ : S47.Short (T.ctxS (i + 1) τ) (10 * τ + 4 + 1 + τ) S₀ := by
    have h1 := ((short_of_bounded T hC hRw).infix hRw'.isInfix).append (short_of_tfree T hC fD₃)
    exact h1.infix ⟨w, [], by rw [hRD]; simp⟩
  have hcls : cl1 T i (T.can i (P₀ ++ v ++ S₀)) = cl1 T i (u ++ Rw) := by
    rw [cl1_of_cls T (T.cls_can hi _), cl1_append, cl1_append, cl1_compl T hv hc',
      ← cl1_append, ← cl1_append, ← hXeq, cl1_of_cls T (T.cls_can hi _)]
  refine ⟨T.can i (P₀ ++ v ++ S₀), T.can_mem i hi _, hcls, ?_⟩
  rcases S47.turn_cases hC le_rfl hcl hXmem hM hc' hv hτu with
    ⟨L', D₁t, D₂t, D₃t, v', E₁t, E₂t, E₃t, R', T2, hv'⟩ | ⟨L', Q₁, Q₂, Q₃, R', hres, hL', hR', sm⟩
  ·
    have hvl := hv.length
    have hvl2 := T2.length_v
    have hn' : (T.ctxS (i + 1) τ).n = n := rfl
    have hS' : (T.ctxS (i + 1) τ).S = τ := rfl
    rw [hn'] at hvl
    have bX : S47.Bounded (T.ctxS (i + 1) τ) ((τ + τ : ℕ) : ℚ) (L' ++ D₃t) :=
      ((sP₀.infix ⟨[], D₁t, by rw [T2.hL]; simp⟩).append (S47.side_short hC T2.side_D₃)).bounded
    have e8 : T.can i (P₀ ++ v ++ S₀) = (L' ++ D₃t) ++ v' ++ (E₃t ++ R') := by
      have := T2.hres
      simp only [List.append_assoc] at this ⊢
      exact this
    rw [e8]
    have hτ0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    have hSτ : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
    rcases hor with hR0 | hu30
    ·
      have sS₀' : S47.Short (T.ctxS (i + 1) τ) τ S₀ := by
        rw [hR0, List.nil_append] at hRD
        exact (short_of_tfree T hC fD₃).infix ⟨w, [], by rw [hRD]; simp⟩
      have key : ((v'.length : ℕ) : ℚ) + 2 * ((T.ctxS (i + 1) τ).S * c'.length) ≤
          ((14 * τ + 6 : ℕ) : ℚ) * c'.length := by
        rw [hS']
        have hk : v'.length + 2 * (τ * c'.length) ≤ (14 * τ + 6) * c'.length := by
          rw [hc'l, hca] at hvl ⊢
          have e7 : (14 * τ + 6) * a.length = 14 * (τ * a.length) + 6 * a.length := by ring
          simp only [List.length_append] at hvl
          omega
        exact_mod_cast hk
      have bZ : S47.Bounded (T.ctxS (i + 1) τ) ((τ + τ : ℕ) : ℚ) (E₃t ++ R') :=
        ((S47.side_short hC T2.side_E₃).append (sS₀'.infix ⟨E₂t, [], by rw [T2.hR]; simp⟩)).bounded
      have hb := type2_core' hC hXmem hM hc' hv hhi' hτu T2 hv' key (List.suffix_refl _)
        (List.prefix_refl _) bX bZ
      refine ⟨bounded_of_S47 T hb ?_, ?_⟩
      · push_cast
        rw [hSτ]
        refine max_le (by linarith) (max_le (by linarith) (by linarith))
      · refine pairBd_of_split fun c₀ hc₀ w₁ w₂ x₁ x₂ hw12 h1 h2 f1 f2 => ?_
        have hp := type2_pair' hC hXmem hM hc' hv hhi' hτu T2 hv' key (Nat.cast_nonneg _)
          (le_refl _) (by push_cast; rw [hSτ]; linarith)
          (by push_cast; rw [hSτ]; linarith) bX bZ hc₀ hw12 h1 h2 f1 f2
        have hq : ((x₁.length + x₂.length : ℕ) : ℚ) ≤ (((25 * τ + 11) * c₀.length : ℕ) : ℚ) := by
          have hcq : (0 : ℚ) ≤ c₀.length := Nat.cast_nonneg _
          push_cast at hp ⊢
          nlinarith
        exact_mod_cast hq
    ·
      have hu₃l : u₃.length = 0 := by rw [hu30]; rfl
      have key : ((v'.length : ℕ) : ℚ) + 2 * ((T.ctxS (i + 1) τ).S * c'.length) ≤
          ((13 * τ + 6 : ℕ) : ℚ) * c'.length := by
        rw [hS']
        have hk : v'.length + 2 * (τ * c'.length) ≤ (13 * τ + 6) * c'.length := by
          rw [hc'l, hca] at hvl ⊢
          have e7 : (13 * τ + 6) * a.length = 13 * (τ * a.length) + 6 * a.length := by ring
          simp only [List.length_append] at hvl
          omega
        exact_mod_cast hk
      have bZ : S47.Bounded (T.ctxS (i + 1) τ) ((τ + (10 * τ + 4 + 1 + τ) : ℕ) : ℚ)
          (E₃t ++ R') :=
        ((S47.side_short hC T2.side_E₃).append (sS₀.infix ⟨E₂t, [], by rw [T2.hR]; simp⟩)).bounded
      have hb := type2_core' hC hXmem hM hc' hv hhi' hτu T2 hv' key (List.suffix_refl _)
        (List.prefix_refl _) bX bZ
      refine ⟨bounded_of_S47 T hb ?_, ?_⟩
      · push_cast
        rw [hSτ]
        refine max_le (by linarith) (max_le (by linarith) (by linarith))
      · refine pairBd_of_split fun c₀ hc₀ w₁ w₂ x₁ x₂ hw12 h1 h2 f1 f2 => ?_
        have hp := type2_pair' hC hXmem hM hc' hv hhi' hτu T2 hv' key (Nat.cast_nonneg _)
          (by push_cast; linarith) (by push_cast; rw [hSτ]; linarith)
          (by push_cast; rw [hSτ]; linarith) bX bZ hc₀ hw12 h1 h2 f1 f2
        have hq : ((x₁.length + x₂.length : ℕ) : ℚ) ≤ (((25 * τ + 11) * c₀.length : ℕ) : ℚ) := by
          have hcq : (0 : ℚ) ≤ c₀.length := Nat.cast_nonneg _
          push_cast at hp ⊢
          nlinarith
        exact_mod_cast hq
  ·
    have e8 : T.can i (P₀ ++ v ++ S₀) = L' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R' := hres
    rw [e8]
    have hU := (sP₀.infix hL'.isInfix).append sm.short
    have hV := sS₀.infix hR'.isInfix
    have h1 := hU.append hV
    have hR'in : R' <:+: Rw' ++ D₃ := (hR'.trans ⟨w, hRD.symm⟩).isInfix
    have sY := (short_of_bounded T hC hRw).infix hRw'.isInfix
    have sD := short_of_tfree T hC fD₃
    refine ⟨bounded_of_short T h1 ?_,
      (pairBd_of_short_infix T hU sY sD ?_ ?_ hR'in).mono ?_⟩
    · show τ + (3 * τ + 1) + (10 * τ + 4 + 1 + τ) ≤ 15 * τ + 6
      omega
    · show τ + (3 * τ + 1) ≤ 10 * τ + 4 + 1
      omega
    · show τ ≤ 10 * τ + 4 + 1
      omega
    · show τ + (3 * τ + 1) + 2 * (10 * τ + 4 + 1) + τ ≤ 25 * τ + 11
      omega

end P725

end BurnsideOdd
