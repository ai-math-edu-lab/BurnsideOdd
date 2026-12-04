import BurnsideOdd.Section72e
import BurnsideOdd.HighTurnB

namespace BurnsideOdd

namespace S72e

open S72 S72c

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem decomp (T : Tower m n τ 0 R) (h7 : T.H7) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hτ : 1 ≤ τ) (hn : 12 * τ + 5 ≤ n)
    {P Q u Rw a : Wd m} (hW : P ++ (u ++ Rw) ++ Q ∈ T.Can i)
    (ha : a ∈ Rt T (i + 1)) (hfu : FracPower a u)
    (hlo : (n - (9 * τ + 4)) * a.length < u.length)
    (hmaxR : ∀ x : Wd m, x <+: Rw → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (u ++ x))
    (hRw : S72c.Bounded T (i + 1) (8 * τ) Rw) :
    ∃ P₀ ut S₀ c : Wd m, T.can i (u ++ Rw) = P₀ ++ ut ++ S₀ ∧
      (T.ctxS (i + 1) τ).MaxOcc P₀ ut S₀ ∧ c ∈ Rt T (i + 1) ∧ FracPower c ut ∧
      c.length = a.length ∧ u.length < ut.length + 2 * (τ * a.length) ∧
      ut.length < u.length + 2 * (τ * a.length) ∧
      S47.Short (T.ctxS (i + 1) τ) τ P₀ ∧ S47.Short (T.ctxS (i + 1) τ) (8 * τ + 1 + τ) S₀ := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hS : T.SideFree i := T.sideFree_zero i h3
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  have e1 : (n - (9 * τ + 4)) * a.length + (9 * τ + 4) * a.length = n * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e2 : (9 * τ + 4) * a.length = 9 * (τ * a.length) + 4 * a.length := by ring
  have e3 : (12 * τ + 5) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hn
  have e4 : (12 * τ + 5) * a.length = 12 * (τ * a.length) + 5 * a.length := by ring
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
  have sP₀ : S47.Short (T.ctxS (i + 1) τ) τ P₀ :=
    (short_of_tfree T hC fE₃).infix ⟨[], x, by rw [hE₃]; simp⟩
  have sS₀ : S47.Short (T.ctxS (i + 1) τ) (8 * τ + 1 + τ) S₀ := by
    have h1 := ((short_of_bounded T hC hRw).infix hRw'.isInfix).append (short_of_tfree T hC fD₃)
    exact h1.infix ⟨w, [], by rw [hRD]; simp⟩
  refine ⟨P₀, x ++ u₂ ++ w, S₀, c, hXeq, hM, hc, hfc, hca, ?_, ?_, sP₀, sS₀⟩
  · simp only [List.length_append]; omega
  · simp only [List.length_append]; omega

section Tail

variable {α : Type*} {C : RankCtx α}

theorem tail_bound (hC : C.Axioms) (hτ1 : 1 ≤ C.τ) {X s' P₀ ut S₀ a : List α} {kX kS K : ℕ}
    (hM : C.MaxOcc P₀ ut S₀) (ha : a ∈ C.Root) (hfu : FracPower a ut) (hs : s' <:+ ut)
    (hsl : s'.length < (2 * C.τ) * a.length) (sX : S47.Short C kX X) (sS : S47.Short C kS S₀)
    (hK1 : kX + 2 * C.τ ≤ K) (hK2 : kX + (C.τ + 1) + kS ≤ K) :
    S47.Short C K (X ++ s' ++ S₀) := by
  have ss : S47.Short C (2 * C.τ) s' :=
    S47h.short_frac hC ha (S47.frac_sub hfu hs.isInfix) (by omega) hsl
  have hal := S47.root_pos hC ha
  intro c hc x hx hf
  have hcl := S47.root_pos hC hc
  have m1 : (kX + 2 * C.τ) * c.length ≤ K * c.length := Nat.mul_le_mul_right _ hK1
  have m2 : (kX + (C.τ + 1) + kS) * c.length ≤ K * c.length := Nat.mul_le_mul_right _ hK2
  have e1 : (kX + 2 * C.τ) * c.length = kX * c.length + (2 * C.τ) * c.length := by ring
  have e2 : (kX + (C.τ + 1) + kS) * c.length =
      kX * c.length + (C.τ + 1) * c.length + kS * c.length := by ring
  have stop : ∀ x₂ x₃, x₂ <:+ ut → x₃ <+: S₀ → FracPower c (x₂ ++ x₃) →
      (C.τ + 1) * c.length ≤ x₂.length → x₃ = [] := by
    intro x₂ x₃ h2 h3 hf23 hl
    obtain ⟨p, hp⟩ := h2
    obtain ⟨S₁, hS₁⟩ := h3
    have hf2 : FracPower c x₂ := S47.frac_sub hf23 ⟨[], x₃, by simp⟩
    have hac := hC.root_length_eq hc ha hf2 (S47.frac_sub hfu ⟨p, [], by rw [← hp]; simp⟩) hl
    have g := S47.frac_glue (c := a) (d := c) (x₁ := p) (x₂ := x₂) (y := x₃) hal hac
      (by rw [hp]; exact hfu) hf23 (by rw [hac]; nlinarith)
    have h0 := (hM.2 [] x₃ P₀ S₁ (by simp) hS₁.symm ⟨a, ha, by rw [List.nil_append, ← hp]; exact g⟩).2
    exact h0
  rcases S47.infix3_cases hx with h | h | h | ⟨x₁, x₂, rfl, h1, h2⟩ | ⟨x₂, x₃, rfl, h2, h3⟩ |
      ⟨x₁, x₃, rfl, h1, h3⟩
  · have := sX c hc x h hf; omega
  · have := ss c hc x h hf; omega
  · have := sS c hc x h hf; omega
  · have b1 := sX c hc x₁ h1.isInfix (S47.frac_sub hf ⟨[], x₂, by simp⟩)
    have b2 := ss c hc x₂ h2.isInfix (S47.frac_sub hf ⟨x₁, [], by simp⟩)
    rw [List.length_append]; omega
  · have b2 := ss c hc x₂ h2.isInfix (S47.frac_sub hf ⟨[], x₃, by simp⟩)
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have h0 := stop x₂ x₃ (h2.trans hs) h3 hf hl
      subst h0
      rw [List.append_nil]; omega
    · have b3 := sS c hc x₃ h3.isInfix (S47.frac_sub hf ⟨x₂, [], by simp⟩)
      rw [List.length_append]; omega
  · have b1 := sX c hc x₁ h1.isInfix (S47.frac_sub hf ⟨[], s' ++ x₃, by simp [List.append_assoc]⟩)
    have hfs : FracPower c (s' ++ x₃) := S47.frac_sub hf ⟨x₁, [], by simp [List.append_assoc]⟩
    by_cases hl : (C.τ + 1) * c.length ≤ s'.length
    · have h0 := stop s' x₃ hs h3 hfs hl
      subst h0
      have b2 := ss c hc s' (List.infix_refl _) (S47.frac_sub hfs ⟨[], [], by simp⟩)
      simp only [List.append_nil, List.length_append]; omega
    · have b3 := sS c hc x₃ h3.isInfix (S47.frac_sub hfs ⟨s', [], by simp⟩)
      simp only [List.length_append]; omega

end Tail

theorem low_turn (T : Tower m n τ 0 R) {i : ℕ} (_hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    {P₀ ut S₀ c : Wd m} (hX : P₀ ++ ut ++ S₀ ∈ T.Can i)
    (hM : (T.ctxS (i + 1) τ).MaxOcc P₀ ut S₀) (hc : c ∈ Rt T (i + 1)) (hfc : FracPower c ut)
    (hlow : ut.length < n * c.length)
    (hlo : n * c.length ≤ ut.length + 11 * (τ * c.length) + 4 * c.length)
    (hτu : τ * c.length ≤ ut.length)
    (sP₀ : S47.Short (T.ctxS (i + 1) τ) τ P₀)
    (sS₀ : S47.Short (T.ctxS (i + 1) τ) (8 * τ + 1 + τ) S₀) :
    ∃ v : Wd m, cl1 T i v = cl1 T i ut ∧
      S72c.Bounded T (i + 1) (13 * τ + 4) (T.can i (P₀ ++ v ++ S₀)) := by
  obtain ⟨c', hc', hc'l, v, hv⟩ := hC.exists_compl hc hfc hlow.le
  have hXmem : P₀ ++ ut ++ S₀ ∈ (T.ctxS (i + 1) τ).Can := hX
  have hτu' : (T.ctxS (i + 1) τ).τ * c'.length ≤ ut.length := by
    show τ * c'.length ≤ _
    rw [hc'l]; exact hτu
  have hhi' : ut.length < (T.ctxS (i + 1) τ).n * c'.length := by
    rw [hc'l]; exact hlow
  refine ⟨v, cl1_compl T hv hc', ?_⟩
  rcases S47.turn_cases hC le_rfl hcl hXmem hM hc' hv hτu' with
    ⟨L', D₁t, D₂t, D₃t, v', E₁t, E₂t, E₃t, R', T2, hv'⟩ | ⟨L', Q₁, Q₂, Q₃, R', hres, hL', hR', sm⟩
  · have hvl := hv.length
    have hvl2 := T2.length_v
    have key : ((v'.length : ℕ) : ℚ) + 2 * ((T.ctxS (i + 1) τ).S * c'.length) ≤
        ((13 * τ + 4 : ℕ) : ℚ) * c'.length := by
      have hn' : (T.ctxS (i + 1) τ).n = n := rfl
      have hS' : (T.ctxS (i + 1) τ).S = τ := rfl
      rw [hn'] at hvl
      rw [hS']
      have hk : v'.length + 2 * (τ * c'.length) ≤ (13 * τ + 4) * c'.length := by
        rw [hc'l] at hvl ⊢
        have e7 : (13 * τ + 4) * c.length = 13 * (τ * c.length) + 4 * c.length := by ring
        omega
      exact_mod_cast hk
    have bX : S47.Bounded (T.ctxS (i + 1) τ) ((τ + τ : ℕ) : ℚ) (L' ++ D₃t) :=
      ((sP₀.infix ⟨[], D₁t, by rw [T2.hL]; simp⟩).append (S47.side_short hC T2.side_D₃)).bounded
    have bZ : S47.Bounded (T.ctxS (i + 1) τ) ((τ + (8 * τ + 1 + τ) : ℕ) : ℚ) (E₃t ++ R') :=
      ((S47.side_short hC T2.side_E₃).append (sS₀.infix ⟨E₂t, [], by rw [T2.hR]; simp⟩)).bounded
    have hb := type2_core' hC hXmem hM hc' hv hhi' hτu' T2 hv' key (List.suffix_refl _)
      (List.prefix_refl _) bX bZ
    have e8 : T.can i (P₀ ++ v ++ S₀) = (L' ++ D₃t) ++ v' ++ (E₃t ++ R') := by
      have := T2.hres
      simp only [List.append_assoc] at this ⊢
      exact this
    rw [e8]
    refine bounded_of_S47 T hb ?_
    have hτ0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    have hSτ : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
    push_cast
    rw [hSτ]
    refine max_le le_rfl (max_le (by linarith) (by linarith))
  · have e8 : T.can i (P₀ ++ v ++ S₀) = L' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R' := hres
    rw [e8]
    have h1 := ((sP₀.infix hL'.isInfix).append sm.short).append (sS₀.infix hR'.isInfix)
    refine bounded_of_short T h1 ?_
    show τ + (3 * τ + 1) + (8 * τ + 1 + τ) ≤ 13 * τ + 4
    omega

theorem high_turn (T : Tower m n τ 0 R) {i : ℕ} (_hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ)) (hτ : 1 ≤ τ)
    {P₀ ut S₀ c : Wd m} (hX : P₀ ++ ut ++ S₀ ∈ T.Can i)
    (hM : (T.ctxS (i + 1) τ).MaxOcc P₀ ut S₀) (hc : c ∈ Rt T (i + 1)) (hfc : FracPower c ut)
    (hhigh : n * c.length ≤ ut.length)
    (hup : ut.length < n * c.length + 12 * (τ * c.length) + 3 * c.length)
    (sP₀ : S47.Short (T.ctxS (i + 1) τ) τ P₀)
    (sS₀ : S47.Short (T.ctxS (i + 1) τ) (8 * τ + 1 + τ) S₀) :
    ∃ v : Wd m, cl1 T i v = cl1 T i ut ∧
      S72c.Bounded T (i + 1) (13 * τ + 4) (T.can i (P₀ ++ v ++ S₀)) := by
  have hXmem : P₀ ++ ut ++ S₀ ∈ (T.ctxS (i + 1) τ).Can := hX
  obtain ⟨a', ha', ha'l, v, hv⟩ := S47h.high_decomp hC hc hfc hhigh
  have hvl : ut.length = n * a'.length + v.length := hv.length
  have hal := S47.root_pos hC ha'
  rw [← ha'l] at hup
  have hcls : cl1 T i v = cl1 T i ut := by
    have e : ut = (List.replicate n a').flatten ++ v := hv.1
    rw [e, cl1_append, cl1_root_pow T ha', one_mul]
  refine ⟨v, hcls, ?_⟩
  obtain ⟨hT1, hT234⟩ := hch a' ha' P₀ ut S₀ v hXmem hM hv
  have sv : ∀ y, y <:+: v → y.length < (τ + 1) * a'.length →
      S47.Short (T.ctxS (i + 1) τ) (τ + 1) y := fun y hy hl =>
    S47h.short_frac hC ha' (S47.frac_sub hv.fracPower_v hy) le_rfl hl
  by_cases h1 : (n + τ) * a'.length ≤ ut.length
  · have hres : T.can i (P₀ ++ v ++ S₀) = P₀ ++ v ++ S₀ := hT1 h1
    rw [hres]
    by_cases h2 : (n + τ + 1) * a'.length ≤ ut.length
    · obtain ⟨a'', ha'', ha''l, v'', hw'', -, hfv'', -, -, hMv⟩ :=
        S47d.high_type1 hC rfl hXmem hM ha' hv.fracPower h2
      have hvv : v'' = v := by
        have h := hw''.symm.trans hv.1
        exact (List.append_inj h (by simp [ha''l])).2
      subst hvv
      have hκ : (0 : ℚ) ≤ 12 * τ + 3 := by positivity
      have bP : S47.Bounded (T.ctxS (i + 1) τ) (12 * τ + 3) P₀ :=
        sP₀.bounded.mono (by linarith)
      have bS : S47.Bounded (T.ctxS (i + 1) τ) (12 * τ + 3) S₀ :=
        sS₀.bounded.mono (by push_cast; linarith)
      have hvl' : ((v''.length : ℕ) : ℚ) ≤ (12 * τ + 3) * a''.length := by
        have : v''.length ≤ (12 * τ + 3) * a''.length := by
          rw [ha''l]
          have e : (12 * τ + 3) * a'.length = 12 * (τ * a'.length) + 3 * a'.length := by ring
          omega
        exact_mod_cast this
      have hb := S47h.bounded_around_max hC hκ bP bS hMv ha'' hfv'' hvl'
      refine bounded_of_S47 T hb ?_
      have hSτ : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
      rw [hSτ]; push_cast; linarith
    · have hs := sv v (List.infix_refl _) (by
        have e : (n + τ + 1) * a'.length = n * a'.length + (τ + 1) * a'.length := by ring
        omega)
      have h3 := (sP₀.append hs).append sS₀
      exact bounded_of_short T h3 (by omega)
  · have hlt : ut.length < (n + τ) * a'.length := Nat.lt_of_not_le h1
    have e : (n + τ) * a'.length = n * a'.length + τ * a'.length := by ring
    rcases hT234 hlt with ⟨L', D₁t, D₂t, D₃t, v', E₁t, E₂t, E₃t, R', T2⟩ |
      ⟨L', Q₁, Q₂, Rt, hres, hL', ⟨D, hD, hQ₁⟩, hQ₂, s, hs, hsl, hRt⟩
    · have hv'v : v' <:+: v := ⟨D₂t, E₁t, T2.hv.symm⟩
      have hsv' := sv v' hv'v (by
        have := hv'v.length_le
        have : τ * a'.length ≤ (τ + 1) * a'.length := Nat.mul_le_mul_right _ (by omega)
        omega)
      have iL : L' <:+: P₀ := ⟨[], D₁t, by rw [T2.hL]; simp⟩
      have iR : R' <:+: S₀ := ⟨E₂t, [], by rw [T2.hR]; simp⟩
      have h3 := ((((sP₀.infix iL).append
        (S47.side_short hC T2.side_D₃)).append hsv').append (S47.side_short hC T2.side_E₃)).append
        (sS₀.infix iR)
      have hres : T.can i (P₀ ++ v ++ S₀) = L' ++ D₃t ++ v' ++ E₃t ++ R' := T2.hres
      rw [hres]
      refine bounded_of_short T h3 ?_
      show τ + τ + (τ + 1) + τ + (8 * τ + 1 + τ) ≤ 13 * τ + 4
      omega
    · have hres' : T.can i (P₀ ++ v ++ S₀) = L' ++ Q₁ ++ Q₂ ++ Rt := hres
      have sQ : S47.Short (T.ctxS (i + 1) τ) (τ + τ + τ) (L' ++ Q₁ ++ Q₂) :=
        ((sP₀.infix hL'.isInfix).append ((S47.side_short hC hD).infix hQ₁)).append
          (S47.side_short hC hQ₂)
      rw [hres']
      by_cases hle : Rt.length ≤ S₀.length
      · have hR : Rt <:+ S₀ := List.suffix_of_suffix_length_le hRt (List.suffix_append _ _) hle
        refine bounded_of_short T (sQ.append (sS₀.infix hR.isInfix)) ?_
        omega
      · obtain ⟨s', hs'⟩ := List.suffix_of_suffix_length_le (List.suffix_append s S₀) hRt
          (by omega)
        have hss : s' <:+ s := by
          obtain ⟨y, hy⟩ := hRt
          refine ⟨y, ?_⟩
          rw [← hs'] at hy
          exact List.append_cancel_right (by simpa only [List.append_assoc] using hy)
        have hsl' : s'.length < (2 * τ) * a'.length := by
          have := hss.length_le
          rcases hsl with h0 | h0
          · rw [h0] at this; simp at this; rw [this]
            exact Nat.mul_pos (by omega) hal
          · have h0' : s.length + n * a'.length < ut.length + τ * a'.length := h0
            have : (2 * τ) * a'.length = τ * a'.length + τ * a'.length := by ring
            omega
        have hfu' : FracPower a' ut := hv.fracPower
        have hb := tail_bound (C := T.ctxS (i + 1) τ) hC hτ (X := L' ++ Q₁ ++ Q₂) (K := 13 * τ + 2)
          hM ha' hfu' (hss.trans hs) hsl' sQ sS₀ (by show τ + τ + τ + 2 * τ ≤ 13 * τ + 2; omega)
          (by show τ + τ + τ + (τ + 1) + (8 * τ + 1 + τ) ≤ 13 * τ + 2; omega)
        rw [← hs']
        have eBase : L' ++ Q₁ ++ Q₂ ++ (s' ++ S₀) = L' ++ Q₁ ++ Q₂ ++ s' ++ S₀ := by
          simp only [List.append_assoc]
        rw [eBase]
        exact bounded_of_short T hb (by omega)

theorem pow_rot {α : Type*} (t d : List α) (j : ℕ) :
    (List.replicate (j + 1) (t ++ d)).flatten = t ++ (List.replicate j (d ++ t)).flatten ++ d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', List.flatten_append, ih, List.replicate_succ' (n := j),
      List.flatten_append]
    simp [List.append_assoc]

theorem rot_pow_infix {α : Type*} (A : List α) (k j : ℕ) :
    (List.replicate j (A.rotate k)).flatten <:+: (List.replicate (j + 1) A).flatten := by
  rw [List.rotate_eq_drop_append_take_mod]
  have e := List.take_append_drop (k % A.length) A
  conv_rhs => rw [← e]
  rw [pow_rot]
  exact ⟨_, _, rfl⟩

theorem cycl_of_pow_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (hτ : 2 ≤ τ)
    {X : Wd m} (hX : ∃ B ∈ T.Can i, (List.replicate τ X).flatten <:+: B)
    (hXn : FreeGroup.mk X ^ n ∉ relN T.Rel i) : X ∈ T.Cycl i := by
  obtain ⟨B, hB, hin⟩ := hX
  have hcyc : CycRed X := by
    apply (T.mem_can_isReduced hi hB).infix
    rw [← S41.pow_two]
    exact ((TowerFull.pow_prefix_le hτ).isInfix).trans hin
  cases i with
  | zero => exact hcyc
  | succ i =>
    have hne : X ≠ [] := ne_nil_of_pow_not_mem hXn
    obtain ⟨A₁, K', hA₁, hK', hdef⟩ := S41.exists_primitive_root _ X (le_refl _) hne
    refine ⟨hcyc, ⟨B, hB, hin⟩, A₁, K', hK', hA₁, hdef, fun j hj hmem => hXn ?_⟩
    rw [hdef]
    exact pow_mem_of_root hj hmem

theorem del_cycl (T : Tower m n τ 0 R) (h11 : T.H11) {i : ℕ} (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hτ : 2 ≤ τ) {A : Wd m} (hA : A ∈ T.Cycl i)
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) {k N : ℕ} {c x Rw : Wd m}
    (hc : c ∈ Rt T (i + 1)) (hrot : A.rotate k = (List.replicate n c).flatten ++ x ++ Rw)
    (hx : x <+: (List.replicate N c).flatten) (hxl : τ * c.length ≤ x.length) :
    x ++ Rw ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A (x ++ Rw) := by
  classical
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hconj : Conj (relN T.Rel (i + 1)) A (x ++ Rw) := by
    refine conj_of_cl1_rotate T k ?_
    rw [hrot, List.append_assoc, cl1_append T i (List.replicate n c).flatten, cl1_root_pow T hc,
      one_mul]
  refine ⟨?_, hconj⟩
  have hXn : FreeGroup.mk (x ++ Rw) ^ n ∉ relN T.Rel (i + 1) := fun h =>
    hAn (conj_pow_mem hconj h)
  have hAne : A ≠ [] := ne_nil_of_pow_not_mem hAn
  obtain ⟨ρ, K, hρ, hK, hAρ⟩ := S41.exists_primitive_root _ A (le_refl _) hAne
  have hpowK : ∀ L, (List.replicate L A).flatten = (List.replicate (L * K) ρ).flatten := by
    intro L; rw [hAρ, S41.pow_mul]
  have hρrel : ∀ l, l ≤ i → (List.replicate n ρ).flatten ∉ T.Rel l := by
    intro l hl hmem
    apply hAn
    rw [hAρ]
    exact pow_mem_of_root (by omega) hmem
  obtain ⟨Lw, Rw₀, hw⟩ := cycl_witness T hA
  have hρρ : FreeGroup.IsReduced (ρ ++ ρ) := by
    apply T.isReduced_append_self_of_pow hτ hi (W := Lw ++ (List.replicate τ A).flatten ++ Rw₀)
      _ hw
    rw [hpowK]
    exact ((TowerFull.pow_prefix_le (Nat.le_mul_of_pos_right τ hK)).isInfix).trans
      ⟨Lw, Rw₀, rfl⟩
  have hτK : τ ≤ τ * K := Nat.le_mul_of_pos_right τ hK
  have hw' : Lw ++ (List.replicate τ ρ).flatten ++
      ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀) ∈ T.Can i := by
    rw [hpowK, show τ * K = τ + (τ * K - τ) by omega, rp_add] at hw
    simpa only [List.append_assoc] using hw
  have hbig : ∀ M, τ ≤ M → Lw ++ (List.replicate M ρ).flatten ++
      ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀) ∈ T.Can i :=
    fun M hM => h11 i hi ρ _ _ _ _ hρ hρρ hρrel hw' hw' M hM
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q : Wd m, P ++ (List.replicate τ (A.rotate k)).flatten ++ Q ∈ T.Can i := by
    have h1 := hbig ((τ + 1) * K) (le_trans hτK (Nat.mul_le_mul_right _ (by omega)))
    rw [← hpowK] at h1
    obtain ⟨s, t, hst⟩ := (rot_pow_infix A k τ).trans
      (⟨Lw, (List.replicate (τ * K - τ) ρ).flatten ++ Rw₀, rfl⟩ :
        (List.replicate (τ + 1) A).flatten <:+: Lw ++ (List.replicate (τ + 1) A).flatten ++
          ((List.replicate (τ * K - τ) ρ).flatten ++ Rw₀))
    exact ⟨s, t, by rw [hst]; exact h1⟩
  have hcl := (hC.root_primitive c hc).length_pos
  have hτN : τ ≤ N := by
    have h1 := hx.length_le
    rw [length_flatten_replicate] at h1
    exact Nat.le_of_mul_le_mul_right (le_trans hxl h1) hcl
  obtain ⟨x', hx'⟩ : (List.replicate τ c).flatten <+: x :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hx
      (by rw [length_flatten_replicate]; exact hxl)
  have hcc : FreeGroup.IsReduced (c ++ c) := by
    apply T.isReduced_append_self_of_pow hτ hi
      (W := P ++ (List.replicate τ (A.rotate k)).flatten ++ Q) _ hPQ
    have h1 : (List.replicate τ c).flatten <:+: A.rotate k := by
      rw [hrot, ← hx']
      exact ⟨(List.replicate n c).flatten, x' ++ Rw, by simp [List.append_assoc]⟩
    have h2 : A.rotate k <:+: (List.replicate τ (A.rotate k)).flatten :=
      (by have := TowerFull.pow_prefix_le (a := A.rotate k) (show 1 ≤ τ by omega)
          rw [S41.pow_one] at this; exact this.isInfix)
    exact (h1.trans h2).trans ⟨P, Q, rfl⟩
  have hcrel : ∀ j, j ≤ i → (List.replicate n c).flatten ∉ T.Rel j := by
    intro j hj hmem
    exact Set.disjoint_left.mp (h3.2.2.2 j (by omega)) hmem hc
  have hcp := hC.root_primitive c hc
  have step : ∀ j, j ≤ τ → P ++ (List.replicate j (x ++ Rw)).flatten ++
      (List.replicate (τ - j) (A.rotate k)).flatten ++ Q ∈ T.Can i := by
    intro j
    induction j with
    | zero => intro _; simpa using hPQ
    | succ j ih =>
      intro hj
      have h0 := ih (by omega)
      rw [show τ - j = (τ - (j + 1)) + 1 by omega, List.replicate_succ, List.flatten_cons] at h0
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
      generalize (List.replicate (τ - (j + 1)) (A.rotate k)).flatten = Y at h0 ⊢
      generalize (List.replicate j (x ++ Rw)).flatten = Z at h0 ⊢
      rw [hrot, ← hx'] at h0
      rw [← hx']
      have hcomm : (List.replicate n c).flatten ++ (List.replicate τ c).flatten =
          (List.replicate τ c).flatten ++ (List.replicate n c).flatten := by
        rw [← rp_add, ← rp_add, Nat.add_comm]
      have e1 : (P ++ Z) ++ (List.replicate τ c).flatten ++
          ((List.replicate n c).flatten ++ (x' ++ Rw ++ Y ++ Q)) ∈ T.Can i := by
        have e : P ++ Z ++ ((List.replicate n c).flatten ++ ((List.replicate τ c).flatten ++ x') ++
            Rw ++ Y) ++ Q = P ++ (Z ++ (((List.replicate n c).flatten ++
              (List.replicate τ c).flatten) ++ (x' ++ (Rw ++ (Y ++ Q))))) := by
          simp only [List.append_assoc]
        rw [e, hcomm] at h0
        simpa only [List.append_assoc] using h0
      have e2 : (P ++ Z ++ (List.replicate n c).flatten) ++ (List.replicate τ c).flatten ++
          (x' ++ Rw ++ Y ++ Q) ∈ T.Can i := by
        simpa only [List.append_assoc] using h0
      have h1 := h11 i hi c (P ++ Z) _ _ _ hcp hcc hcrel e1 e2 τ le_rfl
      simpa only [List.append_assoc] using h1
  have hfin := step τ le_rfl
  rw [Nat.sub_self, List.replicate_zero, List.flatten_nil, List.append_nil] at hfin
  exact cycl_of_pow_can T hi hτ ⟨_, hfin, ⟨P, Q, rfl⟩⟩
    (fun h => hXn (T.N_mono (Nat.le_succ i) h))

def GapDel (T : Tower m n τ δ R) (i : ℕ) : Prop :=
  ∀ (A : Wd m) (k : ℕ) (a u Rw c x R₀ : Wd m), A ∈ T.Cycl i →
    FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1) → Long725 T i A k a u Rw →
    (A.rotate k = u ++ Rw → Bounded T (i + 1) (8 * τ) Rw) →
    c ∈ Rt T (i + 1) → (∃ N, x <+: (List.replicate N c).flatten) →
    A.rotate k = (List.replicate n c).flatten ++ x ++ R₀ →
    (List.replicate n c).flatten ++ x <+: u →
    (n + 10 * τ + 3) * c.length < ((List.replicate n c).flatten ++ x).length →
    dPrime T i (x ++ R₀) + ((n : ℚ) - 2 * (3 * τ + 2)) ≤ dPrime T i A

theorem cycl_of_block (T : Tower m n τ 0 R) (h11 : T.H11) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms) (hτ : 2 ≤ τ)
    {b M P Q : Wd m} (hb : b ∈ Rt T (i + 1))
    (hW : P ++ (List.replicate τ b).flatten ++ M ++ (List.replicate τ b).flatten ++ Q ∈ T.Can i)
    (hXn : FreeGroup.mk ((List.replicate τ b).flatten ++ M) ^ n ∉ relN T.Rel (i + 1)) :
    (List.replicate τ b).flatten ++ M ∈ T.Cycl i := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have h3 : T.IH3At (i + 1) := T.ih3At (by omega) hi1
  have hbp := hC.root_primitive b hb
  have hbb : FreeGroup.IsReduced (b ++ b) :=
    T.isReduced_append_self_of_pow hτ hi ⟨P, M ++ (List.replicate τ b).flatten ++ Q, by
      simp only [List.append_assoc]⟩ hW
  have hbrel : ∀ j, j ≤ i → (List.replicate n b).flatten ∉ T.Rel j := by
    intro j hj hmem
    exact Set.disjoint_left.mp (h3.2.2.2 j (by omega)) hmem hb
  set X := (List.replicate τ b).flatten ++ M with hX
  have hW' : P ++ (List.replicate τ b).flatten ++ (M ++ (List.replicate τ b).flatten ++ Q) ∈
      T.Can i := by simpa only [List.append_assoc] using hW
  have step : ∀ K, P ++ (List.replicate (K + 1) X).flatten ++ (List.replicate τ b).flatten ++ Q ∈
      T.Can i := by
    intro K
    induction K with
    | zero => simpa [hX, List.append_assoc] using hW
    | succ K ih =>
      have h1 := h11 i hi b (P ++ (List.replicate (K + 1) X).flatten) Q P
        (M ++ (List.replicate τ b).flatten ++ Q) hbp hbb hbrel ih hW' τ le_rfl
      rw [List.replicate_succ' (n := K + 1), List.flatten_append, List.flatten_singleton, hX]
      simpa only [List.append_assoc] using h1
  have h := step τ
  refine cycl_of_pow_can T hi hτ ⟨_, h, ?_⟩ (fun h => hXn (T.N_mono (Nat.le_succ i) h))
  exact ((TowerFull.pow_prefix_le (show τ ≤ τ + 1 by omega)).isInfix).trans
    ⟨P, (List.replicate τ b).flatten ++ Q, by simp only [List.append_assoc]⟩

end S72e

end BurnsideOdd
