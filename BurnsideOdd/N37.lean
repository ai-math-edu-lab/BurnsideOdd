import BurnsideOdd.Seam69
import BurnsideOdd.Prop719ActD

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace N37

open Classical S47 S47h S47d

variable {α : Type*} {C : RankCtx α}

theorem turn_high_casesB (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hch : ClassifHigh C)
    {L u R a v : List α} (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : ComplHigh C a u v) :
    ((C.n + C.τ + 1) * a.length ≤ u.length ∧ C.can (L ++ v ++ R) = L ++ v ++ R) ∨
    (∃ L' Qa Qb s R', C.can (L ++ v ++ R) = L' ++ (Qa ++ Qb) ++ (s ++ R') ∧ L' <+: L ∧
      R' <:+ R ∧ Short C C.τ Qa ∧
      ((s = [] ∧ Short C (3 * C.τ + 1) (Qa ++ Qb)) ∨
        (s <:+ u ∧ s.length < 2 * C.τ * a.length ∧ R' = R ∧ Short C (2 * C.S) (Qa ++ Qb)))) := by
  have hul : u.length = C.n * a.length + v.length := hv.length
  obtain ⟨hT1, hT234⟩ := hch a ha L u R v hA hmax hv
  have hS1 : C.S ≤ C.τ + 1 := by omega
  by_cases hbig : (C.n + C.τ + 1) * a.length ≤ u.length
  · left
    refine ⟨hbig, hT1 ?_⟩
    have : (C.n + C.τ) * a.length ≤ (C.n + C.τ + 1) * a.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  right
  have hbig' := Nat.lt_of_not_le hbig
  have e1 : (C.n + C.τ + 1) * a.length = C.n * a.length + (C.τ + 1) * a.length := by ring
  have e2 : (C.n + C.τ) * a.length = C.n * a.length + C.τ * a.length := by ring
  have e3 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  by_cases h1 : (C.n + C.τ) * a.length ≤ u.length
  ·
    refine ⟨L, [], v, [], R, by rw [hT1 h1]; simp, List.prefix_refl _, List.suffix_refl _,
      short_nil hC hτ1, Or.inl ⟨rfl, ?_⟩⟩
    rw [List.nil_append]
    exact (short_frac hC ha hv.fracPower_v le_rfl (by omega)).mono (by omega)
  have hlt := Nat.lt_of_not_le h1
  have hvl : v.length < C.τ * a.length := by omega
  rcases hT234 hlt with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ |
    ⟨L', Q₁, Q₂, Rt, hres, hL', ⟨D, hD, hQ₁⟩, hQ₂, s, hsu, hs, hRt⟩
  ·
    have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
    have sv' : Short C (C.τ + 1) v' :=
      short_frac hC ha (frac_sub hv.fracPower_v hv'v) le_rfl (by have := hv'v.length_le; omega)
    refine ⟨L', D₃, v' ++ E₃, [], R', by rw [T.hres]; simp [List.append_assoc], ⟨D₁, T.hL.symm⟩,
      ⟨E₂, T.hR.symm⟩, (side_short hC T.side_D₃).mono hS, Or.inl ⟨rfl, ?_⟩⟩
    have := ((side_short hC T.side_D₃).append sv').append (side_short hC T.side_E₃)
    rw [← List.append_assoc]
    exact this.mono (by omega)
  ·
    have sQ₁ : Short C C.S Q₁ := (side_short hC hD).infix hQ₁
    have sQ₂ : Short C C.S Q₂ := side_short hC hQ₂
    have hsl : s.length < 2 * C.τ * a.length := by
      rcases hs with hs | hs
      · rw [hs]
        have := root_pos hC ha
        simp only [List.length_nil]
        positivity
      · have : 2 * C.τ * a.length = C.τ * a.length + C.τ * a.length := by ring
        omega
    rcases le_or_gt Rt.length R.length with hle | hlt
    · have hRR : Rt <:+ R := List.suffix_of_suffix_length_le hRt (List.suffix_append s R) hle
      refine ⟨L', Q₁, Q₂, [], Rt, by rw [hres]; simp [List.append_assoc], hL', hRR, sQ₁.mono hS,
        Or.inl ⟨rfl, ?_⟩⟩
      exact (sQ₁.append sQ₂).mono (by omega)
    · obtain ⟨s', hs'⟩ := List.suffix_of_suffix_length_le (List.suffix_append s R) hRt hlt.le
      obtain ⟨p, hp⟩ := hRt
      have hps : p ++ s' = s := by
        rw [← hs', ← List.append_assoc] at hp
        exact List.append_cancel_right hp
      have hs's : s' <:+ s := ⟨p, hps⟩
      have hs'l : s'.length < 2 * C.τ * a.length := lt_of_le_of_lt hs's.length_le hsl
      refine ⟨L', Q₁, Q₂, s', R, by rw [hres, ← hs']; simp [List.append_assoc], hL',
        List.suffix_refl _, sQ₁.mono hS, Or.inr ⟨hs's.trans hsu, hs'l, rfl, ?_⟩⟩
      exact (sQ₁.append sQ₂).mono (by omega)

theorem lemma_4_65B (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hcl : Classif C)
    (hch : ClassifHigh C) {κ : ℚ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    {P w S a v : List α} (hZ : P ++ w ++ S ∈ C.Can) (hM : C.MaxOcc P w S) (ha : a ∈ C.Root)
    (hv : C.IsCompl a w v ∨ ComplHigh C a w v) (bP : Bounded C κ P) (bS : Bounded C κ S)
    (hlo : κ * a.length ≤ w.length) (hhi : (w.length : ℚ) ≤ (C.n + κ) * a.length) :
    C.can (P ++ v ++ S) ∈ SCan C (κ + eps C) ∨
    (((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length ∧
      ∃ L' Qa Qb s R', C.can (P ++ v ++ S) = L' ++ (Qa ++ Qb) ++ (s ++ R') ∧ L' <+: P ∧
        R' <:+ S ∧ Short C C.τ Qa ∧
        ((s = [] ∧ Short C (3 * C.τ + 1) (Qa ++ Qb)) ∨
          (s <:+ w ∧ s.length < 2 * C.τ * a.length ∧ R' = S ∧
            Short C (2 * C.S) (Qa ++ Qb)))) := by
  have hal := root_pos hC ha
  have hap : (0 : ℚ) < a.length := by exact_mod_cast hal
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hn0 : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  by_cases hge : C.n * a.length ≤ w.length
  · have hvh := compl_high_of_ge hv hge
    have hbnd : ((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length := by
      have h1 : (C.n : ℚ) * a.length ≤ w.length := by exact_mod_cast hge
      nlinarith
    rcases turn_high_casesB hC hS hτ1 hch hZ hM ha hvh with ⟨hbig, hres⟩ |
      ⟨L', Qa, Qb, s, R', hres, h1, h2, s1, s2⟩
    · left
      obtain ⟨a', -, hal', v', hw', -, -, -, hcanv, hMv⟩ :=
        high_type1 hC rfl hZ hM ha hvh.fracPower hbig
      have hvv : v' = v := by
        have := hw'.symm.trans hvh.1
        exact (List.append_inj this (by simp [hal'])).2
      subst hvv
      rw [hres]
      refine ⟨hcanv, (bounded_around_max hC (by linarith) bP bS hMv ha hvh.fracPower_v ?_).mono
        (by unfold eps; linarith)⟩
      have hwl : (w.length : ℚ) = C.n * a.length + v'.length := by exact_mod_cast hvh.length
      nlinarith
    · right
      exact ⟨hbnd, L', Qa, Qb, s, R', hres, h1, h2, s1, s2⟩
  · have hlt := Nat.lt_of_not_le hge
    have hvl : C.IsCompl a w v := by
      rcases hv with h | h
      · exact h
      · exfalso; have := h.length; omega
    by_cases hB : C.can (P ++ v ++ S) ∈ SCan C (κ + eps C)
    · exact Or.inl hB
    right
    have hii := lemma_4_65_ii hC hS hκ hZ bP bS hM ha hvl hlo hlt hB
    refine ⟨?_, ?_⟩
    · have : (C.n : ℚ) * a.length < w.length + (3 * C.τ + 1) * a.length := by exact_mod_cast hii
      nlinarith
    have hτu : C.τ * a.length ≤ w.length := tau_le_of_kappa (by linarith) hlo
    rcases turn_cases hC hS hcl hZ hM ha hvl hτu with
      ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T, hv'⟩ | ⟨L', Q₁, Q₂, Q₃, R', hres, hL', hR', sm⟩
    · exact (hB (lemma_4_65_i hC hS hκ hZ bP bS hM ha hvl hlo hlt T hv')).elim
    · refine ⟨L', Q₁, Q₂ ++ Q₃, [], R', by rw [hres]; simp [List.append_assoc], hL', hR', sm.s1,
        Or.inl ⟨rfl, ?_⟩⟩
      rw [← List.append_assoc]
      exact sm.short.mono le_rfl

theorem tail_bounded (hC : C.Axioms) {κ : ℚ} (hκ0 : 0 ≤ κ) {P w S s a : List α}
    (hM : C.MaxOcc P w S) (ha : a ∈ C.Root) (hfw : FracPower a w) (hs : s <:+ w)
    (hsl : (s.length : ℚ) ≤ (κ + C.τ + 1) * a.length) (bS : Bounded C κ S) :
    Bounded C (κ + C.τ + 1) (s ++ S) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hal := root_pos hC ha
  have hfs : FracPower a s := frac_sub hfw hs.isInfix
  intro c hc z hz hf
  have hcl := root_pos hC hc
  have c0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have inS : ∀ y, y <:+: s → FracPower c y → (y.length : ℚ) ≤ (κ + C.τ + 1) * c.length := by
    intro y hy hfy
    by_cases hl : (C.τ + 1) * c.length ≤ y.length
    · have e := hC.root_length_eq hc ha hfy (frac_sub hfs hy) hl
      have h1 : (y.length : ℚ) ≤ s.length := by exact_mod_cast hy.length_le
      have e' : (a.length : ℚ) = c.length := by exact_mod_cast e
      rw [e'] at hsl
      linarith
    · have h1 : (y.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : y.length < (C.τ + 1) * c.length)
      have h2 := cast_mul_le (show (C.τ : ℚ) + 1 ≤ κ + C.τ + 1 by linarith) c.length
      linarith
  rcases infix2_cases hz with h | h | ⟨z₁, z₂, rfl, h1, h2⟩
  · exact inS z h hf
  · have := bS c hc z h hf
    have h2 := cast_mul_le (show κ ≤ κ + C.τ + 1 by linarith) c.length
    linarith
  · have hf1 : FracPower c z₁ := frac_sub hf ⟨[], z₂, by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ z₁.length
    ·
      have e := hC.root_length_eq hc ha hf1 (frac_sub hfs h1.isInfix) hl
      obtain ⟨w₀, hw₀⟩ := h1.trans hs
      have hcle : c.length ≤ (C.τ + 1) * c.length := Nat.le_mul_of_pos_left _ (by omega)
      have hg := frac_glue (c := a) (d := c) (x₁ := w₀) (x₂ := z₁) (y := z₂) hal e
        (by rw [hw₀]; exact hfw) hf (by rw [e]; omega)
      obtain ⟨S₀, hS₀⟩ := h2
      have h0 := (hM.2 [] z₂ P S₀ (by simp) hS₀.symm ⟨a, ha, by
        rw [List.nil_append, ← hw₀]; exact hg⟩).2
      subst h0
      rw [List.append_nil]
      exact inS z₁ h1.isInfix hf1
    · have b2 := bS c hc z₂ h2.isInfix (frac_sub hf ⟨z₁, [], by simp⟩)
      have b1 : (z₁.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : z₁.length < (C.τ + 1) * c.length)
      rw [List.length_append, Nat.cast_add]
      linarith

theorem crossLR {κ₁ κ₂ θ : ℚ} {m' : ℕ} {L' Q R' P w S c : List α}
    (bL : Bounded C κ₁ L') (bR : Bounded C κ₂ R') (sQ : Short C m' Q) (h1 : κ₁ + m' ≤ θ)
    (h2 : κ₂ + m' ≤ θ) (e : L' ++ Q ++ R' = P ++ w ++ S) (hc : c ∈ C.Root)
    (hfc : FracPower c w) (hbig : θ * c.length < w.length) :
    ∃ x y, w = x ++ Q ++ y ∧ L' = P ++ x ∧ R' = y ++ S ∧ x ≠ [] ∧ y ≠ [] := by
  have hm0 : (0 : ℚ) ≤ m' := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have hθ1 := cast_mul_le h1 c.length
  have hθ2 := cast_mul_le h2 c.length
  have e' : P ++ w ++ S = L' ++ (Q ++ R') := by rw [← e, List.append_assoc]
  rcases cut2 e' with ⟨X₂, hX, -⟩ | ⟨Y₁, -, hY⟩ | ⟨w₁, w₂, hw, hX, hY⟩
  · exfalso
    have b := bL c hc w ⟨P, X₂, hX.symm⟩ hfc
    have : κ₁ * c.length ≤ (κ₁ + m') * c.length := cast_mul_le (by linarith) _
    linarith
  · exfalso
    have := lt_short_bounded sQ bR hc ⟨Y₁, S, by simp [hY, List.append_assoc]⟩ hfc
    linarith
  · rcases List.append_eq_append_iff.mp hY with ⟨a', hw₂, hR⟩ | ⟨c', hQ, -⟩
    · refine ⟨w₁, a', by rw [hw, hw₂, List.append_assoc], hX, hR, ?_, ?_⟩
      · rintro rfl
        have := lt_short_bounded sQ bR hc (x := w) ⟨[], S, by rw [hw, hw₂, hR]; simp⟩ hfc
        linarith
      · rintro rfl
        have := lt_bounded_short bL sQ hc (x := w) ⟨P, [], by rw [hX, hw, hw₂]; simp⟩ hfc
        linarith
    · exfalso
      have := lt_bounded_short bL sQ hc (x := w) ⟨P, c', by rw [hX, hQ, hw]; simp⟩ hfc
      linarith

theorem heavy_of_cross {κ θ : ℚ} {L' Qa Qb R' P w S c x y : List α}
    (bL : Bounded C κ L') (sa : Short C C.τ Qa) (hθ2 : κ + eps C ≤ θ) (hc : c ∈ C.Root)
    (hfc : FracPower c w) (hbig : θ * c.length < w.length)
    (hw : w = x ++ (Qa ++ Qb) ++ y) (hL : L' = P ++ x) (hR : R' = y ++ S) :
    HeavyR C (L' ++ Qa) (Qb ++ R') P w S c := by
  refine ⟨x ++ Qa, Qb ++ y, by rw [hw]; simp [List.append_assoc], by rw [hL, List.append_assoc],
    by rw [hR, List.append_assoc], ?_⟩
  have b1 := bL c hc x ⟨P, [], by rw [hL]; simp⟩
    (frac_sub hfc ⟨[], Qa ++ Qb ++ y, by rw [hw]; simp [List.append_assoc]⟩)
  have b2 : (Qa.length : ℚ) < C.τ * c.length := by
    exact_mod_cast sa c hc Qa (List.infix_refl _)
      (frac_sub hfc ⟨x, Qb ++ y, by rw [hw]; simp [List.append_assoc]⟩)
  have hl := congrArg List.length hw
  simp only [List.length_append] at hl
  have hl' : (w.length : ℚ) = x.length + Qa.length + (Qb.length + y.length) := by
    exact_mod_cast (by omega : w.length = x.length + Qa.length + (Qb.length + y.length))
  have h2 := cast_mul_le hθ2 c.length
  unfold eps at h2
  apply nat_le_of_rat
  push_cast
  simp only [List.length_append]
  push_cast
  linarith

theorem seam_existsB (hC : C.Axioms) {κ θ : ℚ} {Z L' Qa Qb R' : List α}
    (hZ : Z = L' ++ (Qa ++ Qb) ++ R') (bL : Bounded C κ L') (sa : Short C C.τ Qa)
    (hcr : ∀ P w S c, L' ++ (Qa ++ Qb) ++ R' = P ++ w ++ S → c ∈ C.Root → FracPower c w →
      θ * c.length < w.length →
      ∃ x y, w = x ++ (Qa ++ Qb) ++ y ∧ L' = P ++ x ∧ R' = y ++ S ∧ x ≠ [] ∧ y ≠ [])
    (hθ2 : κ + eps C ≤ θ) (hθτ : (C.τ : ℚ) + 1 ≤ θ) (hnb : ¬ Bounded C θ Z) :
    ∃ P w S c, SeamAt C θ Z P w S ∧ c ∈ C.Root ∧ FracPower c w ∧ θ * c.length < w.length := by
  obtain ⟨P, w, S, c, hZw, hM, hc, hf, hlt⟩ := exists_max_bigS hC hθτ hnb
  refine ⟨P, w, S, c, ⟨hZw, hM, ⟨c, hc, hf, hlt⟩, ?_⟩, hc, hf, hlt⟩
  intro P₂ w₂ S₂ hZ₂ hM₂ ⟨c₂, hc₂, hf₂, hb₂⟩
  obtain ⟨x, y, hw, hL, hR, -, -⟩ := hcr P w S c (by rw [← hZ, hZw]) hc hf hlt
  obtain ⟨x₂, y₂, hw₂, hL₂, hR₂, -, -⟩ := hcr P₂ w₂ S₂ c₂ (by rw [← hZ, hZ₂]) hc₂ hf₂ hb₂
  have H₁ := heavy_of_cross bL sa hθ2 hc hf hlt hw hL hR
  have H₂ := heavy_of_cross bL sa hθ2 hc₂ hf₂ hb₂ hw₂ hL₂ hR₂
  exact HeavyR.uniq hC hM₂ hM hc₂ hf₂ hc hf H₂ H₁

theorem covers_tail (hC : C.Axioms) (hS : C.S ≤ C.τ) {κ θ : ℚ} {L' Q s T P w S x y c a₀ : List α}
    (bL : Bounded C κ L') (sQ : Short C (2 * C.S) Q) (ha₀ : a₀ ∈ C.Root) (hfs : FracPower a₀ s)
    (hθ : κ + 3 * C.τ + 1 ≤ θ) (hM : C.MaxOcc P w S) (hc : c ∈ C.Root) (hfc : FracPower c w)
    (hbig : θ * c.length < w.length) (hw : w = x ++ Q ++ y) (hL : L' = P ++ x)
    (hR : s ++ T = y ++ S) : S <:+ T := by
  rcases List.append_eq_append_iff.mp hR with ⟨a', hy, hT⟩ | ⟨c', hs, hS'⟩
  · exact ⟨a', hT.symm⟩
  · by_cases hc0 : c' = []
    · subst hc0
      simp only [List.nil_append] at hS'
      rw [hS']
    exfalso
    have hcl := root_pos hC hc
    have hfy : FracPower c y := frac_sub hfc ⟨x ++ Q, [], by rw [hw]; simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ y.length
    · have e := hC.root_length_eq hc ha₀ hfy (frac_sub hfs ⟨[], c', by rw [hs]; simp⟩) hl
      have hcle : c.length ≤ (C.τ + 1) * c.length := Nat.le_mul_of_pos_left _ (by omega)
      have hg := frac_glue (c := c) (d := a₀) (x₁ := x ++ Q) (x₂ := y) (y := c') hcl e.symm
        (by rw [← hw]; exact hfc) (by rw [← hs]; exact hfs) (by omega)
      have h0 := (hM.2 [] c' P T (by simp) hS' ⟨c, hc, by
        rw [List.nil_append, hw]; exact hg⟩).2
      exact hc0 h0
    · have b1 := bL c hc x ⟨P, [], by rw [hL]; simp⟩
        (frac_sub hfc ⟨[], Q ++ y, by rw [hw]; simp [List.append_assoc]⟩)
      have b2 : (Q.length : ℚ) < (2 * C.S : ℕ) * c.length := by
        exact_mod_cast sQ c hc Q (List.infix_refl _)
          (frac_sub hfc ⟨x, y, by rw [hw]⟩)
      have b3 : (y.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : y.length < (C.τ + 1) * c.length)
      have hl' : (w.length : ℚ) = x.length + Q.length + y.length := by
        rw [hw]; simp only [List.length_append]; push_cast; ring
      have hS2 : ((2 * C.S : ℕ) : ℚ) ≤ 2 * C.τ := by push_cast; exact_mod_cast (by omega : 2 * C.S ≤ 2 * C.τ)
      have h3 := cast_mul_le hS2 c.length
      have h4 := cast_mul_le hθ c.length
      linarith

def Mid (C : RankCtx α) (κ : ℚ) (Qa Qb s T : List α) : Prop :=
  Short C C.τ Qa ∧
    ((s = [] ∧ Short C (3 * C.τ + 1) (Qa ++ Qb)) ∨
      (s ≠ [] ∧ (∃ a₀ ∈ C.Root, FracPower a₀ s) ∧ Short C (2 * C.τ) s ∧
        Short C (2 * C.S) (Qa ++ Qb) ∧
        ∀ κ' : ℚ, (C.τ : ℚ) ≤ κ' → Bounded C κ' T → Bounded C (κ' + C.τ + 1) (s ++ T)))

inductive RunB (C : RankCtx α) (κ : ℚ) :
    Bool → List α → List α → List α → List α → List α → List α → Prop
  | stop {b : Bool} {L' Qa Qb s T : List α} :
      L' ++ (Qa ++ Qb) ++ (s ++ T) ∈ SCan C (thr C κ (3 * C.τ + 1) b) →
      RunB C κ b L' Qa Qb s T (L' ++ (Qa ++ Qb) ++ (s ++ T))
  | last {b : Bool} {L' Qa Qb s T P w S a v x y : List α} :
      SeamAt C (thr C κ (3 * C.τ + 1) b) (L' ++ (Qa ++ Qb) ++ (s ++ T)) P w S →
      TurnG C (L' ++ (Qa ++ Qb) ++ (s ++ T)) (C.can (P ++ v ++ S)) P w S a v →
      thr C κ (3 * C.τ + 1) b * a.length < w.length →
      w = x ++ (Qa ++ Qb) ++ y → L' = P ++ x → s ++ T = y ++ S → x ≠ [] → y ≠ [] → S <:+ T →
      C.can (P ++ v ++ S) ∈ SCan C (κ + eps C) →
      RunB C κ b L' Qa Qb s T (C.can (P ++ v ++ S))
  | next {b : Bool} {L' Qa Qb s T P w S a v x y L'' Qa' Qb' s' T'' E : List α} :
      SeamAt C (thr C κ (3 * C.τ + 1) b) (L' ++ (Qa ++ Qb) ++ (s ++ T)) P w S →
      TurnG C (L' ++ (Qa ++ Qb) ++ (s ++ T)) (C.can (P ++ v ++ S)) P w S a v →
      thr C κ (3 * C.τ + 1) b * a.length < w.length →
      w = x ++ (Qa ++ Qb) ++ y → L' = P ++ x → s ++ T = y ++ S → x ≠ [] → y ≠ [] → S <:+ T →
      ((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length →
      C.can (P ++ v ++ S) = L'' ++ (Qa' ++ Qb') ++ (s' ++ T'') → L'' <+: P → T'' <:+ S →
      Bounded C κ L'' → Bounded C κ T'' → Mid C κ Qa' Qb' s' T'' →
      RunB C κ false L'' Qa' Qb' s' T'' E → RunB C κ b L' Qa Qb s T E

theorem RunB.toRun {κ : ℚ} (hm : 2 * C.τ + 1 ≤ 3 * C.τ + 1) {b : Bool} {L' Qa Qb s T E : List α}
    (h : RunB C κ b L' Qa Qb s T E) :
    Run C κ (3 * C.τ + 1) b (L' ++ (Qa ++ Qb) ++ (s ++ T)) E := by
  induction h with
  | stop hZ => exact Run.stop hZ
  | last hs ht _ _ _ _ _ _ _ hB =>
    exact Run.step hs ht (Run.stop (scan_mono (thr_ge hm _ false) hB))
  | next hs ht _ _ _ _ _ _ _ _ hres _ _ _ _ _ _ ih =>
    exact Run.step hs ht (by rw [hres]; exact ih)

theorem RunB.toSRun {κ : ℚ} (hm : 2 * C.τ + 1 ≤ 3 * C.τ + 1) {b : Bool}
    {L' Qa Qb s T E : List α} (h : RunB C κ b L' Qa Qb s T E) :
    ∃ k, Seam69.SRun C κ (3 * C.τ + 1) b (L' ++ (Qa ++ Qb) ++ (s ++ T)) E k := by
  induction h with
  | stop hZ => exact ⟨0, Seam69.SRun.stop hZ⟩
  | last hs ht _ _ _ _ _ _ _ hB =>
    exact ⟨1, Seam69.SRun.step hs ht (Or.inl hB)
      (Seam69.SRun.stop (scan_mono (thr_ge hm _ false) hB))⟩
  | next hs ht _ _ _ _ _ _ _ hbnd hres _ _ _ _ _ _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Seam69.SRun.step hs ht (Or.inr hbnd) (by rw [hres]; exact hk)⟩

theorem seam_stepB (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hcl : Classif C)
    (hch : ClassifHigh C) {κ θ : ℚ} {m' : ℕ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hκn : κ + (3 * C.τ + 1 : ℕ) ≤ C.n) {L' Qa Qb s T : List α}
    (hZ : L' ++ (Qa ++ Qb) ++ (s ++ T) ∈ C.Can) (bL : Bounded C κ L') (bT : Bounded C κ T)
    (sa : Short C C.τ Qa)
    (hmid : (s = [] ∧ Short C m' (Qa ++ Qb) ∧ κ + m' ≤ θ ∧ m' ≤ 3 * C.τ + 1) ∨
      (s ≠ [] ∧ (∃ a₀ ∈ C.Root, FracPower a₀ s) ∧ Short C (2 * C.S) (Qa ++ Qb) ∧
        Bounded C (κ + C.τ + 1) (s ++ T) ∧ κ + 3 * C.τ + 1 ≤ θ))
    (hθ2 : κ + eps C ≤ θ) (hnb : ¬ Bounded C θ (L' ++ (Qa ++ Qb) ++ (s ++ T))) :
    ∃ P w S a v x y, SeamAt C θ (L' ++ (Qa ++ Qb) ++ (s ++ T)) P w S ∧
      TurnG C (L' ++ (Qa ++ Qb) ++ (s ++ T)) (C.can (P ++ v ++ S)) P w S a v ∧
      θ * a.length < w.length ∧
      w = x ++ (Qa ++ Qb) ++ y ∧ L' = P ++ x ∧ s ++ T = y ++ S ∧ x ≠ [] ∧ y ≠ [] ∧ S <:+ T ∧
      (C.can (P ++ v ++ S) ∈ SCan C (κ + eps C) ∨
        (((C.n : ℚ) - (3 * C.τ + 1)) * a.length < w.length ∧
          ∃ L'' Qa' Qb' s' T'', C.can (P ++ v ++ S) = L'' ++ (Qa' ++ Qb') ++ (s' ++ T'') ∧
            L'' <+: P ∧ T'' <:+ S ∧ Bounded C κ L'' ∧ Bounded C κ T'' ∧
            Mid C κ Qa' Qb' s' T'')) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hn0 : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  have hκ0 : 0 ≤ κ := by linarith
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hκn' : κ + 3 * C.τ + 1 ≤ C.n := by push_cast at hκn; linarith
  have hθτ : (C.τ : ℚ) + 1 ≤ θ := by unfold eps at hθ2; linarith
  have hcr : ∀ P w S c, L' ++ (Qa ++ Qb) ++ (s ++ T) = P ++ w ++ S → c ∈ C.Root →
      FracPower c w → θ * c.length < w.length →
      ∃ x y, w = x ++ (Qa ++ Qb) ++ y ∧ L' = P ++ x ∧ s ++ T = y ++ S ∧ x ≠ [] ∧ y ≠ [] := by
    intro P w S c e hc hf hlt
    rcases hmid with ⟨rfl, sQ, hθm, -⟩ | ⟨-, -, sQ, bR, hθm⟩
    · simp only [List.nil_append] at e ⊢
      exact crossLR bL bT sQ hθm hθm e hc hf hlt
    · have h2S : ((2 * C.S : ℕ) : ℚ) ≤ 2 * C.τ := by
        push_cast; linarith
      exact crossLR bL bR sQ (by linarith) (by linarith) e hc hf hlt
  obtain ⟨P, w, S, c, hs, hc, hf, hlt⟩ := seam_existsB hC rfl bL sa hcr hθ2 hθτ hnb
  obtain ⟨x, y, hw, hL, hR, hx, hy⟩ := hcr P w S c hs.1 hc hf hlt
  have hST : S <:+ T := by
    rcases hmid with ⟨rfl, -, -, -⟩ | ⟨-, ⟨a₀, ha₀, hfs⟩, sQ, -, hθm⟩
    · simp only [List.nil_append] at hR
      exact ⟨y, hR.symm⟩
    · exact covers_tail hC hS bL sQ ha₀ hfs hθm hs.2.1 hc hf hlt hw hL hR
  obtain ⟨a, ha, hal, v, hv⟩ := exists_complG hC hc hf
  have t : TurnG C (L' ++ (Qa ++ Qb) ++ (s ++ T)) (C.can (P ++ v ++ S)) P w S a v :=
    ⟨hs.1, hZ, hs.2.1, ha, hv, rfl⟩
  have hlt' : θ * a.length < w.length := by rw [hal]; exact hlt
  refine ⟨P, w, S, a, v, x, y, hs, t, hlt', hw, hL, hR, hx, hy, hST, ?_⟩
  have hZw : P ++ w ++ S ∈ C.Can := hs.1 ▸ hZ
  have bP : Bounded C κ P := bL.infix ⟨[], x, by rw [hL]; simp⟩
  have bS : Bounded C κ S := bT.infix hST.isInfix
  have hlo : κ * a.length ≤ w.length := by
    have := cast_mul_le (show κ ≤ θ by unfold eps at hθ2; linarith) a.length
    linarith
  have hhi : (w.length : ℚ) ≤ (C.n + κ) * a.length := by
    have b1 := bL c hc x ⟨P, [], by rw [hL]; simp⟩
      (frac_sub hf ⟨[], Qa ++ Qb ++ y, by rw [hw]; simp [List.append_assoc]⟩)
    have hl' : (w.length : ℚ) = x.length + (Qa ++ Qb).length + y.length := by
      rw [hw]; simp only [List.length_append]; push_cast; ring
    have hc0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
    rcases hmid with ⟨rfl, sQ, hθm, hm3⟩ | ⟨-, -, sQ, bR, -⟩
    · have b3 := bT c hc y ⟨[], S, by simp only [List.nil_append] at hR; rw [hR]; simp⟩
        (frac_sub hf ⟨x ++ (Qa ++ Qb), [], by rw [hw]; simp⟩)
      have b2 : ((Qa ++ Qb).length : ℚ) < m' * c.length := by
        exact_mod_cast sQ c hc _ (List.infix_refl _) (frac_sub hf ⟨x, y, by rw [hw]⟩)
      have hm3' : (m' : ℚ) ≤ 3 * C.τ + 1 := by exact_mod_cast hm3
      have h4 := cast_mul_le (show κ + m' ≤ (C.n : ℚ) by linarith) c.length
      rw [hal]
      nlinarith
    · have b3 := bR c hc y ⟨[], S, by rw [hR]; simp⟩
        (frac_sub hf ⟨x ++ (Qa ++ Qb), [], by rw [hw]; simp⟩)
      have b2 : ((Qa ++ Qb).length : ℚ) < (2 * C.S : ℕ) * c.length := by
        exact_mod_cast sQ c hc _ (List.infix_refl _) (frac_sub hf ⟨x, y, by rw [hw]⟩)
      push_cast at b2
      have h4 := cast_mul_le (show κ + 2 * C.S + (κ + C.τ + 1) ≤ (C.n : ℚ) + κ by linarith)
        c.length
      rw [hal]
      nlinarith
  rcases lemma_4_65B hC hS hτ1 hcl hch hκ hZw hs.2.1 ha hv bP bS hlo hhi with hB |
    ⟨hbnd, L'', Qa', Qb', s', T'', hres, h1, h2, s1, s2⟩
  · exact Or.inl hB
  · right
    refine ⟨hbnd, L'', Qa', Qb', s', T'', hres, h1, h2, bP.infix h1.isInfix,
      bS.infix h2.isInfix, s1, ?_⟩
    rcases s2 with ⟨rfl, sq⟩ | ⟨hsw, hsl, rfl, sq⟩
    · exact Or.inl ⟨rfl, sq⟩
    · by_cases hs0 : s' = []
      · subst hs0
        refine Or.inl ⟨rfl, sq.mono (by omega)⟩
      · have hfa : FracPower a w := compl_fracPower hv
        refine Or.inr ⟨hs0, ⟨a, ha, frac_sub hfa hsw.isInfix⟩,
          short_frac hC ha (frac_sub hfa hsw.isInfix) (by omega) (by
            have : 2 * C.τ * a.length = (2 * C.τ) * a.length := rfl
            omega), sq, ?_⟩
        intro κ' hκ' bS'
        refine tail_bounded hC (by linarith) hs.2.1 ha hfa hsw ?_ bS'
        have h1' : (s'.length : ℚ) < (2 * C.τ : ℕ) * a.length := by exact_mod_cast hsl
        push_cast at h1'
        have ha0 : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
        have := cast_mul_le (show 2 * (C.τ : ℚ) ≤ κ' + C.τ + 1 by linarith) a.length
        linarith

theorem exists_runB (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hcl : Classif C)
    (hch : ClassifHigh C) {κ : ℚ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hκn : κ + (3 * C.τ + 1 : ℕ) ≤ C.n) :
    ∀ N (b : Bool) (L' Qa Qb s T : List α) (m' : ℕ), L'.length < N →
      L' ++ (Qa ++ Qb) ++ (s ++ T) ∈ C.Can → Bounded C κ L' → Bounded C κ T →
      Short C C.τ Qa →
      ((s = [] ∧ Short C m' (Qa ++ Qb) ∧ κ + m' ≤ thr C κ (3 * C.τ + 1) b ∧
          m' ≤ 3 * C.τ + 1) ∨
        (s ≠ [] ∧ (∃ a₀ ∈ C.Root, FracPower a₀ s) ∧ Short C (2 * C.S) (Qa ++ Qb) ∧
          Bounded C (κ + C.τ + 1) (s ++ T) ∧ κ + 3 * C.τ + 1 ≤ thr C κ (3 * C.τ + 1) b)) →
      ∃ E, RunB C κ b L' Qa Qb s T E := by
  have hm : 2 * C.τ + 1 ≤ 3 * C.τ + 1 := by omega
  have hn0 : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ N ih =>
    intro b L' Qa Qb s T m' hN hZ bL bT sa hmid
    by_cases hb : Bounded C (thr C κ (3 * C.τ + 1) b) (L' ++ (Qa ++ Qb) ++ (s ++ T))
    · exact ⟨_, RunB.stop ⟨hZ, hb⟩⟩
    obtain ⟨P, w, S, a, v, x, y, hs, t, hlt, hw, hL, hR, hx, hy, hST, hout⟩ :=
      seam_stepB hC hS hτ1 hcl hch hκ hκn hZ bL bT sa hmid (thr_ge hm κ b) hb
    rcases hout with hB | ⟨hbnd, L'', Qa', Qb', s', T'', hres, h1, h2, bL'', bT'', hM⟩
    · exact ⟨_, RunB.last hs t hlt hw hL hR hx hy hST hB⟩
    · have hlen : L''.length < N := by
        have := h1.length_le
        have h3 := congrArg List.length hL
        have h4 := List.length_pos_iff.mpr hx
        simp only [List.length_append] at h3
        omega
      have hZ' : L'' ++ (Qa' ++ Qb') ++ (s' ++ T'') ∈ C.Can := by
        rw [← hres]; exact hC.can_mem _
      have hthr : thr C κ (3 * C.τ + 1) false = κ + 3 * C.τ + 1 := by
        simp only [thr, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
      obtain ⟨sa', hM'⟩ := hM
      obtain ⟨E, hE⟩ := ih false L'' Qa' Qb' s' T'' (3 * C.τ + 1) hlen hZ' bL'' bT'' sa' (by
        rcases hM' with ⟨h0, sq⟩ | ⟨h0, hr, -, sq, bR⟩
        · exact Or.inl ⟨h0, sq, by rw [hthr]; push_cast; linarith, le_rfl⟩
        · exact Or.inr ⟨h0, hr, sq, bR κ (by linarith) bT'', by rw [hthr]⟩)
      exact ⟨E, RunB.next hs t hlt hw hL hR hx hy hST hbnd hres h1 h2 bL'' bT'' ⟨sa', hM'⟩ hE⟩

theorem split_cover {s T y S : List α} (hR : s ++ T = y ++ S) (hST : S <:+ T) :
    ∃ y₁, y = s ++ y₁ ∧ T = y₁ ++ S := by
  rcases List.append_eq_append_iff.mp hR with ⟨a', hy, hT⟩ | ⟨c', hs, hS'⟩
  · exact ⟨a', hy, hT⟩
  · have h1 := hST.length_le
    have h2 := congrArg List.length hS'
    simp only [List.length_append] at h2
    have hc : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc
    simp only [List.append_nil, List.nil_append] at hs hS'
    exact ⟨[], by rw [hs, List.append_nil], by rw [hS', List.nil_append]⟩

theorem Mid.short4 {κ : ℚ} {Qa Qb s T : List α} (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ)
    (h : Mid C κ Qa Qb s T) : Short C (4 * C.τ) (Qa ++ Qb ++ s) := by
  rcases h.2 with ⟨rfl, sq⟩ | ⟨-, -, ss, sq, -⟩
  · rw [List.append_nil]; exact sq.mono (by omega)
  · exact (sq.append ss).mono (by omega)

theorem nav_data (hC : C.Axioms) (hS : C.S ≤ C.τ) {κ lam : ℚ} (hlam : (C.τ : ℚ) ≤ lam)
    {L' Qa Qb s T Y P w S a v x y : List α} (hM : Mid C κ Qa Qb s T) (bL : Bounded C lam L')
    (bT : Bounded C lam T) (t : TurnG C (L' ++ (Qa ++ Qb) ++ (s ++ T)) Y P w S a v)
    (hw : w = x ++ (Qa ++ Qb) ++ y) (hL : L' = P ++ x) (hR : s ++ T = y ++ S) (hST : S <:+ T) :
    ∃ y₁, w = x ++ (Qa ++ Qb ++ s) ++ y₁ ∧ T = y₁ ++ S ∧
      (w.length : ℚ) < (2 * lam + 3 * C.τ + 1) * a.length := by
  obtain ⟨y₁, hy, hT⟩ := split_cover hR hST
  refine ⟨y₁, by rw [hw, hy]; simp [List.append_assoc], hT, ?_⟩
  have hfw : FracPower a w := compl_fracPower t.compl
  have ha := t.root
  have b1 := bL a ha x ⟨P, [], by rw [hL]; simp⟩
    (frac_sub hfw ⟨[], Qa ++ Qb ++ y, by rw [hw]; simp [List.append_assoc]⟩)
  have hfy : FracPower a y := frac_sub hfw ⟨x ++ (Qa ++ Qb), [], by rw [hw]; simp⟩
  have hfQ : FracPower a (Qa ++ Qb) := frac_sub hfw ⟨x, y, by rw [hw]⟩
  have hl' : (w.length : ℚ) = x.length + (Qa ++ Qb).length + y.length := by
    rw [hw]; simp only [List.length_append]; push_cast; ring
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  rcases hM.2 with ⟨rfl, sq⟩ | ⟨-, -, -, sq, bR⟩
  · have b3 := bT a ha y ⟨[], S, by simp only [List.nil_append] at hR; rw [hR]; simp⟩ hfy
    have b2 : ((Qa ++ Qb).length : ℚ) < (3 * C.τ + 1 : ℕ) * a.length := by
      exact_mod_cast sq a ha _ (List.infix_refl _) hfQ
    push_cast at b2
    rw [hl']
    nlinarith
  · have b3 := bR lam hlam bT a ha y ⟨[], S, by rw [hR]; simp⟩ hfy
    have b2 : ((Qa ++ Qb).length : ℚ) < (2 * C.S : ℕ) * a.length := by
      exact_mod_cast sq a ha _ (List.infix_refl _) hfQ
    push_cast at b2
    have ha0 : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
    have := cast_mul_le (show 2 * (C.S : ℚ) ≤ 2 * C.τ by linarith) a.length
    rw [hl']
    nlinarith

theorem navB (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) {κ κ₀ lam : ℚ}
    (hθ : ∀ b, thr C κ (3 * C.τ + 1) b ≤ κ₀) (hθ2 : κ + eps C ≤ κ₀) (hκ : (C.τ : ℚ) + 1 ≤ κ₀)
    (hlam : (C.τ : ℚ) ≤ lam) {b : Bool} {L' Qa Qb s T E : List α}
    (h : RunB C κ b L' Qa Qb s T E) :
    Mid C κ Qa Qb s T → Bounded C lam L' → Bounded C lam T →
    L' ++ (Qa ++ Qb) ++ (s ++ T) ∉ SCan C κ₀ →
    ∃ Y X P w S a v x y Q L R, TurnG C Y X P w S a v ∧ Y = L ++ Q ++ R ∧ w = x ++ Q ++ y ∧
      L = P ++ x ∧ R = y ++ S ∧ L <+: L' ∧ R <:+ T ∧ Short C (4 * C.τ) Q ∧ BigS C κ₀ w ∧
      X ∈ SCan C κ₀ ∧ (w.length : ℚ) < (2 * lam + 3 * C.τ + 1) * a.length ∧
      Relation.ReflTransGen (P719a.TurnStep C) (L' ++ (Qa ++ Qb) ++ (s ++ T)) Y := by
  induction h with
  | stop hZ => intro _ _ _ hn; exact absurd (scan_mono (hθ _) hZ) hn
  | @last b L' Qa Qb s T P w S a v x y hs ht _ hw hL hR _ _ hST hB =>
    intro hM bL bT hn
    obtain ⟨y₁, hw', hT, hlen⟩ := nav_data hC hS hlam hM bL bT ht hw hL hR hST
    exact ⟨_, _, P, w, S, a, v, x, y₁, Qa ++ Qb ++ s, L', T, ht, by simp [List.append_assoc],
      hw', hL, hT, List.prefix_refl _, List.suffix_refl _, hM.short4 hS hτ1,
      P719a.bigS_of_seam hC hs (hθ b) hκ ht.can hn, scan_mono hθ2 hB, hlen,
      Relation.ReflTransGen.refl⟩
  | @next b L' Qa Qb s T P w S a v x y L'' Qa' Qb' s' T'' E hs ht _ hw hL hR hx hy hST _ hres h1 h2
      _ _ hM'' _ ih =>
    intro hM bL bT hn
    by_cases hY' : C.can (P ++ v ++ S) ∈ SCan C κ₀
    · obtain ⟨y₁, hw', hT, hlen⟩ := nav_data hC hS hlam hM bL bT ht hw hL hR hST
      exact ⟨_, _, P, w, S, a, v, x, y₁, Qa ++ Qb ++ s, L', T, ht, by simp [List.append_assoc],
        hw', hL, hT, List.prefix_refl _, List.suffix_refl _, hM.short4 hS hτ1,
        P719a.bigS_of_seam hC hs (hθ b) hκ ht.can hn, hY', hlen, Relation.ReflTransGen.refl⟩
    · have hPL : P <+: L' := ⟨x, hL.symm⟩
      have bL'' : Bounded C lam L'' := bL.infix (h1.trans hPL).isInfix
      have bT'' : Bounded C lam T'' := bT.infix (h2.trans hST).isInfix
      obtain ⟨Y, X, P₂, w₂, S₂, a₂, v₂, x₂, y₂, Q₂, L₂, R₂, t₂, hY₂, hw₂, hL₂, hR₂, hLL, hRR, hQ₂,
        hbig, hX, hlen, hch⟩ := ih hM'' bL'' bT'' (by rw [← hres]; exact hY')
      have hw0 : w ≠ [] := by rw [hw]; simp [hx]
      refine ⟨Y, X, P₂, w₂, S₂, a₂, v₂, x₂, y₂, Q₂, L₂, R₂, t₂, hY₂, hw₂, hL₂, hR₂,
        hLL.trans (h1.trans hPL), hRR.trans (h2.trans hST), hQ₂, hbig, hX, hlen, ?_⟩
      refine Relation.ReflTransGen.head ⟨P, w, S, a, v, ht, hw0⟩ ?_
      rw [ht.hB, hres]
      exact hch

theorem lemma_4_70B (hC : C.Axioms) (hS : C.S ≤ C.τ) (hτ1 : 1 ≤ C.τ) (hcl : Classif C)
    (hch : ClassifHigh C) {κ : ℚ} (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hκn : κ + (3 * C.τ + 1 : ℕ) ≤ C.n)
    {A B A₁ D C₁ : List α} (hA : A ∈ SCan C κ) (hB : B ∈ SCan C κ)
    (hZ : C.can (A ++ B) = A₁ ++ D ++ C₁) (hA₁ : A₁ <+: A) (hC₁ : C₁ <:+ B) (hD : C.Side D) :
    RunB C κ true A₁ [] D [] C₁ (prod C κ (3 * C.τ + 1) A B) ∧
      Run C κ (3 * C.τ + 1) true (C.can (A ++ B)) (prod C κ (3 * C.τ + 1) A B) ∧
      prod C κ (3 * C.τ + 1) A B ∈ SCan C (κ + (3 * C.τ + 1 : ℕ)) := by
  have hm : 2 * C.τ + 1 ≤ 3 * C.τ + 1 := by omega
  have hZ' : C.can (A ++ B) = A₁ ++ ([] ++ D) ++ ([] ++ C₁) := by
    rw [hZ, List.nil_append, List.nil_append]
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  obtain ⟨E, hE⟩ := exists_runB hC hS hτ1 hcl hch hκ hκn (A₁.length + 1) true A₁ [] D [] C₁
    C.S (by omega) (by rw [← hZ']; exact hC.can_mem _) (hA.2.infix hA₁.isInfix)
    (hB.2.infix hC₁.isInfix) (short_nil hC hτ1)
    (Or.inl ⟨rfl, by rw [List.nil_append]; exact side_short hC hD,
      by simp [thr, eps]; linarith, by omega⟩)
  have hR : Run C κ (3 * C.τ + 1) true (C.can (A ++ B)) E := by rw [hZ']; exact hE.toRun hm
  have hp := prod_eq hC (thr_tau hκ hm) hR
  rw [hp]
  exact ⟨hE, hR, hR.end_mem hm⟩

end N37

namespace TowerFull

open S47 S47h N37

variable {m n τ : ℕ} {R : ℕ∞}

theorem lemma_4_70B_tower (T : TowerFull m n τ 0 R) (r : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hτ : 2 ≤ τ) (hτn : τ ≤ n)
    (hspec : T.toTower.RelSpecAt r) {κ : ℚ} (hκ : (n : ℚ) / 2 + τ ≤ κ)
    (hκn : κ + (3 * τ + 1 : ℕ) ≤ n) {A B : Wd m}
    (hA : A ∈ SCan (T.toTower.ctxS r τ) κ) (hB : B ∈ SCan (T.toTower.ctxS r τ) κ) :
    ∃ A₁ D C₁, T.can (r - 1) (A ++ B) = A₁ ++ D ++ C₁ ∧ A₁ <+: A ∧ C₁ <:+ B ∧
      (T.toTower.ctxS r τ).Side D ∧
      RunB (T.toTower.ctxS r τ) κ true A₁ [] D [] C₁
        (prod (T.toTower.ctxS r τ) κ (3 * τ + 1) A B) ∧
      Run (T.toTower.ctxS r τ) κ (3 * τ + 1) true (T.can (r - 1) (A ++ B))
        (prod (T.toTower.ctxS r τ) κ (3 * τ + 1) A B) ∧
      prod (T.toTower.ctxS r τ) κ (3 * τ + 1) A B ∈
        SCan (T.toTower.ctxS r τ) (κ + (3 * τ + 1 : ℕ)) := by
  obtain ⟨hC, hcl, hS⟩ := T.s47_hyps r hr hR (by omega) hτ hτn hspec
  have hch := T.classifHigh_zero r τ hr hR (T.ih3At_of_relSpec hspec hR (by omega) hr) hτn
  obtain ⟨A', D₁, D₂, D₃, B', X, htri, hA', hB', -, hcan⟩ :=
    T.toTower.ih10_exists hR hA.1 hB.1
  have hD : (T.toTower.ctxS r τ).Side D₃ := ⟨D₁, D₂, D₃, htri, Or.inr (Or.inr rfl)⟩
  have hA₁ : A' <+: A := ⟨D₁ ++ X, by rw [hA', List.append_assoc]⟩
  have hC₁ : B' <:+ B := ⟨FreeGroup.invRev X ++ D₂, by rw [hB']⟩
  refine ⟨A', D₃, B', hcan, hA₁, hC₁, hD, ?_⟩
  exact lemma_4_70B hC hS (show 1 ≤ τ by omega) hcl hch hκ hκn hA hB hcan hA₁ hC₁ hD

end TowerFull

end BurnsideOdd
