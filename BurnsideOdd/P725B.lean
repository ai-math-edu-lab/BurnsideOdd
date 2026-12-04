import BurnsideOdd.P725

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P725

open S72 S72c S72e N36

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem half_frac_left (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {P v₁ b c x : Wd m} {kP : ℕ} (sP : S47.Short (T.ctxS (i + 1) τ) kP P)
    (hb : b ∈ Rt T (i + 1)) (hfv : FracPower b v₁) (hc : c ∈ Rt T (i + 1))
    (hx : x <:+: P ++ v₁) (hf : FracPower c x) :
    x.length < (kP + (τ + 1)) * c.length ∨
      (b.length = c.length ∧ x.length ≤ kP * c.length + v₁.length) := by
  have e : (kP + (τ + 1)) * c.length = kP * c.length + τ * c.length + c.length := by ring
  have e' : (τ + 1) * c.length = τ * c.length + c.length := by ring
  rcases S47.infix2_cases hx with h | h | ⟨x₁, x₂, rfl, h1, h2⟩
  · left
    have := sP c hc x h hf
    omega
  · by_cases hl : (τ + 1) * c.length ≤ x.length
    · right
      exact ⟨hC.root_length_eq hc hb hf (S47.frac_sub hfv h) hl, by have := h.length_le; omega⟩
    · left
      omega
  · have f2 : FracPower c x₂ := S47.frac_sub hf ⟨x₁, [], by simp⟩
    have a1 := sP c hc x₁ h1.isInfix (S47.frac_sub hf ⟨[], x₂, by simp⟩)
    rw [List.length_append]
    by_cases hl : (τ + 1) * c.length ≤ x₂.length
    · right
      exact ⟨hC.root_length_eq hc hb f2 (S47.frac_sub hfv h2.isInfix) hl,
        by have := h2.length_le; omega⟩
    · left
      omega

theorem half_frac_right (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {S v₂ b c x : Wd m} {kS : ℕ} (sS : S47.Short (T.ctxS (i + 1) τ) kS S)
    (hb : b ∈ Rt T (i + 1)) (hfv : FracPower b v₂) (hc : c ∈ Rt T (i + 1))
    (hx : x <:+: v₂ ++ S) (hf : FracPower c x) :
    x.length < ((τ + 1) + kS) * c.length ∨
      (b.length = c.length ∧ x.length ≤ v₂.length + kS * c.length) := by
  have e : ((τ + 1) + kS) * c.length = τ * c.length + c.length + kS * c.length := by ring
  have e' : (τ + 1) * c.length = τ * c.length + c.length := by ring
  rcases S47.infix2_cases hx with h | h | ⟨x₁, x₂, rfl, h1, h2⟩
  · by_cases hl : (τ + 1) * c.length ≤ x.length
    · right
      exact ⟨hC.root_length_eq hc hb hf (S47.frac_sub hfv h) hl, by have := h.length_le; omega⟩
    · left
      omega
  · left
    have := sS c hc x h hf
    omega
  · have f1 : FracPower c x₁ := S47.frac_sub hf ⟨[], x₂, by simp⟩
    have a2 := sS c hc x₂ h2.isInfix (S47.frac_sub hf ⟨x₁, [], by simp⟩)
    rw [List.length_append]
    by_cases hl : (τ + 1) * c.length ≤ x₁.length
    · right
      exact ⟨hC.root_length_eq hc hb f1 (S47.frac_sub hfv h1.isInfix) hl,
        by have := h1.length_le; omega⟩
    · left
      omega

theorem pairBd_around (T : Tower m n τ δ R) {i : ℕ} (hC : (T.ctxS (i + 1) τ).Axioms)
    {P v S b : Wd m} {kP kS κ κv K : ℕ}
    (sP : S47.Short (T.ctxS (i + 1) τ) kP P) (sS : S47.Short (T.ctxS (i + 1) τ) kS S)
    (hb : b ∈ Rt T (i + 1)) (hfv : FracPower b v) (hvl : v.length ≤ κv * b.length)
    (hbd : S72c.Bounded T (i + 1) κ (P ++ v ++ S))
    (h1 : kP + κ ≤ K) (h2 : κ + kS ≤ K) (h3 : κ + ((τ + 1) + kS) ≤ K)
    (h4 : (kP + (τ + 1)) + κ ≤ K) (h5 : kP + κv + kS ≤ K) :
    PairBd T (i + 1) K (P ++ v ++ S) := by
  refine pairBd_of_split fun c hc w₁ w₂ x₁ x₂ hw f1 f2 g1 g2 => ?_
  have A1 := hbd c x₁ hc g1 (f1.trans ⟨[], w₂, by rw [List.nil_append, hw]⟩)
  have A2 := hbd c x₂ hc g2 (f2.trans ⟨w₁, [], by rw [List.append_nil, hw]⟩)
  have m1 : (kP + κ) * c.length ≤ K * c.length := Nat.mul_le_mul_right _ h1
  have m2 : (κ + kS) * c.length ≤ K * c.length := Nat.mul_le_mul_right _ h2
  have m3 : (κ + ((τ + 1) + kS)) * c.length ≤ K * c.length := Nat.mul_le_mul_right _ h3
  have m4 : ((kP + (τ + 1)) + κ) * c.length ≤ K * c.length := Nat.mul_le_mul_right _ h4
  have m5 : (kP + κv + kS) * c.length ≤ K * c.length := Nat.mul_le_mul_right _ h5
  have e1 : (kP + κ) * c.length = kP * c.length + κ * c.length := by ring
  have e2 : (κ + kS) * c.length = κ * c.length + kS * c.length := by ring
  have e3 : (κ + ((τ + 1) + kS)) * c.length =
      κ * c.length + τ * c.length + c.length + kS * c.length := by ring
  have e4 : ((kP + (τ + 1)) + κ) * c.length =
      kP * c.length + τ * c.length + c.length + κ * c.length := by ring
  have e5 : (kP + κv + kS) * c.length = kP * c.length + κv * c.length + kS * c.length := by ring
  have eL : (kP + (τ + 1)) * c.length = kP * c.length + τ * c.length + c.length := by ring
  have eR : ((τ + 1) + kS) * c.length = τ * c.length + c.length + kS * c.length := by ring
  have hw' : w₁ ++ w₂ = P ++ (v ++ S) := by rw [hw, List.append_assoc]
  rcases List.append_eq_append_iff.mp hw' with ⟨a', hP', -⟩ | ⟨c', hw1, hX'⟩
  ·
    have := sP c hc x₁ (f1.trans ⟨[], a', by rw [hP']; simp⟩) g1
    omega
  rcases List.append_eq_append_iff.mp hX' with ⟨a'', -, hSe⟩ | ⟨c'', hve, hw2⟩
  ·
    have := sS c hc x₂ (f2.trans ⟨a'', [], by rw [hSe]; simp⟩) g2
    omega
  have hv1 : FracPower b c' := S47.frac_sub hfv ⟨[], c'', by rw [hve]; simp⟩
  have hv2 : FracPower b c'' := S47.frac_sub hfv ⟨c', [], by rw [hve]; simp⟩
  have hvl' : v.length = c'.length + c''.length := by rw [hve, List.length_append]
  rcases half_frac_left T hC sP hb hv1 hc (by rw [← hw1]; exact f1) g1 with l1 | ⟨q1, l1⟩ <;>
  rcases half_frac_right T hC sS hb hv2 hc (by rw [← hw2]; exact f2) g2 with l2 | ⟨q2, l2⟩
  · omega
  · omega
  · omega
  · rw [q1] at hvl
    omega

theorem low_turnP (T : Tower m n τ 0 R) {i : ℕ} (_hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    {P₀ ut S₀ c : Wd m} (hX : P₀ ++ ut ++ S₀ ∈ T.Can i)
    (hM : (T.ctxS (i + 1) τ).MaxOcc P₀ ut S₀) (hc : c ∈ Rt T (i + 1)) (hfc : FracPower c ut)
    (hlow : ut.length < n * c.length)
    (hlo : n * c.length ≤ ut.length + 11 * (τ * c.length) + 4 * c.length)
    (hτu : τ * c.length ≤ ut.length)
    (sP₀ : S47.Short (T.ctxS (i + 1) τ) τ P₀)
    (sS₀ : S47.Short (T.ctxS (i + 1) τ) (8 * τ + 1 + τ) S₀) :
    ∃ v : Wd m, cl1 T i v = cl1 T i ut ∧
      S72c.Bounded T (i + 1) (13 * τ + 4) (T.can i (P₀ ++ v ++ S₀)) ∧
      PairBd T (i + 1) (23 * τ + 6) (T.can i (P₀ ++ v ++ S₀)) := by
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
    have hτ0 : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
    have hSτ : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
    refine ⟨bounded_of_S47 T hb ?_, ?_⟩
    · push_cast
      rw [hSτ]
      refine max_le le_rfl (max_le (by linarith) (by linarith))
    · refine pairBd_of_split fun c₀ hc₀ w₁ w₂ x₁ x₂ hw12 h1 h2 f1 f2 => ?_
      have hp := type2_pair' hC hXmem hM hc' hv hhi' hτu' T2 hv' key (Nat.cast_nonneg _)
        (by push_cast; linarith) (by push_cast; rw [hSτ]; linarith)
        (by push_cast; rw [hSτ]; linarith) bX bZ hc₀ hw12 h1 h2 f1 f2
      have hq : ((x₁.length + x₂.length : ℕ) : ℚ) ≤ (((23 * τ + 6) * c₀.length : ℕ) : ℚ) := by
        have hcq : (0 : ℚ) ≤ c₀.length := Nat.cast_nonneg _
        push_cast at hp ⊢
        nlinarith
      exact_mod_cast hq
  · have e8 : T.can i (P₀ ++ v ++ S₀) = L' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R' := hres
    rw [e8]
    have hU := (sP₀.infix hL'.isInfix).append sm.short
    have hV := sS₀.infix hR'.isInfix
    have h1 := hU.append hV
    refine ⟨bounded_of_short T h1 ?_, (pairBd_of_short2 T hU hV ?_).mono ?_⟩
    · show τ + (3 * τ + 1) + (8 * τ + 1 + τ) ≤ 13 * τ + 4
      omega
    · show τ + (3 * τ + 1) ≤ 8 * τ + 1 + τ
      omega
    · show τ + (3 * τ + 1) + 2 * (8 * τ + 1 + τ) ≤ 23 * τ + 6
      omega

theorem high_turnP (T : Tower m n τ 0 R) {i : ℕ} (_hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ)) (hτ : 1 ≤ τ)
    {P₀ ut S₀ c : Wd m} (hX : P₀ ++ ut ++ S₀ ∈ T.Can i)
    (hM : (T.ctxS (i + 1) τ).MaxOcc P₀ ut S₀) (hc : c ∈ Rt T (i + 1)) (hfc : FracPower c ut)
    (hhigh : n * c.length ≤ ut.length)
    (hup : ut.length < n * c.length + 12 * (τ * c.length) + 3 * c.length)
    (sP₀ : S47.Short (T.ctxS (i + 1) τ) τ P₀)
    (sS₀ : S47.Short (T.ctxS (i + 1) τ) (8 * τ + 1 + τ) S₀) :
    ∃ v : Wd m, cl1 T i v = cl1 T i ut ∧
      S72c.Bounded T (i + 1) (13 * τ + 4) (T.can i (P₀ ++ v ++ S₀)) ∧
      PairBd T (i + 1) (23 * τ + 6) (T.can i (P₀ ++ v ++ S₀)) := by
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
      have hvlN : v''.length ≤ (12 * τ + 3) * a''.length := by
        rw [ha''l]
        have e : (12 * τ + 3) * a'.length = 12 * (τ * a'.length) + 3 * a'.length := by ring
        omega
      have hvl' : ((v''.length : ℕ) : ℚ) ≤ (12 * τ + 3) * a''.length := by
        exact_mod_cast hvlN
      have hb := S47h.bounded_around_max hC hκ bP bS hMv ha'' hfv'' hvl'
      have hB : S72c.Bounded T (i + 1) (13 * τ + 4) (P₀ ++ v'' ++ S₀) := by
        refine bounded_of_S47 T hb ?_
        have hSτ : ((T.ctxS (i + 1) τ).τ : ℚ) = τ := rfl
        rw [hSτ]; push_cast; linarith
      refine ⟨hB, pairBd_around T hC sP₀ sS₀ ha'' hfv'' hvlN hB ?_ ?_ ?_ ?_ ?_⟩ <;> omega
    · have hs := sv v (List.infix_refl _) (by
        have e : (n + τ + 1) * a'.length = n * a'.length + (τ + 1) * a'.length := by ring
        omega)
      have hU := sP₀.append hs
      have h3 := hU.append sS₀
      refine ⟨bounded_of_short T h3 (by omega), (pairBd_of_short2 T hU sS₀ ?_).mono ?_⟩
      · show τ + (τ + 1) ≤ 8 * τ + 1 + τ
        omega
      · show τ + (τ + 1) + 2 * (8 * τ + 1 + τ) ≤ 23 * τ + 6
        omega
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
      have hU := (((sP₀.infix iL).append
        (S47.side_short hC T2.side_D₃)).append hsv').append (S47.side_short hC T2.side_E₃)
      have hV := sS₀.infix iR
      have h3 := hU.append hV
      have hres : T.can i (P₀ ++ v ++ S₀) = L' ++ D₃t ++ v' ++ E₃t ++ R' := T2.hres
      rw [hres]
      refine ⟨bounded_of_short T h3 ?_, (pairBd_of_short2 T hU hV ?_).mono ?_⟩
      · show τ + τ + (τ + 1) + τ + (8 * τ + 1 + τ) ≤ 13 * τ + 4
        omega
      · show τ + τ + (τ + 1) + τ ≤ 8 * τ + 1 + τ
        omega
      · show τ + τ + (τ + 1) + τ + 2 * (8 * τ + 1 + τ) ≤ 23 * τ + 6
        omega
    · have hres' : T.can i (P₀ ++ v ++ S₀) = L' ++ Q₁ ++ Q₂ ++ Rt := hres
      have sQ : S47.Short (T.ctxS (i + 1) τ) (τ + τ + τ) (L' ++ Q₁ ++ Q₂) :=
        ((sP₀.infix hL'.isInfix).append ((S47.side_short hC hD).infix hQ₁)).append
          (S47.side_short hC hQ₂)
      rw [hres']
      by_cases hle : Rt.length ≤ S₀.length
      · have hR : Rt <:+ S₀ := List.suffix_of_suffix_length_le hRt (List.suffix_append _ _) hle
        have hV := sS₀.infix hR.isInfix
        refine ⟨bounded_of_short T (sQ.append hV) ?_, (pairBd_of_short2 T sQ hV ?_).mono ?_⟩
        · show τ + τ + τ + (8 * τ + 1 + τ) ≤ 13 * τ + 4
          omega
        · show τ + τ + τ ≤ 8 * τ + 1 + τ
          omega
        · show τ + τ + τ + 2 * (8 * τ + 1 + τ) ≤ 23 * τ + 6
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
        have ss : S47.Short (T.ctxS (i + 1) τ) (2 * τ) s' :=
          S47h.short_frac hC ha' (S47.frac_sub hfu' (hss.trans hs).isInfix)
            (by show τ + 1 ≤ 2 * τ; omega) hsl'
        have hU := sQ.append ss
        rw [← hs']
        have eBase : L' ++ Q₁ ++ Q₂ ++ (s' ++ S₀) = L' ++ Q₁ ++ Q₂ ++ s' ++ S₀ := by
          simp only [List.append_assoc]
        rw [eBase]
        refine ⟨bounded_of_short T hb (by omega), (pairBd_of_short2 T hU sS₀ ?_).mono ?_⟩
        · show τ + τ + τ + 2 * τ ≤ 8 * τ + 1 + τ
          omega
        · show τ + τ + τ + 2 * τ + 2 * (8 * τ + 1 + τ) ≤ 23 * τ + 6
          omega

theorem case23P (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ))
    (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n) (gd : GapDel T i)
    {A : Wd m} {k : ℕ} {a u Rw u₀ Rw₀ P Q : Wd m} (hA : A ∈ T.Cycl i)
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (L : Long725 T i A k a u Rw)
    (hnot1 : A.rotate k = u ++ Rw → Bounded T (i + 1) (8 * τ) Rw)
    (hrot : A.rotate k = u₀ ++ Rw₀) (hu₀u : u₀ <+: u) (hfu₀ : FracPower a u₀)
    (hlo : (n - (9 * τ + 4)) * a.length < u₀.length)
    (hmaxR : ∀ x : Wd m, x <+: Rw₀ → x ≠ [] → ¬ (T.ctxS (i + 1) τ).IsFrac (u₀ ++ x))
    (hRw₀ : Bounded T (i + 1) (8 * τ) Rw₀) (hW : P ++ (u₀ ++ Rw₀) ++ Q ∈ T.Can i) :
    (∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dPrime T i A' + ((n : ℚ) - 2 * (3 * τ + 2)) ≤ dPrime T i A) ∨
    (∃ B : Wd m, B ∈ T.Can i ∧ Conj (relN T.Rel (i + 1)) A B ∧
      Bounded T (i + 1) (13 * τ + 4) B ∧ PairBd T (i + 1) (23 * τ + 6) B) := by
  have hi : (i : ℕ∞) ≤ R := rk_pred hi1
  have hal : 0 < a.length := (hC.root_primitive a L.root).length_pos
  have e1 : (n - (9 * τ + 4)) * a.length + (9 * τ + 4) * a.length = n * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e2 : (9 * τ + 4) * a.length = 9 * (τ * a.length) + 4 * a.length := by ring
  have e3 : (12 * τ + 5) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ (by omega)
  have e4 : (12 * τ + 5) * a.length = 12 * (τ * a.length) + 5 * a.length := by ring
  have e5 : (n + 10 * τ + 3) * a.length = n * a.length + 10 * (τ * a.length) + 3 * a.length := by
    ring
  by_cases hvh : (n + 10 * τ + 3) * a.length < u₀.length
  ·
    left
    obtain ⟨c, hc, hcl', x, hx⟩ := S47h.high_decomp hC L.root hfu₀ (by
      show n * a.length ≤ u₀.length; omega)
    have hu₀ : u₀ = (List.replicate n c).flatten ++ x := hx.1
    obtain ⟨N, hxN⟩ := hx.2
    have hxl : u₀.length = n * c.length + x.length := by
      rw [hu₀, List.length_append, length_flatten_replicate]
    rw [hcl'] at hxl
    have hrot' : A.rotate k = (List.replicate n c).flatten ++ x ++ Rw₀ := by rw [hrot, hu₀]
    obtain ⟨hcyc, hconj⟩ := del_cycl T h11 hi1 hC hτ hA hAn hc hrot' hxN (by rw [hcl']; omega)
    have hd := gd A k a u Rw c x Rw₀ hA hAn L hnot1 hc ⟨N, hxN⟩ hrot' (by rw [← hu₀]; exact hu₀u)
      (by rw [← hu₀, hcl']; exact hvh)
    exact ⟨x ++ Rw₀, hcyc, hconj, hd⟩
  · right
    obtain ⟨P₀, ut, S₀, c, hXeq, hM, hc, hfc, hca, hlt1, hlt2, sP₀, sS₀⟩ :=
      decomp T h7 h12 hi1 hC (by omega) (by omega) hW L.root hfu₀ hlo hmaxR hRw₀
    have hX : P₀ ++ ut ++ S₀ ∈ T.Can i := by rw [← hXeq]; exact T.can_mem i hi _
    obtain ⟨v, hv, hbd, hpr⟩ : ∃ v : Wd m, cl1 T i v = cl1 T i ut ∧
        S72c.Bounded T (i + 1) (13 * τ + 4) (T.can i (P₀ ++ v ++ S₀)) ∧
        PairBd T (i + 1) (23 * τ + 6) (T.can i (P₀ ++ v ++ S₀)) := by
      by_cases hlow : ut.length < n * c.length
      · refine low_turnP T hi1 hC hcl hX hM hc hfc hlow ?_ ?_ sP₀ sS₀
        · rw [hca]; omega
        · rw [hca]; omega
      · refine high_turnP T hi1 hC hch (by omega) hX hM hc hfc (by omega) ?_ sP₀ sS₀
        rw [hca]; omega
    refine ⟨T.can i (P₀ ++ v ++ S₀), T.can_mem i hi _, conj_of_cl1_rotate T k ?_, hbd, hpr⟩
    rw [cl1_of_cls T (T.cls_can hi _), cl1_append, cl1_append, hv, ← cl1_append, ← cl1_append,
      ← hXeq, cl1_of_cls T (T.cls_can hi _), hrot]

theorem gapHighP (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0) {i : ℕ}
    (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ))
    (hτ : 2 ≤ τ) (hn : 36 * τ + 17 ≤ n)
    {A : Wd m} {k : ℕ} {a u Rw : Wd m} (hA : A ∈ T.Cycl i)
    (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) (L : Long725 T i A k a u Rw)
    (hnot1 : A.rotate k = u ++ Rw → Bounded T (i + 1) (8 * τ) Rw) :
    (∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dPrime T i A' + ((n : ℚ) - 2 * (3 * τ + 2)) ≤ dPrime T i A) ∨
    (∃ B : Wd m, B ∈ T.Can i ∧ Conj (relN T.Rel (i + 1)) A B ∧
      Bounded T (i + 1) (13 * τ + 4) B ∧ PairBd T (i + 1) (23 * τ + 6) B) := by
  have gd := gapDel_of T hC (by omega : 1 ≤ τ)
  have hμ1 : mu n τ - τ = n - (9 * τ + 3) := by unfold mu; omega
  obtain ⟨Lw, Rw₀, hw⟩ := cycl_witness T hA
  obtain ⟨P, Q, hW⟩ : ∃ P Q : Wd m, P ++ A.rotate k ++ Q ∈ T.Can i := by
    have h2 : (List.replicate 2 A).flatten <:+: (List.replicate τ A).flatten :=
      (TowerFull.pow_prefix_le hτ).isInfix
    rw [S41.pow_two] at h2
    obtain ⟨s, t, hst⟩ := ((rotate_infix_sq A k).trans h2).trans
      (⟨Lw, Rw₀, rfl⟩ : (List.replicate τ A).flatten <:+: Lw ++ (List.replicate τ A).flatten ++ Rw₀)
    exact ⟨s, t, by rw [hst]; exact hw⟩
  have hlo0 : (n - (9 * τ + 4)) * a.length + a.length = (mu n τ - τ) * a.length := by
    rw [← Nat.succ_mul, hμ1]
    congr 1
    omega
  have hlong := L.long
  rcases L.shape with hsh | ⟨hR0, hlt, hpre⟩
  · rw [hsh] at hW
    exact case23P T h7 h11 h12 hi1 hC hcl hch hτ hn gd hA hAn L hnot1 hsh (List.prefix_refl _)
      L.frac (by omega) (maxR_of_long T hC L hsh (by omega)) (hnot1 hsh) hW
  · obtain ⟨K, hK⟩ := L.occ
    have h72 := long_lt T hC hAn L.root L.frac hK
    have hlen : (A.rotate k).length = A.length := List.length_rotate _ _
    have hle := hpre.length_le
    have hW' : P ++ (A.rotate k ++ []) ++ Q ∈ T.Can i := by rw [List.append_nil]; exact hW
    exact case23P T h7 h11 h12 hi1 hC hcl hch hτ hn gd hA hAn L hnot1 (List.append_nil _).symm hpre
      (S47.frac_sub L.frac hpre.isInfix) (by omega)
      (fun x hx hne => absurd (List.prefix_nil.mp hx) hne)
      (fun c v _ _ hin => by
        have := hin.length_le
        simp only [List.length_nil, Nat.le_zero] at this
        rw [this]; exact Nat.zero_le _) hW'

theorem turnP5 (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0) {i : ℕ}
    (hUpper : IH13At T i) (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hC : (T.ctxS (i + 1) τ).Axioms)
    (hcl : S47.Classif (T.ctxS (i + 1) τ)) (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ))
    (G : CutExact T i) (hτ : 3 ≤ τ) (hn : 36 * τ + 17 ≤ n)
    {A : Wd m} (hA : A ∈ T.Cycl i) (hAn : FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1)) :
    (∀ K, 1 ≤ K → Bounded T (i + 1) (n - (10 * τ + 5)) (List.replicate K A).flatten) ∨
    (∃ A' : Wd m, A' ∈ T.Cycl i ∧ Conj (relN T.Rel (i + 1)) A A' ∧
      dPrime T i A' + ((n : ℚ) - 36 * τ - 16) ≤ dPrime T i A) ∨
    (∃ B : Wd m, B ∈ T.Can i ∧ Conj (relN T.Rel (i + 1)) A B ∧
      Bounded T (i + 1) (15 * τ + 6) B ∧ PairBd T (i + 1) (25 * τ + 11) B) := by
  have hτ2 : 2 ≤ τ := by omega
  have hnq : (36 * (τ : ℚ) + 17) ≤ n := by exact_mod_cast hn
  have hτq : (0 : ℚ) ≤ τ := Nat.cast_nonneg _
  by_cases h0 : ∀ K, 1 ≤ K → Bounded T (i + 1) (n - (10 * τ + 5)) (List.replicate K A).flatten
  · exact Or.inl h0
  right
  obtain ⟨k, a, u, Rw, L⟩ := exists_longP T hC hAn (by omega) h0
  have hal : 0 < a.length := (hC.root_primitive a L.root).length_pos
  have hμ1 : mu n τ - τ = n - (9 * τ + 3) := by unfold mu; omega
  by_cases hbig : (mu n τ - τ) * a.length < u.length
  ·
    have L' := toLong725 L (by rw [hμ1]; omega) hbig
    by_cases hcase1 : A.rotate k = u ++ Rw ∧ ¬ Bounded T (i + 1) (8 * τ) Rw
    · obtain ⟨A', h1, h2, h3⟩ := gapCase1Q T h7 h11 h12 hUpper hi1 hC hcl hch G hτ (by omega)
        hA hAn L' hcase1.1 hcase1.2
      exact Or.inl ⟨A', h1, h2, by linarith⟩
    have hnot1 : A.rotate k = u ++ Rw → Bounded T (i + 1) (8 * τ) Rw := fun h => by
      by_contra hb
      exact hcase1 ⟨h, hb⟩
    rcases gapHighP T h7 h11 h12 hi1 hC hcl hch hτ2 (by omega) hA hAn L' hnot1 with
      ⟨A', h1, h2, h3⟩ | ⟨B, h1, h2, h3, h4⟩
    · exact Or.inl ⟨A', h1, h2, by linarith⟩
    · exact Or.inr ⟨B, h1, h2, bounded_le h3 (by omega), h4.mono (by omega)⟩
  have hup : u.length ≤ (n - (9 * τ + 3)) * a.length := by rw [← hμ1]; omega
  have e93 : (n - (9 * τ + 3)) * a.length + (9 * τ + 3) * a.length = n * a.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have e93' : (9 * τ + 3) * a.length = 9 * (τ * a.length) + 3 * a.length := by ring
  have hlong := L.long
  have hlo1 : (n - (10 * τ + 6)) * a.length + a.length = (n - (10 * τ + 5)) * a.length := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  by_cases hcase1 : A.rotate k = u ++ Rw ∧ ¬ Bounded T (i + 1) (10 * τ + 4) Rw
  ·
    have hlow : u.length + τ * a.length ≤ n * a.length := by omega
    obtain ⟨b, M, P, Q, k', hb, hW, hcl1, hd⟩ := c1BlkLowH T h11 (ℓ := 3 * τ + 2) (by omega)
      hi1 hC hcl hch G hτ2 (th := n - (10 * τ + 5)) (by omega) (by omega) hA hAn L hcase1.1
      (fun h => hcase1.2 (bounded_le h (by omega))) hlow
    obtain ⟨y, hy⟩ : ∃ y, y = (List.replicate (3 * τ + 2) b).flatten := ⟨_, rfl⟩
    rw [← hy] at hcl1 hd
    have hconj : Conj (relN T.Rel (i + 1)) A (y ++ M ++ y) := conj_of_cl1_rotate T k' hcl1
    have hXn : FreeGroup.mk (y ++ M ++ y) ^ n ∉ relN T.Rel (i + 1) :=
      fun h => hAn (conj_pow_mem hconj h)
    have hsplit : (List.replicate (3 * τ + 2 + (3 * τ + 2)) b).flatten =
        y ++ (List.replicate τ b).flatten ++ (List.replicate (2 * τ + 2) b).flatten := by
      rw [show 3 * τ + 2 + (3 * τ + 2) = (3 * τ + 2) + τ + (2 * τ + 2) by omega,
        flatten_replicate_add, flatten_replicate_add, hy]
    have hW' : (P ++ y) ++ (List.replicate τ b).flatten ++
        ((List.replicate (2 * τ + 2) b).flatten ++ M ++ y) ++ (List.replicate τ b).flatten ++
        ((List.replicate (2 * τ + 2) b).flatten ++ Q) ∈ T.Can i := by
      rw [hsplit] at hW; simpa only [List.append_assoc] using hW
    have e : (List.replicate τ b).flatten ++ ((List.replicate (2 * τ + 2) b).flatten ++ M ++ y) =
        y ++ M ++ y := by
      have e1 : y = (List.replicate τ b).flatten ++ (List.replicate (2 * τ + 2) b).flatten := by
        rw [hy, ← flatten_replicate_add, show τ + (2 * τ + 2) = 3 * τ + 2 by omega]
      rw [e1]
      simp only [List.append_assoc]
    have hcyc := cycl_of_block T h11 hi1 hC hτ2 hb hW' (by rw [e]; exact hXn)
    rw [e] at hcyc
    have hyl : (3 * τ + 2) * b.length ≤ y.length := by rw [hy, length_flatten_replicate]
    have hfyy : FracPower b (y ++ y) :=
      ⟨(3 * τ + 2) + (3 * τ + 2), by rw [hy, ← flatten_replicate_add]⟩
    have h6 : dPrime T i (y ++ M ++ y) < dArt T i (y ++ M ++ y) + (3 * τ + 2) :=
      l6_big T hC hb hfyy hyl hyl
    have hth : ((n - (10 * τ + 5) : ℕ) : ℚ) = (n : ℚ) - 10 * τ - 5 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hth] at hd
    have hτ3 : (3 : ℚ) ≤ τ := by exact_mod_cast hτ
    exact Or.inl ⟨_, hcyc, hconj, by linarith⟩
  have hnot1 : A.rotate k = u ++ Rw → Bounded T (i + 1) (10 * τ + 4) Rw := fun h => by
    by_contra hb
    exact hcase1 ⟨h, hb⟩
  obtain ⟨Lw, Rw₀, hw⟩ := cycl_witness T hA
  obtain ⟨P, Q, hW⟩ : ∃ P Q : Wd m, P ++ A.rotate k ++ Q ∈ T.Can i := by
    have h2 : (List.replicate 2 A).flatten <:+: (List.replicate τ A).flatten :=
      (TowerFull.pow_prefix_le hτ2).isInfix
    rw [S41.pow_two] at h2
    obtain ⟨s, t, hst⟩ := ((rotate_infix_sq A k).trans h2).trans
      (⟨Lw, Rw₀, rfl⟩ : (List.replicate τ A).flatten <:+: Lw ++ (List.replicate τ A).flatten ++ Rw₀)
    exact ⟨s, t, by rw [hst]; exact hw⟩
  right
  rcases L.shape with hsh | ⟨hR0, hlt, hpre⟩
  · rw [hsh] at hW
    obtain ⟨B, hB, hcl1, hbd, hp⟩ := coreP5 T h7 h12 hi1 hC hcl (by omega) (by omega) hW L.root
      L.frac (by omega) (by omega) (maxR_of_longP T hC L hsh (by omega)) (hnot1 hsh)
    exact ⟨B, hB, conj_of_cl1_rotate T k (by rw [hcl1, hsh]), hbd, hp⟩
  · obtain ⟨K, hK⟩ := L.occ
    have h72 := long_lt T hC hAn L.root L.frac hK
    have hlen : (A.rotate k).length = A.length := List.length_rotate _ _
    have hle := hpre.length_le
    have hW' : P ++ (A.rotate k ++ []) ++ Q ∈ T.Can i := by rw [List.append_nil]; exact hW
    obtain ⟨B, hB, hcl1, hbd, hp⟩ := coreP5 T h7 h12 hi1 hC hcl (by omega) (by omega) hW' L.root
      (S47.frac_sub L.frac hpre.isInfix) (by omega) (by omega)
      (fun x hx hne => absurd (List.prefix_nil.mp hx) hne)
      (fun c v _ _ hin => by
        have := hin.length_le
        simp only [List.length_nil, Nat.le_zero] at this
        rw [this]; exact Nat.zero_le _)
    exact ⟨B, hB, conj_of_cl1_rotate T k (by rw [hcl1, List.append_nil]), hbd, hp⟩

theorem lemma_7_25P5 (T : Tower m n τ 0 R) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    {i : ℕ} (hUpper : IH13At T i) (hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ R)
    (hC : (T.ctxS (i + 1) τ).Axioms) (hcl : S47.Classif (T.ctxS (i + 1) τ))
    (hch : S47h.ClassifHigh (T.ctxS (i + 1) τ)) (G : CutExact T i)
    (hτ : 3 ≤ τ) (hn : 36 * τ + 17 ≤ n) : L725P T i (n - (10 * τ + 5)) := by
  suffices H : ∀ d, ∀ A : Wd m, dd3 T i A = d → A ∈ T.Cycl i →
      FreeGroup.mk A ^ n ∉ relN T.Rel (i + 1) →
      ∃ Bt : Wd m, Conj (relN T.Rel (i + 1)) A Bt ∧
        ((Bt ∈ T.Can i ∧ ∃ X W : Wd m, Bt = X ++ W ++ FreeGroup.invRev X ∧ CycRed W ∧
            FreeOf n T.Rel (3 * τ) (i + 1) W) ∨
          (Bt ∈ T.Cycl i ∧ ∀ K, 1 ≤ K →
            Bounded T (i + 1) (n - (10 * τ + 5)) (List.replicate K Bt).flatten)) by
    intro A hA hAn
    exact H _ A rfl hA hAn
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A hd hA hAn
    rcases turnP5 T h7 h11 h12 hUpper hi1 hC hcl hch G hτ hn hA hAn with
      h0 | ⟨A', hA', hc, hlt⟩ | ⟨B, hB, hc, hbd, hp⟩
    · exact ⟨A, conj_refl' A, Or.inr ⟨hA, h0⟩⟩
    · obtain ⟨Bt, hcB, halt⟩ := ih (dd3 T i A') (by rw [← hd]; exact dd3_lt T i (by omega) hlt)
        A' rfl hA' (fun h => hAn (conj_pow_mem hc h))
      exact ⟨Bt, conj_trans hc hcB, halt⟩
    · exact case23_endP2 T h11 hi1 (κ := 15 * τ + 6) (K := 25 * τ + 11) (by omega) (by omega)
        (by omega) hAn hB hc hbd hp

end P725

end BurnsideOdd
