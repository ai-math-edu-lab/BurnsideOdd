import BurnsideOdd.Section47c
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace BurnsideOdd

namespace S47d

open Classical S47

variable {α : Type*} {C : RankCtx α}

theorem sub_length' {X : List α} {i l : ℕ} (h : i + l ≤ X.length) : (sub X i l).length = l := by
  unfold sub
  simp only [List.length_take, List.length_drop]
  omega

theorem sub_of_eq {X P x Q : List α} (h : X = P ++ x ++ Q) : sub X P.length x.length = x := by
  subst h
  unfold sub
  rw [List.append_assoc, List.drop_left' rfl, List.take_left' rfl]

theorem sub_eq_block {X P Y Q : List α} (h : X = P ++ Y ++ Q) {j l : ℕ} (h2 : j + l ≤ Y.length) :
    sub X (P.length + j) l = sub Y j l := by
  subst h
  unfold sub
  rw [List.append_assoc, ← List.drop_drop, List.drop_left' rfl,
    List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]

theorem sub_block {X P Y Q : List α} (h : X = P ++ Y ++ Q) {i l : ℕ} (h1 : P.length ≤ i)
    (h2 : i + l ≤ P.length + Y.length) :
    ∃ Y₁ Y₂, Y = Y₁ ++ sub X i l ++ Y₂ ∧ Y₁.length = i - P.length := by
  obtain ⟨j, rfl⟩ : ∃ j, i = P.length + j := ⟨i - P.length, by omega⟩
  rw [sub_eq_block h (by omega)]
  refine ⟨Y.take j, Y.drop (j + l), decomp_sub Y j l, ?_⟩
  simp only [List.length_take]
  omega

theorem sub_infix_block {X P Y Q : List α} (h : X = P ++ Y ++ Q) {i l : ℕ} (h1 : P.length ≤ i)
    (h2 : i + l ≤ P.length + Y.length) : sub X i l <:+: Y := by
  obtain ⟨Y₁, Y₂, hY, -⟩ := sub_block h h1 h2
  exact ⟨Y₁, Y₂, hY.symm⟩

theorem sub_append_sub (X : List α) (i l l' : ℕ) :
    sub X i l ++ sub X (i + l) l' = sub X i (l + l') := by
  unfold sub
  rw [List.take_add, List.drop_drop]

theorem prefix_split {X L M : List α} (h : X = L ++ M) {j : ℕ} (hj : j ≤ L.length) :
    L = X.take j ++ sub X j (L.length - j) := by
  have e1 : X.take j = L.take j := by
    rw [h, List.take_append_of_le_length hj]
  have e2 : sub X j (L.length - j) = L.drop j := by
    have := sub_eq_block (X := X) (P := []) (Y := L) (Q := M) (by rw [h]; simp) (j := j)
      (l := L.length - j) (by omega)
    simp only [List.length_nil, Nat.zero_add] at this
    rw [this]
    unfold sub
    rw [List.take_of_length_le (by simp only [List.length_drop]; omega)]
  rw [e1, e2, List.take_append_drop]

theorem pos3 {P x Q M₁ y M₂ : List α} (h : P ++ x ++ Q = M₁ ++ y ++ M₂) :
    (∃ t, M₁ = P ++ x ++ t) ∨
    (∃ t, M₂ = t ++ x ++ Q) ∨
    (∃ t₁ t₂, y = t₁ ++ x ++ t₂ ∧ P = M₁ ++ t₁) ∨
    (∃ x₁ x₂ t, x = x₁ ++ x₂ ∧ M₁ = P ++ x₁ ∧ y = x₂ ++ t ∧ x₁ ≠ []) ∨
    (∃ x₂ x₃ t, x = x₂ ++ x₃ ∧ y = t ++ x₂ ∧ M₂ = x₃ ++ Q ∧ P = M₁ ++ t ∧ x₃ ≠ []) ∨
    (∃ x₁ x₃, x = x₁ ++ y ++ x₃ ∧ M₁ = P ++ x₁ ∧ M₂ = x₃ ++ Q) := by
  have aux : ∀ Y₁, P = M₁ ++ Y₁ → y ++ M₂ = Y₁ ++ x ++ Q →
      (∃ t, M₂ = t ++ x ++ Q) ∨ (∃ t₁ t₂, y = t₁ ++ x ++ t₂ ∧ P = M₁ ++ t₁) ∨
      (∃ x₂ x₃ t, x = x₂ ++ x₃ ∧ y = t ++ x₂ ∧ M₂ = x₃ ++ Q ∧ P = M₁ ++ t ∧ x₃ ≠ []) := by
    intro Y₁ hP hY
    rcases cut2 hY.symm with ⟨X₂, hy, -⟩ | ⟨Y₁', -, hM₂⟩ | ⟨w₁, w₂, hw, hy, hM₂⟩
    · exact Or.inr (Or.inl ⟨Y₁, X₂, hy, hP⟩)
    · exact Or.inl ⟨Y₁', hM₂⟩
    · by_cases hw₂ : w₂ = []
      · subst hw₂
        exact Or.inr (Or.inl ⟨Y₁, [], by rw [hy, hw]; simp, hP⟩)
      · exact Or.inr (Or.inr ⟨w₁, w₂, Y₁, hw, hy, hM₂, hP, hw₂⟩)
  rcases cut2 (show P ++ x ++ Q = M₁ ++ (y ++ M₂) by rw [h, List.append_assoc]) with
    ⟨X₂, hX, -⟩ | ⟨Y₁, hP, hY⟩ | ⟨w₁, w₂, hw, hX, hY⟩
  · exact Or.inl ⟨X₂, hX⟩
  · rcases aux Y₁ hP hY with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · by_cases hw₁ : w₁ = []
    · subst hw₁
      have hP : P = M₁ ++ [] := by rw [hX]; simp
      rcases aux [] hP (by rw [hY]; simp [hw]) with h1 | h1 | h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · rcases List.append_eq_append_iff.mp hY with ⟨a', hw₂, hM₂⟩ | ⟨c', hy, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w₁, a', by rw [hw, hw₂, List.append_assoc],
          hX, hM₂⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w₁, w₂, c', hw, hX, hy, hw₁⟩)))

theorem bound_sub (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {x z c cz : List α}
    (hxz : x <:+: z) (hc : c ∈ C.Root) (hfx : FracPower c x) (hcz : cz ∈ C.Root)
    (hfz : FracPower cz z) (hz : (z.length : ℚ) ≤ k * cz.length) :
    (x.length : ℚ) ≤ k * c.length := by
  by_cases hl : (C.τ + 1) * c.length ≤ x.length
  · have e : cz.length = c.length := hC.root_length_eq hc hcz hfx (frac_sub hfz hxz) hl
    have : (x.length : ℚ) ≤ z.length := by exact_mod_cast hxz.length_le
    rw [e] at hz
    linarith
  · have h1 : (x.length : ℚ) < (C.τ + 1) * c.length := by
      exact_mod_cast (by omega : x.length < (C.τ + 1) * c.length)
    have := cast_mul_le hk c.length
    linarith

section Classify

variable {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem classify (hC : C.Axioms)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (hτu : C.τ * a.length ≤ u.length) (hhi : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    {P x Q c : List α} (e : L' ++ D₃ ++ v' ++ E₃ ++ R' = P ++ x ++ Q) (hc : c ∈ C.Root)
    (hf : FracPower c x) :
    (∃ t, L' = P ++ x ++ t) ∨
    (∃ x₁ m, x = x₁ ++ m ∧ L' = P ++ x₁ ∧ x₁ ≠ [] ∧ m.length < (C.S + C.τ + 1) * c.length ∧
        P.length + x.length < L'.length + D₃.length + (C.τ + 1) * a.length) ∨
    (c.length = a.length ∧ x.length ≤ v'.length + 2 * (C.S * a.length)) ∨
    (x.length < (C.S + C.τ + 1) * c.length ∧
        ¬ (P.length ≤ L'.length + D₃.length ∧
          L'.length + D₃.length + (C.τ + 1) * a.length ≤ P.length + x.length)) ∨
    (∃ m x₃, x = m ++ x₃ ∧ R' = x₃ ++ Q ∧ x₃ ≠ [] ∧ m.length < (C.S + C.τ + 1) * c.length ∧
        L'.length + D₃.length < P.length) ∨
    (∃ t, R' = t ++ x ++ Q) := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hal := root_pos hC ha
  have hcl := root_pos hC hc
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hv'f : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have sD := side_short hC T.side_D₃
  have sE := side_short hC T.side_E₃
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have e2 : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
  have e3 : (C.S + C.τ + 1) * c.length = C.S * c.length + (C.τ + 1) * c.length := by ring
  have hv'pos : 0 < v'.length := by
    have : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
    omega
  have rl : ∀ y, y <:+: v' → FracPower c y → (C.τ + 1) * c.length ≤ y.length →
      c.length = a.length := by
    intro y hy hfy hl
    have := hC.root_length_eq hc hb hfy (frac_sub hv'f hy) hl
    rw [hbl] at this
    exact this.symm
  have rl' : ∀ y, y <:+: v' → FracPower c y → (C.τ + 1) * a.length ≤ y.length →
      c.length = a.length := by
    intro y hy hfy hl
    have := hC.root_length_eq hb hc (frac_sub hv'f hy) hfy (by rw [hbl]; exact hl)
    rw [hbl] at this
    exact this
  have e' : P ++ x ++ Q = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    rw [← e]; simp only [List.append_assoc]
  rcases pos3 e' with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t₁, t₂, hy, hP⟩ | ⟨x₁, x₂, t, hx, hM₁, hy, hx₁⟩ |
      ⟨x₂, x₃, t, hx, hy, hM₂, hP, hx₃⟩ | ⟨x₁, x₃, hx, hM₁, hM₂⟩
  ·
    have hlen := congrArg List.length ht
    simp only [List.length_append] at hlen
    rcases cut2 ht.symm with ⟨X₂, hX, -⟩ | ⟨Y₁, -, hY⟩ | ⟨w₁, w₂, hw, hX, hY⟩
    · exact Or.inl ⟨X₂, hX⟩
    · have := sD c hc x ⟨Y₁, t, hY.symm⟩ hf
      right; right; right; left
      refine ⟨by rw [e3]; omega, ?_⟩
      rintro ⟨-, h2⟩
      have : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
      omega
    · by_cases hw₁ : w₁ = []
      · subst hw₁
        simp only [List.nil_append] at hw
        have := sD c hc x ⟨[], t, by simp [hY, hw]⟩ hf
        right; right; right; left
        refine ⟨by rw [e3]; omega, ?_⟩
        rintro ⟨-, h2⟩
        have : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
        omega
      · have := sD c hc w₂ ⟨[], t, hY.symm⟩ (frac_sub hf ⟨w₁, [], by rw [hw]; simp⟩)
        right; left
        refine ⟨w₁, w₂, hw, hX, hw₁, by rw [e3]; omega, ?_⟩
        have : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
        omega
  ·
    have hlen := congrArg List.length e'
    simp only [List.length_append] at hlen
    have hlen2 := congrArg List.length ht
    simp only [List.length_append] at hlen2
    have notwin : ¬ (P.length ≤ L'.length + D₃.length ∧
        L'.length + D₃.length + (C.τ + 1) * a.length ≤ P.length + x.length) := by
      rintro ⟨h1, -⟩
      omega
    rcases cut2 ht.symm with ⟨X₂, hX, -⟩ | ⟨Y₁, -, hY⟩ | ⟨w₁, w₂, hw, hX, hY⟩
    · have := sE c hc x ⟨t, X₂, hX.symm⟩ hf
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [e3]; omega, notwin⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Y₁, hY⟩))))
    · by_cases hw₂ : w₂ = []
      · subst hw₂
        simp only [List.append_nil] at hw
        have := sE c hc x ⟨t, [], by rw [hX, hw]; simp⟩ hf
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [e3]; omega, notwin⟩)))
      · have := sE c hc w₁ ⟨t, [], by rw [hX]; simp⟩ (frac_sub hf ⟨[], w₂, by rw [hw]; simp⟩)
        right; right; right; right; left
        refine ⟨w₁, w₂, hw, hY, hw₂, by rw [e3]; omega, ?_⟩
        omega
  ·
    have hlen := congrArg List.length hy
    have hlenP := congrArg List.length hP
    simp only [List.length_append] at hlen hlenP
    by_cases hl : (C.τ + 1) * c.length ≤ x.length
    · exact Or.inr (Or.inr (Or.inl ⟨rl x ⟨t₁, t₂, hy.symm⟩ hf hl, by omega⟩))
    · right; right; right; left
      refine ⟨by rw [e3]; omega, ?_⟩
      rintro ⟨h1, h2⟩
      have hca := rl' x ⟨t₁, t₂, hy.symm⟩ hf (by omega)
      rw [hca] at hl
      omega
  ·
    have hlenM := congrArg List.length hM₁
    have hlenx := congrArg List.length hx
    have hleny := congrArg List.length hy
    simp only [List.length_append] at hlenM hlenx hleny
    have hf2 : FracPower c x₂ := frac_sub hf ⟨x₁, [], by rw [hx]; simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have hca := rl x₂ ⟨[], t, by rw [hy]; simp⟩ hf2 hl
      have hg := frac_glue (c := c) (d := winv C.inv a) (x₁ := x₁) (x₂ := x₂) (y := t) hcl
        (by rw [hca, hbl]) (by rw [← hx]; exact hf) (by rw [← hy]; exact hv'f) (by omega)
      have hfr : C.IsFrac (x₁ ++ v') := ⟨c, hc, by rw [hy, ← List.append_assoc]; exact hg⟩
      have hs := hC.no_swallow ha hA hmax hv hτu hhi T hv' ⟨P, hM₁.symm⟩ hfr
      exact Or.inr (Or.inr (Or.inl ⟨hca, by omega⟩))
    · have hl' : ¬ (C.τ + 1) * a.length ≤ x₂.length := by
        intro h
        have hca := rl' x₂ ⟨[], t, by rw [hy]; simp⟩ hf2 h
        rw [hca] at hl
        exact hl h
      rcases List.append_eq_append_iff.mp hM₁ with ⟨a', hP, hD⟩ | ⟨c', hL, hx₁'⟩
      ·
        have := sD c hc x₁ ⟨a', [], by rw [hD]; simp⟩ (frac_sub hf ⟨[], x₂, by rw [hx]; simp⟩)
        right; right; right; left
        refine ⟨by rw [e3]; omega, ?_⟩
        rintro ⟨-, h2⟩
        omega
      · have hlenL := congrArg List.length hL
        have hlenx₁ := congrArg List.length hx₁'
        simp only [List.length_append] at hlenL hlenx₁
        have hD : D₃.length < C.S * c.length :=
          sD c hc D₃ (List.infix_refl _) (frac_sub hf ⟨c', x₂, by rw [hx, hx₁']⟩)
        by_cases hc' : c' = []
        · have hc0 : c'.length = 0 := by simp [hc']
          right; right; right; left
          refine ⟨by rw [e3]; omega, ?_⟩
          rintro ⟨-, h2⟩
          omega
        · right; left
          refine ⟨c', D₃ ++ x₂, by rw [hx, hx₁', List.append_assoc], hL, hc', ?_, ?_⟩
          · simp only [List.length_append]
            rw [e3]
            omega
          · omega
  ·
    have hlenP := congrArg List.length hP
    have hlenx := congrArg List.length hx
    have hleny := congrArg List.length hy
    simp only [List.length_append] at hlenP hlenx hleny
    have hf2 : FracPower c x₂ := frac_sub hf ⟨[], x₃, by rw [hx]; simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have hca := rl x₂ ⟨t, [], by rw [hy]; simp⟩ hf2 hl
      have hg := frac_glue (c := winv C.inv a) (d := c) (x₁ := t) (x₂ := x₂) (y := x₃)
        (by rw [hbl]; exact hal) (by rw [hca, hbl]) (by rw [← hy]; exact hv'f)
        (by rw [← hx]; exact hf) (by rw [hbl, ← hca]; omega)
      have hfr : C.IsFrac (v' ++ x₃) := ⟨winv C.inv a, hb, by rw [hy]; exact hg⟩
      have hs := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' ⟨Q, hM₂.symm⟩ hfr
      exact Or.inr (Or.inr (Or.inl ⟨hca, by omega⟩))
    · have hl' : ¬ (C.τ + 1) * a.length ≤ x₂.length := by
        intro h
        have hca := rl' x₂ ⟨t, [], by rw [hy]; simp⟩ hf2 h
        rw [hca] at hl
        exact hl h
      have ht : t ≠ [] := by
        rintro rfl
        simp only [List.nil_append] at hy
        rw [← hy] at hl'
        exact hl' hv'
      have htl : 0 < t.length := List.length_pos_iff.mpr ht
      have notwin : ¬ (P.length ≤ L'.length + D₃.length ∧
          L'.length + D₃.length + (C.τ + 1) * a.length ≤ P.length + x.length) := by
        rintro ⟨h1, -⟩
        omega
      rcases List.append_eq_append_iff.mp hM₂ with ⟨a', hx₃, hR⟩ | ⟨c', hE, -⟩
      · have hE : E₃.length < C.S * c.length :=
          sE c hc E₃ (List.infix_refl _) (frac_sub hf ⟨x₂, a', by rw [hx, hx₃, List.append_assoc]⟩)
        have hlenx₃ := congrArg List.length hx₃
        simp only [List.length_append] at hlenx₃
        by_cases ha' : a' = []
        · have ha0 : a'.length = 0 := by simp [ha']
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [e3]; omega, notwin⟩)))
        · right; right; right; right; left
          refine ⟨x₂ ++ E₃, a', by rw [hx, hx₃, List.append_assoc], hR, ha', ?_, by omega⟩
          simp only [List.length_append]
          rw [e3]
          omega
      · have := sE c hc x₃ ⟨[], c', hE.symm⟩ (frac_sub hf ⟨x₂, [], by rw [hx]; simp⟩)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [e3]; omega, notwin⟩)))
  ·
    have hfv : FracPower c v' := frac_sub hf ⟨x₁, x₃, hx.symm⟩
    have hca : c.length = a.length := by
      have := hC.root_length_eq hb hc hv'f hfv (by rw [hbl]; exact hv')
      rw [hbl] at this
      exact this
    have hfr1 : C.IsFrac (x₁ ++ v') := ⟨c, hc, frac_sub hf ⟨[], x₃, by simp [hx]⟩⟩
    have hfr2 : C.IsFrac (v' ++ x₃) := ⟨c, hc, frac_sub hf ⟨x₁, [], by rw [hx]; simp⟩⟩
    have hs1 := hC.no_swallow ha hA hmax hv hτu hhi T hv' ⟨P, hM₁.symm⟩ hfr1
    have hs2 := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' ⟨Q, hM₂.symm⟩ hfr2
    have hlenx := congrArg List.length hx
    simp only [List.length_append] at hlenx
    exact Or.inr (Or.inr (Or.inl ⟨hca, by omega⟩))

end Classify

section After

variable {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem after_turn (hC : C.Axioms) {μ₁ μ₂ : ℚ}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (hτu : C.τ * a.length ≤ u.length) (hhi : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    (hS : (C.S : ℚ) ≤ C.τ) (hσ : (C.S : ℚ) + C.τ + 1 ≤ μ₂ - eps C) (h21 : μ₂ ≤ μ₁)
    (hsmall : (v'.length : ℚ) + 2 * (C.S * a.length) ≤ (μ₂ - eps C) * a.length)
    (kL : ∀ s c', s <:+ L' → s ≠ [] → c' ∈ C.Root → FracPower c' s →
      (s.length : ℚ) ≤ (μ₂ - eps C) * c'.length)
    (kLi : ∀ x c', x <:+: L' → c' ∈ C.Root → FracPower c' x → (x.length : ℚ) ≤ μ₂ * c'.length)
    (bR : Bounded C μ₁ R') {P x Q c : List α} (e : L' ++ D₃ ++ v' ++ E₃ ++ R' = P ++ x ++ Q)
    (hc : c ∈ C.Root) (hf : FracPower c x) :
    ((x.length : ℚ) ≤ (μ₁ + eps C) * c.length) ∧
    (P.length < L'.length + D₃.length → (x.length : ℚ) ≤ μ₂ * c.length) ∧
    (L'.length + D₃.length ≤ P.length → (μ₂ - eps C) * c.length < x.length →
      (L' ++ D₃ ++ v' ++ E₃ ++ R').length < P.length + x.length + R'.length) ∧
    (P.length ≤ L'.length + D₃.length →
      L'.length + D₃.length + (C.τ + 1) * a.length ≤ P.length + x.length →
      (x.length : ℚ) ≤ (μ₂ - eps C) * c.length) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hε : eps C = 2 * C.τ + 1 := rfl
  have hcl := root_pos hC hc
  have hcq : (0 : ℚ) < c.length := by exact_mod_cast hcl
  have hal := root_pos hC ha
  have hpos : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
  have hlen := congrArg List.length e
  simp only [List.length_append] at hlen
  have hBl : (L' ++ D₃ ++ v' ++ E₃ ++ R').length =
      L'.length + D₃.length + v'.length + E₃.length + R'.length := by
    simp only [List.length_append]
  have m1 := cast_mul_le (show μ₂ ≤ μ₁ + eps C by rw [hε]; linarith) c.length
  have m2 := cast_mul_le (show μ₂ - eps C ≤ μ₂ by rw [hε]; linarith) c.length
  have m3 := cast_mul_le (show μ₂ - eps C ≤ μ₁ + eps C by rw [hε]; linarith) c.length
  have m4 := cast_mul_le hσ c.length
  have m5 := cast_mul_le (show (C.S : ℚ) + C.τ + 1 ≤ eps C by rw [hε]; linarith) c.length
  have m6 := cast_mul_le (show μ₂ - eps C + (C.S + C.τ + 1) ≤ μ₂ by rw [hε]; linarith) c.length
  have hσpos : 0 < (μ₂ - eps C) * c.length := by
    have : (0 : ℚ) < C.S + C.τ + 1 := by linarith
    nlinarith
  rcases classify hC hA hmax ha hv hτu hhi T hv' e hc hf with
    ⟨t, ht⟩ | ⟨x₁, m, hxm, hL'P, hne, hm, hend⟩ | ⟨hca, hxl⟩ | ⟨hxl, hnw⟩ |
    ⟨m, x₃, hxm, hR'x, hne, hm, hst⟩ | ⟨t, ht⟩
  · have hlt := congrArg List.length ht
    simp only [List.length_append] at hlt
    have hx := kLi x c ⟨P, t, ht.symm⟩ hc hf
    refine ⟨by linarith, fun _ => hx, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · have : x.length = 0 := by omega
      rw [this, Nat.cast_zero] at h2
      linarith
    · omega
  · have hlx := congrArg List.length hxm
    have hlL := congrArg List.length hL'P
    simp only [List.length_append] at hlx hlL
    have hx₁ := kL x₁ c ⟨P, hL'P.symm⟩ hne hc (frac_sub hf ⟨[], m, by rw [hxm]; simp⟩)
    have hmq : (m.length : ℚ) < (C.S + C.τ + 1) * c.length := by exact_mod_cast hm
    have hxq : (x.length : ℚ) = x₁.length + m.length := by rw [hxm, List.length_append, Nat.cast_add]
    have hx₁pos : 0 < x₁.length := List.length_pos_iff.mpr hne
    have hb : (x.length : ℚ) ≤ μ₂ * c.length := by linarith
    refine ⟨by linarith, fun _ => hb, fun h1 _ => ?_, fun _ h2 => ?_⟩
    · omega
    · omega
  · have hxq : (x.length : ℚ) ≤ (μ₂ - eps C) * c.length := by
      rw [hca]
      have : (x.length : ℚ) ≤ v'.length + 2 * (C.S * a.length) := by exact_mod_cast hxl
      linarith
    refine ⟨by linarith, fun _ => by linarith, fun _ h2 => ?_, fun _ _ => hxq⟩
    linarith
  · have hxq : (x.length : ℚ) < (C.S + C.τ + 1) * c.length := by exact_mod_cast hxl
    refine ⟨by linarith, fun _ => by linarith, fun _ h2 => ?_, fun h1 h2 => ?_⟩
    · linarith
    · exact absurd ⟨h1, h2⟩ hnw
  · have hlx := congrArg List.length hxm
    have hlR := congrArg List.length hR'x
    simp only [List.length_append] at hlx hlR
    have hx₃ := bR c hc x₃ ⟨[], Q, by rw [hR'x]; simp⟩ (frac_sub hf ⟨m, [], by rw [hxm]; simp⟩)
    have hmq : (m.length : ℚ) < (C.S + C.τ + 1) * c.length := by exact_mod_cast hm
    have hxq : (x.length : ℚ) = m.length + x₃.length := by rw [hxm, List.length_append, Nat.cast_add]
    have hx₃pos : 0 < x₃.length := List.length_pos_iff.mpr hne
    refine ⟨by linarith, fun h1 => ?_, fun _ _ => ?_, fun h1 _ => ?_⟩
    · omega
    · rw [hBl]; omega
    · omega
  · have hlt := congrArg List.length ht
    simp only [List.length_append] at hlt
    have hx := bR c hc x ⟨t, Q, ht.symm⟩ hf
    have hv'pos : 0 < v'.length := by omega
    refine ⟨by have := cast_mul_le (show μ₁ ≤ μ₁ + eps C by rw [hε]; linarith) c.length; linarith,
      fun h1 => ?_, fun _ h2 => ?_, fun h1 _ => ?_⟩
    · omega
    · have : 0 < x.length := by
        by_contra h0
        have : x.length = 0 := by omega
        rw [this, Nat.cast_zero] at h2
        linarith
      rw [hBl]; omega
    · omega

end After

def Step471 (C : RankCtx α) (μ₁ μ₂ : ℚ) (X Y : List α) : Prop :=
  X ∈ SCan C (μ₁ + eps C) ∧ Y ∈ SCan C (μ₁ + eps C) ∧
    ∃ L u R a v, TurnData C X Y L u R a v ∧ (μ₂ - eps C) * a.length < u.length

structure Inv471 (C : RankCtx α) (A : List α) (μ₁ μ₂ : ℚ) (X : List α) (p : ℕ) (T : List α) :
    Prop where
  can : X ∈ C.Can
  bnd : Bounded C (μ₁ + eps C) X
  tA : T <:+ A
  tX : T <:+ X
  left : ∀ P x Q c, X = P ++ x ++ Q → c ∈ C.Root → FracPower c x → P.length < p →
    (x.length : ℚ) ≤ μ₂ * c.length
  reach : ∀ P x Q c, X = P ++ x ++ Q → C.MaxOcc P x Q → c ∈ C.Root → FracPower c x →
    p ≤ P.length → (μ₂ - eps C) * c.length < x.length → X.length < P.length + x.length + T.length
  shield : p = 0 ∨ ∃ b ∈ C.Root, (∃ P V Q, X = P ++ V ++ Q ∧ P.length = p ∧ FracPower b V ∧
      (2 * C.τ + 2 + C.S) * b.length ≤ V.length) ∧
    ∀ P x Q c, X = P ++ x ++ Q → c ∈ C.Root → FracPower c x → P.length ≤ p →
      p + (C.τ + 1) * b.length ≤ P.length + x.length → (x.length : ℚ) ≤ (μ₂ - eps C) * c.length

section L471

variable {A : List α} {μ₁ μ₂ : ℚ} {X : List α} {p : ℕ} {T : List α}

def Leftmost (C : RankCtx α) (μ₂ : ℚ) (X : List α) (p : ℕ) (L : List α) : Prop :=
  ∀ P z Q c', X = P ++ z ++ Q → C.MaxOcc P z Q → c' ∈ C.Root → FracPower c' z →
    p ≤ P.length → P.length < L.length → (z.length : ℚ) ≤ (μ₂ - eps C) * c'.length

theorem Inv471.suffix_small (hC : C.Axioms) (I : Inv471 C A μ₁ μ₂ X p T)
    (hσ : (2 * C.τ + 2 + C.S : ℚ) ≤ μ₂ - eps C)
    {L w R c : List α} (hX : X = L ++ w ++ R) (hM : C.MaxOcc L w R) (hc : c ∈ C.Root)
    (hf : FracPower c w) (hp : p ≤ L.length) (hbig : (μ₂ - eps C) * c.length < w.length)
    (hleft : Leftmost C μ₂ X p L)
    {L' D₁ : List α} (hL : L = L' ++ D₁) (hD : C.Side D₁)
    {s c' : List α} (hs : s <:+ L') (hne : s ≠ []) (hc' : c' ∈ C.Root) (hfs : FracPower c' s) :
    (s.length : ℚ) ≤ (μ₂ - eps C) * c'.length := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ μ₂ - eps C := by linarith
  have hcl := root_pos hC hc
  obtain ⟨s₀, hs₀⟩ := hs
  have hXs : X = s₀ ++ s ++ (D₁ ++ w ++ R) := by
    rw [hX, hL, ← hs₀]; simp only [List.append_assoc]
  obtain ⟨P₀, x₀, y₀, S₀, hP₀, hS₀, hMz⟩ := C.exists_maxOcc ⟨c', hc', hfs⟩ s₀ (D₁ ++ w ++ R)
  obtain ⟨cz, hcz, hfz⟩ := hMz.1
  have hXz : X = P₀ ++ (x₀ ++ s ++ y₀) ++ S₀ := by
    rw [hXs, hP₀, hS₀]; simp only [List.append_assoc]
  have hlenL : L.length = L'.length + D₁.length := by rw [hL, List.length_append]
  have hlenL' : L'.length = s₀.length + s.length := by rw [← hs₀, List.length_append]
  have hlenP : s₀.length = P₀.length + x₀.length := by rw [hP₀, List.length_append]
  have hspos : 0 < s.length := List.length_pos_iff.mpr hne
  suffices hz : ((x₀ ++ s ++ y₀).length : ℚ) ≤ (μ₂ - eps C) * cz.length from
    bound_sub hC hk ⟨x₀, y₀, rfl⟩ hc' hfs hcz hfz hz
  by_cases hpz : p ≤ P₀.length
  · exact hleft P₀ _ S₀ cz hXz hMz hcz hfz hpz (by omega)
  · rcases I.shield with h0 | ⟨b, hb, ⟨PV, V, QV, hXV, hPV, hfV, hVl⟩, hwin⟩
    · omega
    · have hbl := root_pos hC hb
      have hlenX : X.length = L.length + w.length + R.length := by
        rw [hX]; simp only [List.length_append]
      have hlenXV : X.length = PV.length + V.length + QV.length := by
        rw [hXV]; simp only [List.length_append]
      have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
      have e2 : (2 * C.τ + 2 + C.S) * b.length =
          2 * (C.τ * b.length) + 2 * b.length + C.S * b.length := by ring
      have claim : p + (C.τ + 1) * b.length ≤ L'.length := by
        by_contra hlt
        by_cases hA' : p + (C.τ + 1) * b.length + C.S * b.length ≤ L.length
        ·
          have hy1 : sub X (p + (C.τ + 1) * b.length) (C.S * b.length) <:+: V :=
            sub_infix_block hXV (by omega) (by omega)
          have hy2 : sub X (p + (C.τ + 1) * b.length) (C.S * b.length) <:+: D₁ :=
            sub_infix_block (show X = L' ++ D₁ ++ (w ++ R) by
              rw [hX, hL]; simp only [List.append_assoc]) (by omega) (by omega)
          have hyl : (sub X (p + (C.τ + 1) * b.length) (C.S * b.length)).length =
              C.S * b.length := sub_length' (by omega)
          have := hC.runs hD hb (frac_sub hfV hy1) hy2
          omega
        ·
          have hw2 : (2 * C.τ + 2 + C.S) * c.length ≤ w.length := by
            apply nat_le_of_rat; push_cast
            have := cast_mul_le hσ c.length
            linarith
          have ec : (2 * C.τ + 2 + C.S) * c.length =
              2 * (C.τ * c.length) + 2 * c.length + C.S * c.length := by ring
          have hwl : (C.τ + 1) * b.length ≤ w.length := by
            by_contra hwl
            have hwV : w <:+: V := by
              have := sub_infix_block hXV (i := L.length) (l := w.length) (by omega) (by omega)
              rwa [sub_of_eq hX] at this
            have hca := hC.root_length_eq hc hb hf (frac_sub hfV hwV)
              (by have e3 : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
                  omega)
            rw [hca] at hwl
            have e3 : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
            omega
          obtain ⟨W₁, W₂, hwW, hW₁⟩ := sub_block hX (i := L.length) (l := (C.τ + 1) * b.length)
            (le_refl _) (by omega)
          have hW₁0 : W₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hW₁0, List.nil_append] at hwW
          have hovV : sub X L.length ((C.τ + 1) * b.length) <:+: V :=
            sub_infix_block hXV (by omega) (by omega)
          have hovl : (sub X L.length ((C.τ + 1) * b.length)).length = (C.τ + 1) * b.length :=
            sub_length' (by omega)
          have hfov_b : FracPower b (sub X L.length ((C.τ + 1) * b.length)) := frac_sub hfV hovV
          have hfov_c : FracPower c (sub X L.length ((C.τ + 1) * b.length)) :=
            frac_sub hf ⟨[], W₂, by rw [hwW]; simp⟩
          have hcb : c.length = b.length :=
            hC.root_length_eq hb hc hfov_b hfov_c (by omega)
          have hx1ov : sub X p (L.length - p) ++ sub X L.length ((C.τ + 1) * b.length) =
              sub X p (L.length - p + (C.τ + 1) * b.length) := by
            have := sub_append_sub X p (L.length - p) ((C.τ + 1) * b.length)
            rwa [show p + (L.length - p) = L.length by omega] at this
          have hfx1 : FracPower b (sub X p (L.length - p) ++
              sub X L.length ((C.τ + 1) * b.length)) := by
            rw [hx1ov]
            exact frac_sub hfV (sub_infix_block hXV (by omega) (by omega))
          have hg := frac_glue (c := b) (d := c) (x₁ := sub X p (L.length - p))
            (x₂ := sub X L.length ((C.τ + 1) * b.length)) (y := W₂) hbl hcb.symm hfx1
            (by rw [← hwW]; exact hf) (by omega)
          have hLsplit := prefix_split (X := X) (L := L) (M := w ++ R)
            (by rw [hX, List.append_assoc]) (j := p) hp
          have hmx := hM.2 (sub X p (L.length - p)) [] (X.take p) R hLsplit (by simp)
            ⟨b, hb, by rw [List.append_nil, hwW, ← List.append_assoc]; exact hg⟩
          have hx1l : (sub X p (L.length - p)).length = L.length - p := sub_length' (by omega)
          rw [hmx.1, List.length_nil] at hx1l
          have := hwin L w R c hX hc hf (by omega) (by omega)
          linarith
      exact hwin P₀ _ S₀ cz hXz hcz hfz (by omega) (by simp only [List.length_append]; omega)

theorem Inv471.infix_mid (hC : C.Axioms) (I : Inv471 C A μ₁ μ₂ X p T)
    (hk : (C.τ : ℚ) + 1 ≤ μ₂ - eps C)
    {L w R : List α} (hX : X = L ++ w ++ R) (hleft : Leftmost C μ₂ X p L)
    {L' : List α} (hL' : L' <+: L) {x c' : List α} (hx : x <:+: L') (hc' : c' ∈ C.Root)
    (hfx : FracPower c' x) : (x.length : ℚ) ≤ μ₂ * c'.length := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hε : eps C = 2 * C.τ + 1 := rfl
  have hk2 : (C.τ : ℚ) + 1 ≤ μ₂ := by linarith
  by_cases hne : x = []
  · rw [hne, List.length_nil, Nat.cast_zero]
    have : (0 : ℚ) ≤ c'.length := Nat.cast_nonneg _
    nlinarith
  obtain ⟨s₀, t₀, h⟩ := hx
  obtain ⟨L'', hL''⟩ := hL'
  have hXs : X = s₀ ++ x ++ (t₀ ++ L'' ++ w ++ R) := by
    rw [hX, ← hL'', ← h]; simp only [List.append_assoc]
  obtain ⟨P₀, x₀, y₀, S₀, hP₀, hS₀, hMz⟩ := C.exists_maxOcc ⟨c', hc', hfx⟩ s₀ (t₀ ++ L'' ++ w ++ R)
  obtain ⟨cz, hcz, hfz⟩ := hMz.1
  have hXz : X = P₀ ++ (x₀ ++ x ++ y₀) ++ S₀ := by
    rw [hXs, hP₀, hS₀]; simp only [List.append_assoc]
  have hlenL : L.length = L'.length + L''.length := by rw [← hL'', List.length_append]
  have hlenL' : L'.length = s₀.length + x.length + t₀.length := by
    rw [← h]; simp only [List.length_append]
  have hlenP : s₀.length = P₀.length + x₀.length := by rw [hP₀, List.length_append]
  have hxpos : 0 < x.length := List.length_pos_iff.mpr hne
  suffices hz : ((x₀ ++ x ++ y₀).length : ℚ) ≤ μ₂ * cz.length from
    bound_sub hC hk2 ⟨x₀, y₀, rfl⟩ hc' hfx hcz hfz hz
  by_cases hpz : P₀.length < p
  · exact I.left P₀ _ S₀ cz hXz hcz hfz hpz
  · have := hleft P₀ _ S₀ cz hXz hMz hcz hfz (by omega) (by omega)
    have := cast_mul_le (show μ₂ - eps C ≤ μ₂ by rw [hε]; linarith) cz.length
    linarith

theorem Inv471.step (hC : C.Axioms) (hS : C.S ≤ C.τ) (h2 : (C.n : ℚ) / 2 + 3 * C.τ + 1 ≤ μ₂)
    (h21 : μ₂ ≤ μ₁) (h1 : μ₁ ≤ (C.n : ℚ) - 7 * C.τ - 3) (hA : A ∈ SCan C μ₁)
    (I : Inv471 C A μ₁ μ₂ X p T)
    {L w R c : List α} (hX : X = L ++ w ++ R) (hM : C.MaxOcc L w R) (hc : c ∈ C.Root)
    (hf : FracPower c w) (hp : p ≤ L.length) (hbig : (μ₂ - eps C) * c.length < w.length)
    (hleft : Leftmost C μ₂ X p L) :
    ∃ X' p' T', Inv471 C A μ₁ μ₂ X' p' T' ∧ T'.length < T.length ∧ Step471 C μ₁ μ₂ X X' := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hSτ : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hε : eps C = 2 * C.τ + 1 := rfl
  have hσ : (2 * C.τ + 2 + C.S : ℚ) ≤ μ₂ - eps C := by rw [hε]; linarith
  have hk : (C.τ : ℚ) + 1 ≤ μ₂ - eps C := by linarith
  have hcl := root_pos hC hc
  have hXc : L ++ w ++ R ∈ C.Can := by rw [← hX]; exact I.can
  have hwb := I.bnd c hc w ⟨L, R, hX.symm⟩ hf
  have hw5 : w.length + (5 * C.τ + 2) * c.length ≤ C.n * c.length := by
    apply nat_le_of_rat; push_cast
    have := cast_mul_le (show μ₁ + eps C ≤ (C.n : ℚ) - (5 * C.τ + 2) by rw [hε]; linarith)
      c.length
    linarith
  have hwn : w.length ≤ C.n * c.length := by omega
  obtain ⟨a, ha, hal, v, hv⟩ := hC.exists_compl hc hf hwn
  have hbig' : (μ₂ - eps C) * a.length < w.length := by rw [hal]; exact hbig
  have hw5' : w.length + (5 * C.τ + 2) * a.length ≤ C.n * a.length := by rw [hal]; exact hw5
  have hal0 := root_pos hC ha
  have e5 : (5 * C.τ + 2) * a.length = 5 * (C.τ * a.length) + 2 * a.length := by ring
  have hτw : C.τ * a.length ≤ w.length := by
    apply nat_le_of_rat; push_cast
    have := cast_mul_le (show (C.τ : ℚ) ≤ μ₂ - eps C by linarith) a.length
    linarith
  have h2τ : w.length + 2 * (C.τ * a.length) ≤ C.n * a.length := by omega
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T₂⟩ :=
    hC.lemma_4_25 a ha L w R v hXc hM hv hτw h2τ
  have hhi : w.length < C.n * a.length := by omega
  have hcost := hC.cost_remainder ha hv T₂
  have hvl := hv.length
  have hvl2 := T₂.length_v
  have hSa : C.S * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hS
  have e2 : (2 * C.τ + 2 + C.S) * a.length =
      2 * (C.τ * a.length) + 2 * a.length + C.S * a.length := by ring
  have hv'2 : (2 * C.τ + 2 + C.S) * a.length ≤ v'.length := by omega
  have e1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  have hv'1 : (C.τ + 1) * a.length ≤ v'.length := by omega
  have hsmall : (v'.length : ℚ) + 2 * (C.S * a.length) ≤ (μ₂ - eps C) * a.length := by
    have c1 : (w.length : ℚ) + v.length = C.n * a.length := by exact_mod_cast hvl
    have c2 : (v'.length : ℚ) ≤ v.length := by exact_mod_cast (by omega : v'.length ≤ v.length)
    have c3 : (C.S : ℚ) * a.length ≤ C.τ * a.length := by exact_mod_cast hSa
    have c4 := cast_mul_le h2 a.length
    rw [hε] at hbig' ⊢
    linarith
  have hreach := I.reach L w R c hX hM hc hf hp hbig
  have hlenX : X.length = L.length + w.length + R.length := by
    rw [hX]; simp only [List.length_append]
  have hRT : R <:+ T := List.suffix_of_suffix_length_le ⟨L ++ w, hX.symm⟩ I.tX (by omega)
  have hR'R : R' <:+ R := ⟨E₂, T₂.hR.symm⟩
  have hR'A : R' <:+ A := hR'R.trans (hRT.trans I.tA)
  have bR' : Bounded C μ₁ R' := hA.2.infix hR'A.isInfix
  have hL'L : L' <+: L := ⟨D₁, T₂.hL.symm⟩
  have kL := fun s c' (hs : s <:+ L') (hne : s ≠ []) (hc' : c' ∈ C.Root) (hfs : FracPower c' s) =>
    I.suffix_small hC hσ hX hM hc hf hp hbig hleft T₂.hL ⟨D₁, D₂, D₃, T₂.triD, Or.inl rfl⟩ hs hne
      hc' hfs
  have kLi := fun x c' (hx : x <:+: L') (hc' : c' ∈ C.Root) (hfx : FracPower c' x) =>
    I.infix_mid hC hk hX hleft hL'L hx hc' hfx
  have hB : C.can (L ++ v ++ R) = L' ++ D₃ ++ v' ++ E₃ ++ R' := T₂.hres
  have AT := fun {P x Q c₁ : List α} (e : C.can (L ++ v ++ R) = P ++ x ++ Q) (hc₁ : c₁ ∈ C.Root)
      (hf₁ : FracPower c₁ x) =>
    after_turn hC hXc hM ha hv hτw hhi T₂ hv'1 hSτ (by linarith) h21 hsmall kL kLi bR'
      (by rw [← hB, e]) hc₁ hf₁
  have hBl : (C.can (L ++ v ++ R)).length =
      (L' ++ D₃ ++ v' ++ E₃ ++ R').length := by rw [hB]
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T₂.hv.symm⟩
  have hv'f : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have hbnd : Bounded C (μ₁ + eps C) (C.can (L ++ v ++ R)) := by
    intro c₁ hc₁ x hx hf₁
    obtain ⟨P, Q, e⟩ := hx
    exact (AT e.symm hc₁ hf₁).1
  refine ⟨C.can (L ++ v ++ R), L'.length + D₃.length, R', ⟨hC.can_mem _, hbnd, hR'A,
    ⟨L' ++ D₃ ++ v' ++ E₃, by rw [hB]⟩, fun P x Q c₁ e hc₁ hf₁ h => (AT e hc₁ hf₁).2.1 h,
    fun P x Q c₁ e _ hc₁ hf₁ h hb₁ => by rw [hBl]; exact (AT e hc₁ hf₁).2.2.1 h hb₁,
    Or.inr ⟨winv C.inv a, hb, ⟨L' ++ D₃, v', E₃ ++ R', by rw [hB]; simp only [List.append_assoc],
      by simp only [List.length_append], hv'f, by rw [hbl]; exact hv'2⟩,
      fun P x Q c₁ e hc₁ hf₁ h h' => (AT e hc₁ hf₁).2.2.2 h (by rw [hbl] at h'; exact h')⟩⟩,
    by have := hR'R.length_le; omega, ⟨⟨I.can, I.bnd⟩, ⟨hC.can_mem _, hbnd⟩,
      L, w, R, a, v, ⟨hX, I.can, hM, ha, hv, rfl⟩, hbig'⟩⟩

theorem Inv471.final (hC : C.Axioms) (hk : (C.τ : ℚ) + 1 ≤ μ₂ - eps C)
    (I : Inv471 C A μ₁ μ₂ X p T)
    (hno : ∀ P w Q c, X = P ++ w ++ Q → C.MaxOcc P w Q → c ∈ C.Root → FracPower c w →
      p ≤ P.length → (w.length : ℚ) ≤ (μ₂ - eps C) * c.length) :
    X ∈ SCan C μ₂ := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hε : eps C = 2 * C.τ + 1 := rfl
  have hk2 : (C.τ : ℚ) + 1 ≤ μ₂ := by linarith
  refine ⟨I.can, fun c hc x hx hf => ?_⟩
  obtain ⟨s, t, hst⟩ := hx
  obtain ⟨P₀, x₀, y₀, S₀, hP₀, hS₀, hMz⟩ := C.exists_maxOcc ⟨c, hc, hf⟩ s t
  obtain ⟨cz, hcz, hfz⟩ := hMz.1
  have hXz : X = P₀ ++ (x₀ ++ x ++ y₀) ++ S₀ := by
    rw [← hst, hP₀, hS₀]; simp only [List.append_assoc]
  suffices hz : ((x₀ ++ x ++ y₀).length : ℚ) ≤ μ₂ * cz.length from
    bound_sub hC hk2 ⟨x₀, y₀, rfl⟩ hc hf hcz hfz hz
  by_cases hpz : P₀.length < p
  · exact I.left P₀ _ S₀ cz hXz hcz hfz hpz
  · have := hno P₀ _ S₀ cz hXz hMz hcz hfz (by omega)
    have := cast_mul_le (show μ₂ - eps C ≤ μ₂ by rw [hε]; linarith) cz.length
    linarith

theorem Inv471.descend (hC : C.Axioms) (hS : C.S ≤ C.τ) (h2 : (C.n : ℚ) / 2 + 3 * C.τ + 1 ≤ μ₂)
    (h21 : μ₂ ≤ μ₁) (h1 : μ₁ ≤ (C.n : ℚ) - 7 * C.τ - 3) (hA : A ∈ SCan C μ₁) :
    ∀ N : ℕ, ∀ X p T, T.length ≤ N → Inv471 C A μ₁ μ₂ X p T →
      ∃ B ∈ SCan C μ₂, Relation.ReflTransGen (Step471 C μ₁ μ₂) X B := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hS0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have hε : eps C = 2 * C.τ + 1 := rfl
  have hk : (C.τ : ℚ) + 1 ≤ μ₂ - eps C := by rw [hε]; linarith
  have key : ∀ X p T, Inv471 C A μ₁ μ₂ X p T →
      X ∈ SCan C μ₂ ∨ ∃ X' p' T', Inv471 C A μ₁ μ₂ X' p' T' ∧ T'.length < T.length ∧
        Step471 C μ₁ μ₂ X X' := by
    intro X p T I
    by_cases hex : ∃ k, ∃ P w Q c, X = P ++ w ++ Q ∧ C.MaxOcc P w Q ∧ c ∈ C.Root ∧
        FracPower c w ∧ p ≤ P.length ∧ (μ₂ - eps C) * c.length < w.length ∧ P.length = k
    · right
      obtain ⟨P, w, Q, c, hX, hM, hc, hf, hp, hbig, hk0⟩ := Nat.find_spec hex
      refine I.step hC hS h2 h21 h1 hA hX hM hc hf hp hbig ?_
      intro P' z Q' c' hX' hM' hc' hf' hp' hlt
      by_contra hz
      have : Nat.find hex ≤ P'.length :=
        Nat.find_min' hex ⟨P', z, Q', c', hX', hM', hc', hf', hp', by push Not at hz; exact hz, rfl⟩
      omega
    · left
      refine I.final hC hk (fun P w Q c hX hM hc hf hp => ?_)
      by_contra hz
      exact hex ⟨_, P, w, Q, c, hX, hM, hc, hf, hp, by push Not at hz; exact hz, rfl⟩
  intro N
  induction N with
  | zero =>
    intro X p T hT I
    rcases key X p T I with h | ⟨X', p', T', -, hlt, -⟩
    · exact ⟨X, h, Relation.ReflTransGen.refl⟩
    · omega
  | succ N ih =>
    intro X p T hT I
    rcases key X p T I with h | ⟨X', p', T', I', hlt, hst⟩
    · exact ⟨X, h, Relation.ReflTransGen.refl⟩
    · obtain ⟨B, hB, hr⟩ := ih X' p' T' (by omega) I'
      exact ⟨B, hB, Relation.ReflTransGen.head hst hr⟩

theorem inv471_init (hC : C.Axioms) (hk : (C.τ : ℚ) + 1 ≤ μ₂ - eps C) (hA : A ∈ SCan C μ₁) :
    Inv471 C A μ₁ μ₂ A 0 A := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hε : eps C = 2 * C.τ + 1 := rfl
  refine ⟨hA.1, hA.2.mono (by rw [hε]; linarith), List.suffix_refl _, List.suffix_refl _,
    fun P x Q c _ _ _ h => absurd h (Nat.not_lt_zero _), fun P x Q c e _ hc _ _ hbig => ?_,
    Or.inl rfl⟩
  have hcq : (0 : ℚ) < c.length := by exact_mod_cast root_pos hC hc
  have : 0 < x.length := by
    by_contra h0
    have : x.length = 0 := by omega
    rw [this, Nat.cast_zero] at hbig
    nlinarith
  omega

theorem lemma_4_71 (hC : C.Axioms) (hS : C.S ≤ C.τ) {μ₁ μ₂ : ℚ}
    (h2 : (C.n : ℚ) / 2 + 3 * C.τ + 1 ≤ μ₂) (h21 : μ₂ ≤ μ₁) (h1 : μ₁ ≤ (C.n : ℚ) - 7 * C.τ - 3)
    {A : List α} (hA : A ∈ SCan C μ₁) :
    ∃ B ∈ SCan C μ₂, Relation.ReflTransGen (Step471 C μ₁ μ₂) A B := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hε : eps C = 2 * C.τ + 1 := rfl
  have hk : (C.τ : ℚ) + 1 ≤ μ₂ - eps C := by rw [hε]; linarith
  exact Inv471.descend hC hS h2 h21 h1 hA A.length A 0 A le_rfl (inv471_init hC hk hA)

end L471

def RelR (C : RankCtx α) : Subgroup C.G :=
  Subgroup.normalClosure {g | ∃ a ∈ C.Root, g = C.cls (List.replicate C.n a).flatten}

theorem turn_cls_eq (hC : C.Axioms) {A B L u R a v : List α} (t : TurnData C A B L u R a v) :
    (QuotientGroup.mk (C.cls A) : C.G ⧸ RelR C) = QuotientGroup.mk (C.cls B) := by
  rw [QuotientGroup.eq, t.hB, hC.cls_turn t.compl, t.hA, hC.cls_append, hC.cls_append]
  have hx : C.cls (List.replicate C.n a).flatten ∈ RelR C :=
    Subgroup.subset_normalClosure ⟨a, t.root, rfl⟩
  have h := (Subgroup.normalClosure_normal (s := {g | ∃ a ∈ C.Root,
    g = C.cls (List.replicate C.n a).flatten})).conj_mem _ (Subgroup.inv_mem _ hx)
    (C.cls u * C.cls R)⁻¹
  have h' : (C.cls u * C.cls R)⁻¹ * (C.cls (List.replicate C.n a).flatten)⁻¹ *
      (C.cls u * C.cls R)⁻¹⁻¹ ∈ RelR C := h
  convert h' using 1
  group

theorem cls_eq_of_rtg {r : List α → List α → Prop}
    (hr : ∀ X Y, r X Y → (QuotientGroup.mk (C.cls X) : C.G ⧸ RelR C) = QuotientGroup.mk (C.cls Y))
    {X Y : List α} (h : Relation.ReflTransGen r X Y) :
    (QuotientGroup.mk (C.cls X) : C.G ⧸ RelR C) = QuotientGroup.mk (C.cls Y) := by
  induction h with
  | refl => rfl
  | tail _ hst ih => exact ih.trans (hr _ _ hst)

theorem Step471.cls_eq (hC : C.Axioms) {μ₁ μ₂ : ℚ} {X Y : List α} (h : Step471 C μ₁ μ₂ X Y) :
    (QuotientGroup.mk (C.cls X) : C.G ⧸ RelR C) = QuotientGroup.mk (C.cls Y) := by
  obtain ⟨-, -, L, u, R, a, v, t, -⟩ := h
  exact turn_cls_eq hC t

theorem rtg_mono {r q : List α → List α → Prop} (h : ∀ X Y, r X Y → q X Y) {X Y : List α}
    (hr : Relation.ReflTransGen r X Y) : Relation.ReflTransGen q X Y := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (h _ _ hst)

def lam (C : RankCtx α) : ℚ := (C.n : ℚ) / 2 + 3 * C.τ + 1

theorem cor_4_72 (hC : C.Axioms) (hS : C.S ≤ C.τ) (hcl : Classif C) (hτ5 : 5 ≤ C.τ)
    (hn : 32 * C.τ + 6 ≤ C.n) {hi : List α → List α → Prop} (hhi : HighDescent C hi)
    {A : List α} (hA : A ∈ C.Can) :
    ∃ A', A' ∈ SCan C (lam C) ∧
      Relation.ReflTransGen (fun X Y => Step C ((C.n : ℚ) / 2 + 9 * C.τ) hi X Y ∨
        Step471 C ((C.n : ℚ) / 2 + 9 * C.τ) (lam C) X Y) A A' := by
  have hn' : (32 * C.τ + 6 : ℚ) ≤ C.n := by exact_mod_cast hn
  obtain ⟨A₁, hA₁, r₁⟩ := cor_4_68 hC hS hcl hτ5 (by omega) (le_refl _) hhi hA
  obtain ⟨A', hA', r₂⟩ := lemma_4_71 hC hS (μ₁ := (C.n : ℚ) / 2 + 9 * C.τ) (μ₂ := lam C)
    (le_refl _) (by unfold lam; have : (5 : ℚ) ≤ C.τ := by exact_mod_cast hτ5
                    linarith)
    (by linarith) hA₁
  exact ⟨A', hA', Relation.ReflTransGen.trans (rtg_mono (fun _ _ h => Or.inl h) r₁)
    (rtg_mono (fun _ _ h => Or.inr h) r₂)⟩

theorem getElem?_pow' {a : List α} {n i : ℕ} (hi : i < n * a.length) :
    (List.replicate n a).flatten[i]? = pw a i := by
  have hlt : i < (List.replicate n a).flatten.length := by
    rw [length_flatten_replicate]; exact hi
  have h := List.getElem?_eq_getElem hlt
  exact h.trans (getElem?_flatten_replicate n i h).symm

theorem pw_add_mul' (a : List α) (i n : ℕ) : pw a (i + n * a.length) = pw a i := by
  unfold pw
  rw [Nat.add_mul_mod_self_right]

theorem shift_pow {a b x u' : List α} {n : ℕ} (hab : a.length = b.length) (hpos : 0 < a.length)
    (hxu : x ++ u' <+: (List.replicate n b).flatten) (hu : u' <+: (List.replicate n a).flatten)
    (hl : a.length ≤ u'.length) :
    x ++ (List.replicate n a).flatten = (List.replicate n b).flatten ++ x := by
  have hxl : x.length + u'.length ≤ n * b.length := by
    have := hxu.length_le
    rw [List.length_append, length_flatten_replicate] at this
    exact this
  have hx : ∀ j, j < x.length → x[j]? = pw b j := by
    intro j hj
    have e1 : (x ++ u')[j]? = x[j]? := List.getElem?_append_left hj
    obtain ⟨t, ht⟩ := hxu
    have e2 : (x ++ u' ++ t)[j]? = (x ++ u')[j]? :=
      List.getElem?_append_left (by rw [List.length_append]; omega)
    rw [← e1, ← e2, ht, getElem?_pow' (by omega)]
  have agree : ∀ j, pw a j = pw b (x.length + j) := by
    refine periodic_agree (p := a.length) hpos (fun i => pw_add_length a i) (fun i => ?_)
      (fun j hj => ?_)
    · show pw b (x.length + (i + a.length)) = pw b (x.length + i)
      rw [← Nat.add_assoc, hab, pw_add_length]
    · have hj' : j < u'.length := by omega
      obtain ⟨t, ht⟩ := hu
      have e1 : (u' ++ t)[j]? = u'[j]? := List.getElem?_append_left hj'
      rw [ht, getElem?_pow' (by rw [hab]; omega)] at e1
      obtain ⟨t', ht'⟩ := hxu
      have e2 : (x ++ u' ++ t')[x.length + j]? = u'[j]? := by
        rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_left hj']
      rw [ht', getElem?_pow' (by omega)] at e2
      rw [e1, e2]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i x.length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left (by
      rw [length_flatten_replicate]; omega), getElem?_pow' (by omega), hx i h]
  · rw [List.getElem?_append_right h]
    rcases Nat.lt_or_ge i (n * b.length) with h2 | h2
    · rw [List.getElem?_append_left (by rw [length_flatten_replicate]; exact h2),
        getElem?_pow' h2, getElem?_pow' (by rw [hab]; omega), agree,
        show x.length + (i - x.length) = i by omega]
    · rw [List.getElem?_append_right (by rw [length_flatten_replicate]; exact h2),
        length_flatten_replicate]
      rcases Nat.lt_or_ge (i - n * b.length) x.length with h3 | h3
      · rw [hx _ h3, getElem?_pow' (by rw [hab]; omega), agree,
          show x.length + (i - x.length) = (i - n * b.length) + n * b.length by omega,
          pw_add_mul']
      · rw [List.getElem?_eq_none (by rw [length_flatten_replicate, hab]; omega),
          List.getElem?_eq_none (by omega)]

def HighTurn (C : RankCtx α) (A B : List α) : Prop :=
  ∃ L u R a v, A = L ++ u ++ R ∧ A ∈ C.Can ∧ C.MaxOcc L u R ∧ a ∈ C.Root ∧
    u = (List.replicate C.n a).flatten ++ v ∧ B = C.can (L ++ v ++ R)

def HighDescentMid (C : RankCtx α) (hi : List α → List α → Prop) : Prop :=
  ∀ A ∈ C.Can, ∀ P w S c, A = P ++ w ++ S → C.MaxOcc P w S → c ∈ C.Root → FracPower c w →
    C.n * c.length < w.length → w.length < (C.n + C.τ + 1) * c.length →
    ∃ B ∈ C.Can, hi A B ∧ dsum C (5 * C.τ + 3) B ≤ dsum C (5 * C.τ + 3) A - 1

theorem letters_pow {a x : List α} (hx : ∀ i, i < x.length → x[i]? = pw a i) {K : ℕ}
    (hK : K * a.length ≤ x.length) :
    x = (List.replicate K a).flatten ++ x.drop (K * a.length) ∧
      ∀ i, i < (x.drop (K * a.length)).length → (x.drop (K * a.length))[i]? = pw a i := by
  constructor
  · have e : x.take (K * a.length) = (List.replicate K a).flatten := by
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i (K * a.length) with h | h
      · rw [List.getElem?_take_of_lt h, hx i (by omega), getElem?_pow' h]
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          List.getElem?_eq_none (by rw [length_flatten_replicate]; omega)]
    rw [← e, List.take_append_drop]
  · intro i hi
    rw [List.getElem?_drop, hx _ (by rw [List.length_drop] at hi; omega),
      show K * a.length + i = i + K * a.length by omega, pw_add_mul']

theorem high_type1 (hC : C.Axioms) {A P w S c : List α} (hA : A = P ++ w ++ S) (hAc : A ∈ C.Can)
    (hM : C.MaxOcc P w S) (hc : c ∈ C.Root) (hf : FracPower c w)
    (hbig : (C.n + C.τ + 1) * c.length ≤ w.length) :
    ∃ a ∈ C.Root, a.length = c.length ∧ ∃ v, w = (List.replicate C.n a).flatten ++ v ∧
      FracPower a w ∧ FracPower a v ∧ (C.τ + 1) * a.length ≤ v.length ∧ P ++ v ++ S ∈ C.Can ∧
      C.MaxOcc P v S := by
  have hcl := root_pos hC hc
  obtain ⟨ρ, hρ⟩ := hf.letters
  have ha : c.rotate ρ ∈ C.Root := hC.root_rotate c hc ρ
  have hal : (c.rotate ρ).length = c.length := List.length_rotate _ _
  have hwa : ∀ i, i < w.length → w[i]? = pw (c.rotate ρ) i := fun i hi => by
    rw [hρ i hi, pw_rotate hcl]
  generalize c.rotate ρ = a at ha hal hwa
  have hap : 0 < a.length := by omega
  have e1 : (C.n + C.τ + 1) * a.length = C.n * a.length + (C.τ + 1) * a.length := by ring
  rw [← hal] at hbig
  obtain ⟨hw1, hv1⟩ := letters_pow hwa (K := C.n) (by omega)
  generalize hvdef : w.drop (C.n * a.length) = v at hw1 hv1
  have hvl : v.length = w.length - C.n * a.length := by rw [← hvdef, List.length_drop]
  have hfav : FracPower a v := fracPower_of_letters hap (ρ := 0) (fun i hi => by
    rw [hv1 i hi, Nat.zero_add])
  have hfw : FracPower a w := fracPower_of_letters hap (ρ := 0) (fun i hi => by
    rw [hwa i hi, Nat.zero_add])
  have hv' : (C.τ + 1) * a.length ≤ v.length := by omega
  have eτ : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  obtain ⟨hv2, -⟩ := letters_pow hv1 (K := C.τ) (by omega)
  obtain ⟨hw2, -⟩ := letters_pow hwa (K := C.τ) (by
    have : C.τ * a.length ≤ (C.n + C.τ + 1) * a.length := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hAc' : P ++ w ++ S ∈ C.Can := hA ▸ hAc
  have hcan : P ++ v ++ S ∈ C.Can := by
    have h1 : P ++ (List.replicate C.τ a).flatten ++ (w.drop (C.τ * a.length) ++ S) ∈ C.Can := by
      have e : P ++ (List.replicate C.τ a).flatten ++ (w.drop (C.τ * a.length) ++ S) =
          P ++ w ++ S := by
        conv_rhs => rw [hw2]
        simp only [List.append_assoc]
      rw [e]; exact hAc'
    have h2 : (P ++ (List.replicate C.n a).flatten) ++ (List.replicate C.τ a).flatten ++
        (v.drop (C.τ * a.length) ++ S) ∈ C.Can := by
      have e : (P ++ (List.replicate C.n a).flatten) ++ (List.replicate C.τ a).flatten ++
          (v.drop (C.τ * a.length) ++ S) = P ++ w ++ S := by
        conv_rhs => rw [hw1, hv2]
        simp only [List.append_assoc]
      rw [e]; exact hAc'
    have h3 := hC.ih_11 a ha P _ _ _ C.τ le_rfl h1 h2
    have e : P ++ v ++ S = P ++ (List.replicate C.τ a).flatten ++
        (v.drop (C.τ * a.length) ++ S) := by
      conv_lhs => rw [hv2]
      simp only [List.append_assoc]
    rw [e]; exact h3
  refine ⟨a, ha, hal, v, hw1, hfw, hfav, hv', hcan, ⟨⟨a, ha, hfav⟩, ?_⟩⟩
  intro x y P₀ S₀ hP hS ⟨c', hc', hfc⟩
  have hc'l : c'.length = a.length :=
    hC.root_length_eq ha hc' hfav (frac_sub hfc ⟨x, y, rfl⟩) hv'
  have hc'pos : 0 < c'.length := by omega
  have hvt : w.take v.length = v := by
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i v.length with h | h
    · rw [List.getElem?_take_of_lt h, hwa i (by omega), hv1 i h]
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none h]
  have g1 : FracPower c' (x ++ w) := by
    have := frac_glue (c := c') (d := a) (x₁ := x) (x₂ := w.take v.length)
      (y := w.drop v.length) hc'pos hc'l (by rw [hvt]; exact frac_sub hfc ⟨[], y, by simp⟩)
      (by rw [List.take_append_drop]; exact hfw) (by rw [hvt]; omega)
    rwa [List.append_assoc, List.take_append_drop] at this
  have g2 : FracPower a (w ++ y) := by
    have := frac_glue (c := a) (d := c') (x₁ := (List.replicate C.n a).flatten) (x₂ := v)
      (y := y) hap hc'l.symm (by rw [← hw1]; exact hfw)
      (frac_sub hfc ⟨x, [], by simp⟩) (by omega)
    rwa [← hw1] at this
  have g3 := frac_glue (c := c') (d := a) (x₁ := x) (x₂ := w) (y := y) hc'pos hc'l g1 g2
    (by omega)
  exact hM.2 x y P₀ S₀ hP hS ⟨c', hc', g3⟩

theorem dsum_high (hC : C.Axioms) (hS : C.S ≤ C.τ) (hS1 : 1 ≤ C.S) {P w S a v : List α}
    (hM : C.MaxOcc P w S) (ha : a ∈ C.Root) (hfaw : FracPower a w)
    (hwl : w.length = C.n * a.length + v.length)
    (hfav : FracPower a v) (hv' : (C.τ + 1) * a.length ≤ v.length) (hMv : C.MaxOcc P v S)
    (hn : 5 * C.τ + 3 ≤ C.n) :
    dsum C (5 * C.τ + 3) (P ++ v ++ S) ≤
      dsum C (5 * C.τ + 3) (P ++ w ++ S) - C.n + (12 * C.τ + 2 * C.S + 8) := by
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hk : (C.τ : ℚ) + 1 ≤ 5 * C.τ + 3 := by linarith
  have hal := root_pos hC ha
  have hap : (0 : ℚ) < a.length := by exact_mod_cast hal
  have hn' : (5 * C.τ + 3) * a.length ≤ C.n * a.length := Nat.mul_le_mul_right _ hn
  have hu : Big C (5 * C.τ + 3) w := ⟨a, ha, hfaw, by
    have : ((5 * C.τ + 3) * a.length : ℕ) ≤ (w.length : ℕ) := by omega
    exact_mod_cast this⟩
  have hww : (C.τ + 1) * a.length ≤ w.length := by omega
  have h1 := account hC hk (L := P) (u := w) (R := S) (L' := P) (Q := v) (R' := S) (L₂ := [])
    (R₂ := []) hM hu (by simp) (by simp)
  rw [meas_eq hC ha hfaw hww] at h1
  have h0V : (0 : ℚ) ≤ (v.length : ℚ) / a.length := div_nonneg (Nat.cast_nonneg _) hap.le
  have h2 := sum_ex_long hC hS (L' := P) (D₃ := []) (E₃ := []) (R' := S)
    (short_nil hC hS1) (short_nil hC hS1) ha hfav hv' h0V (fun t ht hV => by
      obtain ⟨x₁, x₃, hw', hX, hZ⟩ := hV
      obtain ⟨-, hMt, -⟩ := mem_occs.mp ht
      obtain ⟨c, hc, hf⟩ := hMt.1
      rw [hw'] at hf
      obtain ⟨e1, e3⟩ := hMv.2 x₁ x₃ t.1 t.2.2 (by simpa using hX) (by simpa using hZ) ⟨c, hc, hf⟩
      rw [hw', e1, e3, List.nil_append, List.append_nil, meas_eq hC ha hfav hv'])
  simp only [List.nil_append, List.append_nil] at h2
  have e : (w.length : ℚ) / a.length = C.n + v.length / a.length := by
    rw [hwl, Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, div_self hap.ne', mul_one]
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  linarith

theorem highDescent_of_mid (hC : C.Axioms) (hS : C.S ≤ C.τ) (hS1 : 1 ≤ C.S)
    (hn : 14 * C.τ + 9 ≤ C.n) {hi : List α → List α → Prop} (hmid : HighDescentMid C hi) :
    HighDescent C (fun A B => HighTurn C A B ∨ hi A B) := by
  intro A hA P w S c hAw hM hc hf hlt
  by_cases hmidc : w.length < (C.n + C.τ + 1) * c.length
  · obtain ⟨B, hB, hiAB, hd⟩ := hmid A hA P w S c hAw hM hc hf hlt hmidc
    exact ⟨B, hB, Or.inr hiAB, hd⟩
  · obtain ⟨a, ha, -, v, hw, hfaw, hfav, hv', hcan, hMv⟩ :=
      high_type1 hC hAw hA hM hc hf (by omega)
    refine ⟨C.can (P ++ v ++ S), hC.can_mem _, Or.inl ⟨P, w, S, a, v, hAw, hA, hM, ha, hw, rfl⟩, ?_⟩
    rw [hC.can_of_mem _ hcan, hAw]
    have hwl : w.length = C.n * a.length + v.length := by
      rw [hw, List.length_append, length_flatten_replicate]
    have h := dsum_high hC hS hS1 hM ha hfaw hwl hfav hv' hMv (by omega)
    have : (14 * C.τ + 9 : ℚ) ≤ C.n := by exact_mod_cast hn
    have : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
    linarith

theorem HighTurn.cls_eq (hC : C.Axioms) {A B : List α} (h : HighTurn C A B) :
    (QuotientGroup.mk (C.cls A) : C.G ⧸ RelR C) = QuotientGroup.mk (C.cls B) := by
  obtain ⟨L, u, R, a, v, hA, -, -, ha, hu, hB⟩ := h
  rw [QuotientGroup.eq, hB, hC.can_cls, hA, hu]
  simp only [hC.cls_append]
  have hx : C.cls (List.replicate C.n a).flatten ∈ RelR C :=
    Subgroup.subset_normalClosure ⟨a, ha, rfl⟩
  have h := (Subgroup.normalClosure_normal (s := {g | ∃ a ∈ C.Root,
    g = C.cls (List.replicate C.n a).flatten})).conj_mem _ (Subgroup.inv_mem _ hx)
    (C.cls v * C.cls R)⁻¹
  have h' : (C.cls v * C.cls R)⁻¹ * (C.cls (List.replicate C.n a).flatten)⁻¹ *
      (C.cls v * C.cls R)⁻¹⁻¹ ∈ RelR C := h
  convert h' using 1
  group

theorem cor_4_72_mid (hC : C.Axioms) (hS : C.S ≤ C.τ) (hS1 : 1 ≤ C.S) (hcl : Classif C)
    (hτ5 : 5 ≤ C.τ) (hn : 32 * C.τ + 6 ≤ C.n) {hi : List α → List α → Prop}
    (hmid : HighDescentMid C hi) {A : List α} (hA : A ∈ C.Can) :
    ∃ A', A' ∈ SCan C (lam C) ∧
      Relation.ReflTransGen (fun X Y =>
        Step C ((C.n : ℚ) / 2 + 9 * C.τ) (fun A B => HighTurn C A B ∨ hi A B) X Y ∨
        Step471 C ((C.n : ℚ) / 2 + 9 * C.τ) (lam C) X Y) A A' :=
  cor_4_72 hC hS hcl hτ5 hn (highDescent_of_mid hC hS hS1 (by omega) hmid) hA

end S47d

end BurnsideOdd
