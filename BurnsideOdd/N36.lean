import BurnsideOdd.NLow2C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace N36

open S72 S72c S72e

variable {m n τ δ : ℕ} {R : ℕ∞}

section PairCore

variable {α : Type*} {C : RankCtx α}

theorem split_right {k : ℚ} (hk : 0 ≤ k) {P Q c x : List α} (hc : c ∈ C.Root)
    (bQ : S47.Bounded C k Q) (hx : x <:+: P ++ Q) (hf : FracPower c x) :
    (x.length : ℚ) ≤ P.length + k * c.length := by
  have hcq : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have hkc : 0 ≤ k * c.length := mul_nonneg hk hcq
  have hP0 : (0 : ℚ) ≤ P.length := Nat.cast_nonneg _
  rcases S47.infix2_cases hx with h | h | ⟨x₁, x₂, rfl, h1, h2⟩
  · have l := h.length_le
    have l' : (x.length : ℚ) ≤ P.length := by exact_mod_cast l
    linarith
  · have := bQ c hc x h hf
    linarith
  · have b2 := bQ c hc x₂ h2.isInfix (S47.frac_sub hf ⟨x₁, [], by simp⟩)
    have l1 := h1.length_le
    have l1' : (x₁.length : ℚ) ≤ P.length := by exact_mod_cast l1
    rw [List.length_append, Nat.cast_add]
    linarith

theorem split_left {k : ℚ} (hk : 0 ≤ k) {P Q c x : List α} (hc : c ∈ C.Root)
    (bP : S47.Bounded C k P) (hx : x <:+: P ++ Q) (hf : FracPower c x) :
    (x.length : ℚ) ≤ Q.length + k * c.length := by
  have hcq : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have hkc : 0 ≤ k * c.length := mul_nonneg hk hcq
  have hQ0 : (0 : ℚ) ≤ Q.length := Nat.cast_nonneg _
  rcases S47.infix2_cases hx with h | h | ⟨x₁, x₂, rfl, h1, h2⟩
  · have := bP c hc x h hf
    linarith
  · have l := h.length_le
    have l' : (x.length : ℚ) ≤ Q.length := by exact_mod_cast l
    linarith
  · have b1 := bP c hc x₁ h1.isInfix (S47.frac_sub hf ⟨[], x₂, by simp⟩)
    have l2 := h2.length_le
    have l2' : (x₂.length : ℚ) ≤ Q.length := by exact_mod_cast l2
    rw [List.length_append, Nat.cast_add]
    linarith

theorem type2_pair' (hC : C.Axioms) {κ : ℚ} {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hhi : u.length < C.n * a.length)
    (hτu : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    (key : (v'.length : ℚ) + 2 * (C.S * a.length) ≤ κ * a.length)
    {kX kZ : ℚ} (hkX : 0 ≤ kX) (hXZ : kX ≤ kZ) (hkZ : kZ + C.τ + 1 ≤ κ)
    (hkX2 : kX + 2 * C.τ + 2 ≤ κ)
    (bX : S47.Bounded C kX (L' ++ D₃)) (bZ : S47.Bounded C kZ (E₃ ++ R'))
    {c w₁ w₂ x₁ x₂ : List α} (hc : c ∈ C.Root)
    (hw : w₁ ++ w₂ = (L' ++ D₃) ++ v' ++ (E₃ ++ R'))
    (h1 : x₁ <:+: w₁) (h2 : x₂ <:+: w₂) (f1 : FracPower c x₁) (f2 : FracPower c x₂) :
    ((x₁.length : ℚ) + x₂.length) ≤ (κ + kZ) * c.length := by
  have hτq : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hkZ0 : 0 ≤ kZ := le_trans hkX hXZ
  have hBd := type2_core' hC hA hmax ha hv hhi hτu T hv' key (List.suffix_refl _)
    (List.prefix_refl _) bX bZ
  have hM : max κ (max (kX + C.τ + 1) (kZ + C.τ + 1)) = κ :=
    max_eq_left (max_le (by linarith) hkZ)
  rw [hM] at hBd
  have hcl := S47.root_pos hC hc
  have hcq : (0 : ℚ) < c.length := by exact_mod_cast hcl
  have p0 : (0 : ℚ) ≤ C.τ * c.length := mul_nonneg hτq hcq.le
  have p1 : (0 : ℚ) ≤ kZ * c.length := mul_nonneg hkZ0 hcq.le
  have p2 : kX * (c.length : ℚ) ≤ kZ * c.length := mul_le_mul_of_nonneg_right hXZ hcq.le
  have pk : (kZ + C.τ + 1) * (c.length : ℚ) ≤ κ * c.length := mul_le_mul_of_nonneg_right hkZ hcq.le
  have e0 : (κ + kZ) * (c.length : ℚ) = κ * c.length + kZ * c.length := by ring
  have pk2 : (kX + 2 * C.τ + 2) * (c.length : ℚ) ≤ κ * c.length :=
    mul_le_mul_of_nonneg_right hkX2 hcq.le
  have e3 : (kX + 2 * C.τ + 2) * (c.length : ℚ) =
      kX * c.length + 2 * (C.τ * c.length) + 2 * c.length := by ring
  have e1 : (kZ + C.τ + 1) * (c.length : ℚ) = kZ * c.length + C.τ * c.length + c.length := by
    ring
  have e2 : (kX + C.τ + 1) * (c.length : ℚ) = kX * c.length + C.τ * c.length + c.length := by
    ring
  have hB1 : x₁ <:+: (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    rw [← hw]; exact h1.trans ⟨[], w₂, by simp⟩
  have hB2 : x₂ <:+: (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    rw [← hw]; exact h2.trans ⟨w₁, [], by simp⟩
  have a1 := hBd c hc x₁ hB1 f1
  have a2 := hBd c hc x₂ hB2 f2
  have hw' : w₁ ++ w₂ = (L' ++ D₃) ++ (v' ++ (E₃ ++ R')) := by rw [hw, List.append_assoc]
  rcases List.append_eq_append_iff.mp hw' with ⟨a', hX, -⟩ | ⟨c', hw1, hX'⟩
  ·
    have b1 := bX c hc x₁ (h1.trans ⟨[], a', by rw [hX]; simp⟩) f1
    linarith
  rcases List.append_eq_append_iff.mp hX' with ⟨a'', hc', hZ⟩ | ⟨c'', hv12, hw2⟩
  ·
    have b2 := bZ c hc x₂ (h2.trans ⟨a'', [], by rw [hZ]; simp⟩) f2
    linarith
  have hx1 : x₁ <:+: (L' ++ D₃) ++ c' := by rw [← hw1]; exact h1
  have hx2 : x₂ <:+: c'' ++ (E₃ ++ R') := by rw [← hw2]; exact h2
  have hvl : v'.length = c'.length + c''.length := by rw [hv12, List.length_append]
  have hvlq : (v'.length : ℚ) = c'.length + c''.length := by exact_mod_cast hvl
  have s1 := split_left hkX hc bX hx1 f1
  have s2 := split_right hkZ0 hc bZ hx2 f2
  rcases half_left hC hA hmax ha hv hhi hτu T hv' hkX bX hv12 hc hx1 f1 with
    ⟨hca, l1⟩ | l1 <;>
  rcases half_right hC hA hmax ha hv hhi hτu T hv' hkZ0 bZ hv12 hc hx2 f2 with
    ⟨hca', l2⟩ | l2
  ·
    have hq : ((x₁.length + x₂.length : ℕ) : ℚ) ≤
        ((c'.length + c''.length : ℕ) : ℚ) + 2 * (C.S * a.length) := by
      push_cast
      have : x₁.length + x₂.length ≤ c'.length + c''.length + 2 * (C.S * a.length) := by omega
      exact_mod_cast this
    rw [← hvl] at hq
    push_cast at hq
    have hac : (a.length : ℚ) = c.length := by exact_mod_cast hca.symm
    rw [hac] at key hq
    linarith
  ·
    have hq : (x₁.length : ℚ) ≤ c'.length + C.S * a.length := by
      have : x₁.length ≤ c'.length + C.S * a.length := by omega
      exact_mod_cast this
    have hac : (a.length : ℚ) = c.length := by exact_mod_cast hca.symm
    rw [hac] at key hq
    have p3 : (0 : ℚ) ≤ C.S * c.length := mul_nonneg (Nat.cast_nonneg _) hcq.le
    linarith
  ·
    have hq : (x₂.length : ℚ) ≤ c''.length + C.S * a.length := by
      have : x₂.length ≤ c''.length + C.S * a.length := by omega
      exact_mod_cast this
    have hac : (a.length : ℚ) = c.length := by exact_mod_cast hca'.symm
    rw [hac] at key hq
    have p3 : (0 : ℚ) ≤ C.S * c.length := mul_nonneg (Nat.cast_nonneg _) hcq.le
    linarith
  · linarith

end PairCore

end N36

end BurnsideOdd
