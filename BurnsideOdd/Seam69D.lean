import BurnsideOdd.Seam69C

namespace BurnsideOdd

namespace Seam69

open Classical S47 S47h S47i

variable {α : Type*} {C : RankCtx α}

theorem AnchorL.mono {k₁ k₂ k₁' k₂' : ℕ} {X Y Z L u a P w b : List α}
    (h : AnchorL k₁ k₂ X Y Z L u a P w b) (h1 : k₁ ≤ k₁') (h2 : k₂ ≤ k₂') :
    AnchorL k₁' k₂' X Y Z L u a P w b := by
  obtain ⟨u₁, u₂, u₃, w₁, w₂, w₃, M₀, R₀, Yp, Zs, e1, e2, e3, e4, e5, e6, l1, l2⟩ := h
  refine ⟨u₁, u₂, u₃, w₁, w₂, w₃, M₀, R₀, Yp, Zs, e1, e2, e3, e4, e5, e6, ?_, ?_⟩
  · have := Nat.mul_le_mul_right a.length h1; omega
  · have := Nat.mul_le_mul_right b.length h2; omega

theorem two_occ (hC : C.Axioms) {X L u R P w S a b : List α}
    (hX1 : X = L ++ u ++ R) (hX2 : X = P ++ w ++ S) (hlt : L.length < P.length)
    (mu : C.MaxOcc L u R) (mw : C.MaxOcc P w S) (ha : a ∈ C.Root) (hfa : FracPower a u)
    (hb : b ∈ C.Root) (hfb : FracPower b w) :
    ∃ y c q M, u = y ++ c ∧ w = c ++ q ∧ P = L ++ y ++ M ∧ R = M ++ q ++ S ∧
      c.length < (C.τ + 1) * a.length ∧ c.length < (C.τ + 1) * b.length := by
  have hal := root_pos hC ha
  have hbl := root_pos hC hb
  have hτ := hC.tau_pos ha
  have hpa : 0 < (C.τ + 1) * a.length := Nat.mul_pos (by omega) hal
  have hpb : 0 < (C.τ + 1) * b.length := Nat.mul_pos (by omega) hbl
  have e : L ++ (u ++ R) = P ++ (w ++ S) := by
    rw [← List.append_assoc, ← hX1, hX2, List.append_assoc]
  rcases List.append_eq_append_iff.mp e with ⟨y₀, hP, he⟩ | ⟨c₀, hL, -⟩
  · have hy₀ : y₀ ≠ [] := by
      intro h0; rw [h0, List.append_nil] at hP; rw [hP] at hlt; omega
    rcases List.append_eq_append_iff.mp he with ⟨a'', h1, h2⟩ | ⟨c', h1, h2⟩
    · exact ⟨u, [], w, a'', by simp, by simp, by rw [hP, h1, List.append_assoc],
        by rw [h2, List.append_assoc], by simpa using hpa, by simpa using hpb⟩
    · rcases List.append_eq_append_iff.mp h2 with ⟨a₃, h3, h4⟩ | ⟨c₃, h3, h4⟩
      · exfalso
        have := (mw.2 y₀ a₃ L R hP h4 ⟨a, ha, by rw [List.append_assoc, ← h3, ← h1]; exact hfa⟩).1
        exact hy₀ this
      · have hc₃ : c₃ ≠ [] := by
          intro h0
          rw [h0, List.append_nil] at h3
          have := (mw.2 y₀ [] L S hP (by simp) ⟨a, ha, by
            rw [List.append_nil, h3, ← h1]; exact hfa⟩).1
          exact hy₀ this
        have hmax : C.MaxOcc L (y₀ ++ c') (c₃ ++ S) := by rw [← h1, ← h4]; exact mu
        obtain ⟨-, hov⟩ := hC.overlap_lt hmax hc₃ ha (by rw [← h1]; exact hfa) hb
          (by rw [← h3]; exact hfb)
        have m1 : (C.τ + 1) * min a.length b.length ≤ (C.τ + 1) * a.length :=
          Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
        have m2 : (C.τ + 1) * min a.length b.length ≤ (C.τ + 1) * b.length :=
          Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
        exact ⟨y₀, c', c₃, [], h1, h3, by rw [hP, List.append_nil], by rw [h4, List.nil_append],
          by omega, by omega⟩
  · exfalso
    have := congrArg List.length hL
    simp only [List.length_append] at this
    omega

theorem anchor_of_cuts_left {X Y Z L u R P w S a b y c q M T₂ R₁ Yp' P₁ T₁ Zs' : List α}
    {k₁ k₂ : ℕ} (hX2 : X = P ++ w ++ S)
    (hu : u = y ++ c) (hw : w = c ++ q) (hP : P = L ++ y ++ M) (hR : R = M ++ q ++ S)
    (hca : c.length < (C.τ + 1) * a.length) (hcb : c.length < (C.τ + 1) * b.length)
    (hfa : FracPower a u) (hfb : FracPower b w) (ha : a ∈ C.Root) (hb : b ∈ C.Root)
    (hR₁ : R = T₂ ++ R₁) (hY : Y = Yp' ++ R₁) (sT₂ : Short C k₂ T₂)
    (hP₁ : P = P₁ ++ T₁) (hZ : Z = P₁ ++ Zs') (sT₁ : Short C k₁ T₁)
    (hlu : (C.τ + 1 + k₁) * a.length ≤ u.length) (hlw : (C.τ + 1 + k₂) * b.length ≤ w.length) :
    AnchorL (C.τ + 1 + k₁) (C.τ + 1 + k₂) X Y Z L u a P w b := by
  have hlw' := congrArg List.length hw
  have hlu' := congrArg List.length hu
  simp only [List.length_append] at hlw' hlu'
  have e1 : (C.τ + 1 + k₂) * b.length = (C.τ + 1) * b.length + k₂ * b.length := by ring
  have e2 : (C.τ + 1 + k₁) * a.length = (C.τ + 1) * a.length + k₁ * a.length := by ring
  obtain ⟨w₁, w₂, G, hw12, hR₁', hlw2⟩ : ∃ w₁ w₂ G, w = w₁ ++ w₂ ∧ R₁ = G ++ w₂ ++ S ∧
      w.length < w₂.length + (C.τ + 1 + k₂) * b.length := by
    have e : (M ++ q) ++ S = T₂ ++ R₁ := by rw [← hR, hR₁]
    rcases List.append_eq_append_iff.mp e with ⟨a', hT, -⟩ | ⟨c', hMq, hR₁c⟩
    · exfalso
      have := sT₂ b hb q ⟨M, a', by rw [hT]⟩ (frac_sub hfb ⟨c, [], by rw [hw, List.append_nil]⟩)
      omega
    · rcases List.append_eq_append_iff.mp hMq with ⟨a'', hT, hq⟩ | ⟨c'', hM, hc'⟩
      · have := sT₂ b hb a'' ⟨M, [], by rw [hT, List.append_nil]⟩
          (frac_sub hfb ⟨c, c', by rw [hw, hq, List.append_assoc]⟩)
        have hlq := congrArg List.length hq
        simp only [List.length_append] at hlq
        refine ⟨c ++ a'', c', [], by rw [hw, hq, List.append_assoc], by rw [hR₁c, List.nil_append],
          ?_⟩
        omega
      · refine ⟨c, q, c'', hw, by rw [hR₁c, hc', List.append_assoc], ?_⟩
        omega
  obtain ⟨u₂, u₃, H, hu23, hP₁', hlu2⟩ : ∃ u₂ u₃ H, u = u₂ ++ u₃ ∧ P₁ = L ++ u₂ ++ H ∧
      u.length < u₂.length + (C.τ + 1 + k₁) * a.length := by
    have e : L ++ (y ++ M) = P₁ ++ T₁ := by rw [← List.append_assoc, ← hP, hP₁]
    rcases List.append_eq_append_iff.mp e with ⟨a', hP₁e, hyM⟩ | ⟨c', -, hT⟩
    · rcases List.append_eq_append_iff.mp hyM with ⟨a'', ha', -⟩ | ⟨c'', hy, hT⟩
      · exact ⟨y, c, a'', hu, by rw [hP₁e, ha', List.append_assoc], by omega⟩
      · have := sT₁ a ha c'' ⟨[], M, by rw [hT, List.nil_append]⟩
          (frac_sub hfa ⟨a', c, by rw [hu, hy, List.append_assoc]⟩)
        have hly := congrArg List.length hy
        simp only [List.length_append] at hly
        refine ⟨a', c'' ++ c, [], by rw [hu, hy, List.append_assoc], by rw [hP₁e, List.append_nil],
          ?_⟩
        omega
    · exfalso
      have := sT₁ a ha y ⟨c', M, by rw [hT, List.append_assoc]⟩
        (frac_sub hfa ⟨[], c, by rw [hu, List.nil_append]⟩)
      omega
  refine ⟨[], u₂, u₃, w₁, w₂, [], H ++ T₁ ++ w₁, S, Yp' ++ G, H ++ Zs', by simp [hu23],
    by simp [hw12], ?_, ?_, ?_, ?_, hlu2, hlw2⟩
  · rw [hX2, hP₁, hP₁', hw12]; simp only [List.append_assoc, List.nil_append]
  · rw [hP₁, hP₁']; simp only [List.append_assoc, List.nil_append]
  · rw [hY, hR₁']; simp only [List.append_assoc]
  · rw [hZ, hP₁']; simp only [List.append_assoc, List.nil_append]

def CutsOf (C : RankCtx α) (k : ℕ) (P S Z : List α) : Prop :=
  ∃ P₁ T₁ T₂ S₁ M, P = P₁ ++ T₁ ∧ S = T₂ ++ S₁ ∧ Z = P₁ ++ M ++ S₁ ∧ Short C k T₁ ∧ Short C k T₂

open RankR Ind

variable {m n τ k : ℕ}

end Seam69

end BurnsideOdd
