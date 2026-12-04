import BurnsideOdd.Assembly

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace N34

open Classical S47 S47h S47i Seam69

variable {α : Type*} {C : RankCtx α}

theorem cut_anchorP {L w S A' F₁ x₀ b : List α} (hb : b ∈ C.Root) (hfw : FracPower b w)
    (hX : L ++ w ++ S = A' ++ (F₁ ++ x₀)) (hF : Short C C.S F₁) (hx₀ : x₀.length ≤ 1)
    (hw : C.S * b.length + 1 < w.length) :
    ∃ w₂ w₃ T, w = w₂ ++ w₃ ∧ A' = L ++ w₂ ++ T ∧ w₃.length ≤ C.S * b.length + 1 ∧
      T <+: S := by
  have bound : ∀ y, y <:+: F₁ ++ x₀ → y <:+: w → y.length ≤ C.S * b.length + 1 := by
    intro y hy hyw
    rcases infix2_cases hy with h | h | ⟨y₁, y₂, rfl, h1, h2⟩
    · have := hF b hb y h (frac_sub hfw hyw); omega
    · have := h.length_le; omega
    · have := hF b hb y₁ h1.isInfix (frac_sub hfw
        (List.IsInfix.trans (⟨[], y₂, by simp⟩ : y₁ <:+: y₁ ++ y₂) hyw))
      have := h2.length_le
      simp only [List.length_append]
      omega
  rcases List.append_eq_append_iff.mp hX with ⟨a', hA', hS⟩ | ⟨c', hLw, hQ⟩
  · exact ⟨w, [], a', by simp, hA', by simp, ⟨F₁ ++ x₀, hS.symm⟩⟩
  · have hc' : c' <+: F₁ ++ x₀ := ⟨S, hQ.symm⟩
    rcases List.append_eq_append_iff.mp hLw with ⟨a'', hA', hw'⟩ | ⟨c'', -, hc⟩
    · exact ⟨a'', c', [], hw', by rw [hA', List.append_nil],
        bound c' hc'.isInfix ⟨a'', [], by rw [hw', List.append_nil]⟩, ⟨S, by simp⟩⟩
    · exfalso
      have := bound w (List.IsInfix.trans (⟨c'', [], by rw [List.append_nil, hc]⟩ : w <:+: c')
        hc'.isInfix)
        (List.infix_refl _)
      omega

theorem transportP (hC : C.Axioms) (hn : 1 ≤ C.n) (hMid : IH10I C) {X X' L w S b v : List α}
    {x : α} (t : TurnG C X X' L w S b v) (hx : [x] ∈ C.Can)
    (hw : (C.τ + C.S + 2) * b.length ≤ w.length) :
    ∃ P₀ x' w₂ z S₀ T F₃ D' b' v',
      TurnG C (C.can (X ++ [x])) (C.can (X' ++ [x])) P₀ (x' ++ w₂ ++ z) S₀ b' v' ∧
      b'.length = b.length ∧ L = P₀ ++ x' ∧ T ++ F₃ ++ D' = z ++ S₀ ∧ T <+: S ∧
      Short C C.S F₃ ∧ D'.length ≤ 1 := by
  have hbl := root_pos hC t.root
  obtain ⟨x₀, A', F₁, F₂, F₃, D', tri, hXd, hxd, hcan⟩ := hMid X [x] t.can hx
  have hlx := congrArg List.length hxd
  simp only [List.length_append, List.length_singleton, winv_length] at hlx
  have hx₀ : x₀.length ≤ 1 := by omega
  have hD' : D'.length ≤ 1 := by omega
  have hF : Short C C.S F₁ := side_short hC ⟨F₁, F₂, F₃, tri, Or.inl rfl⟩
  have hF₃ : Short C C.S F₃ := side_short hC ⟨F₁, F₂, F₃, tri, Or.inr (Or.inr rfl)⟩
  have hfw := compl_fracPower t.compl
  have hX : L ++ w ++ S = A' ++ (F₁ ++ x₀) := by rw [← t.hA, hXd, List.append_assoc]
  have e1 : (C.τ + C.S + 2) * b.length = C.τ * b.length + C.S * b.length + 2 * b.length := by
    ring
  obtain ⟨w₂, w₃, T, hw23, hA', hw₃, hTS⟩ := cut_anchorP t.root hfw hX hF hx₀ (by omega)
  have hl23 := congrArg List.length hw23
  simp only [List.length_append] at hl23
  have hw₂ : (C.τ + 1) * b.length ≤ w₂.length := by
    have e2 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
    omega
  have hY : C.can (X ++ [x]) = L ++ w₂ ++ (T ++ F₃ ++ D') := by
    rw [hcan, hA']; simp only [List.append_assoc]
  obtain ⟨P₀, x', z, S₀, b', v', hP₀, hR₀, t', hb'⟩ :=
    corr_occ hC hY (hC.can_mem _) t.root (frac_sub hfw ⟨[], w₃, by rw [hw23]; simp⟩) hw₂
  have hres : C.can (P₀ ++ v' ++ S₀) = C.can (X' ++ [x]) := by
    apply hC.can_eq_of_cls
    have ebl : b.length ≤ (C.τ + 1) * b.length := Nat.le_mul_of_pos_left _ (by omega)
    have c1 := cls_turn_anchor hC hn t' rfl (show b'.length ≤ w₂.length by rw [hb']; omega)
    have c2 := cls_turn_anchor hC hn t (u₁ := []) (u₂ := w₂) (u₃ := w₃)
      (by rw [hw23]; simp) (by omega)
    rw [hC.can_cls] at c1
    rw [c1, hb', hP₀.symm, hC.can_cls,
      show C.cls (X ++ [x]) = C.cls X * C.cls [x] from hC.cls_append _ _,
      show C.cls (X' ++ [x]) = C.cls X' * C.cls [x] from hC.cls_append _ _, c2]
    simp only [List.append_nil]
    group
  exact ⟨P₀, x', w₂, z, S₀, T, F₃, D', b', v', by rw [← hres]; exact t', hb', hP₀, hR₀, hTS,
    hF₃, hD'⟩

theorem len_le_short_tail {k : ℕ} {F D Z c : List α} (hF : Short C k F) (hD : D.length ≤ 1)
    (hc : c ∈ C.Root) (hZ : Z <:+: F ++ D) (hf : FracPower c Z) : Z.length ≤ k * c.length := by
  have h0 : 0 < k * c.length := by
    have := hF c hc [] List.nil_infix ⟨0, List.nil_infix⟩
    simpa using this
  rcases infix2_cases hZ with h | h | ⟨Z₁, Z₂, rfl, h1, h2⟩
  · exact (hF c hc Z h hf).le
  · have := h.length_le; omega
  · have := hF c hc Z₁ h1.isInfix (frac_sub hf ⟨[], Z₂, by simp⟩)
    have := h2.length_le
    simp only [List.length_append]
    omega

open RankR Ind

variable {m n τ k : ℕ}

end N34

end BurnsideOdd
