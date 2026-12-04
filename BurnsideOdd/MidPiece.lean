import BurnsideOdd.GapSeam

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

theorem count_arith {P y w b₁ b₂ b₃ L : ℕ} (hwy : w ≤ y) (hin : b₁ = b₂ ∨ b₃ = L)
    (hP : P + 3 * y + w ≤ L)
    (hs : ∀ i, i ≤ 3 → ¬ (P + i * y + w ≤ b₁) ∧ ¬ (b₁ ≤ P + i * y ∧ P + i * y + w ≤ b₂) ∧
      ¬ (b₃ ≤ P + i * y))
    (hρ : ∀ i, i ≤ 2 → ¬ (b₂ ≤ P + i * y ∧ P + i * y + y + w ≤ b₃)) : False := by
  have e0 := hs 0 (by omega)
  have e1 := hs 1 (by omega)
  have e2 := hs 2 (by omega)
  have e3 := hs 3 (by omega)
  have r0 := hρ 0 (by omega)
  have r1 := hρ 1 (by omega)
  have r2 := hρ 2 (by omega)
  omega

section Words

variable {α : Type*}

theorem infix_of_pos {M A B C U w V : List α} (hM : M = A ++ B ++ C) (hM' : M = U ++ w ++ V)
    (h1 : A.length ≤ U.length) (h2 : U.length + w.length ≤ A.length + B.length) : w <:+: B := by
  have e1 : M.drop U.length = w ++ V := by rw [hM', List.append_assoc, List.drop_left]
  have e2 : M.drop U.length = B.drop (U.length - A.length) ++ C := by
    have e : M.drop U.length = (M.drop A.length).drop (U.length - A.length) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [e, hM, List.append_assoc, List.drop_left, List.drop_append_of_le_length (by omega)]
  have h3 : w <+: B.drop (U.length - A.length) ++ C := by
    rw [← e2, e1]
    exact List.prefix_append _ _
  have hp : w <+: B.drop (U.length - A.length) :=
    List.prefix_of_prefix_length_le h3 (List.prefix_append _ _) (by rw [List.length_drop]; omega)
  exact hp.isInfix.trans (List.drop_suffix _ _).isInfix

theorem pat_zero (Y w₀ : List α) : Pat Y w₀ 0 = w₀ := by simp [Pat, pw]

theorem pat_one (Y w₀ : List α) : Pat Y w₀ 1 = Y ++ w₀ := by simp [Pat, pw]

theorem length_pat (Y w₀ : List α) (j : ℕ) : (Pat Y w₀ j).length = j * Y.length + w₀.length := by
  simp [Pat]

theorem pat_split {Y w₀ X₁ : List α} (hY : Y = w₀ ++ X₁) {i j K : ℕ} (h : i + j ≤ K) :
    ∃ R, Pat Y w₀ K = pw Y i ++ Pat Y w₀ j ++ R := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Pat
  cases d with
  | zero => exact ⟨[], by rw [Nat.add_zero, pw_add Y i j]; simp⟩
  | succ d =>
    refine ⟨X₁ ++ pw Y d ++ w₀, ?_⟩
    rw [pw_add Y (i + j) (d + 1), pw_add Y i j, pw_succ]
    subst hY
    simp [List.append_assoc]

end Words

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem midPieceBudget_holds (hC : (RankR.ctxR T).Axioms) (hτ : 1 ≤ τ) : MidPieceBudget T := by
  intro M hM V hV a₀ a₁ X₁ kr mm hR F hF hPF
  obtain ⟨s₁, s₂, ρ, s₃, r, hMe, h23, hs₁, hs₂, hs₃, hr, hρ⟩ := hM
  obtain ⟨ha, -, hmm, hY, -⟩ := hR
  obtain ⟨U, V', hUV⟩ := hPF.trans hF
  generalize hYg : V.rotate kr = Y at hUV hY
  generalize hag : a₀ ++ a₁ = a at hUV hY ha
  generalize hwg : pw a mm ++ a₀ = w₀ at hUV hY
  have hapos : 0 < a.length := (hC.root_primitive a ha).length_pos
  have hpow : pw a τ <:+: w₀ := by
    have e : pw a mm = pw a τ ++ pw a (mm - τ) := by
      rw [← pw_add]
      congr 1
      omega
    refine ⟨[], pw a (mm - τ) ++ a₀, ?_⟩
    rw [← hwg, e]
    simp
  have hwY : w₀ <:+: Y := by rw [hY]; exact List.infix_append_left
  have hwlen : τ * a.length ≤ w₀.length := by
    have := hpow.length_le
    rwa [length_pw] at this
  have hwpos : 0 < w₀.length := lt_of_lt_of_le (Nat.mul_pos (by omega) hapos) hwlen
  have hwy : w₀.length ≤ Y.length := hwY.length_le
  have side : ∀ S, P719a.SideBitC (RankR.ctxR T) S → ¬ w₀ <:+: S := by
    intro S hS h
    rcases hS with rfl | ⟨D, hD, hSD⟩
    · have := h.length_le
      simp only [List.length_nil] at this
      omega
    · exact side_noPow T hC hD hSD ha (hpow.trans h)
  have hYprim : Primitive Y := hYg ▸ S71.primitive_rotate hV.1 kr
  have hYnr : Y ∉ (RankR.ctxR T).Root := by
    intro hYR
    apply hV.2.2.2
    rw [← RankR.mem_root]
    rw [S71b.rotate_back hV.1.length_pos hYg.symm]
    exact hC.root_rotate Y hYR _
  have two : ¬ (Y ++ w₀) <:+: ρ := by
    intro h
    have hpr : FracPower r (Y ++ w₀) := S71.fracPower_infix hρ h
    have hpY : FracPower Y (Y ++ w₀) := by
      refine ⟨2, [], X₁, ?_⟩
      simp only [List.nil_append, List.append_assoc]
      rw [← hY]
      simp
    have hak : (List.replicate (RankR.ctxR T).τ a).flatten <:+: Y.rotate 0 := by
      rw [List.rotate_zero]
      exact hpow.trans hwY
    have hlt := S71b.frac_window_lt hC hYprim hYnr ha hak hr hpY hpr
    rw [List.length_append, RankR.ctxR_τ] at hlt
    omega
  have occ : ∀ i j, i + j ≤ 3 → ∃ U' V'', M = U' ++ Pat Y w₀ j ++ V'' ∧
      U'.length = U.length + i * Y.length := by
    intro i j hij
    obtain ⟨R, hR⟩ := pat_split hY hij
    refine ⟨U ++ pw Y i, R ++ V', ?_, by simp⟩
    rw [← hUV, hR]
    simp [List.append_assoc]
  have hL := congrArg List.length hUV
  rw [hMe] at hL
  simp only [List.length_append, length_pat] at hL
  apply count_arith (P := U.length) (y := Y.length) (w := w₀.length) (b₁ := s₁.length)
    (b₂ := s₁.length + s₂.length) (b₃ := s₁.length + s₂.length + ρ.length)
    (L := s₁.length + s₂.length + ρ.length + s₃.length) hwy
  · rcases h23 with rfl | rfl
    · left; simp
    · right; simp
  · omega
  · intro i hi
    obtain ⟨U', V'', hM', hU'⟩ := occ i 0 (by omega)
    rw [pat_zero] at hM'
    have hiy := Nat.mul_le_mul_right Y.length hi
    refine ⟨fun h => side s₁ hs₁ ?_, fun h => side s₂ hs₂ ?_, fun h => side s₃ hs₃ ?_⟩
    · exact infix_of_pos (A := []) (C := s₂ ++ ρ ++ s₃) (by rw [hMe]; simp) hM' (by simp)
        (by simp; omega)
    · exact infix_of_pos (A := s₁) (C := ρ ++ s₃) (by rw [hMe]; simp) hM' (by omega)
        (by omega)
    · exact infix_of_pos (A := s₁ ++ s₂ ++ ρ) (C := []) (by rw [hMe]; simp) hM'
        (by simp; omega) (by simp; omega)
  · intro i hi h
    obtain ⟨U', V'', hM', hU'⟩ := occ i 1 (by omega)
    rw [pat_one] at hM'
    apply two
    exact infix_of_pos (A := s₁ ++ s₂) (C := s₃) (by rw [hMe]) hM' (by simp; omega)
      (by simp; omega)

end GapMid

end BurnsideOdd
