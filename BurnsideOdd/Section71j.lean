import BurnsideOdd.Section71i

namespace BurnsideOdd

namespace S71c

section Cut

variable {α : Type*}

theorem split_pow_aux {Y : List α} {G : ℕ → List α} {i₀ : ℕ}
    (h : ∀ i, i₀ ≤ i → G (i + 1) = Y ++ G i) :
    ∀ t, G (i₀ + t) = (List.replicate t Y).flatten ++ G i₀ := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega, h _ (by omega), ih, List.replicate_succ,
      List.flatten_cons, List.append_assoc]

theorem shape_of_split {W F G : ℕ → List α} {j₀ N₂ : ℕ}
    (h : ∀ i j, j₀ ≤ i → j₀ ≤ j → N₂ ≤ i + j → W (i + j) = F j ++ G i) :
    ∃ (γ N₃ : ℕ) (Lt Rt Y : List α), ∀ N, N₃ ≤ N →
      W N = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt := by
  set i₀ := max j₀ N₂ with hi₀
  have key : ∀ i, i₀ ≤ i → F (j₀ + 1) ++ G i = F j₀ ++ G (i + 1) := by
    intro i hi
    have e1 := h i (j₀ + 1) (by omega) (by omega) (by omega)
    have e2 := h (i + 1) j₀ (by omega) le_rfl (by omega)
    rw [show i + (j₀ + 1) = i + 1 + j₀ by omega] at e1
    rw [← e1, ← e2]
  rcases le_or_gt (F j₀).length (F (j₀ + 1)).length with hl | hl
  ·
    obtain ⟨Y, hY⟩ : F j₀ <+: F (j₀ + 1) := by
      have e := key i₀ le_rfl
      have p1 : F (j₀ + 1) <+: F j₀ ++ G (i₀ + 1) := ⟨G i₀, e⟩
      have p2 : F j₀ <+: F j₀ ++ G (i₀ + 1) := List.prefix_append _ _
      exact List.prefix_of_prefix_length_le p2 p1 hl
    have hG : ∀ i, i₀ ≤ i → G (i + 1) = Y ++ G i := by
      intro i hi
      have := key i hi
      rw [← hY, List.append_assoc] at this
      exact (List.append_cancel_left this).symm
    have hpow := split_pow_aux hG
    refine ⟨i₀ + j₀, i₀ + j₀, F j₀, G i₀, Y, fun N hN => ?_⟩
    have e := h (N - j₀) j₀ (by omega) le_rfl (by omega)
    rw [show N - j₀ + j₀ = N by omega] at e
    rw [e, show N - j₀ = i₀ + (N - (i₀ + j₀)) by omega, hpow, List.append_assoc]
  ·
    exfalso
    obtain ⟨Z, hZ⟩ : F (j₀ + 1) <+: F j₀ := by
      have e := key i₀ le_rfl
      have p1 : F (j₀ + 1) <+: F j₀ ++ G (i₀ + 1) := ⟨G i₀, e⟩
      have p2 : F j₀ <+: F j₀ ++ G (i₀ + 1) := List.prefix_append _ _
      exact List.prefix_of_prefix_length_le p1 p2 hl.le
    have hZl : 0 < Z.length := by
      have := congrArg List.length hZ
      simp only [List.length_append] at this
      omega
    have hG : ∀ i, i₀ ≤ i → G i = Z ++ G (i + 1) := by
      intro i hi
      have := key i hi
      rw [← hZ, List.append_assoc] at this
      exact List.append_cancel_left this
    have hlen : ∀ t, (G (i₀ + t)).length + t * Z.length = (G i₀).length := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have e := congrArg List.length (hG (i₀ + t) (by omega))
        simp only [List.length_append] at e
        rw [show i₀ + (t + 1) = i₀ + t + 1 by omega]
        have : (t + 1) * Z.length = t * Z.length + Z.length := by ring
        omega
    have := hlen ((G i₀).length + 1)
    have h2 : ((G i₀).length + 1) * Z.length ≥ (G i₀).length + 1 :=
      Nat.le_mul_of_pos_right _ hZl
    omega

end Cut

end S71c

end BurnsideOdd
