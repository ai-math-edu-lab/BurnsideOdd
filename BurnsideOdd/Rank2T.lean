import BurnsideOdd.Rank2S
import BurnsideOdd.IH13C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open S71 S71b S71c L510 RankR Final

section Generic

variable {α : Type*} {C : RankCtx α} {θ : ℕ} {lam m : ℕ → ℕ} {lo hi : ℕ} {X : List α}
  {tieW : List α → ℕ → Bool} {Bd : List α → List α → Prop}

theorem caseP8B (hC : C.Axioms) (hcom : CommonLt2 C θ X) (hXl : 0 < X.length) (NB : Named8 C θ lam m lo hi X tieW)
    {W W' Lw Rw Rw' : List α} {S S' a j : ℕ} {u : List α}
    (hW : W = Lw ++ (List.replicate S X).flatten ++ Rw)
    (hW' : W' = Lw ++ (List.replicate S' X).flatten ++ Rw')
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hj : a ≤ Lw.length + j * X.length) (hjS : j + 8 ≤ S) (hjS' : j + 8 ≤ S') :
    OccAt C θ W' a u ∧
      (a ∈ C.canCfgW θ lam m (tieW W) W ↔ a ∈ C.canCfgW θ lam m (tieW W') W') := by
  have hWl := pow_len hW
  have hW'l := pow_len hW'
  have h8 : (j + 8) * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hjS
  have h8' : (j + 8) * X.length ≤ S' * X.length := Nat.mul_le_mul_right _ hjS'
  have e8 : (j + 8) * X.length = j * X.length + 8 * X.length := by ring
  have hend : a + u.length < Lw.length + j * X.length + 2 * X.length := by
    by_contra hc
    have := hcom _ _ _ _ _ (max a Lw.length)
      (Lw.length + j * X.length + 2 * X.length) _ hW ho (le_max_left _ _) (le_max_right _ _)
      (by omega) (by omega) (by omega)
    omega
  set e := Lw.length + (j + 8) * X.length with he
  have hw : win W 0 (e - 0) = win W' 0 (e - 0) := by
    simp only [Nat.sub_zero]
    unfold win
    simp only [List.drop_zero]
    rw [he, pow_take hW hjS, pow_take hW' hjS']
  have hX8 : win W (Lw.length + j * X.length) (8 * X.length) = (List.replicate 8 X).flatten :=
    pow_win hW (by omega)
  have ho' := ho.transfer hw (Nat.zero_le _) (by omega) (by omega) (by omega)
    (by rcases Nat.eq_zero_or_pos a with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h) (Or.inl (by omega))
  simp only [Nat.zero_add, Nat.sub_zero] at ho'
  refine ⟨ho', ?_⟩
  have := decide_eqB8 hC NB.std0 NB.can_inv NB.tri_inv NB.right8 NB.left8 NB.tie NB.thinR
    NB.thinL H H' ho hw (Nat.zero_le _) (by omega) (by omega) (by omega)
    (by rcases Nat.eq_zero_or_pos a with h | h
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl h) (Or.inl (by omega)) hmeas (Or.inl ⟨rfl, rfl⟩)
    (Or.inr ⟨Lw.length + j * X.length, hj, Nat.zero_le _, by omega, hX8⟩)
    (Or.inr (Or.inr ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
  simpa using this

theorem caseS8B (hC : C.Axioms) (hcom : CommonLt2 C θ X) (hXl : 0 < X.length) (NB : Named8 C θ lam m lo hi X tieW)
    {W W' Lw Lw' Rw : List α} {S S' a j' : ℕ} {u : List α}
    (hW : W = Lw ++ (List.replicate S X).flatten ++ Rw)
    (hW' : W' = Lw' ++ (List.replicate S' X).flatten ++ Rw)
    (H : C.WordHyp θ W) (H' : C.WordHyp θ W') (ho : OccAt C θ W a u)
    (hmeas : ∃ b ∈ C.Root, FracPower b u ∧ lo * b.length < 2 * u.length ∧
      2 * u.length < hi * b.length)
    (hj'1 : Lw.length + j' * X.length ≤ a + u.length) (hj'8 : 8 ≤ j') (hj'S : j' ≤ S)
    (hS' : S - j' + 8 ≤ S') :
    OccAt C θ W' (Lw'.length + (S' - (S - j' + 8)) * X.length +
        (a - (Lw.length + (j' - 8) * X.length))) u ∧
      (a ∈ C.canCfgW θ lam m (tieW W) W ↔ Lw'.length + (S' - (S - j' + 8)) * X.length +
        (a - (Lw.length + (j' - 8) * X.length)) ∈ C.canCfgW θ lam m (tieW W') W') := by
  have hWl := pow_len hW
  have hW'l := pow_len hW'
  set s := Lw.length + (j' - 8) * X.length with hs
  set s' := Lw'.length + (S' - (S - j' + 8)) * X.length with hs'
  have ej : j' * X.length = (j' - 8) * X.length + 8 * X.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hj'8]
  have hSl : S * X.length = (j' - 8) * X.length + (S - j' + 8) * X.length := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hS'l : S' * X.length = (S' - (S - j' + 8)) * X.length + (S - j' + 8) * X.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hS']
  have hst : s < a := by
    by_contra hc
    have := hcom _ _ _ _ _ (max a Lw.length) (Lw.length + j' * X.length) _ hW ho
      (le_max_left _ _) (le_max_right _ _) (by omega) hj'1 (by
        have : j' * X.length ≤ S * X.length := Nat.mul_le_mul_right _ hj'S
        omega)
    omega
  have hw : win W s (W.length - s) = win W' s' (W.length - s) := by
    have hlen : W.length - s = W'.length - s' := by omega
    rw [win_full, hlen, win_full, hs, hs', pow_drop hW (by omega), pow_drop hW' (by omega)]
    congr 3
    omega
  have hX8 : win W s (8 * X.length) = (List.replicate 8 X).flatten := pow_win hW (by omega)
  have hLE : LeftEnd X W s a u.length := by
    refine ⟨win W (s + 8 * X.length) (a + u.length - s - 8 * X.length), ?_⟩
    rw [← hX8, ← win_add]
    congr 1
    omega
  have hle : s' + (W.length - s) = W'.length := by omega
  have ho' := ho.transfer hw (by omega) (by have := ho.end_le; omega) le_rfl (by omega)
    (Or.inl hst) (by
      rcases Nat.lt_or_ge (a + u.length) W.length with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by have := ho.end_le; omega, hle⟩)
  refine ⟨ho', ?_⟩
  exact decide_eqB8 hC NB.std0 NB.can_inv NB.tri_inv NB.right8 NB.left8 NB.tie NB.thinR
    NB.thinL H H' ho hw (by omega) (by have := ho.end_le; omega) le_rfl (by omega)
    (Or.inl hst) (by
      rcases Nat.lt_or_ge (a + u.length) W.length with h | h
      · exact Or.inl h
      · exact Or.inr ⟨by have := ho.end_le; omega, hle⟩) hmeas (Or.inr hLE)
    (Or.inl ⟨rfl, hle⟩) (Or.inl ⟨rfl, hle⟩) (Or.inr (Or.inr ⟨rfl, hle⟩))

theorem decLoc8B (hC : C.Axioms) (hcom : CommonLt2 C θ X) (hXl : 0 < X.length)
    (NB : Named8 C θ lam m 0 (2 * C.n + 1) X tieW) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R)) :
    DecLoc C θ lam m tieW L X R N₁ where
  left := by
    intro N N' a j u hN hN' ho ha hjN hjN'
    exact caseP8B hC hcom hXl NB (W := L ++ (List.replicate N X).flatten ++ R)
      (W' := L ++ (List.replicate N' X).flatten ++ R) (Lw := L) (Rw := R) (Rw' := R) (S := N)
      (S' := N') rfl rfl (HA N hN) (HA N' hN') ho (meas_all hC (HA N hN) ho) ha hjN hjN'
  right := by
    intro N N' a j u hN hN' ho ha hj8 hjN hNN'
    have h := caseS8B hC hcom hXl NB (W := L ++ (List.replicate N X).flatten ++ R)
      (W' := L ++ (List.replicate N' X).flatten ++ R) (Lw := L) (Lw' := L) (Rw := R) (S := N)
      (S' := N') (j' := j) rfl rfl (HA N hN) (HA N' hN') ho (meas_all hC (HA N hN) ho)
      (by omega) hj8 hjN hNN'
    have e1 : (N' - (N - j + 8)) * X.length + (N - j + 8) * X.length = N' * X.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hNN']
    have e2 : (N - j + 8) * X.length + (j - 8) * X.length = N * X.length := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have e3 : (j - 8) * X.length + 8 * X.length = j * X.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hj8]
    have hpos : L.length + (N' - (N - j + 8)) * X.length + (a - (L.length + (j - 8) * X.length)) =
        a + N' * X.length - N * X.length := by omega
    rw [hpos] at h
    exact h

theorem cor_7_14_8B (hC : C.Axioms) (BI : Blocker C Bd) (hcom : CommonLt2 C θ X)
    (hXl : 0 < X.length) {U B₁ B₂ V : List α} (hUV : X ++ X = U ++ (B₁ ++ B₂) ++ V)
    (hblk : ∀ A B, Bd (A ++ B₁) (B₂ ++ B))
    (hbi : ∀ A B, Bd (A ++ winv C.inv B₂) (winv C.inv B₁ ++ B))
    (NB : Named8 C θ lam m 0 (2 * C.n + 1) X tieW) {L R : List α} {N₁ : ℕ}
    (HA : ∀ N, N₁ ≤ N → C.WordHyp θ (L ++ (List.replicate N X).flatten ++ R))
    (h3 : Case3 C θ L X R N₁) :
    ∃ (γ N₂ : ℕ) (Lt Rt Y : List α), CjR C X Y ∧ ∀ N, N₂ ≤ N →
      C.canR θ lam m (tieW (L ++ (List.replicate N X).flatten ++ R))
        (L ++ (List.replicate N X).flatten ++ R) = Lt ++ (List.replicate (N - γ) Y).flatten ++ Rt := by
  obtain ⟨γ, N₂, Lt, Rt, Y, hY⟩ := shape_case3B hC NB.can_inv BI hcom hXl hUV hblk hbi HA
    (decLoc8B hC hcom hXl NB HA) h3
  exact ⟨γ, N₂, Lt, Rt, Y, cjR_of_shape hC HA hY, hY⟩

end Generic

end Rank2

end BurnsideOdd
