import BurnsideOdd.ZoneL
import BurnsideOdd.CertPos
import BurnsideOdd.P719Count
import BurnsideOdd.Cnt11
import BurnsideOdd.N38
import BurnsideOdd.RunClsB
import BurnsideOdd.ToggleD
import BurnsideOdd.L718B
import BurnsideOdd.ZoneY
import BurnsideOdd.WinLowD
import BurnsideOdd.Cor711S
import BurnsideOdd.GapMid2H
import BurnsideOdd.GapLongI
import BurnsideOdd.ZoneJ
import BurnsideOdd.CertV
import BurnsideOdd.RunClsI
import BurnsideOdd.NLow2C

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CntMid

open RankCtx Ind S71 S71b S71c S71d L510 GapMid TurnProp

section Gen

variable {α : Type*} {C : RankCtx α}

theorem neartop_pair (hC : C.Axioms) {θ : ℕ} {X L₀ M R₀ A B : List α}
    (hX : X = L₀ ++ M ++ R₀) (hL : L₀ <:+: A) (hR : R₀ <:+: B) {κ lam : ℚ}
    (hA : S47.Bounded C κ A) (hB : S47.Bounded C κ B) (hκ0 : 0 ≤ κ)
    (hκ : κ + ((C.τ + 1 : ℕ) : ℚ) ≤ lam)
    (hM : ∀ c w a, OccAt C θ X c w → a ∈ C.Root → FracPower a w → lam * a.length < w.length →
      L₀.length ≤ c → c + w.length ≤ L₀.length + M.length → False)
    {c c' : ℕ} {w w' a a' : List α} (o : OccAt C θ X c w) (o' : OccAt C θ X c' w')
    (ha : a ∈ C.Root) (hf : FracPower a w) (ha' : a' ∈ C.Root) (hf' : FracPower a' w')
    (hb : lam * a.length < w.length) (hb' : lam * a'.length < w'.length) (hcc : c < c') :
    c < L₀.length ∧ c + w.length ≤ L₀.length + M.length ∧ L₀.length ≤ c' ∧
      L₀.length + M.length < c' + w'.length ∧
      ((L₀.length - c : ℕ) : ℚ) ≤ κ * a.length ∧
      ((c' + w'.length - (L₀.length + M.length) : ℕ) : ℚ) ≤ κ * a'.length := by
  have hXl : X.length = L₀.length + M.length + R₀.length := by
    rw [hX]; simp only [List.length_append]
  have hend := o.end_le
  have hend' := o'.end_le
  have h3 : L₀.length ≤ c' := by
    by_contra h
    push Not at h
    exact cross_left hC (Rest := M ++ R₀) (by rw [hX, List.append_assoc]) hL hA hκ o o' ha hf
      ha' hf' hb hcc h
  have h2 : c + w.length ≤ L₀.length + M.length := by
    by_contra h
    push Not at h
    exact cross_right hC (Rest := L₀ ++ M) hX hR hB hκ0 hκ o o' ha hf ha' hf' hb' hcc
      (by simp only [List.length_append]; exact h)
  have h1 : c < L₀.length := by
    by_contra h
    push Not at h
    exact hM c w a o ha hf hb h h2
  have h4 : L₀.length + M.length < c' + w'.length := by
    by_contra h
    push Not at h
    exact hM c' w' a' o' ha' hf' hb' h3 h
  have hκl : κ ≤ lam := by
    have : (0 : ℚ) ≤ ((C.τ + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    linarith
  have h5 : L₀.length < c + w.length := by
    by_contra h
    push Not at h
    have hX' : X = [] ++ L₀ ++ (M ++ R₀) := by
      rw [hX]; simp only [List.nil_append, List.append_assoc]
    have hw : w <:+: L₀ := by
      have := TurnProp.win_in hX' (i := c) (L := w.length) (by simp) (by simpa using h)
      rwa [o.win] at this
    have hbd := hA a ha w (hw.trans hL) hf
    have hap : (0 : ℚ) ≤ a.length := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hκl hap
    linarith
  have h6 : c' < L₀.length + M.length := by
    by_contra h
    push Not at h
    have hX' : X = (L₀ ++ M) ++ R₀ ++ [] := by rw [hX, List.append_nil]
    have hw : w' <:+: R₀ := by
      have := TurnProp.win_in hX' (i := c') (L := w'.length)
        (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega)
      rwa [o'.win] at this
    have hbd := hB a' ha' w' (hw.trans hR) hf'
    have hap : (0 : ℚ) ≤ a'.length := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hκl hap
    linarith
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · have hX' : X = [] ++ L₀ ++ (M ++ R₀) := by rw [hX]; simp only [List.nil_append, List.append_assoc]
    have hpL : win X c (L₀.length - c) <:+: L₀ :=
      TurnProp.win_in hX' (i := c) (L := L₀.length - c) (by simp) (by simp only [List.length_nil, Nat.zero_add]; omega)
    have hpw : win X c (L₀.length - c) <:+: w := by
      have := win_sub X (i := c) (l := w.length) (j := c) (m := L₀.length - c) le_rfl
        (by omega) hend
      rwa [o.win] at this
    have hpl : (win X c (L₀.length - c)).length = L₀.length - c := win_length (by omega)
    have hbd := hA a ha _ (hpL.trans hL) (S71.fracPower_infix hf hpw)
    rw [hpl] at hbd
    exact hbd
  · have hX' : X = (L₀ ++ M) ++ R₀ ++ [] := by rw [hX, List.append_nil]
    have hpR : win X (L₀ ++ M).length (c' + w'.length - (L₀ ++ M).length) <:+: R₀ :=
      TurnProp.win_in hX' (i := (L₀ ++ M).length) (L := c' + w'.length - (L₀ ++ M).length) le_rfl
        (by simp only [List.length_append] at hXl ⊢; omega)
    have hpw : win X (L₀ ++ M).length (c' + w'.length - (L₀ ++ M).length) <:+: w' := by
      have := win_sub X (i := c') (l := w'.length) (j := (L₀ ++ M).length)
        (m := c' + w'.length - (L₀ ++ M).length) (by simp only [List.length_append]; omega)
        (by simp only [List.length_append]; omega) hend'
      rwa [o'.win] at this
    have hpl : (win X (L₀ ++ M).length (c' + w'.length - (L₀ ++ M).length)).length =
        c' + w'.length - (L₀ ++ M).length :=
      win_length (by simp only [List.length_append] at hXl ⊢; omega)
    have hbd := hB a' ha' _ (hpR.trans hR) (S71.fracPower_infix hf' hpw)
    rw [hpl] at hbd
    simp only [List.length_append] at hbd
    exact hbd

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem rho_window3 (hC : (RankR.ctxR T).Axioms) (hτ : 1 ≤ τ)
    {W L s₁ s₂ ρ s₃ R w a : Wd m} {c i₀ : ℕ} (hW : W = L ++ s₁ ++ s₂ ++ ρ ++ s₃ ++ R)
    (h23 : s₂ = [] ∨ s₃ = [])
    (b1 : P719a.SideBitC (RankR.ctxR T) s₁) (b2 : P719a.SideBitC (RankR.ctxR T) s₂)
    (b3 : P719a.SideBitC (RankR.ctxR T) s₃)
    (o : OccAt (RankR.ctxR T) (5 * τ + 3) W c w) (ha : a ∈ (RankR.ctxR T).Root)
    (hf : FracPower a w) (hi1 : L.length ≤ i₀) (hi2 : c ≤ i₀)
    (hi3 : i₀ + (3 * τ + 1) * a.length ≤
      L.length + s₁.length + s₂.length + ρ.length + s₃.length)
    (hi4 : i₀ + (3 * τ + 1) * a.length ≤ c + w.length) :
    ∃ i, c ≤ i ∧ L.length + s₁.length + s₂.length ≤ i ∧
      i + (τ + 1) * a.length ≤ c + w.length ∧
      i + (τ + 1) * a.length ≤ L.length + s₁.length + s₂.length + ρ.length := by
  have hal : 0 < a.length := (hC.root_primitive a ha).length_pos
  obtain ⟨t, ht⟩ : ∃ x, x = τ * a.length := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; exact Nat.mul_pos (by omega) hal
  have e3 : (3 * τ + 1) * a.length = 3 * t + a.length := by rw [ht]; ring
  have e1 : (τ + 1) * a.length = t + a.length := by rw [ht]; ring
  rw [e3] at hi3 hi4
  rw [e1]
  have W1 : W = L ++ s₁ ++ (s₂ ++ ρ ++ s₃ ++ R) := by rw [hW]; simp only [List.append_assoc]
  have W2 : W = (L ++ s₁) ++ s₂ ++ (ρ ++ s₃ ++ R) := by rw [hW]; simp only [List.append_assoc]
  have W3 : W = (L ++ s₁ ++ s₂ ++ ρ) ++ s₃ ++ R := hW
  have l2 : (L ++ s₁).length = L.length + s₁.length := by simp only [List.length_append]
  have l3 : (L ++ s₁ ++ s₂ ++ ρ).length = L.length + s₁.length + s₂.length + ρ.length := by
    simp only [List.length_append]
  have sp1 := fun i => side_piece T hC W1 b1 o ha hf hal hτ (i := i)
  have sp2 := fun i => side_piece T hC W2 b2 o ha hf hal hτ (i := i)
  have sp3 := fun i => side_piece T hC W3 b3 o ha hf hal hτ (i := i)
  rw [← ht] at sp1 sp2 sp3
  rw [l2] at sp2
  rw [l3] at sp3
  have h1 : L.length + s₁.length < i₀ + t := by
    by_contra h; exact sp1 i₀ hi2 hi1 (by omega) (by omega)
  rcases h23 with h0 | h0
  ·
    subst h0
    simp only [List.length_nil, Nat.add_zero] at hi3 sp3 ⊢
    obtain ⟨i, hi⟩ : ∃ x, x = max i₀ (L.length + s₁.length) := ⟨_, rfl⟩
    have hm1 : i₀ ≤ i := hi ▸ le_max_left _ _
    have hm2 : L.length + s₁.length ≤ i := hi ▸ le_max_right _ _
    have hm3 : i = i₀ ∨ i = L.length + s₁.length := hi ▸ max_choice _ _
    have hi5 : i < i₀ + t := by rcases hm3 with h | h <;> omega
    have h3 : i + t + a.length ≤ L.length + s₁.length + ρ.length := by
      by_contra h
      rcases Nat.lt_or_ge i₀ (L.length + s₁.length + ρ.length) with h' | h'
      · exact sp3 (L.length + s₁.length + ρ.length) (by omega) le_rfl (by omega) (by omega)
      · exact sp3 i₀ hi2 h' (by omega) (by omega)
    exact ⟨i, by omega, hm2, by omega, by omega⟩
  ·
    subst h0
    simp only [List.length_nil, Nat.add_zero] at hi3
    have h2 : L.length + s₁.length + s₂.length < i₀ + 2 * t := by
      by_contra h
      rcases Nat.lt_or_ge i₀ (L.length + s₁.length) with h' | h'
      · exact sp2 (L.length + s₁.length) (by omega) le_rfl (by omega) (by omega)
      · exact sp2 i₀ hi2 h' (by omega) (by omega)
    obtain ⟨i, hi⟩ : ∃ x, x = max i₀ (L.length + s₁.length + s₂.length) := ⟨_, rfl⟩
    have hm1 : i₀ ≤ i := hi ▸ le_max_left _ _
    have hm2 : L.length + s₁.length + s₂.length ≤ i := hi ▸ le_max_right _ _
    have hm3 : i = i₀ ∨ i = L.length + s₁.length + s₂.length := hi ▸ max_choice _ _
    have hi5 : i < i₀ + 2 * t := by rcases hm3 with h | h <;> omega
    exact ⟨i, by omega, hm2, by omega, by omega⟩

end Tower

end CntMid

end BurnsideOdd
