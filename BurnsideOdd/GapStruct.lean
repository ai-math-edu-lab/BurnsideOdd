import BurnsideOdd.GapOld
import BurnsideOdd.GapSeam
import BurnsideOdd.GapMidG
import BurnsideOdd.GapMidF
import BurnsideOdd.MidPiece
import BurnsideOdd.CanAlt

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 CanAlt

section Turned

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

def GoodX (X c : Wd m) : Prop :=
  ∃ P u S : Wd m, Turned T tieW X P u S ∧
    (FracPower c u ∨ FracPower (winv (RankR.ctxR T).inv c) u)

theorem turned_of_occ (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {lbl : ℕ}
    (hlab : lbl ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X)
    {P0 x0 k0 y0 S0 b0 : Wd m}
    (ho : (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Occ (RankR.ctxR T) lbl P0 x0 k0 y0 S0 b0) :
    Turned T tieW X P0 (x0 ++ k0 ++ y0) S0 ∧ P0.length = lbl := by
  obtain ⟨hP, hl⟩ := TState.ofWord_occ hC H ho
  exact ⟨⟨hl, by rw [hP]; exact hlab⟩, hP⟩

theorem frac_of_same_len {a b w z : Wd m} (ha : Primitive a) (hb : Primitive b)
    (hl : a.length = b.length) (hwa : FracPower a z) (hwb : FracPower b z)
    (hz : a.length ≤ z.length) (hw : FracPower b w) : FracPower a w := by
  obtain ⟨kk, hkk⟩ := common_frac_power hb ha hwb hwa (by rw [hl, Nat.gcd_self]; omega)
  obtain ⟨N, hN⟩ := hw
  rw [hkk]
  exact ⟨N + 1, hN.trans (S72.pow_infix_rotate_pow b kk N)⟩

end Turned

section Block

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)

theorem kept_split {α : Type*} (D v E : List α) {ℓ : ℕ} (h : D.length ≤ ℓ) :
    (D ++ v ++ E).take ℓ = D ++ v.take (min (ℓ - D.length) v.length) ++
      E.take (ℓ - D.length - v.length) := by
  have hv : v.take (ℓ - D.length) = v.take (min (ℓ - D.length) v.length) := by
    rcases Nat.le_total (ℓ - D.length) v.length with h1 | h1
    · rw [Nat.min_eq_left h1]
    · rw [Nat.min_eq_right h1, List.take_of_length_le h1, List.take_of_length_le le_rfl]
  rw [List.append_assoc, List.take_append, List.take_of_length_le h, List.take_append, hv,
    List.append_assoc]

theorem blk_facts (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (H : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {κ : ℚ} (hBd : S47.Bounded (RankR.ctxR T) κ X)
    (hκ : κ + ((11 * τ + 5 : ℕ) : ℚ) ≤ (n : ℚ)) {lbl : ℕ}
    (hlab : lbl ∈ (RankR.ctxR T).canCfgW (5 * τ + 3) (RankR.thr n τ) RankR.mSeq (tieW X) X)
    {b : Blk (Fin m × Bool)} (hb : BlkOK (RankR.ctxR T) (5 * τ + 3) X lbl b) :
    ∃ c : Wd m, c ∈ (RankR.ctxR T).Root ∧ GoodX T tieW X c ∧ b.D.length ≤ b.ℓ ∧
      (5 * τ + 3) * c.length < min (b.ℓ - b.D.length) b.v.length ∧ FracPower c b.v ∧
      (RankR.ctxR T).Side b.D ∧ (RankR.ctxR T).Side b.E ∧
      (∃ P u S, Turned T tieW X P u S ∧ P.length + u.length ≤ b.p) ∧
      b.ℓ ≤ (b.D ++ b.v ++ b.E).length ∧ (b.ℓ < (b.D ++ b.v ++ b.E).length → b.q = b.p) ∧
      b.p ≤ b.q ∧ b.q ≤ X.length := by
  obtain ⟨a, hA⟩ := hb
  have hA' := hA
  have hR := blkA_right hA
  have hF := blkA_facts hA
  obtain ⟨P0, x0, k0, y0, S0, b0, P, x, vv, L', D₁, D₂, E₁, E₂, R', ho, ha, hab, hv, h1, h2, T2,
    n1, -, hD₂, hE₁, hfv, hkept, hℓ, hcut, -, hpq, hqX⟩ := hA'
  obtain ⟨-, -, -, -, hSD, hSE, -, -⟩ := hF
  have hww := winv_winv hC.inv_inv
  have hci : winv (RankR.ctxR T).inv a ∈ (RankR.ctxR T).Root := hC.root_inv a ha
  obtain ⟨hMx, hb0, hfb0, hkb0⟩ := occAux_data _ _ _ ho
  have hwX : X = P0 ++ (x0 ++ k0 ++ y0) ++ S0 := by
    have := TState.occ_word ho; rwa [TState.ofWord_word] at this
  have hfa : FracPower a (x0 ++ k0 ++ y0) := by
    have hfxa : FracPower a (x ++ k0 ++ y0) := hv.fracPower
    have hky : k0 ++ y0 <:+: x ++ k0 ++ y0 := ⟨x, [], by simp [List.append_assoc]⟩
    have hky0 : k0 ++ y0 <:+: x0 ++ k0 ++ y0 := ⟨x0, [], by simp [List.append_assoc]⟩
    have hb0l := (hC.root_primitive b0 hb0).length_pos
    have hτ1 : 1 ≤ (RankR.ctxR T).τ + 1 := by omega
    have : b0.length ≤ (k0 ++ y0).length := by
      simp only [List.length_append]
      have : 1 * b0.length ≤ ((RankR.ctxR T).τ + 1) * b0.length := Nat.mul_le_mul_right _ hτ1
      omega
    exact frac_of_same_len (hC.root_primitive a ha) (hC.root_primitive b0 hb0) hab
      (S71.fracPower_infix hfxa hky) (S71.fracPower_infix hfb0 hky0) (by omega) hfb0
  obtain ⟨hTu, hPl⟩ := turned_of_occ T tieW hC H hlab ho
  have hgood : GoodX T tieW X (winv (RankR.ctxR T).inv a) :=
    ⟨P0, x0 ++ k0 ++ y0, S0, hTu, Or.inr (by rw [hww]; exact hfa)⟩
  have hal : (winv (RankR.ctxR T).inv a).length = a.length := winv_length _ _
  have hBx : ((x0 ++ k0 ++ y0).length : ℚ) ≤ κ * b0.length :=
    hBd b0 hb0 _ ⟨P0, S0, by rw [hwX]⟩ hfb0
  obtain ⟨w, hw, hvw⟩ := hv
  have l1 := congrArg List.length hw
  have l2 := congrArg List.length T2.hv
  rw [hvw, winv_length] at l2
  rw [List.length_append, length_flatten_replicate] at l1
  simp only [List.length_append] at l2 l1
  change x.length < x0.length + (τ * a.length + (τ + 1) * a.length) at n1
  change D₂.length < τ * a.length at hD₂
  change E₁.length < τ * a.length at hE₁
  change _ = n * a.length at l1
  change b.D.length + b.v.length ≤ b.ℓ + (τ + τ + 1) * a.length at hkept
  have key : ((5 * τ + 3) * a.length : ℚ) + (2 * τ + 1) * a.length < b.v.length := by
    have hκ' : (κ + (11 * τ + 5)) * (a.length : ℚ) ≤ n * a.length :=
      mul_le_mul_of_nonneg_right (by push_cast at hκ; linarith) (by positivity)
    have e1 : ((n * a.length : ℕ) : ℚ) = (x.length : ℚ) + k0.length + y0.length + w.length := by
      rw [← l1]; push_cast; ring
    have e2 : (w.length : ℚ) = D₂.length + b.v.length + E₁.length := by exact_mod_cast l2
    have e3 : (x.length : ℚ) < x0.length + (τ * a.length + (τ + 1) * a.length) := by
      exact_mod_cast n1
    have e4 : (D₂.length : ℚ) < τ * a.length := by exact_mod_cast hD₂
    have e5 : (E₁.length : ℚ) < τ * a.length := by exact_mod_cast hE₁
    rw [← hab] at hBx
    simp only [List.length_append, Nat.cast_add] at hBx
    push_cast at e1
    nlinarith
  have hvl : (5 * τ + 3) * a.length + (2 * τ + 1) * a.length < b.v.length := by exact_mod_cast key
  have hDℓ : b.D.length ≤ b.ℓ := by
    have : (τ + τ + 1) * a.length = (2 * τ + 1) * a.length := by ring
    omega
  refine ⟨winv (RankR.ctxR T).inv a, hci, hgood, hDℓ, ?_, hfv, hSD, hSE, ?_, hℓ, hcut, hpq, hqX⟩
  · rw [hal]
    have : (τ + τ + 1) * a.length = (2 * τ + 1) * a.length := by ring
    omega
  · obtain ⟨P0', x0', k0', y0', S0', b0', E₂', ho', -, hS'⟩ := hR
    obtain ⟨eP, ex, ek, ey, eS, -⟩ := TState.occ_unique hC ho ho'
    subst eP ex ek ey eS
    refine ⟨P0, x0 ++ k0 ++ y0, S0, hTu, ?_⟩
    have l3 := congrArg List.length hwX
    have l4 := congrArg List.length hS'
    simp only [List.length_append, List.length_drop] at l3 l4
    simp only [List.length_append]
    omega

end Block

end GapMid

end BurnsideOdd
