import BurnsideOdd.TwoWide

namespace BurnsideOdd.TwoWide

open RankCtx RankR Ind S71 S71b S71c S71d L510 GapMid L718 RunCls Loc4 Inert

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem seg_pre {X P Q : Wd m} {s e : ℕ} (h : S71d.seg X s (s + (P ++ Q).length) = P ++ Q)
    (hX : s + (P ++ Q).length ≤ X.length) (he : e = s + P.length) : S71d.seg X s e = P := by
  subst he; exact (GapMid.seg_split X P Q (by simp) hX h).1

theorem seg_suf {X P Q : Wd m} {s e₁ e₂ : ℕ} (h : S71d.seg X s (s + (P ++ Q).length) = P ++ Q)
    (hX : s + (P ++ Q).length ≤ X.length) (he₁ : e₁ = s + P.length)
    (he₂ : e₂ = s + (P ++ Q).length) : S71d.seg X e₁ e₂ = Q := by
  subst he₁ he₂; exact (GapMid.seg_split X P Q (by simp) hX h).2

theorem core_words {X G a₀ a₁ : Wd m} {z : ℕ} (hτ : 2 ≤ τ)
    (text : S71d.seg X z (z + (Pat (w0 a₀ a₁ τ ++ G) (w0 a₀ a₁ τ) 3).length) =
      Pat (w0 a₀ a₁ τ ++ G) (w0 a₀ a₁ τ) 3)
    (hz : z + (Pat (w0 a₀ a₁ τ ++ G) (w0 a₀ a₁ τ) 3).length ≤ X.length) :
    (∀ i, i ≤ 3 → S71d.seg X (z + i*(w0 a₀ a₁ τ ++ G).length)
        (z + i*(w0 a₀ a₁ τ ++ G).length + τ*(a₀++a₁).length) = GapMid.pw (a₀++a₁) τ) ∧
    (∀ i, i ≤ 2 → S71d.seg X (z + i*(w0 a₀ a₁ τ ++ G).length)
        (z + i*(w0 a₀ a₁ τ ++ G).length + ((w0 a₀ a₁ τ).length + G.length + 2*(a₀++a₁).length)) =
        w0 a₀ a₁ τ ++ G ++ ((a₀++a₁) ++ (a₀++a₁))) ∧
    (∀ i, i ≤ 2 → S71d.seg X (z + i*(w0 a₀ a₁ τ ++ G).length + ((w0 a₀ a₁ τ).length - 2*(a₀++a₁).length))
        (z + i*(w0 a₀ a₁ τ ++ G).length + ((w0 a₀ a₁ τ ++ G).length + (w0 a₀ a₁ τ).length)) =
        (a₁++a₀) ++ (a₁++a₀) ++ G ++ w0 a₀ a₁ τ) := by
  have back : w0 a₀ a₁ τ = w0 a₀ a₁ (τ-2) ++ (a₁ ++ a₀) ++ (a₁ ++ a₀) := by
    dsimp only [w0,GapMid.pw]
    rw [pow_append_comm,pow_append_comm,show τ=(τ-2)+2 by omega,flatten_replicate_add]
    simp [List.append_assoc]
  have front : w0 a₀ a₁ τ = ((a₀++a₁)++(a₀++a₁)) ++ (GapMid.pw (a₀++a₁) (τ-2) ++ a₀) := by
    change GapMid.pw (a₀++a₁) τ ++ a₀ = _
    conv_lhs => rw [show τ=2+(τ-2) by omega,GapMid.pw_add]
    simp [GapMid.pw,List.append_assoc]
  have lpw : (GapMid.pw (a₀++a₁) τ).length = τ*(a₀++a₁).length := GapMid.length_pw _ τ
  have wsplit : w0 a₀ a₁ τ = GapMid.pw (a₀++a₁) τ ++ a₀ := rfl
  have ba : (a₁ ++ a₀).length = (a₀ ++ a₁).length := by simp [Nat.add_comm]
  have lrest := congrArg List.length back
  simp only [List.length_append, ba] at lrest
  set w := w0 a₀ a₁ τ with hw
  set Y := w ++ G with hYd
  set a := a₀ ++ a₁ with ha
  set b := a₁ ++ a₀ with hb
  have frame := eq_of_seg text hz
  have ltake : (X.take z).length = z := by rw [List.length_take]; omega
  have lY : Y.length = w.length + G.length := List.length_append
  have lp3 : (Pat Y w 3).length = 3*Y.length + w.length := length_pat Y w 3
  have lp1 : (Pat Y w 1).length = 1*Y.length + w.length := length_pat Y w 1
  have lw : w.length = τ*a.length + a₀.length := by
    rw [wsplit, List.length_append, lpw]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have core := pat_at (rfl : Y = w ++ G) (i := i) (j := 0) (by omega) frame
    rw [ltake, pat_zero, wsplit] at core
    have mi : i*Y.length ≤ 3*Y.length := Nat.mul_le_mul_right _ hi
    have lw' : (GapMid.pw a τ ++ a₀).length = w.length := by rw [← wsplit]
    exact seg_pre core (by rw [lw']; omega) (by rw [lpw])
  · intro i hi
    have core := pat_at (rfl : Y = w ++ G) (i := i) (j := 1) (by omega) frame
    rw [ltake, pat_one] at core
    have eq : Y ++ w = (w ++ G ++ (a ++ a)) ++ (GapMid.pw a (τ-2) ++ a₀) := by
      rw [hYd]
      conv_lhs => arg 2; rw [front]
      simp only [List.append_assoc]
    have l1 : ((w ++ G ++ (a ++ a)) ++ (GapMid.pw a (τ-2) ++ a₀)).length = Y.length + w.length := by
      rw [← eq, List.length_append]
    rw [eq] at core
    have mi : (i+1)*Y.length ≤ 3*Y.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at mi
    exact seg_pre core (by rw [l1]; omega) (by simp only [List.length_append]; omega)
  · intro i hi
    have core := pat_at (rfl : Y = w ++ G) (i := i) (j := 1) (by omega) frame
    rw [ltake, pat_one] at core
    have eq : Y ++ w = w0 a₀ a₁ (τ-2) ++ (b ++ b ++ G ++ w) := by
      rw [hYd]
      conv_lhs => arg 1; arg 1; rw [back]
      simp only [List.append_assoc]
    have l1 : (w0 a₀ a₁ (τ-2) ++ (b ++ b ++ G ++ w)).length = Y.length + w.length := by
      rw [← eq, List.length_append]
    rw [eq] at core
    have mi : (i+1)*Y.length ≤ 3*Y.length := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at mi
    have lr : (w0 a₀ a₁ (τ-2)).length + 2*a.length = w.length := by
      have := congrArg List.length back
      simp only [List.length_append, hb, ha] at this ⊢
      omega
    exact seg_suf core (by rw [l1]; omega) (by omega) (by rw [l1])

variable (dec : Wd m → Wd m → Dec10 m)

end BurnsideOdd.TwoWide
