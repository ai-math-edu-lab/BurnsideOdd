import BurnsideOdd.GapStructB
import BurnsideOdd.GapLongC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510

section SeamCopy

open S47 S47h Ind RankR S71d Final P719a

variable {m n τ k : ℕ}

theorem seamThrough_d (T : TowerFull m n τ 0 (k : ℕ∞)) (tieW : Wd m → ℕ → Bool)
    (dec : Wd m → Wd m → Dec10 m) (H : Sec6.Hyp (ctx6 T tieW)) (hτ : 5 ≤ τ)
    (hn0 : 36 * τ + 14 ≤ n) (d : ℕ) (hn : 2 * d + 8 * τ + 2 ≤ n) {A B A'' E B'' : Wd m}
    (hH : P719.Hyp719 T (rankData T tieW dec) A B A'' E B'')
    (hZ : A'' ++ E ++ B'' ∉ S47.SCan (ctxR T) ((n : ℚ) - d)) :
    ∃ c ∈ (ctxR T).Root, ∃ xa xb : Wd m, xa <:+ A'' ∧ xb <+: B'' ∧
      FracPower c (xa ++ E ++ xb) ∧
      ((n : ℚ) - d) * c.length < ((xa ++ E ++ xb).length : ℚ) ∧
      ((n : ℚ) / 2 - d - 4 * (τ : ℚ) - 1) * c.length < (xa.length : ℚ) ∧
      ((n : ℚ) / 2 - d - 4 * (τ : ℚ) - 1) * c.length < (xb.length : ℚ) := by
  obtain ⟨hA, hB, hpA, hsB, hE, hW⟩ := hH
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hlam := P719.Can_sub_lam_H T tieW dec H
  have bA := (hlam hA).2.infix hpA.isInfix
  have bB := (hlam hB).2.infix hsB.isInfix
  have sE : S47.Short (ctxR T) τ E := P719.short_of_freeMod T (by omega) (by omega) hE
  have hnb : ¬ S47.Bounded (ctxR T) ((n : ℚ) - d) (A'' ++ E ++ B'') :=
    fun hb => hZ ⟨by rw [ctxR_Can]; exact hW, hb⟩
  unfold S47.Bounded at hnb
  push Not at hnb
  obtain ⟨c, hc, x, hx, hf, hlt⟩ := hnb
  have c0' : (0 : ℚ) < (c.length : ℚ) := by exact_mod_cast S47.root_pos hC hc
  set L : ℚ := (c.length : ℚ) with hL
  have c0 : (0 : ℚ) < L := c0'
  have hnq : (2 * (d : ℚ) + 8 * τ + 2) ≤ n := by exact_mod_cast hn
  have hτq : (5 : ℚ) ≤ τ := by exact_mod_cast hτ
  have hτL : 0 ≤ (τ : ℚ) * L := mul_nonneg (by linarith) c0.le
  have hdL : 0 ≤ (d : ℚ) * L := mul_nonneg (Nat.cast_nonneg _) c0.le
  have gap : 0 ≤ ((n : ℚ) / 2 - d - 4 * (τ : ℚ) - 1) * L := mul_nonneg (by linarith) c0.le
  have LA : ∀ y, y <:+: A'' → FracPower c y → (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * τ + 1) * L :=
    fun y hy hfy => bA c hc y hy hfy
  have LB : ∀ y, y <:+: B'' → FracPower c y → (y.length : ℚ) ≤ ((n : ℚ) / 2 + 3 * τ + 1) * L :=
    fun y hy hfy => bB c hc y hy hfy
  have LE : ∀ y, y <:+: E → FracPower c y → (y.length : ℚ) < τ * L := fun y hy hfy => by
    have := sE c hc y hy hfy
    rw [hL]
    exact_mod_cast this
  have hy0 : ∀ y : Wd m, (0 : ℚ) ≤ y.length := fun y => Nat.cast_nonneg _
  rcases infix_append_cases hx with h1 | h1 | ⟨y1, y2, rfl, hy1, hy2⟩
  · exfalso
    rcases infix_append_cases h1 with h2 | h2 | ⟨z1, z2, rfl, hz1, hz2⟩
    · have := LA x h2 hf; nlinarith
    · have := LE x h2 hf; nlinarith
    · have e1 := LA z1 hz1.isInfix (frac_left hf)
      have e2 := LE z2 hz2.isInfix (frac_right hf)
      rw [List.length_append] at hlt
      push_cast at hlt
      nlinarith
  · exfalso
    have := LB x h1 hf; nlinarith
  · rcases suffix_append_cases hy1 with h3 | ⟨xa, hxa, rfl⟩
    · exfalso
      have e1 := LE y1 h3.isInfix (frac_left hf)
      have e2 := LB y2 hy2.isInfix (frac_right hf)
      rw [List.length_append] at hlt
      push_cast at hlt
      nlinarith
    · have fE : FracPower c E := frac_right (frac_left hf)
      have e1 := LE E (List.infix_refl E) fE
      have e2 := LB y2 hy2.isInfix (frac_right hf)
      have e3 := LA xa hxa.isInfix (frac_left (frac_left hf))
      refine ⟨c, hc, xa, y2, hxa, hy2, hf, hlt, ?_, ?_⟩
      · rw [List.length_append, List.length_append] at hlt
        push_cast at hlt
        nlinarith
      · rw [List.length_append, List.length_append] at hlt
        push_cast at hlt
        nlinarith

end SeamCopy

end GapMid

end BurnsideOdd
