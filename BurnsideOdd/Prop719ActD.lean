import BurnsideOdd.Prop719ActC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719a

open S47 S47h

section Generic

variable {α : Type*} {C : RankCtx α}

theorem short_append {k₁ k₂ : ℕ} {X Y : List α} (h1 : Short C k₁ X)
    (h2 : Short C k₂ Y) : Short C (k₁ + k₂) (X ++ Y) := by
  intro c hc y hy hf
  have hle1 : k₁ * c.length ≤ (k₁ + k₂) * c.length := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hle2 : k₂ * c.length ≤ (k₁ + k₂) * c.length := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  rcases infix_append_cases hy with h | h | ⟨yl, ym, rfl, hyl, hym⟩
  · exact lt_of_lt_of_le (h1 c hc y h hf) hle1
  · exact lt_of_lt_of_le (h2 c hc y h hf) hle2
  · have e1 := h1 c hc yl hyl.isInfix (frac_sub hf ⟨[], ym, by simp⟩)
    have e2 := h2 c hc ym hym.isInfix (frac_sub hf ⟨yl, [], by simp⟩)
    rw [List.length_append, Nat.add_mul]
    omega

theorem short_of_frac (hC : C.Axioms) {q : ℕ} (hq : C.τ + 1 ≤ q) {a v : List α}
    (ha : a ∈ C.Root) (hf : FracPower a v) (hl : v.length < q * a.length) : Short C q v := by
  intro c hc y hy hfy
  by_cases h : (C.τ + 1) * c.length ≤ y.length
  · have e : a.length = c.length := hC.root_length_eq hc ha hfy (frac_sub hf hy) h
    have := hy.length_le
    rw [← e]
    omega
  · have : (C.τ + 1) * c.length ≤ q * c.length := Nat.mul_le_mul_right _ hq
    omega

theorem bigS_of_seam (hC : C.Axioms) {θ κ₀ : ℚ} {Z P w S : List α} (hs : SeamAt C θ Z P w S)
    (hθ : θ ≤ κ₀) (hκ : (C.τ : ℚ) + 1 ≤ κ₀) (hZc : Z ∈ C.Can) (hZ : Z ∉ SCan C κ₀) :
    BigS C κ₀ w := by
  have hnb : ¬ Bounded C κ₀ Z := fun hb => hZ ⟨hZc, hb⟩
  obtain ⟨P₂, w₂, S₂, c, hZ₂, hM₂, hc, hf, hlt⟩ := exists_max_bigS hC hκ hnb
  have hc0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  obtain ⟨-, rfl⟩ := hs.2.2.2 P₂ w₂ S₂ hZ₂ hM₂ ⟨c, hc, hf, by nlinarith⟩
  exact ⟨c, hc, hf, hlt⟩

def TurnStep (C : RankCtx α) (U V : List α) : Prop :=
  ∃ P w S a v, TurnG C U V P w S a v ∧ w ≠ []

theorem nav (hC : C.Axioms) {κ κ₀ : ℚ} {mm : ℕ} (hθ : ∀ b, thr C κ mm b ≤ κ₀)
    (hθ2 : κ + eps C ≤ κ₀) (hκ : (C.τ : ℚ) + 1 ≤ κ₀) {b : Bool} {L' Qa Qb R' E : List α}
    (h : RunS C κ mm b L' Qa Qb R' E) :
    Short C mm (Qa ++ Qb) → L' ++ (Qa ++ Qb) ++ R' ∉ SCan C κ₀ →
    ∃ Y X P w S a v x y Q L R, TurnG C Y X P w S a v ∧ Y = L ++ Q ++ R ∧ w = x ++ Q ++ y ∧
      L = P ++ x ∧ R = y ++ S ∧ L <+: L' ∧ R <:+ R' ∧ Short C mm Q ∧ BigS C κ₀ w ∧
      X ∈ SCan C κ₀ ∧ Relation.ReflTransGen (TurnStep C) (L' ++ (Qa ++ Qb) ++ R') Y := by
  induction h with
  | stop hZ => intro _ hn; exact absurd (scan_mono (hθ _) hZ) hn
  | @last b L' Qa Qb R' P w S a v x y hs ht _ hw hL hR _ _ hB =>
    intro hQ hn
    exact ⟨_, _, P, w, S, a, v, x, y, Qa ++ Qb, L', R', ht, rfl, hw, hL, hR,
      List.prefix_refl _, List.suffix_refl _, hQ, bigS_of_seam hC hs (hθ b) hκ ht.can hn,
      scan_mono hθ2 hB, Relation.ReflTransGen.refl⟩
  | @next b L' Qa Qb R' P w S a v x y L'' Qa' Qb' R'' E hs ht _ hw hL hR hx hy _ hres h1 h2 _ _
      _ s2 _ ih =>
    intro hQ hn
    by_cases hY' : C.can (P ++ v ++ S) ∈ SCan C κ₀
    · exact ⟨_, _, P, w, S, a, v, x, y, Qa ++ Qb, L', R', ht, rfl, hw, hL, hR,
        List.prefix_refl _, List.suffix_refl _, hQ, bigS_of_seam hC hs (hθ b) hκ ht.can hn, hY',
        Relation.ReflTransGen.refl⟩
    · obtain ⟨Y, X, P₂, w₂, S₂, a₂, v₂, x₂, y₂, Q₂, L₂, R₂, t₂, hY₂, hw₂, hL₂, hR₂, hLL, hRR, hQ₂,
        hbig, hX, hch⟩ := ih s2 (by rw [← hres]; exact hY')
      have hw0 : w ≠ [] := by rw [hw]; simp [hx]
      refine ⟨Y, X, P₂, w₂, S₂, a₂, v₂, x₂, y₂, Q₂, L₂, R₂, t₂, hY₂, hw₂, hL₂, hR₂,
        hLL.trans (h1.trans ⟨x, hL.symm⟩), hRR.trans (h2.trans ⟨y, hR.symm⟩), hQ₂, hbig, hX, ?_⟩
      refine Relation.ReflTransGen.head ⟨P, w, S, a, v, ht, hw0⟩ ?_
      rw [ht.hB, hres]
      exact hch

end Generic

section Window

variable {α : Type*} {C : RankCtx α}

theorem turned_big (hC : C.Axioms) {θ : ℕ} {A : List α} (H : C.WordHyp θ A) {lam m : ℕ → ℕ}
    (tie : ℕ → Bool) {a : ℕ} (ha : a ∈ C.canCfgW θ lam m tie A) {P₀ x₀ k₀ y₀ S₀ b₀ : List α}
    (ho : (TState.ofWord C θ A).Occ C a P₀ x₀ k₀ y₀ S₀ b₀) :
    C.n * b₀.length < 2 * (x₀ ++ k₀ ++ y₀).length + 2 * C.S * b₀.length +
      4 * ((C.S + C.τ + 1) * b₀.length) := by
  have hY := H.sysAx hC
  have hQ := H.sysQuant hC
  have hz : (TState.ofWord C θ A).Side C [] a (x₀ ++ k₀ ++ y₀) b₀.length :=
    (TState.side_of_not_mem List.not_mem_nil).mpr ⟨P₀, x₀, k₀, y₀, S₀, b₀, ho, rfl, rfl⟩
  by_contra hlt
  push Not at hlt
  exact SideSys.not_mem_canCfg_of_low hY hQ tie hz (by omega) ha

end Window

end P719a

end BurnsideOdd
