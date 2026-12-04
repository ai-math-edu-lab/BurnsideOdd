import BurnsideOdd.NLow
import BurnsideOdd.FactorShape

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace AnchS

open S47 S47h P719a

section Generic

variable {α : Type*} {C : RankCtx α}

theorem navF (hC : C.Axioms) {κ κ₀ : ℚ} {mm : ℕ} (hθ : ∀ b, thr C κ mm b ≤ κ₀)
    (hθ2 : κ + eps C ≤ κ₀) (hκ : (C.τ : ℚ) + 1 ≤ κ₀) {b : Bool} {L' Qa Qb R' E : List α}
    (h : RunS C κ mm b L' Qa Qb R' E) :
    Short C mm (Qa ++ Qb) → L' ++ (Qa ++ Qb) ++ R' ∉ SCan C κ₀ →
    ∃ Y X P w S a v x y Q L R, TurnG C Y X P w S a v ∧ Y = L ++ Q ++ R ∧ w = x ++ Q ++ y ∧
      L = P ++ x ∧ R = y ++ S ∧ L <+: L' ∧ R <:+ R' ∧ Short C mm Q ∧ BigS C κ₀ w ∧
      X ∈ SCan C κ₀ ∧ Relation.ReflTransGen (TurnStep C) (L' ++ (Qa ++ Qb) ++ R') Y ∧
      ((thr C κ mm b * a.length < w.length ∧ L = L' ∧ R = R' ∧ Q = Qa ++ Qb) ∨
        (thr C κ mm false * a.length < w.length ∧ L.length < L'.length ∧
          R.length < R'.length)) := by
  induction h with
  | stop hZ => intro _ hn; exact absurd (scan_mono (hθ _) hZ) hn
  | @last b L' Qa Qb R' P w S a v x y hs ht hthr hw hL hR _ _ hB =>
    intro hQ hn
    exact ⟨_, _, P, w, S, a, v, x, y, Qa ++ Qb, L', R', ht, rfl, hw, hL, hR,
      List.prefix_refl _, List.suffix_refl _, hQ, bigS_of_seam hC hs (hθ b) hκ ht.can hn,
      scan_mono hθ2 hB, Relation.ReflTransGen.refl, Or.inl ⟨hthr, rfl, rfl, rfl⟩⟩
  | @next b L' Qa Qb R' P w S a v x y L'' Qa' Qb' R'' E hs ht hthr hw hL hR hx hy _ hres h1 h2 _ _
      _ s2 _ ih =>
    intro hQ hn
    by_cases hY' : C.can (P ++ v ++ S) ∈ SCan C κ₀
    · exact ⟨_, _, P, w, S, a, v, x, y, Qa ++ Qb, L', R', ht, rfl, hw, hL, hR,
        List.prefix_refl _, List.suffix_refl _, hQ, bigS_of_seam hC hs (hθ b) hκ ht.can hn, hY',
        Relation.ReflTransGen.refl, Or.inl ⟨hthr, rfl, rfl, rfl⟩⟩
    · obtain ⟨Y, X, P₂, w₂, S₂, a₂, v₂, x₂, y₂, Q₂, L₂, R₂, t₂, hY₂, hw₂, hL₂, hR₂, hLL, hRR, hQ₂,
        hbig, hX, hch, hcase⟩ := ih s2 (by rw [← hres]; exact hY')
      have hw0 : w ≠ [] := by rw [hw]; simp [hx]
      have hLlt : L''.length < L'.length := by
        have h1l := h1.length_le
        have e : L'.length = P.length + x.length := by rw [hL, List.length_append]
        have : 0 < x.length := List.length_pos_of_ne_nil hx
        omega
      have hRlt : R''.length < R'.length := by
        have h2l := h2.length_le
        have e : R'.length = y.length + S.length := by rw [hR, List.length_append]
        have : 0 < y.length := List.length_pos_of_ne_nil hy
        omega
      refine ⟨Y, X, P₂, w₂, S₂, a₂, v₂, x₂, y₂, Q₂, L₂, R₂, t₂, hY₂, hw₂, hL₂, hR₂,
        hLL.trans (h1.trans ⟨x, hL.symm⟩), hRR.trans (h2.trans ⟨y, hR.symm⟩), hQ₂, hbig, hX, ?_,
        ?_⟩
      · refine Relation.ReflTransGen.head ⟨P, w, S, a, v, ht, hw0⟩ ?_
        rw [ht.hB, hres]
        exact hch
      · right
        rcases hcase with ⟨hth, e1, e2, -⟩ | ⟨hth, hl1, hl2⟩
        · subst e1 e2
          exact ⟨hth, hLlt, hRlt⟩
        · have := hLL.length_le
          have := hRR.length_le
          exact ⟨hth, by omega, by omega⟩

end Generic

end AnchS

end BurnsideOdd
