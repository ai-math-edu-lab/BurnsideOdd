import BurnsideOdd.Loc4
import BurnsideOdd.Block

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace LeftEntry

open RankCtx S71 S71b S71c

variable {α : Type*}

section Words

theorem frac_phase0 {a p : List α} (hal : 0 < a.length) (hp : FracPower a p) (hap : a <+: p) :
    p <+: GapMid.pw a p.length := by
  obtain ⟨ρ, hρ⟩ := Blk.frac_prefix_rotate hal hp
  have hlen : a.length ≤ p.length := hap.length_le
  have h1 : a <+: (List.replicate p.length (a.rotate ρ)).flatten := hap.trans hρ
  obtain ⟨e, he⟩ : ∃ e, p.length = e + 1 := ⟨p.length - 1, by omega⟩
  have h2 : a.rotate ρ <+: (List.replicate p.length (a.rotate ρ)).flatten := by
    rw [he, List.replicate_succ, List.flatten_cons]
    exact List.prefix_append _ _
  have heq : a = a.rotate ρ :=
    List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le h1 h2 (by simp)) (by simp)
  have e2 : a.rotate ρ = a := heq.symm
  rw [e2] at hρ
  exact hρ

theorem not_comm_of_primitive {a₀ a₁ : List α} (hp : Primitive (a₀ ++ a₁)) (h0 : a₀ ≠ [])
    (h1 : a₁ ≠ []) (hc : a₀ ++ a₁ = a₁ ++ a₀) : False := by
  have hal := hp.length_pos
  have hrot : (a₀ ++ a₁).rotate a₀.length = a₀ ++ a₁ := by
    rw [List.rotate_append_length_eq, hc]
  have h0l : 0 < a₀.length := List.length_pos_iff.mpr h0
  have h1l : 0 < a₁.length := List.length_pos_iff.mpr h1
  apply hp.minimal_period a₀.length h0l (by simp only [List.length_append]; omega)
  intro i
  have e := BurnsideOdd.pw_rotate hal a₀.length i
  rw [hrot] at e
  rw [Nat.add_comm i]
  exact e.symm

end Words

section Ctx

variable {C : RankCtx α} {θ : ℕ}

theorem root_of_pow_succ (hC : C.Axioms) (hτ : 2 ≤ C.τ) {a c p : List α} (ha : a ∈ C.Root)
    (hc : c ∈ C.Root) (hp : FracPower c p) (hap : GapMid.pw a (C.τ + 1) <:+: p) :
    ∃ k, a = c.rotate k := by
  have hτp : (List.replicate C.τ a).flatten <:+: p := by
    refine List.IsInfix.trans ?_ hap
    show GapMid.pw a C.τ <:+: GapMid.pw a (C.τ + 1)
    rw [GapMid.pw_succ']
    exact (List.prefix_append _ _).isInfix
  rcases Blk.rootSep_of_axioms hC hτ a ha c hc p hp hτp with h | ⟨h1, -⟩
  · exact h
  · have haP := hC.root_primitive a ha
    have hcP := hC.root_primitive c hc
    have hfa : FracPower a (GapMid.pw a (C.τ + 1)) := ⟨C.τ + 1, List.infix_refl _⟩
    have hfc : FracPower c (GapMid.pw a (C.τ + 1)) := S71.fracPower_infix hp hap
    have hl : (GapMid.pw a (C.τ + 1)).length = C.τ * a.length + a.length := by
      rw [GapMid.length_pw, Nat.succ_mul]
    exact common_frac_power hcP haP hfc hfa (by rw [hl]; omega)

end Ctx

end LeftEntry

end BurnsideOdd
