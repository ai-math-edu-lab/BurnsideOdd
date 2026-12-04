import BurnsideOdd.Prop719ActD

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace P719a

open Ind RankR S71d Final

variable {m n τ k : ℕ}

theorem steps_eqv (T : TowerFull m n τ 0 (k : ℕ∞)) {U V : Wd m}
    (h : Relation.ReflTransGen (TurnStep (ctxR T)) U V) : Sec6.Eqv (NR T) U V := by
  induction h with
  | refl =>
    show _ ∈ NR T
    rw [inv_mul_cancel]
    exact Subgroup.one_mem _
  | @tail b c _ hst ih =>
    obtain ⟨P, w, S, a, v, t, hw⟩ := hst
    have h1 : Sec6.Eqv (ctx6 T (tieCR T)).N b c :=
      f_turn_equiv T (tieCR T) b c _ ⟨P, w, S, a, v, t, hw, rfl⟩
    show (FreeGroup.mk U)⁻¹ * FreeGroup.mk c ∈ NR T
    have e : (FreeGroup.mk U)⁻¹ * FreeGroup.mk c =
        ((FreeGroup.mk U)⁻¹ * FreeGroup.mk b) * ((FreeGroup.mk b)⁻¹ * FreeGroup.mk c) := by group
    rw [e]
    exact Subgroup.mul_mem _ ih h1

end P719a

end BurnsideOdd
