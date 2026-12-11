import BurnsideOdd.Tau11.LayoutKernel_anchone
import BurnsideOdd.Tau11.LayoutUnprepared_final

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLK7

open L510 RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls Loc4 Sp12C Sp12D Sp12X Sp12U
open CLPREP.Sp11 (PWin)

section General
variable {α : Type*} {C : RankCtx α}

theorem reader_reads34 (hC : C.Axioms) {A L D tail : List α} (wa : A = L ++ D ++ tail)
    (sD : S47.Short C 11 D) (rd : CLJOINT.Reader C A L) : CLUnprep.Reads34 C (L ++ D) tail := by
  obtain ⟨c, hc, st, z, sl, zA, fc, price, stream⟩ := rd
  have lA : A.length = L.length + D.length + tail.length := by
    rw [wa]; simp only [List.length_append]
  have p1 := CLJOINT.piece hC hc fc (lo := st) (hi := L.length) rfl stream le_rfl (by omega)
  have p2 := CLJOINT.piece hC hc fc (lo := L.length) (hi := L.length + D.length)
    (S71d.seg_eq (P := L) (M := D) (Q := tail) wa rfl rfl) sD (by omega) (by omega)
  have hne : L ++ D ≠ [] := by
    intro h0; have := congrArg List.length h0; simp only [List.length_append, List.length_nil] at this
    omega
  obtain ⟨U, xl, hUx⟩ : ∃ U xl, L ++ D = U ++ [xl] :=
    ⟨(L ++ D).dropLast, (L ++ D).getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hUl : U.length + 1 = L.length + D.length := by
    have := congrArg List.length hUx; simp only [List.length_append, List.length_singleton] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, j = z - (L.length + D.length) := ⟨_, rfl⟩
  have j34 : 34 * c.length < j := by omega
  have jt : j ≤ tail.length := by omega
  refine ⟨c, hc, xl, U, j, hUx, jt, j34, ?_⟩
  have htk : (tail.take j).length = j := by rw [List.length_take]; omega
  have hA2 : A = U ++ ([xl] ++ tail.take j) ++ tail.drop j := by
    rw [wa, hUx]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [List.take_append_drop]
  have sg : S71d.seg A (L.length + D.length - 1) (L.length + D.length + j) = [xl] ++ tail.take j :=
    S71d.seg_eq hA2 (by omega) (by simp only [List.length_append, List.length_singleton, htk]; omega)
  rw [← sg]
  exact S47.frac_sub fc (S71d.seg_sub A (by omega) (by omega))

end General

end BurnsideOdd.CLK7
