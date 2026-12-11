import BurnsideOdd.Tau11.LayoutUnprepared_count

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPROT

open RankCtx RankR Ind S71 S71b S71c S71d GapMid RunCls

section General

variable {α : Type*} {C : RankCtx α}

theorem noread11 (hC : C.Axioms) (tau : C.τ = 11) {P x rest w S a : List α}
    (hxw : x <+: w) (hmax : C.MaxOcc P w S) (ha : a ∈ C.Root) (hfa : FracPower a w)
    (long : 12 * a.length ≤ x.length) : ¬ CLUnprep.Reads34 C P (x ++ rest) := by
  rintro ⟨e, he, z, P', j, hP, hj, big, fe⟩
  have hel := (hC.root_primitive e he).length_pos
  obtain ⟨r, hr⟩ := hxw
  let j' := min j x.length
  have hjx : j' ≤ x.length := Nat.min_le_right _ _
  have h1 : (x ++ rest).take j' = x.take j' := List.take_append_of_le_length hjx
  have sub : [z] ++ x.take j' <+: [z] ++ (x ++ rest).take j := by
    rw [List.prefix_append_right_inj, ← h1]; exact List.take_prefix_take_left (Nat.min_le_left _ _)
  have fz : FracPower e ([z] ++ x.take j') := S47.frac_sub fe sub.isInfix
  have hxt : w.take j' = x.take j' := by rw [← hr, List.take_append_of_le_length hjx]
  have hwl : j' ≤ w.length := by rw [← hr, List.length_append]; omega
  have hmax' : C.MaxOcc (P' ++ [z]) (w.take j' ++ w.drop j') S := by
    rw [List.take_append_drop, ← hP]; exact hmax
  have key := hC.overlap_lt_left (Y := P') (q := [z]) (c := w.take j') (p := w.drop j') (X := S)
    hmax' (List.cons_ne_nil _ _) ha (by rw [List.take_append_drop]; exact hfa) he
    (by rw [hxt]; exact fz)
  rw [tau, List.length_take, min_eq_left hwl] at key
  have m1 := Nat.min_le_left a.length e.length
  have m2 := Nat.min_le_right a.length e.length
  have := key.2
  omega

theorem noread_pre11 (hC : C.Axioms) (tau : C.τ = 11) {L p x rest w S a : List α}
    (sp : S47.Short C 22 p) (hxw : x <+: w) (hmax : C.MaxOcc (L ++ p) w S) (ha : a ∈ C.Root)
    (hfa : FracPower a w) (long : 12 * a.length ≤ x.length) :
    ¬ CLUnprep.Reads34 C L (p ++ x ++ rest) := by
  rintro ⟨e, he, z, L', j, hL, hj, big, fe⟩
  have hel := (hC.root_primitive e he).length_pos
  by_cases hjp : j ≤ p.length
  · have t1 : (p ++ x ++ rest).take j = p.take j := by
      rw [List.append_assoc, List.take_append_of_le_length hjp]
    rw [t1] at fe
    have f2 : FracPower e (p.take j) := S47.frac_sub fe (List.suffix_append _ _).isInfix
    have := sp e he (p.take j) (List.take_prefix _ _).isInfix f2
    rw [List.length_take, min_eq_left hjp] at this
    omega
  · push Not at hjp
    have t1 : (p ++ x ++ rest).take j = p ++ (x ++ rest).take (j - p.length) := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega)]
    rw [t1] at fe
    have fp : FracPower e p := S47.frac_sub fe ⟨[z], (x ++ rest).take (j - p.length), by
      simp only [List.append_assoc]⟩
    have lp := sp e he p (List.infix_refl _) fp
    obtain ⟨r, hr⟩ := hxw
    let j' := min (j - p.length) x.length
    have hjx : j' ≤ x.length := Nat.min_le_right _ _
    have hne : [z] ++ p ≠ [] := by simp
    obtain ⟨s, z', hs⟩ : ∃ s z', [z] ++ p = s ++ [z'] :=
      ⟨([z] ++ p).dropLast, ([z] ++ p).getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hLp : L ++ p = (L' ++ s) ++ [z'] := by
      rw [hL, List.append_assoc, hs, ← List.append_assoc]
    have h1 : (x ++ rest).take j' = x.take j' := List.take_append_of_le_length hjx
    have pre : [z'] ++ x.take j' <+: [z'] ++ (x ++ rest).take (j - p.length) := by
      rw [List.prefix_append_right_inj, ← h1]
      exact List.take_prefix_take_left (Nat.min_le_left _ _)
    have suf : [z'] ++ (x ++ rest).take (j - p.length) <:+
        [z] ++ (p ++ (x ++ rest).take (j - p.length)) :=
      ⟨s, by rw [← List.append_assoc [z] p, hs, List.append_assoc]⟩
    have fz : FracPower e ([z'] ++ x.take j') := S47.frac_sub fe (pre.isInfix.trans suf.isInfix)
    have hxt : w.take j' = x.take j' := by rw [← hr, List.take_append_of_le_length hjx]
    have hwl : j' ≤ w.length := by rw [← hr, List.length_append]; omega
    have hmax' : C.MaxOcc ((L' ++ s) ++ [z']) (w.take j' ++ w.drop j') S := by
      rw [List.take_append_drop, ← hLp]; exact hmax
    have key := hC.overlap_lt_left (Y := L' ++ s) (q := [z']) (c := w.take j') (p := w.drop j')
      (X := S) hmax' (List.cons_ne_nil _ _) ha (by rw [List.take_append_drop]; exact hfa) he
      (by rw [hxt]; exact fz)
    rw [tau, List.length_take, min_eq_left hwl] at key
    have m1 := Nat.min_le_left a.length e.length
    have m2 := Nat.min_le_right a.length e.length
    have := key.2
    omega

end General

end BurnsideOdd.CLPROT
