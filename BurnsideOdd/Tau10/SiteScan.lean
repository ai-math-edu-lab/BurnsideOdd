import BurnsideOdd.Sp12AOHat

namespace BurnsideOdd.LayoutStageNs

open RankCtx

variable {α : Type*} {C : RankCtx α}

private theorem left_piece {P w S U D : List α} {b : ℕ}
    (word : P ++ w ++ S = U ++ D) (start : P.length ≤ U.length)
    (over : P.length + w.length ≤ U.length + b) :
    ∃ K, K <:+: w ∧ K <:+: U ∧ w.length ≤ K.length+b := by
  obtain ⟨p,eu,tail⟩ := Sp12AO.split_left
    (show P ++ (w ++ S) = U ++ D by simpa [List.append_assoc] using word) start
  have len := congrArg List.length eu
  simp only [List.length_append] at len
  rcases List.append_eq_append_iff.mp tail with ⟨k,ep,_⟩ | ⟨k,ew,_⟩
  · refine ⟨w,List.infix_refl _,(List.prefix_append w k).isInfix.trans ?_,by omega⟩
    rw [← ep,eu]; exact (List.suffix_append P p).isInfix
  · exact ⟨p,⟨[],k,by simpa using ew.symm⟩,⟨P,[],by simp [eu]⟩,by omega⟩

theorem bounded_around_site (ax : C.Axioms) {κ cap : ℚ}
    {U q V a : List α} (site : C.MaxOcc U q V) (root : a ∈ C.Root)
    (frac : FracPower a q) (long : (C.τ+1)*a.length ≤ q.length)
    (size : (q.length : ℚ) ≤ cap*a.length)
    (left : S47.Bounded C κ U) (right : S47.Bounded C κ V)
    (room : κ+C.τ+1 ≤ cap) (floor : (C.τ : ℚ)+1 ≤ cap) :
    S47.Bounded C cap (U ++ q ++ V) := by
  apply (S47.bounded_iff_max ax floor _).mpr
  intro P w S word mx c hc fc
  have localBound {Y : List α} (hy : S47.Bounded C κ Y)
      (h : ∃ K, K <:+: w ∧ K <:+: Y ∧ w.length ≤ K.length + (C.τ+1)*c.length) :
      (w.length : ℚ) ≤ cap*c.length := by
    obtain ⟨K,kw,ky,hk⟩ := h
    have base := hy c hc K ky (S47.frac_sub fc kw)
    have d : (w.length : ℚ) ≤ K.length + ((C.τ:ℚ)+1)*c.length := by exact_mod_cast hk
    have r := mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℚ) c.length)
    linarith
  rcases lt_trichotomy P.length U.length with lt | eq | gt
  · apply localBound left
    have o := ax.occ_overlap word.symm mx hc fc site root frac lt
    have le := Nat.mul_le_mul_left (C.τ+1) (min_le_left c.length a.length)
    exact left_piece (by simpa [List.append_assoc] using word.symm)
      lt.le (by omega)
  · obtain ⟨_,ew,_⟩ := RankCtx.maxOcc_eq_of_start (C:=C) rfl word site mx eq.symm
    subst w
    rwa [ax.root_length_eq root hc frac fc long]
  · apply localBound right
    have endpoints := TC.maxOcc_end_lt_of_start_lt word site mx gt
    have totals := congrArg List.length word
    simp only [List.length_append] at totals
    have o := ax.occ_overlap word site root frac mx hc fc gt
    have le := Nat.mul_le_mul_left (C.τ+1) (min_le_right a.length c.length)
    have rev : S.reverse ++ w.reverse ++ P.reverse = V.reverse ++ (q.reverse ++ U.reverse) := by
      simpa only [List.reverse_append,List.append_assoc] using congrArg List.reverse word.symm
    obtain ⟨K,kw,kv,hl⟩ := left_piece (b:=(C.τ+1)*c.length) rev
      (by simp only [List.length_reverse]; omega) (by simp only [List.length_reverse]; omega)
    exact ⟨K.reverse,by simpa using List.reverse_infix.mpr kw,
      by simpa using List.reverse_infix.mpr kv,by simpa using hl⟩

end BurnsideOdd.LayoutStageNs
