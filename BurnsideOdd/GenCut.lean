import BurnsideOdd.GenInit

namespace BurnsideOdd

variable {α ι : Type*}

theorem split3 (u : List α) (m : ℕ) (h : 2 * m ≤ u.length) :
    ∃ x k y, u = x ++ k ++ y ∧ x.length = m ∧ y.length = m := by
  refine ⟨u.take m, (u.drop m).take (u.length - 2 * m), (u.drop m).drop (u.length - 2 * m),
    ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]
    omega
  · rw [List.length_drop, List.length_drop]
    omega

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.occ_overlap (hC : C.Axioms) {P u S P₂ u₂ S₂ a a₂ : List α}
    (hA : P ++ u ++ S = P₂ ++ u₂ ++ S₂) (hM : C.MaxOcc P u S) (ha : a ∈ C.Root)
    (hfa : FracPower a u) (hM₂ : C.MaxOcc P₂ u₂ S₂) (ha₂ : a₂ ∈ C.Root)
    (hfa₂ : FracPower a₂ u₂) (hlt : P.length < P₂.length) :
    P.length + u.length < P₂.length + (C.τ + 1) * min a.length a₂.length := by
  have hal := (hC.root_primitive a ha).length_pos
  have hal₂ := (hC.root_primitive a₂ ha₂).length_pos
  have hmin : 0 < (C.τ + 1) * min a.length a₂.length := Nat.mul_pos (by omega) (by omega)
  have h0 : P ++ (u ++ S) = P₂ ++ (u₂ ++ S₂) := by simpa [List.append_assoc] using hA
  rcases List.append_eq_append_iff.mp h0 with ⟨p, hP₂, hrest⟩ | ⟨p', hP, -⟩
  · have hlp := congrArg List.length hP₂
    rw [List.length_append] at hlp
    have hpne : p ≠ [] := by
      intro h
      rw [h, List.length_nil] at hlp
      omega
    rcases List.append_eq_append_iff.mp hrest with ⟨d, hp, -⟩ | ⟨c, hu, hrest2⟩
    · have hl := congrArg List.length hp
      rw [List.length_append] at hl
      omega
    · have hlu := congrArg List.length hu
      rw [List.length_append] at hlu
      have hcontained : ∀ r, c = u₂ ++ r → S₂ = r ++ S → False := by
        intro r hc hS₂
        have hfr : C.IsFrac (p ++ u₂ ++ r) := by
          have e : p ++ u₂ ++ r = u := by
            rw [hu, hc]
            simp [List.append_assoc]
          rw [e]
          exact ⟨a, ha, hfa⟩
        exact hpne (hM₂.2 p r P S hP₂ hS₂ hfr).1
      rcases List.append_eq_append_iff.mp hrest2 with ⟨r, hc, hS₂⟩ | ⟨q, hu₂, hS⟩
      · exact (hcontained r hc hS₂).elim
      · by_cases hq : q = []
        · exfalso
          refine hcontained [] ?_ ?_
          · rw [hu₂, hq]
            simp
          · rw [hS, hq]
            simp
        · have hM' : C.MaxOcc P (p ++ c) (q ++ S₂) := by
            rw [← hu, ← hS]
            exact hM
          have hza : FracPower a (p ++ c) := by
            rw [← hu]
            exact hfa
          have hub : FracPower a₂ (c ++ q) := by
            rw [← hu₂]
            exact hfa₂
          have hov := (hC.overlap_lt hM' hq ha hza ha₂ hub).2
          omega
  · have hl := congrArg List.length hP
    rw [List.length_append] at hl
    omega

end RankCtx

structure OccData (α : Type*) where
  P : List α
  u : List α
  S : List α
  a : List α
  v : List α

def OccOK (C : RankCtx α) (A : List α) (o : OccData α) : Prop :=
  A = o.P ++ o.u ++ o.S ∧ C.MaxOcc o.P o.u o.S ∧ o.a ∈ C.Root ∧ C.IsCompl o.a o.u o.v ∧
    (2 * C.S + 3 * C.τ + 3) * o.a.length ≤ o.u.length ∧
    o.u.length + (4 * C.S + 3 * C.τ + 4) * o.a.length ≤ C.n * o.a.length

end BurnsideOdd
