import BurnsideOdd.Cost

namespace BurnsideOdd

variable {α : Type*}

theorem prefix_pow_of_letters {x c : List α} (hx : 0 < x.length)
    (h : ∀ i, i < c.length → c[i]? = pw x i) :
    c <+: (List.replicate c.length x).flatten := by
  have hle : c.length ≤ c.length * x.length := Nat.le_mul_of_pos_right _ hx
  refine prefix_of_getElem? ?_ ?_
  · rw [length_flatten_replicate]
    exact hle
  · intro i hi
    have hlt : i < (List.replicate c.length x).flatten.length := by
      rw [length_flatten_replicate]
      omega
    rw [h i hi, List.getElem?_eq_getElem hlt]
    exact getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hlt)

theorem fracPower_of_letters {b u : List α} (hb : 0 < b.length) {ρ : ℕ}
    (h : ∀ i, i < u.length → u[i]? = pw b (ρ + i)) : FracPower b u := by
  refine ⟨ρ + u.length, ?_⟩
  have hF : (List.replicate (ρ + u.length) b).flatten.length = (ρ + u.length) * b.length :=
    length_flatten_replicate _ _
  have hge : ρ + u.length ≤ (ρ + u.length) * b.length := Nat.le_mul_of_pos_right _ hb
  have hpre : u <+: ((List.replicate (ρ + u.length) b).flatten).drop ρ := by
    refine prefix_of_getElem? ?_ ?_
    · rw [List.length_drop, hF]
      omega
    · intro i hi
      have hlt : ρ + i < (List.replicate (ρ + u.length) b).flatten.length := by
        rw [hF]
        omega
      rw [h i hi, List.getElem?_drop, List.getElem?_eq_getElem hlt]
      exact getElem?_flatten_replicate _ _ (List.getElem?_eq_getElem hlt)
  exact hpre.isInfix.trans (List.drop_suffix _ _).isInfix

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.tau_pos (hC : C.Axioms) {b : List α} (hb : b ∈ C.Root) : 1 ≤ C.τ := by
  by_contra h
  have h0 : C.τ = 0 := by omega
  apply hC.cor_4_6 b hb b hb
  rw [h0]
  exact ⟨[], b, by simp⟩

theorem Axioms.overlap_lt (hC : C.Axioms) {X p c q Y a b : List α}
    (hmax : C.MaxOcc X (p ++ c) (q ++ Y)) (hq : q ≠ [])
    (ha : a ∈ C.Root) (hza : FracPower a (p ++ c))
    (hb : b ∈ C.Root) (hub : FracPower b (c ++ q)) :
    c.length < 2 * max a.length b.length ∧
      c.length < (C.τ + 1) * min a.length b.length := by
  have hal := (hC.root_primitive a ha).length_pos
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨ρ, hρ⟩ := hza.letters
  obtain ⟨r, hr⟩ := hub.letters
  have hc1 : ∀ i, i < c.length → c[i]? = pw a (ρ + p.length + i) := by
    intro i hi
    have h1 : p.length ≤ p.length + i := by omega
    have h2 : p.length + i < (p ++ c).length := by rw [List.length_append]; omega
    have e := hρ (p.length + i) h2
    rw [List.getElem?_append_right h1, Nat.add_sub_cancel_left] at e
    rw [e, Nat.add_assoc]
  have hc2 : ∀ i, i < c.length → c[i]? = pw b (r + i) := by
    intro i hi
    have h2 : i < (c ++ q).length := by rw [List.length_append]; omega
    have e := hr i h2
    rw [List.getElem?_append_left hi] at e
    exact e
  obtain ⟨x', hx'def⟩ : ∃ x', x' = a.rotate (ρ + p.length) := ⟨_, rfl⟩
  obtain ⟨y', hy'def⟩ : ∃ y', y' = b.rotate r := ⟨_, rfl⟩
  have hx'l : x'.length = a.length := by rw [hx'def, List.length_rotate]
  have hy'l : y'.length = b.length := by rw [hy'def, List.length_rotate]
  have hx' : x' ∈ C.Root := by rw [hx'def]; exact hC.root_rotate a ha _
  have hy' : y' ∈ C.Root := by rw [hy'def]; exact hC.root_rotate b hb _
  have hcx : ∀ i, i < c.length → c[i]? = pw x' i := by
    intro i hi
    rw [hc1 i hi, hx'def, pw_rotate hal]
  have hcy : ∀ i, i < c.length → c[i]? = pw y' i := by
    intro i hi
    rw [hc2 i hi, hy'def, pw_rotate hbl]
  have hpx : c <+: (List.replicate c.length x').flatten :=
    prefix_pow_of_letters (by rw [hx'l]; exact hal) hcx
  have hpy : c <+: (List.replicate c.length y').flatten :=
    prefix_pow_of_letters (by rw [hy'l]; exact hbl) hcy
  by_cases hxy : x' = y'
  ·
    exfalso
    have hfrac : FracPower a (p ++ (c ++ q)) := by
      refine fracPower_of_letters hal (ρ := ρ) ?_
      intro i hi
      rcases Nat.lt_or_ge i p.length with h | h
      · have h2 : i < (p ++ c).length := by rw [List.length_append]; omega
        have e := hρ i h2
        rw [List.getElem?_append_left h] at e
        rw [List.getElem?_append_left h, e]
      · have h2 : i - p.length < (c ++ q).length := by
          rw [List.length_append] at hi
          omega
        rw [List.getElem?_append_right h, hr _ h2, ← pw_rotate hbl, ← hy'def, ← hxy,
          hx'def, pw_rotate hal,
          show ρ + p.length + (i - p.length) = ρ + i by omega]
    have hfr : C.IsFrac ([] ++ (p ++ c) ++ q) := by
      refine ⟨a, ha, ?_⟩
      rw [List.nil_append, List.append_assoc]
      exact hfrac
    exact hq (hmax.2 [] q X Y (by simp) rfl hfr).2
  · rcases Nat.le_total x'.length y'.length with hle | hle
    · obtain ⟨h1, h2⟩ := hC.common_prefix_roots hx' hy' hxy hle hpx hpy
      rw [hy'l] at h1
      rw [hx'l] at h2
      rw [hx'l, hy'l] at hle
      rw [Nat.max_eq_right hle, Nat.min_eq_left hle]
      exact ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hC.common_prefix_roots hy' hx' (Ne.symm hxy) hle hpy hpx
      rw [hx'l] at h1
      rw [hy'l] at h2
      rw [hx'l, hy'l] at hle
      rw [Nat.max_eq_left hle, Nat.min_eq_right hle]
      exact ⟨h1, h2⟩

end RankCtx

end BurnsideOdd
