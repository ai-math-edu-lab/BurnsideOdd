import BurnsideOdd.Tau11.LayoutOrdinary_wsucc

namespace BurnsideOdd.LayoutOrdinary

variable {α : Type*}

theorem glue_letters {w c : List α} {r d m : ℕ} (hp : 0 < c.length)
    (left : ∀ t, t < m → t < w.length → w[t]? = BurnsideOdd.pw c (r + t))
    (right : ∀ t, d ≤ t → t + c.length < w.length → w[t]? = w[t + c.length]?)
    (ov : d + c.length ≤ m) : ∀ t, t < w.length → w[t]? = BurnsideOdd.pw c (r + t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    by_cases tm : t < m
    · exact left t tm ht
    · have e := right (t - c.length) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      rw [← e, ih (t - c.length) (by omega) (by omega)]
      have : r + t = (r + (t - c.length)) + c.length := by omega
      rw [this, BurnsideOdd.pw_add_length]

theorem frac_of_letters {U c : List α} {r : ℕ} (hc : 0 < c.length)
    (h : ∀ t, t < U.length → U[t]? = BurnsideOdd.pw c (r + t)) : FracPower (c.rotate r) U := by
  refine ⟨U.length, (prefix_pow_of_letters (by rw [List.length_rotate]; exact hc)
    (fun i hi => ?_)).isInfix⟩
  rw [h i hi, BurnsideOdd.pw_rotate hc]

theorem period_prefix {M y₁ y₂ c c' : List α} (hc : 0 < c.length) (hlen : c'.length = c.length)
    (f₁ : FracPower c (M ++ y₁)) (f₂ : FracPower c' (M ++ y₂)) (hM : c.length ≤ M.length)
    (hy : y₁.length ≤ y₂.length) : y₁ <+: y₂ := by
  have key : ∀ t, t < M.length + y₁.length → (M ++ y₁)[t]? = (M ++ y₂)[t]? := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht
      by_cases tm : t < M.length
      · rw [List.getElem?_append_left tm, List.getElem?_append_left tm]
      · have p1 := f₁.period (t - c.length) (by rw [List.length_append]; omega)
        have p2 := f₂.period (t - c.length) (by rw [List.length_append, hlen]; omega)
        rw [hlen, Nat.sub_add_cancel (by omega)] at p2
        rw [Nat.sub_add_cancel (by omega)] at p1
        rw [← p1, ← p2, ih (t - c.length) (by omega) (by omega)]
  have e : y₁ = y₂.take y₁.length := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < y₁.length
    · have := key (M.length + i) (by omega)
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
        Nat.add_sub_cancel_left] at this
      rw [this, List.getElem?_take_of_lt hi]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  rw [e]
  exact List.take_prefix _ _

theorem seg_append_left {Co r : List α} {a b : ℕ} (hb : b ≤ Co.length) :
    S71d.seg (Co ++ r) a b = S71d.seg Co a b := by
  unfold S71d.seg
  rw [List.take_append_of_le_length hb]

theorem seg_of_append {A B : List α} {j : ℕ} (hj : A.length ≤ j) :
    S71d.seg (A ++ B) A.length j = B.take (j - A.length) := by
  unfold S71d.seg
  obtain ⟨k, rfl⟩ : ∃ k, j = A.length + k := ⟨j - A.length, by omega⟩
  simp only [Nat.add_sub_cancel_left]
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.drop_left]

end BurnsideOdd.LayoutOrdinary
