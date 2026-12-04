import BurnsideOdd.ToggleD
import BurnsideOdd.FinWideC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace BurnsideOdd

namespace LemF12C

variable {α : Type*}

theorem frac_pw {a w : List α} (h : FracPower a w) :
    ∃ s, ∀ j, j < w.length → w[j]? = pw a (s + j) := by
  obtain ⟨N, P, Q, e⟩ := h
  refine ⟨P.length, fun j hj => ?_⟩
  have hlen : (P ++ w ++ Q).length = N * a.length := by
    rw [e, length_flatten_replicate]
  simp only [List.length_append] at hlen
  have hi : P.length + j < N * a.length := by omega
  rw [← L515.getElem?_pow hi, ← e, List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem winv_winv {inv : α → α} (hinv : ∀ x, inv (inv x) = x) (w : List α) :
    winv inv (winv inv w) = w := by
  have e : (inv ∘ inv) = id := funext hinv
  simp [winv, List.map_reverse, e]

theorem pw_add_mul (a : List α) (i k : ℕ) : pw a (i + a.length * k) = pw a i := by
  unfold pw
  rw [Nat.add_mul_mod_self_left]

theorem opp_half {inv : α → α} (hinv : ∀ x, inv (inv x) = x) (hne : ∀ x, inv x ≠ x)
    {a w : List α} (hpos : 0 < a.length) (hred : L515.PwRed inv a)
    (h1 : FracPower a w) (h2 : FracPower (winv inv a) w) : 2 * w.length < a.length := by
  by_contra hc
  have hc' : a.length ≤ 2 * w.length := by omega
  obtain ⟨s, hs⟩ := frac_pw h1
  have h2' : FracPower a (winv inv w) := by
    have := fracPower_winv inv h2
    rwa [winv_winv hinv] at this
  obtain ⟨t, ht⟩ := frac_pw h2'
  have hwl : (winv inv w).length = w.length := winv_length _ _
  have hL : 0 < w.length := by omega
  have key : ∀ j, j < w.length →
      pw a (t + (w.length - 1 - j)) = Option.map inv (pw a (s + j)) := by
    intro j hj
    have hj' : w.length - 1 - j < (winv inv w).length := by rw [hwl]; omega
    rw [← ht (w.length - 1 - j) hj', ← hs j hj]
    unfold winv
    rw [List.getElem?_map, List.getElem?_reverse (by omega)]
    congr 2
    omega
  set p := a.length with hp
  set D := t + (w.length - 1) + p * (s + 1) - s with hD
  have hDge : s ≤ t + (w.length - 1) + p * (s + 1) := by
    have : s + 1 ≤ p * (s + 1) := Nat.le_mul_of_pos_left _ hpos
    omega
  have hdm := Nat.div_add_mod D p
  have hml : D % p < p := Nat.mod_lt _ hpos
  set q := D / p
  set mm := D % p
  set j := mm / 2 with hj
  have hjL : j < w.length := by omega
  have hjm : mm = 2 * j + mm % 2 := by omega
  have hidx : t + (w.length - 1 - j) + p * (s + 1) = (s + j + mm % 2) + p * q := by omega
  have e1 : pw a (t + (w.length - 1 - j)) = pw a (s + j + mm % 2) := by
    rw [← pw_add_mul a (t + (w.length - 1 - j)) (s + 1),
      show t + (w.length - 1 - j) + a.length * (s + 1) = s + j + mm % 2 + a.length * q from hidx]
    exact pw_add_mul a _ q
  obtain ⟨x, hx⟩ : ∃ x, pw a (s + j) = some x := ⟨_, L515.pw_eq_some hpos _⟩
  have hk := key j hjL
  rw [e1, hx, Option.map_some] at hk
  rcases Nat.mod_two_eq_zero_or_one mm with h0 | h0
  · rw [h0, Nat.add_zero, hx] at hk
    exact hne x (Option.some.inj hk).symm
  · rw [h0] at hk
    exact hred (s + j) x (inv x) hx hk rfl

theorem opp_half_rot {inv : α → α} (hinv : ∀ x, inv (inv x) = x) (hne : ∀ x, inv x ≠ x)
    {e b c w : List α} (hpos : 0 < e.length) (hred : L515.PwRed inv e) (hb : b ~r e)
    (hc : c ~r e) (h1 : FracPower b w) (h2 : FracPower (winv inv c) w) :
    2 * w.length < b.length := by
  have hbe : b.length = e.length := hb.perm.length_eq
  rw [hbe]
  exact opp_half hinv hne hpos hred (FinWide.frac_of_rot hb h1)
    (FinWide.frac_of_rot (FinWide.winv_rot inv hc) h2)

end LemF12C

end BurnsideOdd
