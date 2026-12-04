import Mathlib.Tactic.Common
import Mathlib.Data.Nat.Notation

namespace BurnsideOdd

def tm (n : ℕ) : Bool :=
  if h : n = 0 then false else xor (n % 2 == 1) (tm (n / 2))
decreasing_by omega

theorem tm_zero : tm 0 = false := by
  rw [tm]; simp

theorem tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by
  by_cases h : n = 0
  · subst h; rfl
  · conv_lhs => rw [tm]
    have h2 : 2 * n ≠ 0 := by omega
    have h3 : 2 * n / 2 = n := by omega
    have h4 : 2 * n % 2 = 0 := by omega
    simp [h2, h3, h4]

theorem tm_two_mul_add_one (n : ℕ) : tm (2 * n + 1) = !tm n := by
  conv_lhs => rw [tm]
  have h1 : (2 * n + 1) / 2 = n := by omega
  have h2 : (2 * n + 1) % 2 = 1 := by omega
  simp [h1, h2]

theorem odd_of_tm_eq_succ {k : ℕ} (h : tm k = tm (k + 1)) : k % 2 = 1 := by
  by_contra hk
  obtain ⟨n, rfl⟩ : ∃ n, k = 2 * n := ⟨k / 2, by omega⟩
  rw [tm_two_mul, tm_two_mul_add_one] at h
  cases hn : tm n <;> simp [hn] at h

theorem tm_no_cube (k : ℕ) : ¬ (tm k = tm (k + 1) ∧ tm (k + 1) = tm (k + 2)) := by
  rintro ⟨h1, h2⟩
  have a := odd_of_tm_eq_succ h1
  have b := odd_of_tm_eq_succ h2
  omega

theorem exists_tm_eq_succ (k : ℕ) : ∃ j, k ≤ j ∧ j ≤ k + 3 ∧ tm j = tm (j + 1) := by
  by_contra hcon
  have hne : ∀ j, k ≤ j → j ≤ k + 3 → tm j ≠ tm (j + 1) := fun j h1 h2 h3 =>
    hcon ⟨j, h1, h2, h3⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 * n + 1 = k ∨ 2 * n + 1 = k + 1 := ⟨k / 2, by omega⟩
  have h1 : tm (2 * n + 1) ≠ tm (2 * n + 1 + 1) := hne _ (by omega) (by omega)
  have h2 : tm (2 * n + 3) ≠ tm (2 * n + 3 + 1) := hne _ (by omega) (by omega)
  have e1 : tm (2 * n + 1 + 1) = tm (n + 1) := by
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]; exact tm_two_mul _
  have e2 : tm (2 * n + 3) = !tm (n + 1) := by
    rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega]; exact tm_two_mul_add_one _
  have e3 : tm (2 * n + 3 + 1) = tm (n + 2) := by
    rw [show 2 * n + 3 + 1 = 2 * (n + 2) by omega]; exact tm_two_mul _
  rw [tm_two_mul_add_one, e1] at h1
  rw [e2, e3] at h2
  have a : tm n = tm (n + 1) := by
    cases h : tm n <;> cases h' : tm (n + 1) <;> simp_all
  have b : tm (n + 1) = tm (n + 1 + 1) := by
    show tm (n + 1) = tm (n + 2)
    cases h : tm (n + 1) <;> cases h' : tm (n + 2) <;> simp_all
  exact tm_no_cube n ⟨a, b⟩

def Overlap (f : ℕ → Bool) (i p : ℕ) : Prop :=
  0 < p ∧ ∀ j, j ≤ p → f (i + j) = f (i + j + p)

theorem tm_overlapFree : ∀ p i, ¬ Overlap tm i p := by
  intro p
  induction p using Nat.strongRecOn with
  | _ p ih =>
    rintro i ⟨hp, h⟩
    obtain ⟨r, rfl | rfl⟩ : ∃ r, p = 2 * r ∨ p = 2 * r + 1 := ⟨p / 2, by omega⟩
    ·
      have hr : 0 < r := by omega
      obtain ⟨s, rfl | rfl⟩ : ∃ s, i = 2 * s ∨ i = 2 * s + 1 := ⟨i / 2, by omega⟩
      · apply ih r (by omega) s
        refine ⟨hr, fun j hj => ?_⟩
        have := h (2 * j) (by omega)
        rw [show 2 * s + 2 * j = 2 * (s + j) by omega,
          show 2 * (s + j) + 2 * r = 2 * (s + j + r) by omega, tm_two_mul, tm_two_mul] at this
        exact this
      · apply ih r (by omega) s
        refine ⟨hr, fun j hj => ?_⟩
        have := h (2 * j) (by omega)
        rw [show 2 * s + 1 + 2 * j = 2 * (s + j) + 1 by omega,
          show 2 * (s + j) + 1 + 2 * r = 2 * (s + j + r) + 1 by omega,
          tm_two_mul_add_one, tm_two_mul_add_one] at this
        simpa using this
    ·
      by_cases hr0 : r = 0
      ·
        subst hr0
        have a0 := h 0 (by omega)
        have a1 := h 1 (by omega)
        have a0' : tm i = tm (i + 1) := by simpa using a0
        have a1' : tm (i + 1) = tm (i + 2) := by simpa using a1
        exact tm_no_cube i ⟨a0', a1'⟩
      obtain ⟨j, hj1, hj2, hj⟩ := exists_tm_eq_succ i
      obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
      have hjodd := odd_of_tm_eq_succ hj
      by_cases hd : d + 1 ≤ 2 * r + 1
      ·
        have a := h d (by omega)
        have b := h (d + 1) hd
        have c : tm (i + d + (2 * r + 1)) = tm (i + d + (2 * r + 1) + 1) := by
          rw [← a, hj]
          rw [show i + d + (2 * r + 1) + 1 = i + (d + 1) + (2 * r + 1) by omega]
          exact b
        have := odd_of_tm_eq_succ c
        omega
      ·
        have hd3 : d = 3 := by omega
        have hr1 : r = 1 := by omega
        subst hd3
        subst hr1
        have a0 := h 0 (by omega)
        have a1 := h 1 (by omega)
        have a0' : tm i = tm (i + 3) := by simpa using a0
        have a1' : tm (i + 1) = tm (i + 3 + 1) := by simpa using a1
        have c : tm i = tm (i + 1) := by rw [a0', hj, ← a1']
        have := odd_of_tm_eq_succ c
        omega

def m (i : ℕ) : ℕ := if tm (i + 2) then 2 else 1

theorem m_mem (i : ℕ) : m i = 1 ∨ m i = 2 := by
  unfold m; split <;> simp

theorem m_eq_iff (i j : ℕ) : m i = m j ↔ tm (i + 2) = tm (j + 2) := by
  unfold m
  cases tm (i + 2) <;> cases tm (j + 2) <;> simp

theorem m_BBb_free (i p : ℕ) (hp : 0 < p) : ¬ ∀ j, j ≤ p → m (i + j) = m (i + j + p) := by
  intro h
  apply tm_overlapFree p (i + 2)
  refine ⟨hp, fun j hj => ?_⟩
  have := (m_eq_iff _ _).1 (h j hj)
  rw [show i + 2 + j = i + j + 2 by omega, show i + j + 2 + p = i + j + p + 2 by omega]
  exact this

theorem tm_values :
    tm 3 = false ∧ tm 4 = true ∧ tm 5 = false ∧ tm 6 = false ∧ tm 7 = true ∧ tm 8 = true ∧
    tm 9 = false ∧ tm 10 = false ∧ tm 11 = true ∧ tm 12 = false ∧ tm 13 = true ∧
    tm 14 = true ∧ tm 15 = false ∧ tm 16 = true := by
  have t1 : tm 1 = true := by simpa [tm_zero] using tm_two_mul_add_one 0
  have t2 : tm 2 = true := by simpa [t1] using tm_two_mul 1
  have t3 : tm 3 = false := by simpa [t1] using tm_two_mul_add_one 1
  have t4 : tm 4 = true := by simpa [t2] using tm_two_mul 2
  have t5 : tm 5 = false := by simpa [t2] using tm_two_mul_add_one 2
  have t6 : tm 6 = false := by simpa [t3] using tm_two_mul 3
  have t7 : tm 7 = true := by simpa [t3] using tm_two_mul_add_one 3
  have t8 : tm 8 = true := by simpa [t4] using tm_two_mul 4
  refine ⟨t3, t4, t5, t6, t7, t8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [t4] using tm_two_mul_add_one 4
  · simpa [t5] using tm_two_mul 5
  · simpa [t5] using tm_two_mul_add_one 5
  · simpa [t6] using tm_two_mul 6
  · simpa [t6] using tm_two_mul_add_one 6
  · simpa [t7] using tm_two_mul 7
  · simpa [t7] using tm_two_mul_add_one 7
  · simpa [t8] using tm_two_mul 8

theorem m_values :
    m 1 = 1 ∧ m 2 = 2 ∧ m 3 = 1 ∧ m 4 = 1 ∧ m 5 = 2 ∧ m 6 = 2 ∧ m 7 = 1 ∧ m 8 = 1 ∧
    m 9 = 2 ∧ m 10 = 1 ∧ m 11 = 2 ∧ m 12 = 2 ∧ m 13 = 1 ∧ m 14 = 2 := by
  obtain ⟨h3, h4, h5, h6, h7, h8, hBase, hMid, h11, h12, hUpper, hTop, h15, hLarge⟩ := tm_values
  unfold m
  simp [h3, h4, h5, h6, h7, h8, hBase, hMid, h11, h12, hUpper, hTop, h15, hLarge]

end BurnsideOdd
