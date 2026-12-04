import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.List.PeriodicityLemma

namespace BurnsideOdd

variable {α : Type*}

theorem periodic_add_mul {x : ℕ → α} {p : ℕ} (hx : ∀ i, x (i + p) = x i) (i n : ℕ) :
    x (i + n * p) = x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + (n + 1) * p = i + n * p + p by ring, hx, ih]

theorem periodic_mod {x : ℕ → α} {p : ℕ} (hx : ∀ i, x (i + p) = x i) (i : ℕ) :
    x i = x (i % p) := by
  have hi : i = i % p + (i / p) * p := by
    have := Nat.mod_add_div i p
    rw [Nat.mul_comm] at this
    omega
  conv_lhs => rw [hi]
  exact periodic_add_mul hx _ _

theorem eq_of_shift_agree {x : ℕ → α} {p d : ℕ} (hp : 0 < p) (hx : ∀ i, x (i + p) = x i)
    (h : ∀ i, i < p → x i = x (i + d)) : ∀ i, x (i + d) = x i := by
  intro i
  have h2 : x (i + d) = x (i % p + d) := by
    have e : i + d = (i % p + d) + (i / p) * p := by
      have := Nat.mod_add_div i p
      rw [Nat.mul_comm] at this
      omega
    rw [e]
    exact periodic_add_mul hx _ _
  rw [periodic_mod hx i, h2]
  exact (h (i % p) (Nat.mod_lt i hp)).symm

theorem fine_wilf_fun {f : ℕ → α} {p q N : ℕ}
    (hp : ∀ i, i + p < N → f i = f (i + p)) (hq : ∀ i, i + q < N → f i = f (i + q))
    (hN : p + q - Nat.gcd p q ≤ N) :
    ∀ i, i + Nat.gcd p q < N → f i = f (i + Nat.gcd p q) := by
  have hlen : ((List.range N).map f).length = N := by simp
  have hget : ∀ i, i < N → ((List.range N).map f)[i]? = some (f i) := by
    intro i h
    simp [List.getElem?_range h]
  have per : ∀ d, (∀ i, i + d < N → f i = f (i + d)) →
      ((List.range N).map f).HasPeriod d := by
    intro d hd
    rw [List.hasPeriod_iff_getElem?]
    intro i hi
    rw [hlen] at hi
    rw [hget i (by omega), hget (i + d) (by omega), hd i (by omega)]
  have hg := List.HasPeriod.gcd (per p hp) (per q hq) (by rw [hlen]; exact hN)
  rw [List.hasPeriod_iff_getElem?] at hg
  intro i hi
  have := hg i (by rw [hlen]; omega)
  rw [hget i (by omega), hget _ hi] at this
  exact Option.some.inj this

theorem eq_mod_of_period_on {f : ℕ → α} {g P : ℕ} (hg : 0 < g)
    (h : ∀ i, i + g < P → f i = f (i + g)) : ∀ a, a < P → f a = f (a % g) := by
  intro a
  induction a using Nat.strongRecOn with
  | _ a ih =>
    intro ha
    by_cases hlt : a < g
    · rw [Nat.mod_eq_of_lt hlt]
    · have h1 := h (a - g) (by omega)
      rw [show a - g + g = a by omega] at h1
      rw [← h1, ih (a - g) (by omega) (by omega)]
      have e : (a - g) % g = a % g := by
        conv_rhs => rw [show a = (a - g) + g by omega]
        rw [Nat.add_mod_right]
      rw [e]

theorem period_of_dvd {f : ℕ → α} {P g N : ℕ} (hP : 0 < P) (hg : 0 < g) (hdvd : g ∣ P)
    (hf : ∀ i, f (i + P) = f i) (hPN : P ≤ N) (h : ∀ i, i + g < N → f i = f (i + g)) :
    ∀ i, f (i + g) = f i := by
  intro i
  rw [periodic_mod hf (i + g), periodic_mod hf i]
  have ha : (i + g) % P < N := Nat.lt_of_lt_of_le (Nat.mod_lt _ hP) hPN
  have hb : i % P < N := Nat.lt_of_lt_of_le (Nat.mod_lt _ hP) hPN
  rw [eq_mod_of_period_on hg h _ ha, eq_mod_of_period_on hg h _ hb,
    Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]

theorem lemma_4_9 {x y : ℕ → α} {p q N : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hx : ∀ i, x (i + p) = x i) (hy : ∀ i, y (i + q) = y i)
    (hagree : ∀ i, i < N → x i = y i) (hN : p + q - Nat.gcd p q ≤ N) :
    (∀ i, x (i + Nat.gcd p q) = x i) ∧ ∀ i, x i = y i := by
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  have hgp : Nat.gcd p q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
  have hgq : Nat.gcd p q ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  have hxp : ∀ i, i + p < N → x i = x (i + p) := fun i _ => (hx i).symm
  have hxq : ∀ i, i + q < N → x i = x (i + q) := fun i hi => by
    rw [hagree i (by omega), hagree (i + q) hi, hy]
  have fw := fine_wilf_fun hxp hxq hN
  have hxg : ∀ i, x (i + Nat.gcd p q) = x i :=
    period_of_dvd hp hg (Nat.gcd_dvd_left p q) hx (by omega) fw
  have fwy : ∀ i, i + Nat.gcd p q < N → y i = y (i + Nat.gcd p q) := fun i hi => by
    rw [← hagree i (by omega), ← hagree (i + Nat.gcd p q) hi]
    exact fw i hi
  have hyg : ∀ i, y (i + Nat.gcd p q) = y i :=
    period_of_dvd hq hg (Nat.gcd_dvd_right p q) hy (by omega) fwy
  refine ⟨hxg, fun i => ?_⟩
  rw [periodic_mod hxg i, periodic_mod hyg i]
  exact hagree _ (by have := Nat.mod_lt i hg; omega)

theorem lemma_4_9_primitive {x y : ℕ → α} {p q N : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hx : ∀ i, x (i + p) = x i) (hy : ∀ i, y (i + q) = y i)
    (hminx : ∀ d, 0 < d → d < p → ¬ ∀ i, x (i + d) = x i)
    (hminy : ∀ d, 0 < d → d < q → ¬ ∀ i, y (i + d) = y i)
    (hagree : ∀ i, i < N → x i = y i) (hN : p + q - Nat.gcd p q ≤ N) :
    p = q ∧ ∀ i, x i = y i := by
  obtain ⟨hxg, hxy⟩ := lemma_4_9 hp hq hx hy hagree hN
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  have hgp : Nat.gcd p q ≤ p := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
  have hgq : Nat.gcd p q ≤ q := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  have e1 : Nat.gcd p q = p := by
    by_contra hne
    exact hminx _ hg (by omega) hxg
  have e2 : Nat.gcd p q = q := by
    by_contra hne
    refine hminy _ hg (by omega) (fun i => ?_)
    rw [← hxy, ← hxy]
    exact hxg i
  exact ⟨by omega, hxy⟩

theorem lemma_4_10 {x y : ℕ → α} {p q N v : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hx : ∀ i, x (i + p) = x i) (hy : ∀ i, y (i + q) = y i)
    (hne : ¬ ∀ i, x i = y i) (hagree : ∀ i, i < N → x i = y i) :
    N < 2 * q ∧ (v * p + p ≤ N → v * p < q) := by
  have hg : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
  have hlt : N < p + q - Nat.gcd p q := by
    by_contra h
    exact hne (lemma_4_9 hp (by omega) hx hy hagree (by omega)).2
  exact ⟨by omega, fun h => by omega⟩

end BurnsideOdd
