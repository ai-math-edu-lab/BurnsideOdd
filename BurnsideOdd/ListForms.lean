import BurnsideOdd.Periodic
import BurnsideOdd.WordLemmas
import Mathlib.Data.List.Rotate

namespace BurnsideOdd

variable {α : Type*}

def pw (w : List α) (i : ℕ) : Option α := w[i % w.length]?

theorem pw_add_length (w : List α) (i : ℕ) : pw w (i + w.length) = pw w i := by
  unfold pw
  rw [Nat.add_mod_right]

theorem pw_of_lt {w : List α} {i : ℕ} (h : i < w.length) : pw w i = w[i]? := by
  unfold pw
  rw [Nat.mod_eq_of_lt h]

theorem length_flatten_replicate (n : ℕ) (x : List α) :
    (List.replicate n x).flatten.length = n * x.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

theorem getElem?_flatten_replicate {x : List α} {a : α} :
    ∀ (n i : ℕ), (List.replicate n x).flatten[i]? = some a → pw x i = some a := by
  intro n
  induction n with
  | zero =>
    intro i h
    simp at h
  | succ n ih =>
    intro i h
    rw [List.replicate_succ, List.flatten_cons] at h
    rcases Nat.lt_or_ge i x.length with hi | hi
    · rw [List.getElem?_append_left hi] at h
      rw [pw_of_lt hi]
      exact h
    · rw [List.getElem?_append_right hi] at h
      have e := pw_add_length x (i - x.length)
      rw [show i - x.length + x.length = i by omega] at e
      rw [e]
      exact ih _ h

theorem pw_eq_of_prefix {x c : List α} {n i : ℕ} (hc : c <+: (List.replicate n x).flatten)
    (hi : i < c.length) : pw x i = some c[i] := by
  obtain ⟨t, ht⟩ := hc
  apply getElem?_flatten_replicate n i
  rw [← ht, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem getElem?_append_pw {x y : List α} (hxy : ∀ i, pw x i = pw y i) (i : ℕ)
    (hi : i < x.length + y.length) : (x ++ y)[i]? = pw x i := by
  rcases Nat.lt_or_ge i x.length with h | h
  · rw [List.getElem?_append_left h, pw_of_lt h]
  · have h2 : i - x.length < y.length := by omega
    have e := pw_add_length x (i - x.length)
    rw [show i - x.length + x.length = i by omega] at e
    rw [List.getElem?_append_right h, ← pw_of_lt h2, ← hxy, e]

theorem lemma_4_9_list {x y c : List α} {n k : ℕ}
    (hcx : c <+: (List.replicate n x).flatten) (hcy : c <+: (List.replicate k y).flatten)
    (hlen : x.length + y.length - Nat.gcd x.length y.length ≤ c.length) :
    x ++ y = y ++ x := by
  by_cases hx : x = []
  · subst hx
    simp
  by_cases hy : y = []
  · subst hy
    simp
  have hxl : 0 < x.length := List.length_pos_iff.mpr hx
  have hyl : 0 < y.length := List.length_pos_iff.mpr hy
  have agree : ∀ i, i < c.length → pw x i = pw y i := by
    intro i hi
    rw [pw_eq_of_prefix hcx hi, pw_eq_of_prefix hcy hi]
  obtain ⟨-, hxy⟩ := lemma_4_9 (x := pw x) (y := pw y) (p := x.length) (q := y.length)
    (N := c.length) hxl hyl (pw_add_length x) (pw_add_length y) agree hlen
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i (x.length + y.length) with hi | hi
  · have hi' : i < y.length + x.length := by omega
    rw [getElem?_append_pw hxy i hi, getElem?_append_pw (fun j => (hxy j).symm) i hi']
    exact hxy i
  · have h1 : (x ++ y).length ≤ i := by rw [List.length_append]; omega
    have h2 : (y ++ x).length ≤ i := by rw [List.length_append]; omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem lemma_4_9_list' {x y c : List α} {n k : ℕ} (hne : x ++ y ≠ y ++ x)
    (hcx : c <+: (List.replicate n x).flatten) (hcy : c <+: (List.replicate k y).flatten) :
    c.length < x.length + y.length - Nat.gcd x.length y.length := by
  by_contra h
  exact hne (lemma_4_9_list hcx hcy (by omega))

def Primitive (a : List α) : Prop :=
  ∀ (u : List α) (k : ℕ), a = (List.replicate k u).flatten → k = 1

theorem getElem?_take_lt (a : List α) {g j : ℕ} (hj : j < g) (hg : g ≤ a.length) :
    (a.take g)[j]? = a[j]? := by
  have h : j < (a.take g).length := by rw [List.length_take]; omega
  have e : (a.take g ++ a.drop g)[j]? = (a.take g)[j]? := List.getElem?_append_left h
  rw [List.take_append_drop] at e
  exact e.symm

theorem Primitive.minimal_period {a : List α} (ha : Primitive a) :
    ∀ d, 0 < d → d < a.length → ¬ ∀ i, pw a (i + d) = pw a i := by
  intro d hd hda hper
  have hal : 0 < a.length := by omega
  obtain ⟨hg, -⟩ := lemma_4_9 (x := pw a) (y := pw a) (p := d) (q := a.length)
    (N := d + a.length) hd hal hper (pw_add_length a) (fun _ _ => rfl) (Nat.sub_le _ _)
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd d a.length := ⟨_, rfl⟩
  rw [← hgdef] at hg
  have hgpos : 0 < g := by rw [hgdef]; exact Nat.gcd_pos_of_pos_left _ hd
  have hgd : g ≤ d := by rw [hgdef]; exact Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)
  obtain ⟨k, hk⟩ : g ∣ a.length := by rw [hgdef]; exact Nat.gcd_dvd_right _ _
  have hu : (a.take g).length = g := by rw [List.length_take]; omega
  have hlenF : (List.replicate k (a.take g)).flatten.length = a.length := by
    rw [length_flatten_replicate, hu, hk, Nat.mul_comm]
  have key : a = (List.replicate k (a.take g)).flatten := by
    apply List.ext_getElem?
    intro i
    rcases Nat.lt_or_ge i a.length with hi | hi
    · have hlt : i < (List.replicate k (a.take g)).flatten.length := by rw [hlenF]; exact hi
      have h1 := getElem?_flatten_replicate k i (List.getElem?_eq_getElem hlt)
      have e1 : pw (a.take g) i = a[i % g]? := by
        unfold pw
        rw [hu]
        exact getElem?_take_lt a (Nat.mod_lt i hgpos) (by omega)
      have e2 : pw a i = a[i % g]? := by
        rw [periodic_mod (x := pw a) hg i]
        exact pw_of_lt (by have := Nat.mod_lt i hgpos; omega)
      rw [List.getElem?_eq_getElem hlt, ← h1, e1, ← e2, pw_of_lt hi]
    · have h2 : (List.replicate k (a.take g)).flatten.length ≤ i := by rw [hlenF]; exact hi
      rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]
  have hk1 := ha _ _ key
  rw [hk1] at hk
  omega

theorem getElem?_power_prefix {a a₁ : List α} (s : ℕ) (h₁ : a₁ <+: a) {i : ℕ}
    (hi : i < s * a.length + a₁.length) :
    ((List.replicate s a).flatten ++ a₁)[i]? = pw a i := by
  rcases Nat.lt_or_ge i (s * a.length) with h | h
  · have hlt : i < (List.replicate s a).flatten.length := by
      rw [length_flatten_replicate]; exact h
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    exact (getElem?_flatten_replicate s i (List.getElem?_eq_getElem hlt)).symm
  · have hge : (List.replicate s a).flatten.length ≤ i := by
      rw [length_flatten_replicate]; exact h
    have h2 : i - s * a.length < a₁.length := by omega
    obtain ⟨r, hr⟩ := h₁
    have h3 : ∀ j, j < a₁.length → a[j]? = a₁[j]? := by
      intro j hj
      rw [← hr, List.getElem?_append_left hj]
    have h4 : i - s * a.length < a.length := by
      have := congrArg List.length hr
      rw [List.length_append] at this
      omega
    have e := periodic_add_mul (x := pw a) (pw_add_length a) (i - s * a.length) s
    rw [show i - s * a.length + s * a.length = i by omega] at e
    rw [List.getElem?_append_right hge, length_flatten_replicate, ← h3 _ h2, ← pw_of_lt h4, e]

theorem lemma_7_7_list {a a₁ a₂ B C D : List α} {s t n k : ℕ}
    (ha : Primitive a)
    (hB : B = (List.replicate s a).flatten ++ a₁) (hC : C = (List.replicate t a).flatten ++ a₂)
    (h₁ : a₁ <+: a) (h₁ne : a₁ ≠ []) (h₁lt : a₁.length < a.length)
    (h₂ : a₂ <+: a) (h₂lt : a₂.length < a.length)
    (hs : 3 ≤ s) (hts : t ≤ s + 1) (hBC : B ≠ C) (hlen : B.length ≤ C.length)
    (hDB : D <+: (List.replicate n B).flatten) (hDC : D <+: (List.replicate k C).flatten) :
    D.length < C.length + a.length := by
  have hBl : B.length = s * a.length + a₁.length := by
    rw [hB, List.length_append, length_flatten_replicate]
  have hCl : C.length = t * a.length + a₂.length := by
    rw [hC, List.length_append, length_flatten_replicate]
  have hB0 : ∀ i, i < s * a.length + a₁.length → pw B i = pw a i := by
    intro i hi
    have hi' : i < B.length := by rw [hBl]; exact hi
    rw [pw_of_lt hi', hB]
    exact getElem?_power_prefix s h₁ hi
  have hC0 : ∀ i, i < t * a.length + a₂.length → pw C i = pw a i := by
    intro i hi
    have hi' : i < C.length := by rw [hCl]; exact hi
    rw [pw_of_lt hi', hC]
    exact getElem?_power_prefix t h₂ hi
  have hlt : B.length < C.length := by
    rcases Nat.lt_or_ge B.length C.length with h | h
    · exact h
    · exfalso
      apply hBC
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i B.length with hi | hi
      · have hiC : i < C.length := by omega
        rw [← pw_of_lt hi, ← pw_of_lt hiC, hB0 i (by omega), hC0 i (by omega)]
      · have hiC : C.length ≤ i := by omega
        rw [List.getElem?_eq_none hi, List.getElem?_eq_none hiC]
  have hagree : ∀ i, i < D.length → pw B i = pw C i := by
    intro i hi
    rw [pw_eq_of_prefix hDB hi, pw_eq_of_prefix hDC hi]
  have hpB : ∀ i, pw B (i + (s * a.length + a₁.length)) = pw B i := by
    intro i
    rw [← hBl]
    exact pw_add_length B i
  have hpC : ∀ i, pw C (i + (t * a.length + a₂.length)) = pw C i := by
    intro i
    rw [← hCl]
    exact pw_add_length C i
  have hal : 0 < a.length := by omega
  have key := lemma_7_7 (x := pw a) (β := pw B) (γ := pw C) (p := a.length) (s := s) (t := t)
    (s₁ := a₁.length) (s₂ := a₂.length) (d := D.length) hal (pw_add_length a)
    ha.minimal_period hs hts (List.length_pos_iff.mpr h₁ne) h₁lt h₂lt hpB hB0 hpC hC0
    (by omega) hagree
  omega

theorem Primitive.length_pos {a : List α} (ha : Primitive a) : 0 < a.length := by
  by_cases h0 : a = []
  · have := ha [] 0 (by simp [h0])
    omega
  · exact List.length_pos_iff.mpr h0

theorem Primitive.minimal_period_shift {a : List α} (ha : Primitive a) (r : ℕ) :
    ∀ d, 0 < d → d < a.length → ¬ ∀ i, pw a (r + (i + d)) = pw a (r + i) := by
  intro d hd hda hper
  apply ha.minimal_period d hd hda
  intro j
  have hra : r ≤ r * a.length := Nat.le_mul_of_pos_right r ha.length_pos
  have e1 := periodic_add_mul (x := pw a) (pw_add_length a) (j + d) r
  have e2 := periodic_add_mul (x := pw a) (pw_add_length a) j r
  have e3 := hper (j + r * a.length - r)
  rw [show r + (j + r * a.length - r + d) = j + r * a.length + d by omega,
    show r + (j + r * a.length - r) = j + r * a.length by omega] at e3
  rw [show j + d + r * a.length = j + r * a.length + d by omega] at e1
  rw [← e1, e3, e2]

theorem remark_5_13 {a Z : List α} {n : ℕ} (ha : Primitive a) (hn : n % 2 = 1) :
    (List.replicate n a).flatten ≠ Z ++ Z := by
  intro h
  have hal := ha.length_pos
  have hlen : n * a.length = Z.length + Z.length := by
    have := congrArg List.length h
    rw [length_flatten_replicate, List.length_append] at this
    exact this
  have hval : ∀ i, i < Z.length + Z.length → pw a i = (Z ++ Z)[i]? := by
    intro i hi
    have hlt : i < (Z ++ Z).length := by rw [List.length_append]; exact hi
    have h1 : (List.replicate n a).flatten[i]? = some (Z ++ Z)[i] := by
      rw [h, List.getElem?_eq_getElem hlt]
    rw [getElem?_flatten_replicate n i h1, List.getElem?_eq_getElem hlt]
  have hq : ∀ i, i + Z.length < Z.length + Z.length → pw a i = pw a (i + Z.length) := by
    intro i hi
    have hi0 : i < Z.length + Z.length := by omega
    have hi1 : i < Z.length := by omega
    have hi2 : Z.length ≤ i + Z.length := by omega
    rw [hval i hi0, hval (i + Z.length) hi, List.getElem?_append_left hi1,
      List.getElem?_append_right hi2, Nat.add_sub_cancel]
  have hp : ∀ i, i + a.length < Z.length + Z.length → pw a i = pw a (i + a.length) :=
    fun i _ => (pw_add_length a i).symm
  have hn1 : a.length ≤ n * a.length := Nat.le_mul_of_pos_left _ (by omega)
  have hg : 0 < Nat.gcd a.length Z.length := Nat.gcd_pos_of_pos_left _ hal
  have hN : a.length + Z.length - Nat.gcd a.length Z.length ≤ Z.length + Z.length := by
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have hn1' : n = 1 := by omega
      subst hn1'
      have hd : Z.length ∣ a.length := ⟨2, by omega⟩
      have := Nat.le_of_dvd hg (Nat.dvd_gcd hd (Nat.dvd_refl _))
      omega
    · have := Nat.mul_le_mul_right a.length h2
      omega
  have fw := fine_wilf_fun (f := pw a) hp hq hN
  have hgper : ∀ i, pw a (i + Nat.gcd a.length Z.length) = pw a i :=
    period_of_dvd (f := pw a) hal hg (Nat.gcd_dvd_left _ _) (pw_add_length a) (by omega) fw
  have hga : Nat.gcd a.length Z.length = a.length := by
    by_contra hne
    have hle := Nat.le_of_dvd hal (Nat.gcd_dvd_left a.length Z.length)
    exact ha.minimal_period _ hg (by omega) hgper
  obtain ⟨k, hk⟩ : a.length ∣ Z.length := by
    have := Nat.gcd_dvd_right a.length Z.length
    rw [hga] at this
    exact this
  have e : n * a.length = (2 * k) * a.length := by
    rw [hlen, hk]
    ring
  have := Nat.eq_of_mul_eq_mul_right hal e
  omega

def FracPower (a u : List α) : Prop := ∃ n, u <:+: (List.replicate n a).flatten

theorem FracPower.letters {a u : List α} (h : FracPower a u) :
    ∃ r, ∀ i, i < u.length → u[i]? = pw a (r + i) := by
  obtain ⟨n, s, t, hst⟩ := h
  refine ⟨s.length, fun i hi => ?_⟩
  have h1 : s.length + i < (s ++ u).length := by rw [List.length_append]; omega
  have h2 : s.length ≤ s.length + i := by omega
  have e : (List.replicate n a).flatten[s.length + i]? = some u[i] := by
    rw [← hst, List.getElem?_append_left h1, List.getElem?_append_right h2,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
  rw [getElem?_flatten_replicate n _ e, List.getElem?_eq_getElem hi]

theorem FracPower.period {a u : List α} (h : FracPower a u) (i : ℕ)
    (hi : i + a.length < u.length) : u[i]? = u[i + a.length]? := by
  obtain ⟨r, hr⟩ := h.letters
  have hi0 : i < u.length := by omega
  rw [hr i hi0, hr _ hi, ← Nat.add_assoc, pw_add_length]

theorem common_frac_power {a b u : List α} (ha : Primitive a) (hb : Primitive b)
    (hua : FracPower a u) (hub : FracPower b u)
    (hlen : a.length + b.length - Nat.gcd a.length b.length ≤ u.length) :
    ∃ k, b = a.rotate k := by
  obtain ⟨r, hr⟩ := hua.letters
  obtain ⟨r', hr'⟩ := hub.letters
  have hal := ha.length_pos
  have hbl := hb.length_pos
  obtain ⟨hL, hxy⟩ := lemma_4_9_primitive (x := fun i => pw a (r + i))
    (y := fun i => pw b (r' + i)) (p := a.length) (q := b.length) (N := u.length) hal hbl
    (fun i => by
      show pw a (r + (i + a.length)) = pw a (r + i)
      rw [← Nat.add_assoc, pw_add_length])
    (fun i => by
      show pw b (r' + (i + b.length)) = pw b (r' + i)
      rw [← Nat.add_assoc, pw_add_length])
    (ha.minimal_period_shift r) (hb.minimal_period_shift r')
    (fun i hi => (hr i hi).symm.trans (hr' i hi)) hlen
  have hxy' : ∀ i, pw a (r + i) = pw b (r' + i) := hxy
  refine ⟨r + r' * (b.length - 1), ?_⟩
  apply List.ext_getElem?
  intro j
  rcases Nat.lt_or_ge j b.length with hj | hj
  · have hja : j < a.length := by omega
    have hmul : r' * b.length = r' * (b.length - 1) + r' := by
      have h : b.length = (b.length - 1) + 1 := by omega
      conv_lhs => rw [h]
      ring
    have e1 := hxy' (j + r' * (b.length - 1))
    have e2 := periodic_add_mul (x := pw b) (pw_add_length b) j r'
    rw [show r' + (j + r' * (b.length - 1)) = j + r' * b.length by omega, e2] at e1
    rw [List.getElem?_rotate hja, ← pw_of_lt hj, ← e1]
    unfold pw
    rw [show r + (j + r' * (b.length - 1)) = j + (r + r' * (b.length - 1)) by omega]
  · have h2 : (a.rotate (r + r' * (b.length - 1))).length ≤ j := by
      rw [List.length_rotate]
      omega
    rw [List.getElem?_eq_none hj, List.getElem?_eq_none h2]

end BurnsideOdd
