import BurnsideOdd.ListForms
import Mathlib.Data.List.Rotate

namespace BurnsideOdd

namespace Sec72

variable {α : Type*}

theorem getElem?_pow {x : List α} {k j : ℕ} (hj : j < k * x.length) :
    (List.replicate k x).flatten[j]? = pw x j := by
  have hlt : j < (List.replicate k x).flatten.length := by
    rw [length_flatten_replicate]
    exact hj
  rw [List.getElem?_eq_getElem hlt]
  exact (getElem?_flatten_replicate k j (List.getElem?_eq_getElem hlt)).symm

theorem pw_rotate (a : List α) (c j : ℕ) : pw (a.rotate c) j = pw a (j + c) := by
  unfold pw
  rw [List.length_rotate]
  rcases Nat.eq_zero_or_pos a.length with h | h
  · have : a = [] := List.length_eq_zero_iff.mp h
    subst this
    simp
  · rw [List.getElem?_rotate (Nat.mod_lt _ h), Nat.mod_add_mod]

theorem eq_pow_of_reads {l y : List α} {k : ℕ} (hlen : l.length = k * y.length)
    (h : ∀ i, i < l.length → l[i]? = pw y i) : l = (List.replicate k y).flatten := by
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i l.length with hi | hi
  · have hj : i < k * y.length := by omega
    rw [h i hi, getElem?_pow hj]
  · have h2 : (List.replicate k y).flatten.length ≤ i := by
      rw [length_flatten_replicate, ← hlen]
      exact hi
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]

theorem fracPower_infix {a w w' : List α} (h : FracPower a w) (hi : w' <:+: w) :
    FracPower a w' := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hi.trans hn⟩

theorem eq_rotate_pow_of_frac {a v : List α} {k : ℕ} (hv : FracPower a v)
    (hlen : v.length = k * a.length) : ∃ c, v = (List.replicate k (a.rotate c)).flatten := by
  obtain ⟨r, hr⟩ := hv.letters
  refine ⟨r, eq_pow_of_reads (by rw [List.length_rotate]; exact hlen) fun i hi => ?_⟩
  rw [hr i hi, pw_rotate, Nat.add_comm]

theorem prefix_rotate_of_infix_pow {X v : List α} {N : ℕ}
    (hv : v <:+: (List.replicate N X).flatten) (hvl : v.length ≤ X.length) :
    ∃ r, v <+: X.rotate r := by
  obtain ⟨r, hr⟩ := FracPower.letters (a := X) (u := v) ⟨N, hv⟩
  refine ⟨r, List.prefix_iff_eq_take.mpr ?_⟩
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i v.length with hi | hi
  · rw [hr i hi, List.getElem?_take_of_lt hi,
      List.getElem?_rotate (by omega)]
    unfold pw
    rw [Nat.add_comm]
  · have h2 : ((X.rotate r).take v.length).length ≤ i := by
      rw [List.length_take]
      omega
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]

theorem rotate_append_le {P Q : List α} {j : ℕ} (hj : j ≤ P.length) :
    (P ++ Q).rotate j = P.drop j ++ Q ++ P.take j := by
  rw [List.rotate_eq_drop_append_take (by rw [List.length_append]; omega),
    List.drop_append_of_le_length hj, List.take_append_of_le_length hj]

theorem rotate_append_ge {P Q : List α} {j : ℕ} (hj : P.length ≤ j) :
    (P ++ Q).rotate j = (Q ++ P).rotate (j - P.length) := by
  conv_lhs => rw [show j = P.length + (j - P.length) by omega]
  rw [← List.rotate_rotate, List.rotate_append_length_eq]

def Bnd (a : List α) (c : ℕ) (w : List α) : Prop :=
  ∀ v, v <:+: w → FracPower a v → v.length < c

theorem Bnd.pos {a w : List α} {c : ℕ} (h : Bnd a c w) : 0 < c :=
  h [] List.nil_infix ⟨0, List.nil_infix⟩

theorem Bnd.mono_infix {a w w' : List α} {c : ℕ} (h : Bnd a c w) (hw : w' <:+: w) :
    Bnd a c w' :=
  fun v hv hf => h v (hv.trans hw) hf

theorem Bnd.mono {a w : List α} {c c' : ℕ} (h : Bnd a c w) (hc : c ≤ c') : Bnd a c' w :=
  fun v hv hf => Nat.lt_of_lt_of_le (h v hv hf) hc

theorem Bnd.append {a A B : List α} {c d : ℕ} (hA : Bnd a c A) (hB : Bnd a d B) :
    Bnd a (c + d) (A ++ B) := by
  intro v ⟨s, t, hst⟩ hf
  have hc := hA.pos
  have hd := hB.pos
  rw [List.append_assoc] at hst
  rcases List.append_eq_append_iff.mp hst with ⟨a', hA', hvt⟩ | ⟨c', hs', hB'⟩
  · rcases List.append_eq_append_iff.mp hvt with ⟨a'', ha', -⟩ | ⟨c', hv', hB'⟩
    · have : v <:+: A := ⟨s, a'', by rw [hA', ha', List.append_assoc]⟩
      have := hA v this hf
      omega
    · have h1 : a' <:+: A := ⟨s, [], by rw [hA', List.append_nil]⟩
      have h2 : c' <:+: B := ⟨[], t, by rw [hB', List.nil_append]⟩
      have l1 := hA a' h1 (fracPower_infix hf ⟨[], c', by rw [hv', List.nil_append]⟩)
      have l2 := hB c' h2 (fracPower_infix hf ⟨a', [], by rw [hv', List.append_nil]⟩)
      rw [hv', List.length_append]
      omega
  · have : v <:+: B := ⟨c', t, by rw [hB', List.append_assoc]⟩
    have := hB v this hf
    omega

theorem Bnd.rotate_head {a P Q : List α} {c d j : ℕ} (hP : Bnd a c P) (hQ : Bnd a d Q)
    (hj : j ≤ P.length) : Bnd a (2 * c + d) ((P ++ Q).rotate j) := by
  rw [rotate_append_le hj]
  have h1 : Bnd a c (P.drop j) := hP.mono_infix (List.drop_suffix _ _).isInfix
  have h2 : Bnd a c (P.take j) := hP.mono_infix (List.take_prefix _ _).isInfix
  exact ((h1.append hQ).append h2).mono (by omega)

theorem Bnd.rotate4 {a P₁ P₂ P₃ P₄ : List α} {c₁ c₂ c₃ c₄ K : ℕ}
    (h₁ : Bnd a c₁ P₁) (h₂ : Bnd a c₂ P₂) (h₃ : Bnd a c₃ P₃) (h₄ : Bnd a c₄ P₄)
    (k₁ : 2 * c₁ + c₂ + c₃ + c₄ ≤ K) (k₂ : c₁ + 2 * c₂ + c₃ + c₄ ≤ K)
    (k₃ : c₁ + c₂ + 2 * c₃ + c₄ ≤ K) (k₄ : c₁ + c₂ + c₃ + 2 * c₄ ≤ K) (i : ℕ) :
    Bnd a K ((P₁ ++ P₂ ++ P₃ ++ P₄).rotate i) := by
  have p₁ := h₁.pos
  have p₂ := h₂.pos
  have p₃ := h₃.pos
  have p₄ := h₄.pos
  obtain ⟨X, hX⟩ : ∃ X, X = P₁ ++ P₂ ++ P₃ ++ P₄ := ⟨_, rfl⟩
  rw [← hX]
  have hXl : X.length = P₁.length + P₂.length + P₃.length + P₄.length := by
    rw [hX]
    simp only [List.length_append]
  rcases Nat.eq_zero_or_pos X.length with h0 | hpos
  · have : X = [] := List.length_eq_zero_iff.mp h0
    rw [this, List.rotate_nil]
    exact (h₁.mono_infix List.nil_infix).mono (by omega)
  rw [← List.rotate_mod]
  obtain ⟨j, hj⟩ : ∃ j, j = i % X.length := ⟨_, rfl⟩
  rw [← hj]
  have hjX : j < X.length := by rw [hj]; exact Nat.mod_lt _ hpos
  by_cases c1 : j ≤ P₁.length
  · rw [show X = P₁ ++ (P₂ ++ P₃ ++ P₄) by rw [hX]; simp only [List.append_assoc]]
    exact (h₁.rotate_head ((h₂.append h₃).append h₄) c1).mono (by omega)
  by_cases c2 : j ≤ P₁.length + P₂.length
  · rw [show X = P₁ ++ (P₂ ++ P₃ ++ P₄) by rw [hX]; simp only [List.append_assoc],
      rotate_append_ge (by omega),
      show P₂ ++ P₃ ++ P₄ ++ P₁ = P₂ ++ (P₃ ++ P₄ ++ P₁) by simp only [List.append_assoc]]
    exact (h₂.rotate_head ((h₃.append h₄).append h₁) (by omega)).mono (by omega)
  by_cases c3 : j ≤ P₁.length + P₂.length + P₃.length
  · rw [show X = (P₁ ++ P₂) ++ (P₃ ++ P₄) by rw [hX]; simp only [List.append_assoc],
      rotate_append_ge (by rw [List.length_append]; omega),
      show P₃ ++ P₄ ++ (P₁ ++ P₂) = P₃ ++ (P₄ ++ P₁ ++ P₂) by simp only [List.append_assoc]]
    exact (h₃.rotate_head ((h₄.append h₁).append h₂)
      (by rw [List.length_append]; omega)).mono (by omega)
  · rw [show X = (P₁ ++ P₂ ++ P₃) ++ P₄ by rw [hX],
      rotate_append_ge (by simp only [List.length_append]; omega),
      show P₄ ++ (P₁ ++ P₂ ++ P₃) = P₄ ++ (P₁ ++ P₂ ++ P₃) from rfl]
    exact (h₄.rotate_head ((h₁.append h₂).append h₃)
      (by simp only [List.length_append]; omega)).mono (by omega)

theorem Bnd.of_infix_pow {a X v : List α} {N K : ℕ} (hX : ∀ i, Bnd a K (X.rotate i))
    (hv : v <:+: (List.replicate N X).flatten) (hvl : v.length ≤ X.length)
    (hf : FracPower a v) : v.length < K := by
  obtain ⟨r, hr⟩ := prefix_rotate_of_infix_pow hv hvl
  exact hX r v hr.isInfix hf

def Free (Rt : Set (List α)) (k : ℕ) (w : List α) : Prop :=
  ∀ b ∈ Rt, ¬ (List.replicate k b).flatten <:+: w

theorem Free.bnd {Rt : Set (List α)} (hrot : ∀ b ∈ Rt, ∀ k, b.rotate k ∈ Rt)
    {a w : List α} {k : ℕ} (ha : a ∈ Rt) (hw : Free Rt k w) : Bnd a (k * a.length) w := by
  intro v hv hfv
  by_contra hlt
  have hle : k * a.length ≤ v.length := by omega
  have hv'len : (v.take (k * a.length)).length = k * a.length := by
    rw [List.length_take]
    omega
  have hv'inf : v.take (k * a.length) <:+: v := (List.take_prefix _ _).isInfix
  obtain ⟨c, hc⟩ := eq_rotate_pow_of_frac (fracPower_infix hfv hv'inf) hv'len
  rw [hc] at hv'inf
  exact hw _ (hrot a ha c) (hv'inf.trans hv)

theorem lemma_7_22_gen {Rt : Set (List α)} (hprim : ∀ b ∈ Rt, Primitive b)
    (hrot : ∀ b ∈ Rt, ∀ k, b.rotate k ∈ Rt)
    {E W₁ D W₂ u a : List α} {e w₁ d w₂ K N : ℕ}
    (hE : Free Rt e E) (hW₁ : Free Rt w₁ W₁) (hD : Free Rt d D) (hW₂ : Free Rt w₂ W₂)
    (k₁ : 2 * e + w₁ + d + w₂ ≤ K) (k₂ : e + 2 * w₁ + d + w₂ ≤ K)
    (k₃ : e + w₁ + 2 * d + w₂ ≤ K) (k₄ : e + w₁ + d + 2 * w₂ ≤ K)
    (ha : a ∈ Rt) (hu : FracPower a u) (hlen : (K + 1) * a.length ≤ u.length)
    (hocc : u <:+: (List.replicate N (E ++ W₁ ++ D ++ W₂)).flatten) :
    ∃ c s, a.rotate c ∈ Rt ∧
      E ++ W₁ ++ D ++ W₂ = (List.replicate s (a.rotate c)).flatten := by
  have hpa := hprim a ha
  have hp := hpa.length_pos
  obtain ⟨p, hpdef⟩ : ∃ p, p = a.length := ⟨_, rfl⟩
  rw [← hpdef] at hp hlen
  obtain ⟨X, hX⟩ : ∃ X, X = E ++ W₁ ++ D ++ W₂ := ⟨_, rfl⟩
  rw [← hX] at hocc ⊢
  have hrotX : ∀ i, Bnd a (K * p) (X.rotate i) := by
    intro i
    rw [hX]
    have bE := hE.bnd hrot ha
    have bW₁ := hW₁.bnd hrot ha
    have bD := hD.bnd hrot ha
    have bW₂ := hW₂.bnd hrot ha
    rw [← hpdef] at bE bW₁ bD bW₂
    have m : ∀ x y : ℕ, x ≤ y → x * p ≤ y * p := fun x y h => Nat.mul_le_mul_right p h
    exact Bnd.rotate4 bE bW₁ bD bW₂
      (by have := m _ _ k₁; rw [show (2 * e + w₁ + d + w₂) * p
          = 2 * (e * p) + w₁ * p + d * p + w₂ * p by ring] at this; exact this)
      (by have := m _ _ k₂; rw [show (e + 2 * w₁ + d + w₂) * p
          = e * p + 2 * (w₁ * p) + d * p + w₂ * p by ring] at this; exact this)
      (by have := m _ _ k₃; rw [show (e + w₁ + 2 * d + w₂) * p
          = e * p + w₁ * p + 2 * (d * p) + w₂ * p by ring] at this; exact this)
      (by have := m _ _ k₄; rw [show (e + w₁ + d + 2 * w₂) * p
          = e * p + w₁ * p + d * p + 2 * (w₂ * p) by ring] at this; exact this) i
  have hKp : (K + 1) * p = K * p + p := by ring
  have hlong : X.length + p ≤ u.length := by
    by_cases hXu : X.length ≤ u.length
    · have hinf : u.take X.length <:+: u := (List.take_prefix _ _).isInfix
      have hl : (u.take X.length).length = X.length := by
        rw [List.length_take]
        omega
      have := Bnd.of_infix_pow hrotX (hinf.trans hocc) (by omega) (fracPower_infix hu hinf)
      omega
    · have := Bnd.of_infix_pow hrotX hocc (by omega) hu
      omega
  have hXpos : 0 < X.length := by
    rcases Nat.eq_zero_or_pos X.length with h0 | h0
    · exfalso
      have hle := hocc.length_le
      rw [length_flatten_replicate, h0, Nat.mul_zero] at hle
      omega
    · exact h0
  obtain ⟨r, hr⟩ := hu.letters
  obtain ⟨r', hr'⟩ := FracPower.letters (a := X) (u := u) ⟨N, hocc⟩
  have hg0 : 0 < Nat.gcd p X.length := Nat.gcd_pos_of_pos_left _ hp
  obtain ⟨hxg, hxy⟩ := lemma_4_9 (x := fun i => pw a (r + i)) (y := fun i => pw X (r' + i))
    (p := p) (q := X.length) (N := u.length) hp hXpos
    (fun i => by
      show pw a (r + (i + p)) = pw a (r + i)
      rw [← Nat.add_assoc, hpdef, pw_add_length])
    (fun i => by
      show pw X (r' + (i + X.length)) = pw X (r' + i)
      rw [← Nat.add_assoc, pw_add_length])
    (fun i hi => (hr i hi).symm.trans (hr' i hi)) (by omega)
  have hgp : Nat.gcd p X.length = p := by
    by_contra hne
    have hle := Nat.le_of_dvd hp (Nat.gcd_dvd_left p X.length)
    exact hpa.minimal_period_shift r _ hg0 (by omega) hxg
  obtain ⟨s, hs⟩ : p ∣ X.length := by
    have := Nat.gcd_dvd_right p X.length
    rw [hgp] at this
    exact this
  have hxy' : ∀ i, pw a (r + i) = pw X (r' + i) := hxy
  refine ⟨r + r' * (X.length - 1), s, hrot a ha _, ?_⟩
  apply eq_pow_of_reads (by rw [List.length_rotate, ← hpdef, hs, Nat.mul_comm])
  intro j hj
  have hmul : r' * X.length = r' * (X.length - 1) + r' := by
    have h : X.length = (X.length - 1) + 1 := by omega
    conv_lhs => rw [h]
    ring
  have e1 := hxy' (j + r' * (X.length - 1))
  have e2 := periodic_add_mul (x := pw X) (pw_add_length X) j r'
  rw [show r' + (j + r' * (X.length - 1)) = j + r' * X.length by omega, e2] at e1
  rw [← pw_of_lt hj, ← e1, pw_rotate]
  congr 1
  omega

theorem flatten_replicate_succ (a : List α) (s : ℕ) :
    (List.replicate (s + 1) a).flatten = (List.replicate s a).flatten ++ a := by
  rw [List.replicate_succ', List.flatten_append]
  simp

theorem pow_split (P S : List α) (n : ℕ) :
    (List.replicate (n + 1) (P ++ S)).flatten = P ++ (List.replicate n (S ++ P)).flatten ++ S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [flatten_replicate_succ, ih, flatten_replicate_succ]
    simp only [List.append_assoc]

end Sec72

end BurnsideOdd
