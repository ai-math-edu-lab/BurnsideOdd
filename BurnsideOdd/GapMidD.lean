import BurnsideOdd.GapMidB

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open Ind S71d

section Seg

variable {α : Type*}

theorem split3 (W : List α) {i j : ℕ} (hij : i ≤ j) (_hj : j ≤ W.length) :
    W = W.take i ++ seg W i j ++ W.drop j := by
  unfold seg
  have h1 : (W.take j).take i = W.take i := by rw [List.take_take, Nat.min_eq_left hij]
  conv_lhs => rw [← List.take_append_drop j W]
  conv_lhs => rw [← List.take_append_drop i (W.take j), h1]

theorem length_seg (W : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.length) :
    (seg W i j).length = j - i := by
  simp only [seg, List.length_drop, List.length_take]
  omega

theorem seg_append (W : List α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ W.length) :
    seg W i j ++ seg W j k = seg W i k := by
  have e1 := split3 W hij (by omega)
  have e2 := split3 W hjk hk
  have e3 := split3 W (show i ≤ k by omega) hk
  have hl : (W.take i).length = i := by rw [List.length_take]; omega
  have hlj : (W.take j).length = j := by rw [List.length_take]; omega
  have hWj : W.take j = W.take i ++ seg W i j := by
    have : W.take j = (W.take i ++ seg W i j ++ W.drop j).take j := by rw [← e1]
    rw [this, List.take_left' (by rw [List.length_append, hl, length_seg W hij (by omega)]; omega)]
  have e4 : W = W.take i ++ (seg W i j ++ seg W j k) ++ W.drop k := by
    conv_lhs => rw [e2, hWj]
    simp only [List.append_assoc]
  have h5 := seg_eq e4
  have h6 := seg_eq e3
  rw [hl, List.length_append, length_seg W hij (by omega), length_seg W hjk hk,
    show i + (j - i + (k - j)) = k by omega] at h5
  rw [hl, length_seg W (show i ≤ k by omega) hk, show i + (k - i) = k by omega] at h6
  rw [← h5]

theorem seg_split (W P Q : List α) {s e : ℕ} (hse : s ≤ e) (he : e ≤ W.length)
    (h : seg W s e = P ++ Q) : seg W s (s + P.length) = P ∧ seg W (s + P.length) e = Q := by
  have hl := congrArg List.length h
  rw [length_seg W hse he, List.length_append] at hl
  have ha := seg_append W (show s ≤ s + P.length by omega) (show s + P.length ≤ e by omega) he
  rw [h] at ha
  exact List.append_inj ha (by rw [length_seg W (by omega) (by omega)]; omega)

end Seg

section MaxOccExt

variable {α : Type*}

theorem maxOcc_ext_aux (C : RankCtx α) (W : List α) : ∀ (k i j : ℕ), i ≤ j → j ≤ W.length →
    W.length - (j - i) ≤ k → C.IsFrac (seg W i j) →
    ∃ i' j', i' ≤ i ∧ j ≤ j' ∧ i' ≤ j' ∧ j' ≤ W.length ∧
      C.MaxOcc (W.take i') (seg W i' j') (W.drop j') := by
  intro k
  induction k with
  | zero =>
    intro i j hij hj hk hx
    refine ⟨i, j, le_rfl, le_rfl, hij, hj, hx, ?_⟩
    intro x y L₀ R₀ hL hR _
    have hLl := congrArg List.length hL
    have hRl := congrArg List.length hR
    simp only [List.length_take, List.length_drop, List.length_append] at hLl hRl
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
  | succ k ih =>
    intro i j hij hj hk hx
    by_cases hmax : C.MaxOcc (W.take i) (seg W i j) (W.drop j)
    · exact ⟨i, j, le_rfl, le_rfl, hij, hj, hmax⟩
    · have : ¬ ∀ x y L₀ R₀, W.take i = L₀ ++ x → W.drop j = y ++ R₀ →
          C.IsFrac (x ++ seg W i j ++ y) → x = [] ∧ y = [] := fun h => hmax ⟨hx, h⟩
      push Not at this
      obtain ⟨x, y, L₀, R₀, hL, hR, hxy, hne⟩ := this
      have hW := split3 W hij hj
      have hLl := congrArg List.length hL
      have hRl := congrArg List.length hR
      simp only [List.length_take, List.length_drop, List.length_append] at hLl hRl
      have hpos : 0 < x.length + y.length := by
        by_contra h0
        exact hne (List.eq_nil_of_length_eq_zero (by omega)) (List.eq_nil_of_length_eq_zero (by omega))
      have e : W = L₀ ++ (x ++ seg W i j ++ y) ++ R₀ := by
        conv_lhs => rw [hW]
        rw [hL, hR]
        simp only [List.append_assoc]
      have key := seg_eq e
      rw [List.length_append, List.length_append, length_seg W hij hj] at key
      have e2 : seg W (i - x.length) (j + y.length) = x ++ seg W i j ++ y := by
        rw [show i - x.length = L₀.length by omega,
          show j + y.length = L₀.length + (x.length + (j - i) + y.length) by omega, key]
      obtain ⟨i', j', h1, h2, h3, h4, h5⟩ := ih (i - x.length) (j + y.length) (by omega) (by omega)
        (by omega) (by rw [e2]; exact hxy)
      exact ⟨i', j', by omega, by omega, h3, h4, h5⟩

theorem maxOcc_ext (C : RankCtx α) (W : List α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.length)
    (hx : C.IsFrac (seg W i j)) :
    ∃ i' j', i' ≤ i ∧ j ≤ j' ∧ i' ≤ j' ∧ j' ≤ W.length ∧
      C.MaxOcc (W.take i') (seg W i' j') (W.drop j') :=
  maxOcc_ext_aux C W _ i j hij hj le_rfl hx

end MaxOccExt

section Roots

variable {α : Type*}

theorem pow_infix_of_frac {c x : List α} {K : ℕ} (hc : 0 < c.length) (hx : FracPower c x)
    (hK : (K + 1) * c.length ≤ x.length) : pw c K <:+: x := by
  obtain ⟨n, s, t, hst⟩ := hx
  have hlen : s.length + x.length + t.length = n * c.length := by
    have := congrArg List.length hst
    simp only [List.length_append, length_flatten_replicate] at this
    omega
  obtain ⟨m, hm⟩ : ∃ m, m = (s.length + c.length - 1) / c.length := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (s.length + c.length - 1) c.length
  have hml := Nat.mod_lt (s.length + c.length - 1) hc
  rw [← hm, Nat.mul_comm] at hdm
  have hK' : K * c.length + c.length ≤ x.length := by rw [Nat.add_mul, Nat.one_mul] at hK; exact hK
  have hmK : m + K ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hc
    rw [Nat.add_mul]
    omega
  obtain ⟨r, hr⟩ : ∃ r, n = m + (K + r) := ⟨n - m - K, by omega⟩
  have e : (List.replicate n c).flatten = pw c m ++ pw c K ++ pw c r := by
    show pw c n = _
    rw [hr, pw_add, pw_add, List.append_assoc]
  have h1 := seg_eq e
  have h2 := seg_eq hst.symm
  have h3 := seg_sub (List.replicate n c).flatten (i := s.length) (i' := (pw c m).length)
    (j := s.length + x.length) (j' := (pw c m).length + (pw c K).length)
    (by rw [length_pw]; omega) (by rw [length_pw, length_pw]; omega)
  rwa [h1, h2] at h3

theorem frac_rotate {c y : List α} (k : ℕ) (hy : FracPower (c.rotate k) y) : FracPower c y := by
  obtain ⟨n, h⟩ := hy
  refine ⟨n + 1, h.trans ?_⟩
  show pw (c.rotate k) n <:+: pw c (n + 1)
  rw [pw_rotate c k n]
  exact ⟨c.take (k % c.length), c.drop (k % c.length), rfl⟩

theorem root_ident {C : RankCtx α} (hC : C.Axioms) {c c' x : List α} (hc : c ∈ C.Root)
    (hc' : c' ∈ C.Root) (hx : FracPower c x) (hx' : FracPower c' x)
    (hl : (C.τ + 2) * c.length ≤ x.length) : ∃ k, c' = c.rotate k := by
  have hcl := (hC.root_primitive c hc).length_pos
  rw [Nat.add_mul] at hl
  have h1 : pw c C.τ <:+: x := pow_infix_of_frac hcl hx (by rw [Nat.add_mul]; omega)
  have h2 : c'.length < C.τ * c.length :=
    S71.length_lt_of_cor_4_6 (fun k => hC.cor_4_6 c hc _ (hC.root_rotate c' hc' k))
      (S71.fracPower_infix hx' h1)
  exact common_frac_power (hC.root_primitive c hc) (hC.root_primitive c' hc') hx hx'
    (by have := Nat.sub_le (c.length + c'.length) (Nat.gcd c.length c'.length); omega)

theorem rot_eq_self {V : List α} (hV : Primitive V) {d : ℕ} (hd0 : 0 < d) (hd : d < V.length) :
    V.rotate d ≠ V := by
  intro h
  apply hV.minimal_period d hd0 hd
  intro i
  have hl := hV.length_pos
  have := congrArg (fun l : List α => l[i % V.length]?) h
  rw [List.getElem?_rotate (Nat.mod_lt _ hl), Nat.mod_add_mod] at this
  exact this

theorem rotate_inj {V : List α} (hV : Primitive V) {e₁ e₂ : ℕ} (h1 : e₁ < V.length)
    (h2 : e₂ < V.length) (h : V.rotate e₁ = V.rotate e₂) : e₁ = e₂ := by
  have key : ∀ a b, a < b → b < V.length → V.rotate a = V.rotate b → False := by
    intro a b hab hb hr
    have := congrArg (fun l : List α => l.rotate (V.length - a)) hr
    simp only [List.rotate_rotate] at this
    rw [show a + (V.length - a) = V.length by omega, List.rotate_length,
      ← List.rotate_mod V (b + (V.length - a)),
      show (b + (V.length - a)) % V.length = b - a by
        rw [show b + (V.length - a) = (b - a) + V.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]] at this
    exact rot_eq_self hV (d := b - a) (by omega) (by omega) this.symm
  rcases Nat.lt_trichotomy e₁ e₂ with h' | h' | h'
  · exact (key _ _ h' h2 h).elim
  · exact h'
  · exact (key _ _ h' h1 h.symm).elim

theorem seg_pw_rot (V : List α) (hV : 0 < V.length) {N r : ℕ}
    (hr : r + V.length ≤ N * V.length) : seg (pw V N) r (r + V.length) = V.rotate r := by
  obtain ⟨m, e, hme, he⟩ : ∃ m e, r = m * V.length + e ∧ e < V.length :=
    ⟨r / V.length, r % V.length, by rw [Nat.mul_comm]; exact (Nat.div_add_mod r V.length).symm,
      Nat.mod_lt _ hV⟩
  have hrot : V.rotate r = V.rotate e := by
    rw [← List.rotate_mod V r, hme, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
  rw [hrot]
  have hmN : m + 1 ≤ N := by
    by_contra h'
    have : N * V.length ≤ m * V.length := Nat.mul_le_mul_right _ (by omega)
    omega
  by_cases h2 : m + 2 ≤ N
  · obtain ⟨l, hl⟩ : ∃ l, N = m + ((l + 1) + 1) := ⟨N - m - 2, by omega⟩
    have e1 : pw V N = (pw V m ++ V.take e) ++ V.rotate e ++
        (pw (V.rotate e) l ++ V.drop e) := by
      rw [hl, pw_add, pw_rotate V e (l + 1), Nat.mod_eq_of_lt he, pw_succ]
      simp only [List.append_assoc]
    have h := seg_eq e1
    rwa [List.length_append, length_pw, List.length_take, List.length_rotate,
      Nat.min_eq_left (by omega), ← hme] at h
  · have hN : N = m + 1 := by omega
    have he0 : e = 0 := by
      by_contra h'
      rw [hN, Nat.add_mul, Nat.one_mul] at hr
      omega
    subst he0
    have e1 : pw V N = pw V m ++ V.rotate 0 ++ [] := by
      rw [hN, pw_add, List.rotate_zero, List.append_nil]
      simp [pw]
    have h := seg_eq e1
    rw [length_pw, List.length_rotate] at h
    rw [hme, Nat.add_zero]
    exact h

theorem align {V : List α} (hV : Primitive V) {N r kr : ℕ}
    (hr : r + V.length ≤ N * V.length) (h : seg (pw V N) r (r + V.length) = V.rotate kr) :
    r % V.length = kr % V.length := by
  have hl := hV.length_pos
  rw [seg_pw_rot V hl hr, ← List.rotate_mod V r, ← List.rotate_mod V kr] at h
  exact rotate_inj hV (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) h

end Roots

end GapMid

end BurnsideOdd
