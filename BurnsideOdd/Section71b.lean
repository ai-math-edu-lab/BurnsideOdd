import BurnsideOdd.Section71
import BurnsideOdd.Section72Words
import BurnsideOdd.Section47a

namespace BurnsideOdd

namespace S71b

variable {α : Type*}

open S71

theorem infix_of_getElem {y v : List α} {o : ℕ} (_hlen : o + y.length ≤ v.length)
    (h : ∀ t, t < y.length → y[t]? = v[o + t]?) : y <:+: v := by
  have e : y = (v.drop o).take y.length := by
    apply List.ext_getElem?
    intro t
    rcases Nat.lt_or_ge t y.length with ht | ht
    · rw [h t ht, List.getElem?_take_of_lt ht, List.getElem?_drop]
    · rw [List.getElem?_eq_none ht, List.getElem?_eq_none (by rw [List.length_take]; omega)]
  rw [e]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem prefix_pow_of_reads {y x : List α} {K : ℕ} (hK : y.length ≤ K * x.length)
    (h : ∀ t, t < y.length → y[t]? = pw x t) : y <+: (List.replicate K x).flatten := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem?
  intro t
  rcases Nat.lt_or_ge t y.length with ht | ht
  · rw [h t ht, List.getElem?_take_of_lt ht, S71.getElem?_pow (by omega)]
  · rw [List.getElem?_eq_none ht, List.getElem?_eq_none (by rw [List.length_take]; omega)]

theorem rotate_back {X c : List α} {k : ℕ} (hX : 0 < X.length) (h : c = X.rotate k) :
    X = c.rotate (X.length - k % X.length) := by
  rw [h, List.rotate_rotate]
  have e : k + (X.length - k % X.length) = X.length * (k / X.length + 1) := by
    have h1 := Nat.div_add_mod k X.length
    have h2 := Nat.mod_lt k hX
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [e, List.rotate_length_mul]

theorem exists_phase {ℓ : ℕ} (hℓ : 0 < ℓ) (r k : ℕ) : ∃ o, o < ℓ ∧ (r + o) % ℓ = k % ℓ := by
  refine ⟨(k % ℓ + (ℓ - r % ℓ)) % ℓ, Nat.mod_lt _ hℓ, ?_⟩
  rw [Nat.add_mod_mod]
  have h1 := Nat.div_add_mod r ℓ
  have h2 := Nat.mod_lt r hℓ
  have e : r + (k % ℓ + (ℓ - r % ℓ)) = k % ℓ + ℓ * (r / ℓ + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem infix_of_frac_long {X p y : List α} {k : ℕ} (hX : 0 < X.length) (hp : FracPower X p)
    (hy : y <:+: X.rotate k) (hlen : X.length + y.length ≤ p.length) : y <:+: p := by
  obtain ⟨r, hr⟩ := hp.letters
  obtain ⟨s, t, hst⟩ := hy
  have hl : (s ++ y ++ t).length = X.length := by rw [hst, List.length_rotate]
  simp only [List.length_append] at hl
  obtain ⟨o, ho, hph⟩ := exists_phase hX r (k + s.length)
  apply infix_of_getElem (o := o) (by omega)
  intro i hi
  have h1 : y[i]? = (X.rotate k)[s.length + i]? := by
    rw [← hst, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  rw [hr (o + i) (by omega), h1, ← pw_of_lt (by rw [List.length_rotate]; omega), pw_rotate hX]
  apply pw_congr
  rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_mod (r + o) i, hph, ← Nat.add_mod (k + s.length) i]

theorem fracPower_rotate {B y : List α} (hB : 0 < B.length) (h : FracPower B y) (k : ℕ) :
    FracPower (B.rotate k) y := by
  obtain ⟨r, hr⟩ := h.letters
  obtain ⟨o, -, hph⟩ := exists_phase hB k r
  apply fracPower_of_readsAt (r := o) (by rw [List.length_rotate]; exact hB)
  intro i hi
  rw [hr i hi, pw_rotate hB]
  apply pw_congr
  rw [← Nat.add_assoc, Nat.add_mod (k + o) i, hph, ← Nat.add_mod r i]

theorem prefix_take_pow {c y : List α} (hc : 0 < c.length) (hcy : c.length ≤ y.length)
    (h : FracPower c y) : y <+: (List.replicate y.length (y.take c.length)).flatten := by
  obtain ⟨r, hr⟩ := h.letters
  have hl : (y.take c.length).length = c.length := by rw [List.length_take]; omega
  apply prefix_pow_of_reads
  · rw [hl]
    exact Nat.le_mul_of_pos_right _ hc
  · intro t ht
    have hm := Nat.mod_lt t hc
    unfold pw
    rw [hl, List.getElem?_take_of_lt hm, hr t ht, hr _ (by omega)]
    apply pw_congr
    rw [Nat.add_mod_mod]

theorem frac_window_lt {C : RankCtx α} (hC : C.Axioms) {X a c p : List α} {k : ℕ}
    (hX : Primitive X) (hXR : X ∉ C.Root) (ha : a ∈ C.Root)
    (hak : (List.replicate C.τ a).flatten <:+: X.rotate k) (hc : c ∈ C.Root)
    (hpX : FracPower X p) (hpc : FracPower c p) : p.length < X.length + C.τ * a.length := by
  by_contra hcon
  have hXl := hX.length_pos
  have hy : (List.replicate C.τ a).flatten <:+: p :=
    infix_of_frac_long hXl hpX hak (by rw [length_flatten_replicate]; omega)
  have hcl : c.length < C.τ * a.length :=
    length_lt_of_cor_4_6 (fun k => hC.cor_4_6 a ha _ (hC.root_rotate c hc k))
      (S71.fracPower_infix hpc hy)
  obtain ⟨k', hk'⟩ := common_frac_power hX (hC.root_primitive c hc) hpX hpc (by omega)
  apply hXR
  rw [rotate_back hXl hk']
  exact hC.root_rotate c hc _

theorem frac_window_lt_two {C : RankCtx α} (hC : C.Axioms) {X a c p : List α} {k : ℕ}
    (hX : Primitive X) (hXR : X ∉ C.Root) (ha : a ∈ C.Root)
    (hak : (List.replicate C.τ a).flatten <:+: X.rotate k) (hc : c ∈ C.Root)
    (hpX : FracPower X p) (hpc : FracPower c p) : p.length < 2 * X.length := by
  have h := frac_window_lt hC hX hXR ha hak hc hpX hpc
  have h2 := hak.length_le
  rw [length_flatten_replicate, List.length_rotate] at h2
  omega

theorem tail_right {a a₀ B v : List α} {τ m : ℕ} (ha : Primitive a) (h₀ : a₀ <+: a)
    (h₀lt : a₀.length < a.length) (hw : Primitive ((List.replicate m a).flatten ++ a₀))
    (hτ : 4 ≤ τ) (hm : τ ≤ m) (hB : Primitive B)
    (h46 : ∀ k, ¬ ((List.replicate τ a).flatten <:+: B.rotate k)) (hv : FracPower B v) :
    ¬ ((List.replicate m a).flatten ++ a₀ ++ a ++ a <:+: v) := by
  intro hy
  have hpa := ha.length_pos
  have hBpos := hB.length_pos
  have hwl : ((List.replicate m a).flatten ++ a₀).length = m * a.length + a₀.length := by
    rw [List.length_append, length_flatten_replicate]
  have hm2 : (List.replicate m a).flatten = a ++ a ++ (List.replicate (m - 2) a).flatten := by
    obtain ⟨d, hd⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
    rw [hd, Nat.add_sub_cancel, Nat.add_comm, flatten_replicate_add]
    simp
  have haa : a ++ a <+: (List.replicate m a).flatten ++ a₀ :=
    ⟨(List.replicate (m - 2) a).flatten ++ a₀, by rw [hm2]; simp⟩
  have hyF : FracPower B ((List.replicate m a).flatten ++ a₀ ++ a ++ a) :=
    S71.fracPower_infix hv hy
  have hyw : (List.replicate m a).flatten ++ a₀ ++ a ++ a <+:
      (List.replicate 2 ((List.replicate m a).flatten ++ a₀)).flatten := by
    have e : (List.replicate 2 ((List.replicate m a).flatten ++ a₀)).flatten =
        ((List.replicate m a).flatten ++ a₀) ++ ((List.replicate m a).flatten ++ a₀) := by simp
    rw [e, List.append_assoc]
    exact (List.prefix_append_right_inj _).mpr haa
  have hyl : ((List.replicate m a).flatten ++ a₀ ++ a ++ a).length =
      m * a.length + a₀.length + 2 * a.length := by
    simp only [List.length_append, length_flatten_replicate]
    omega
  have h4 : 4 * a.length ≤ m * a.length := Nat.mul_le_mul_right _ (by omega)
  by_cases hne : ∀ k, a ≠ B.rotate k
  · have hwy : (List.replicate m a).flatten ++ a₀ <:+: v :=
      ((List.prefix_append _ a).trans (List.prefix_append _ a)).isInfix.trans hy
    obtain ⟨hmτ, k, a₂, hk, ha₂, h02, h2a⟩ := lemma_7_6_1_list ha hB hne h₀ (by omega) hm h46 hv hwy
    subst hmτ
    have hBl : B.length = (m - 1) * a.length + a₂.length := by
      have := congrArg List.length hk
      rw [List.length_rotate, List.length_append, length_flatten_replicate] at this
      exact this
    obtain ⟨d, hd⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    have hd1 : m - 1 = d := by omega
    rw [hd1] at hBl
    have ey : (List.replicate m a).flatten ++ a₀ ++ a ++ a =
        (List.replicate d a).flatten ++ (a ++ (a₀ ++ a ++ a)) := by
      rw [hd, flatten_replicate_succ']
      simp only [List.append_assoc]
    have hdl : (List.replicate d a).flatten.length = d * a.length := length_flatten_replicate d a
    have htake : ((List.replicate m a).flatten ++ a₀ ++ a ++ a).take B.length =
        (List.replicate d a).flatten ++ a.take a₂.length := by
      rw [ey, List.take_append, List.take_of_length_le (by omega), hBl, hdl,
        Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega)]
    have hpre := prefix_take_pow hBpos (by rw [hyl, hBl]; have := Nat.mul_le_mul_right a.length (show d ≤ m by omega); omega) hyF
    rw [htake] at hpre
    have hdm : d * a.length + a.length = m * a.length := by rw [hd]; ring
    have h77 := lemma_7_7_list (a := a) (a₁ := a.take a₂.length) (a₂ := a₀)
      (B := (List.replicate d a).flatten ++ a.take a₂.length)
      (C := (List.replicate m a).flatten ++ a₀) (s := d) (t := m) ha rfl rfl
      (List.take_prefix _ _)
      (by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take, List.length_nil] at this
        omega)
      (by rw [List.length_take]; omega) h₀ h₀lt (by omega) (by omega)
      (by
        intro h0
        have := congrArg List.length h0
        rw [List.length_append, List.length_append, length_flatten_replicate,
          length_flatten_replicate, List.length_take] at this
        have := Nat.min_le_left a₂.length a.length
        omega)
      (by
        rw [List.length_append, List.length_append, length_flatten_replicate,
          length_flatten_replicate, List.length_take]
        have := Nat.min_le_left a₂.length a.length
        omega)
      hpre hyw
    rw [hyl, hwl] at h77
    omega
  · push Not at hne
    obtain ⟨k, hk⟩ := hne
    have hya : FracPower a ((List.replicate m a).flatten ++ a₀ ++ a ++ a) := by
      have h := fracPower_rotate hBpos hyF k
      rwa [← hk] at h
    obtain ⟨k', hk'⟩ := common_frac_power hw ha ⟨2, hyw.isInfix⟩ hya (by rw [hwl, hyl]; omega)
    have := congrArg List.length hk'
    rw [List.length_rotate, hwl] at this
    omega

theorem tail_left {a₀ a₁ B v : List α} {τ m : ℕ} (ha : Primitive (a₀ ++ a₁)) (h₁ : a₁ ≠ [])
    (hw : Primitive ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀))
    (hτ : 4 ≤ τ) (hm : τ ≤ m) (hB : Primitive B)
    (h46 : ∀ k, ¬ ((List.replicate τ (a₁ ++ a₀)).flatten <:+: B.rotate k))
    (hv : FracPower B v) :
    ¬ (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) <:+: v) := by
  intro hW
  have h₁r : a₁.reverse ≠ [] := fun h => h₁ (List.reverse_eq_nil_iff.mp h)
  have ha' : Primitive (a₀.reverse ++ a₁.reverse) := by
    have h := primitive_reverse (primitive_append_comm ha)
    rw [List.reverse_append] at h
    exact h
  have hw' : Primitive ((List.replicate m (a₀.reverse ++ a₁.reverse)).flatten ++ a₀.reverse) := by
    have h := primitive_reverse hw
    rw [pow_append_comm, List.reverse_append, reverse_pow, List.reverse_append] at h
    exact h
  have h₀lt' : a₀.reverse.length < (a₀.reverse ++ a₁.reverse).length := by
    have := List.length_pos_iff.mpr h₁r
    rw [List.length_append]
    omega
  have h46' : ∀ k, ¬ ((List.replicate τ (a₀.reverse ++ a₁.reverse)).flatten <:+:
      B.reverse.rotate k) := by
    intro k hk
    have e : (List.replicate τ (a₀.reverse ++ a₁.reverse)).flatten =
        ((List.replicate τ (a₁ ++ a₀)).flatten).reverse := by
      rw [reverse_pow, List.reverse_append]
    rw [e, List.rotate_reverse, List.reverse_infix] at hk
    exact h46 _ hk
  apply tail_right ha' (List.prefix_append _ _) h₀lt' hw' hτ hm (primitive_reverse hB) h46'
    (fracPower_reverse hv)
  have e : (List.replicate m (a₀.reverse ++ a₁.reverse)).flatten ++ a₀.reverse ++
      (a₀.reverse ++ a₁.reverse) ++ (a₀.reverse ++ a₁.reverse) =
      (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀)).reverse := by
    rw [pow_append_comm]
    simp only [List.reverse_append, reverse_pow, List.append_assoc]
  rw [e]
  exact List.reverse_infix.mpr hW

def PowAt (W X : List α) (s N : ℕ) : Prop :=
  s + N * X.length ≤ W.length ∧ ∀ i, i < N * X.length → W[s + i]? = pw X i

theorem powAt_of_eq {W X pre post : List α} {N : ℕ}
    (h : pre ++ (List.replicate N X).flatten ++ post = W) : PowAt W X pre.length N := by
  have hl := congrArg List.length h
  simp only [List.length_append, length_flatten_replicate] at hl
  refine ⟨by omega, fun i hi => ?_⟩
  rw [← h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_flatten_replicate]; exact hi), S71.getElem?_pow hi]

def win (W : List α) (j L : ℕ) : List α := (W.drop j).take L

theorem win_length {W : List α} {j L : ℕ} (h : j + L ≤ W.length) : (win W j L).length = L := by
  unfold win
  rw [List.length_take, List.length_drop]
  omega

theorem win_get {W : List α} {j L t : ℕ} (ht : t < L) : (win W j L)[t]? = W[j + t]? := by
  unfold win
  rw [List.getElem?_take_of_lt ht, List.getElem?_drop]

theorem win_frac {W X : List α} {s N i L : ℕ} (hX : 0 < X.length) (hP : PowAt W X s N)
    (hi : i + L ≤ N * X.length) : FracPower X (win W (s + i) L) := by
  apply fracPower_of_readsAt (r := i) hX
  intro t ht
  have hl : (win W (s + i) L).length = L := win_length (by have := hP.1; omega)
  rw [hl] at ht
  rw [win_get ht, Nat.add_assoc, hP.2 _ (by omega)]

theorem win_in_left {u V : List α} {j L : ℕ} (h : j + L ≤ u.length) :
    win (u ++ V) j L <:+: u := by
  have hl : (win (u ++ V) j L).length = L := win_length (by rw [List.length_append]; omega)
  apply infix_of_getElem (o := j) (by rw [hl]; omega)
  intro t ht
  rw [hl] at ht
  rw [win_get ht, List.getElem?_append_left (by omega)]

theorem win_in_right {u V : List α} {j L : ℕ} (h : u.length ≤ j) (h2 : j + L ≤ (u ++ V).length) :
    win (u ++ V) j L <:+: V := by
  have hl : (win (u ++ V) j L).length = L := win_length h2
  rw [List.length_append] at h2
  apply infix_of_getElem (o := j - u.length) (by rw [hl]; omega)
  intro t ht
  rw [hl] at ht
  rw [win_get ht, List.getElem?_append_right (by omega)]
  congr 1
  omega

theorem win_in_mid {u M z : List α} {j L : ℕ} (h1 : u.length ≤ j)
    (h2 : j + L ≤ u.length + M.length) :
    ∃ S T, M = S ++ win (u ++ M ++ z) j L ++ T ∧ S.length = j - u.length := by
  have hl : (win (u ++ M ++ z) j L).length = L :=
    win_length (by simp only [List.length_append]; omega)
  have e : win (u ++ M ++ z) j L = (M.drop (j - u.length)).take L := by
    apply List.ext_getElem?
    intro t
    rcases Nat.lt_or_ge t L with ht | ht
    · rw [win_get ht, List.getElem?_take_of_lt ht, List.getElem?_drop, List.append_assoc,
        List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
      congr 1
      omega
    · rw [List.getElem?_eq_none (by rw [hl]; exact ht),
        List.getElem?_eq_none (by rw [List.length_take]; omega)]
  refine ⟨M.take (j - u.length), (M.drop (j - u.length)).drop L, ?_, ?_⟩
  · rw [e, List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rw [List.length_take]
    omega

theorem win_eq {W X Y pre tgt : List α} {s N i k K : ℕ} (hX : 0 < X.length)
    (hP : PowAt W X s N) (hY : X.rotate k = Y) (hi : i + tgt.length ≤ N * X.length)
    (hph : i % X.length = (k + pre.length) % X.length)
    (hpre : pre ++ tgt <+: (List.replicate K Y).flatten) :
    win W (s + i) tgt.length = tgt := by
  have hl : (win W (s + i) tgt.length).length = tgt.length :=
    win_length (by have := hP.1; omega)
  apply List.ext_getElem?
  intro t
  rcases Nat.lt_or_ge t tgt.length with ht | ht
  · rw [win_get ht, Nat.add_assoc, hP.2 _ (by omega)]
    have h1 : pre.length + t < (pre ++ tgt).length := by rw [List.length_append]; omega
    have h2 : pw Y (pre.length + t) = (pre ++ tgt)[pre.length + t]? := by
      rw [pw_eq_of_prefix hpre h1, List.getElem?_eq_getElem h1]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h2
    rw [← h2, ← hY, pw_rotate hX]
    apply pw_congr
    rw [← Nat.add_assoc, Nat.add_mod i t, hph, ← Nat.add_mod (k + pre.length) t]
  · rw [List.getElem?_eq_none (by rw [hl]; exact ht), List.getElem?_eq_none ht]

theorem pow_append_head {w X₁ : List α} (e : ℕ) :
    ∃ R, (List.replicate e (w ++ X₁)).flatten ++ w = w ++ R := by
  cases e with
  | zero => exact ⟨[], by simp⟩
  | succ e =>
    refine ⟨X₁ ++ (List.replicate e (w ++ X₁)).flatten ++ w, ?_⟩
    rw [List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc]

theorem lemma_7_9_block {C : RankCtx α} (hC : C.Axioms) (hτ : 4 ≤ C.τ)
    {X a₀ a₁ X₁ u M z B B' : List α} {k m N : ℕ}
    (hX : Primitive X) (hXR : X ∉ C.Root) (ha : a₀ ++ a₁ ∈ C.Root) (ha₁ : a₁ ≠ [])
    (hm : C.τ ≤ m)
    (hrot : X.rotate k = (List.replicate m (a₀ ++ a₁)).flatten ++ a₀ ++ X₁)
    (hmax : X₁ = [] ∨
      MaxIn (FracPower (a₀ ++ a₁)) X₁ ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) X₁)
    (hB : B ∈ C.Root) (hu : FracPower B u) (hB' : B' ∈ C.Root) (hz : FracPower B' z)
    (hsub : (List.replicate N X).flatten <:+: u ++ M ++ z) (hN : 5 ≤ N) :
    ∃ S T, M = S ++ ((List.replicate (N - 5)
        ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀ ++ X₁)).flatten ++
      ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀)) ++ T := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 5 := ⟨N - 5, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨w, hw⟩ : ∃ w, w = (List.replicate m (a₀ ++ a₁)).flatten ++ a₀ := ⟨_, rfl⟩
  rw [← hw] at hrot hmax ⊢
  obtain ⟨Y, hY⟩ : ∃ Y, Y = w ++ X₁ := ⟨_, rfl⟩
  rw [← hY] at hrot ⊢
  have hXl := hX.length_pos
  have hYl : Y.length = X.length := by rw [← hrot, List.length_rotate]
  have hYw : Y.length = w.length + X₁.length := by rw [hY, List.length_append]
  have hwl : w.length = m * (a₀ ++ a₁).length + a₀.length := by
    rw [hw, List.length_append, length_flatten_replicate]
  have hal : (a₀ ++ a₁).length = a₀.length + a₁.length := List.length_append
  have ha1 : 0 < a₁.length := List.length_pos_iff.mpr ha₁
  have hτa : C.τ * (a₀ ++ a₁).length ≤ m * (a₀ ++ a₁).length := Nat.mul_le_mul_right _ hm
  have h4a : 4 * (a₀ ++ a₁).length ≤ m * (a₀ ++ a₁).length :=
    Nat.mul_le_mul_right _ (by omega)
  have hprim := hC.root_primitive _ ha
  have hYprim : Primitive Y := by rw [← hrot]; exact primitive_rotate hX k
  have hwY : w <+: Y := by rw [hY]; exact List.prefix_append _ _
  have hak : (List.replicate C.τ (a₀ ++ a₁)).flatten <:+: X.rotate k := by
    rw [hrot, hY, hw]
    exact (pow_infix_block a₀ hm).trans (List.prefix_append _ _).isInfix
  have h46 : ∀ c ∈ C.Root, ∀ j, ¬ ((List.replicate C.τ (a₀ ++ a₁)).flatten <:+: c.rotate j) :=
    fun c hc j => hC.cor_4_6 _ ha _ (hC.root_rotate c hc j)
  have hroot' : a₁ ++ a₀ ∈ C.Root := by
    have := hC.root_rotate _ ha a₀.length
    rwa [List.rotate_append_length_eq] at this
  have h46' : ∀ c ∈ C.Root, ∀ j, ¬ ((List.replicate C.τ (a₁ ++ a₀)).flatten <:+: c.rotate j) :=
    fun c hc j => hC.cor_4_6 _ hroot' _ (hC.root_rotate c hc j)
  obtain ⟨pre, post, hW⟩ := hsub
  have hP := powAt_of_eq hW
  have hPl := hP.1
  have hWl : (u ++ M ++ z).length = u.length + M.length + z.length := by
    simp only [List.length_append]
  have hqℓ : k % X.length < X.length := Nat.mod_lt _ hXl
  have hNl : (N' + 5) * X.length = N' * X.length + 5 * X.length := by ring
  have bad : ∀ (c v : List α), c ∈ C.Root → FracPower c v → ∀ i L,
      i + L ≤ (N' + 5) * X.length → win (u ++ M ++ z) (pre.length + i) L <:+: v →
      X.length + C.τ * (a₀ ++ a₁).length ≤ L → False := by
    intro c v hc hv i L hi hin hL
    have h1 := frac_window_lt hC hX hXR ha hak hc (win_frac hXl hP hi)
      (S71.fracPower_infix hv hin)
    rw [win_length (by omega)] at h1
    omega
  have inU : ∀ j L, j + L ≤ u.length → win (u ++ M ++ z) j L <:+: u := by
    intro j L h
    rw [List.append_assoc]
    exact win_in_left h
  have inZ : ∀ j L, u.length + M.length ≤ j → j + L ≤ (u ++ M ++ z).length →
      win (u ++ M ++ z) j L <:+: z := by
    intro j L h1 h2
    exact win_in_right (by rw [List.length_append]; exact h1) h2
  have c1 : u.length ≤ pre.length + (k % X.length + 2 * X.length) := by
    by_contra hc
    exact bad B u hB hu (k % X.length) (X.length + w.length) (by omega)
      (inU _ _ (by omega)) (by omega)
  have c2 : ∀ P, P + w.length + 2 * X.length ≤ (N' + 5) * X.length →
      pre.length + P + w.length ≤ u.length + M.length := by
    intro P hPb
    by_contra hc
    exact bad B' z hB' hz (P + X.length) (X.length + w.length) (by omega)
      (inZ _ _ (by omega) (by omega)) (by omega)
  have block : ∀ j₀, j₀ * X.length ≤ 2 * X.length →
      u.length ≤ pre.length + (k % X.length + j₀ * X.length) →
      pre.length + (k % X.length + j₀ * X.length + N' * X.length) + w.length ≤
        u.length + M.length →
      ∃ S T, M = S ++ ((List.replicate N' Y).flatten ++ w) ++ T := by
    intro j₀ hj₀ h1 h2
    have hlen : ((List.replicate N' Y).flatten ++ w).length = N' * X.length + w.length := by
      rw [List.length_append, length_flatten_replicate, hYl]
    have hid := win_eq (pre := []) (tgt := (List.replicate N' Y).flatten ++ w) (K := N' + 1)
      (i := k % X.length + j₀ * X.length) hXl hP hrot (by rw [hlen]; omega)
      (by rw [List.length_nil, Nat.add_zero, Nat.add_mul_mod_self_right, Nat.mod_mod])
      (by
        rw [List.nil_append, flatten_replicate_succ']
        exact (List.prefix_append_right_inj _).mpr hwY)
    obtain ⟨S, T, hM, -⟩ := win_in_mid (u := u) (M := M) (z := z)
      (j := pre.length + (k % X.length + j₀ * X.length)) (L := N' * X.length + w.length)
      (by omega) (by omega)
    rw [← hlen, hid] at hM
    exact ⟨S, T, hM⟩
  have e2 : (2 + N') * X.length = 2 * X.length + N' * X.length := by ring
  by_cases hA : k % X.length + w.length ≤ X.length
  ·
    refine block 2 le_rfl c1 ?_
    have := c2 (k % X.length + 2 * X.length + N' * X.length) (by omega)
    omega
  · by_cases h1 : u.length ≤ pre.length + (k % X.length + 1 * X.length)
    ·
      refine block 1 (by omega) h1 ?_
      have := c2 (k % X.length + 1 * X.length + N' * X.length) (by omega)
      omega
    ·
      refine block 2 le_rfl c1 ?_
      by_contra h2
      have hprY : Primitive ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀ ++ X₁) := by
        rw [← hw, ← hY]
        exact hYprim
      have hmx : X₁ ≠ [] → MaxIn (FracPower (a₀ ++ a₁)) X₁
          ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) X₁ := by
        intro hne
        rw [← hw]
        exact hmax.resolve_left hne
      by_cases hσ : 2 * (a₀ ++ a₁).length ≤ X.length - k % X.length
      ·
        have haaw : (a₀ ++ a₁) ++ (a₀ ++ a₁) <+: w := by
          obtain ⟨d, hd⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
          rw [hw, hd, Nat.add_comm d 2, flatten_replicate_add]
          exact ⟨(List.replicate d (a₀ ++ a₁)).flatten ++ a₀, by simp⟩
        have hlen : (Y ++ ((a₀ ++ a₁) ++ (a₀ ++ a₁))).length =
            X.length + 2 * (a₀ ++ a₁).length := by
          rw [List.length_append, List.length_append, hYl]
          omega
        have e3 : (N' + 3) * X.length = N' * X.length + 3 * X.length := by ring
        have hid := win_eq (pre := []) (tgt := Y ++ ((a₀ ++ a₁) ++ (a₀ ++ a₁))) (K := 2)
          (i := k % X.length + (N' + 3) * X.length) hXl hP hrot (by rw [hlen]; omega)
          (by simp only [List.length_nil, Nat.add_zero, Nat.add_mul_mod_self_right, Nat.mod_mod])
          (by
            rw [List.nil_append]
            have e : (List.replicate 2 Y).flatten = Y ++ Y := by simp
            rw [e]
            exact (List.prefix_append_right_inj _).mpr (haaw.trans hwY))
        have hin := inZ (pre.length + (k % X.length + (N' + 3) * X.length))
          (Y ++ ((a₀ ++ a₁) ++ (a₀ ++ a₁))).length (by omega) (by rw [hlen]; omega)
        rw [hid] at hin
        by_cases hX₁ : X₁ = []
        · apply tail_right hprim (List.prefix_append _ _)
            (by rw [List.length_append]; omega) (by rw [← hw]; rw [hY, hX₁, List.append_nil] at hYprim; exact hYprim)
            hτ hm (hC.root_primitive B' hB') (h46 B' hB') hz
          rw [hY, hX₁, List.append_nil, hw] at hin
          simpa only [List.append_assoc] using hin
        · apply lemma_7_6_2_list hprim (List.prefix_append _ _)
            (by rw [List.length_append]; omega) (by omega) hm hX₁ (hmx hX₁) hprY
            (h46 B' hB') hz
          rw [hY, hw] at hin
          simpa only [List.append_assoc] using hin
      ·
        obtain ⟨d, hd⟩ : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
        have ew : w = a₀ ++ (List.replicate d (a₁ ++ a₀)).flatten ++ (a₁ ++ a₀) ++ (a₁ ++ a₀) := by
          rw [hw, pow_append_comm, hd, flatten_replicate_add]
          simp
        have hprel : (a₀ ++ (List.replicate d (a₁ ++ a₀)).flatten).length =
            w.length - 2 * (a₀ ++ a₁).length := by
          have := congrArg List.length ew
          simp only [List.length_append] at this
          simp only [List.length_append, List.length_append] at hal ⊢
          omega
        have hlen : (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ X₁ ++ w).length =
            X.length + 2 * (a₀ ++ a₁).length := by
          simp only [List.length_append] at hal hYw ⊢
          omega
        have hid := win_eq (pre := a₀ ++ (List.replicate d (a₁ ++ a₀)).flatten)
          (tgt := a₁ ++ a₀ ++ (a₁ ++ a₀) ++ X₁ ++ w) (K := 2)
          (i := k % X.length - X₁.length - 2 * (a₀ ++ a₁).length) hXl hP hrot
          (by rw [hlen]; omega)
          (by
            rw [hprel, ← Nat.add_mod_right (k % X.length - X₁.length - 2 * (a₀ ++ a₁).length),
              show k % X.length - X₁.length - 2 * (a₀ ++ a₁).length + X.length =
                k % X.length + (w.length - 2 * (a₀ ++ a₁).length) by omega, Nat.mod_add_mod])
          (by
            have e : (List.replicate 2 Y).flatten = Y ++ Y := by simp
            rw [e]
            have e2 : a₀ ++ (List.replicate d (a₁ ++ a₀)).flatten ++
                (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ X₁ ++ w) = Y ++ w := by
              calc a₀ ++ (List.replicate d (a₁ ++ a₀)).flatten ++
                    (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ X₁ ++ w)
                  = (a₀ ++ (List.replicate d (a₁ ++ a₀)).flatten ++ (a₁ ++ a₀) ++ (a₁ ++ a₀)) ++
                      X₁ ++ w := by simp only [List.append_assoc]
                _ = w ++ X₁ ++ w := by rw [← ew]
                _ = Y ++ w := by rw [hY]
            rw [e2]
            exact (List.prefix_append_right_inj _).mpr hwY)
        have hin := inU (pre.length + (k % X.length - X₁.length - 2 * (a₀ ++ a₁).length))
          (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ X₁ ++ w).length (by rw [hlen]; omega)
        rw [hid] at hin
        by_cases hX₁ : X₁ = []
        · apply tail_left hprim ha₁ (by rw [← hw]; rw [hY, hX₁, List.append_nil] at hYprim; exact hYprim)
            hτ hm (hC.root_primitive B hB) (h46' B hB) hu
          rw [hX₁, List.append_nil, hw] at hin
          exact hin
        · apply lemma_7_6_3_list hprim ha₁ (by omega) hm hX₁ (hmx hX₁) hprY (h46 B hB) hu
          rw [hw] at hin
          exact hin

def HasGap (C : RankCtx α) (V : List α) : Prop :=
  ∃ a ∈ C.Root, ∃ b ∈ C.Root, ∃ c ∈ C.Root, ∃ M₁ M₂ : List α,
    (List.replicate C.τ a).flatten ++ M₁ ++ (List.replicate C.τ b).flatten ++ M₂ ++
      (List.replicate C.τ c).flatten <:+: V

theorem lemma_7_10_no_member {C : RankCtx α} (hC : C.Axioms) (hτ : 4 ≤ C.τ)
    {X a₀ a₁ X₁ u M z B B' : List α} {k m N : ℕ}
    (hX : Primitive X) (hXR : X ∉ C.Root) (ha : a₀ ++ a₁ ∈ C.Root) (ha₁ : a₁ ≠ [])
    (hm : C.τ ≤ m)
    (hrot : X.rotate k = (List.replicate m (a₀ ++ a₁)).flatten ++ a₀ ++ X₁)
    (hmax : X₁ = [] ∨
      MaxIn (FracPower (a₀ ++ a₁)) X₁ ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) X₁)
    (hB : B ∈ C.Root) (hu : FracPower B u) (hB' : B' ∈ C.Root) (hz : FracPower B' z)
    (hsub : (List.replicate N X).flatten <:+: u ++ M ++ z) (hgap : ¬ HasGap C M) : N ≤ 6 := by
  by_contra hN
  obtain ⟨S, T, hM⟩ :=
    lemma_7_9_block hC hτ hX hXR ha ha₁ hm hrot hmax hB hu hB' hz hsub (by omega)
  apply hgap
  have hsplit : (List.replicate m (a₀ ++ a₁)).flatten = (List.replicate C.τ (a₀ ++ a₁)).flatten ++
      (List.replicate (m - C.τ) (a₀ ++ a₁)).flatten := by
    rw [← flatten_replicate_add, Nat.add_sub_cancel' hm]
  obtain ⟨e, he⟩ : ∃ e, N - 5 = 2 + e := ⟨N - 7, by omega⟩
  obtain ⟨R, hR⟩ := pow_append_head (w := (List.replicate m (a₀ ++ a₁)).flatten ++ a₀) (X₁ := X₁) e
  generalize hw : (List.replicate m (a₀ ++ a₁)).flatten ++ a₀ = w at hM hR
  generalize hY : w ++ X₁ = Y at hM hR
  have hblock : (List.replicate (N - 5) Y).flatten ++ w = Y ++ Y ++ (w ++ R) := by
    rw [he, flatten_replicate_add, List.append_assoc, hR]
    simp
  have hbM : Y ++ Y ++ (w ++ R) <:+: M := by
    rw [hM, ← hblock]
    exact List.infix_append _ _ _
  refine ⟨a₀ ++ a₁, ha, a₀ ++ a₁, ha, a₀ ++ a₁, ha,
    (List.replicate (m - C.τ) (a₀ ++ a₁)).flatten ++ a₀ ++ X₁,
    (List.replicate (m - C.τ) (a₀ ++ a₁)).flatten ++ a₀ ++ X₁, ?_⟩
  refine List.IsInfix.trans ?_ hbM
  refine List.IsPrefix.isInfix ⟨(List.replicate (m - C.τ) (a₀ ++ a₁)).flatten ++ a₀ ++ R, ?_⟩
  rw [← hY, ← hw, hsplit]
  simp only [List.append_assoc]

theorem lemma_7_10_free {C : RankCtx α} (hC : C.Axioms) (hτ : 4 ≤ C.τ)
    {X a₀ a₁ X₁ u M z B B' : List α} {k m N : ℕ}
    (hX : Primitive X) (hXR : X ∉ C.Root) (ha : a₀ ++ a₁ ∈ C.Root) (ha₁ : a₁ ≠ [])
    (hm : C.τ ≤ m)
    (hrot : X.rotate k = (List.replicate m (a₀ ++ a₁)).flatten ++ a₀ ++ X₁)
    (hmax : X₁ = [] ∨
      MaxIn (FracPower (a₀ ++ a₁)) X₁ ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) X₁)
    (hB : B ∈ C.Root) (hu : FracPower B u) (hB' : B' ∈ C.Root) (hz : FracPower B' z)
    (hsub : (List.replicate N X).flatten <:+: u ++ M ++ z)
    (hfree : ∀ c ∈ C.Root, ¬ ((List.replicate C.τ c).flatten <:+: M)) : N ≤ 4 := by
  by_contra hN
  obtain ⟨S, T, hM⟩ :=
    lemma_7_9_block hC hτ hX hXR ha ha₁ hm hrot hmax hB hu hB' hz hsub (by omega)
  apply hfree _ ha
  refine (pow_infix_block a₀ hm).trans ?_
  refine List.IsInfix.trans ?_ (hM ▸ List.infix_append S _ T)
  exact (List.suffix_append _ _).isInfix

theorem occ_local {C : RankCtx α} (hC : C.Axioms) {X a₀ L R x c : List α} {k S : ℕ}
    (hX : Primitive X) (hXR : X ∉ C.Root) (ha₀ : a₀ ∈ C.Root)
    (h47 : (List.replicate C.τ a₀).flatten <:+: X.rotate k) (hS : 3 ≤ S)
    (hc : c ∈ C.Root) (hxc : FracPower c x) (hx : x <:+: L ++ (List.replicate S X).flatten ++ R) :
    x <:+: L ++ (List.replicate 2 X).flatten ∨ x <:+: (List.replicate 3 X).flatten ∨
      x <:+: (List.replicate 2 X).flatten ++ R := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 3 := ⟨S - 3, by omega⟩
  have hXl := hX.length_pos
  obtain ⟨s, t, h⟩ := hx
  have hP := powAt_of_eq (W := L ++ (List.replicate (S' + 3) X).flatten ++ R) rfl
  have hWl : (L ++ (List.replicate (S' + 3) X).flatten ++ R).length =
      L.length + (S' + 3) * X.length + R.length := by
    simp only [List.length_append, length_flatten_replicate]
  have e3 : (S' + 3) * X.length = S' * X.length + 3 * X.length := by ring
  have e1 : (S' + 1) * X.length = S' * X.length + X.length := by ring
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hread : ∀ j, j < x.length →
      x[j]? = (L ++ (List.replicate (S' + 3) X).flatten ++ R)[s.length + j]? := by
    intro j hj
    rw [← h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hj]
  have nowin : ∀ j, L.length ≤ j → j + 2 * X.length ≤ L.length + (S' + 3) * X.length →
      s.length ≤ j → j + 2 * X.length ≤ s.length + x.length → False := by
    intro j h1 h2 h3 h4
    have hwf := win_frac (i := j - L.length) (L := 2 * X.length) hXl hP (by omega)
    have hwin : win (L ++ (List.replicate (S' + 3) X).flatten ++ R) (L.length + (j - L.length))
        (2 * X.length) <:+: x := by
      have hlw := win_length (W := L ++ (List.replicate (S' + 3) X).flatten ++ R)
        (j := L.length + (j - L.length)) (L := 2 * X.length) (by omega)
      apply infix_of_getElem (o := j - s.length) (by rw [hlw]; omega)
      intro t' ht'
      rw [hlw] at ht'
      rw [win_get ht', hread _ (by omega)]
      congr 1
      omega
    have := frac_window_lt_two hC hX hXR ha₀ h47 hc hwf (S71.fracPower_infix hxc hwin)
    rw [win_length (by omega)] at this
    omega
  by_cases c1 : s.length + x.length ≤ L.length + 2 * X.length
  · left
    have e : L ++ (List.replicate (S' + 3) X).flatten ++ R =
        (L ++ (List.replicate 2 X).flatten) ++ ((List.replicate (S' + 1) X).flatten ++ R) := by
      rw [show S' + 3 = 2 + (S' + 1) by omega, flatten_replicate_add]
      simp only [List.append_assoc]
    apply infix_of_getElem (o := s.length)
      (by simp only [List.length_append, length_flatten_replicate]; omega)
    intro j hj
    rw [hread j hj, e, List.getElem?_append_left
      (by simp only [List.length_append, length_flatten_replicate]; omega)]
  by_cases c2 : L.length + (S' + 1) * X.length ≤ s.length
  · right; right
    have e : L ++ (List.replicate (S' + 3) X).flatten ++ R =
        (L ++ (List.replicate (S' + 1) X).flatten) ++ ((List.replicate 2 X).flatten ++ R) := by
      rw [show S' + 3 = (S' + 1) + 2 by omega, flatten_replicate_add]
      simp only [List.append_assoc]
    apply infix_of_getElem (o := s.length - (L.length + (S' + 1) * X.length))
      (by simp only [List.length_append, length_flatten_replicate] at hl ⊢; omega)
    intro j hj
    rw [hread j hj, e, List.getElem?_append_right
      (by simp only [List.length_append, length_flatten_replicate]; omega)]
    congr 1
    simp only [List.length_append, length_flatten_replicate]
    omega
  by_cases c3 : L.length ≤ s.length
  · by_cases c4 : s.length + x.length ≤ L.length + (S' + 3) * X.length
    · right; left
      have hrx : ReadsAt X (s.length - L.length) x := by
        intro j hj
        rw [hread j hj, show s.length + j = L.length + (s.length - L.length + j) by omega,
          hP.2 _ (by omega)]
      have hfx : FracPower X x := fracPower_of_readsAt hXl hrx
      have hx2 := frac_window_lt_two hC hX hXR ha₀ h47 hc hfx hxc
      have hrx' : ReadsAt X ((s.length - L.length) % X.length) x := by
        intro j hj
        rw [hrx j hj]
        apply pw_congr
        rw [Nat.mod_add_mod]
      have hlt := Nat.mod_lt (s.length - L.length) hXl
      obtain ⟨S₁, T₁, hST, -⟩ := split_of_readsAt (K := 3) hrx' (by omega)
      exact ⟨S₁, T₁, hST.symm⟩
    · exact (nowin (L.length + (S' + 1) * X.length) (by omega) (by omega) (by omega)
        (by omega)).elim
  · exact (nowin L.length le_rfl (by omega) (by omega) (by omega)).elim

def IH11Prev (C : RankCtx α) (X : List α) : Prop :=
  ∀ L₁ R₁ L₂ R₂ : List α, ∀ N, C.τ ≤ N →
    L₁ ++ (List.replicate C.τ X).flatten ++ R₁ ∈ C.Can →
    L₂ ++ (List.replicate C.τ X).flatten ++ R₂ ∈ C.Can →
    L₁ ++ (List.replicate N X).flatten ++ R₂ ∈ C.Can

theorem lemma_7_17 {C : RankCtx α} (hC : C.Axioms) (hτ : 3 ≤ C.τ)
    {X a₀ L₁ R₁ L₂ R₂ : List α} {k N₁ N₂ S : ℕ} {κ : ℚ}
    (hX : Primitive X) (hXR : X ∉ C.Root) (ha₀ : a₀ ∈ C.Root)
    (h47 : (List.replicate C.τ a₀).flatten <:+: X.rotate k) (ih11 : IH11Prev C X)
    (hA : L₁ ++ (List.replicate N₁ X).flatten ++ R₁ ∈ S47.SCan C κ)
    (hB : L₂ ++ (List.replicate N₂ X).flatten ++ R₂ ∈ S47.SCan C κ)
    (hN₁ : C.τ ≤ N₁) (hN₂ : C.τ ≤ N₂) (hS : C.τ ≤ S) :
    L₁ ++ (List.replicate S X).flatten ++ R₂ ∈ S47.SCan C κ := by
  refine ⟨?_, ?_⟩
  · apply ih11 L₁ ((List.replicate (N₁ - C.τ) X).flatten ++ R₁)
      (L₂ ++ (List.replicate (N₂ - C.τ) X).flatten) R₂ S hS
    · have e : L₁ ++ (List.replicate C.τ X).flatten ++
          ((List.replicate (N₁ - C.τ) X).flatten ++ R₁) =
          L₁ ++ (List.replicate N₁ X).flatten ++ R₁ := by
        conv_rhs => rw [show N₁ = C.τ + (N₁ - C.τ) by omega, flatten_replicate_add]
        simp only [List.append_assoc]
      rw [e]
      exact hA.1
    · have e : L₂ ++ (List.replicate (N₂ - C.τ) X).flatten ++
          (List.replicate C.τ X).flatten ++ R₂ =
          L₂ ++ (List.replicate N₂ X).flatten ++ R₂ := by
        conv_rhs => rw [show N₂ = (N₂ - C.τ) + C.τ by omega, flatten_replicate_add]
        simp only [List.append_assoc]
      rw [e]
      exact hB.1
  · intro c hc x hx hxc
    have hpre : ∀ (L R : List α) (N : ℕ), 2 ≤ N →
        L ++ (List.replicate 2 X).flatten <:+: L ++ (List.replicate N X).flatten ++ R := by
      intro L R N hN
      refine List.IsPrefix.isInfix ⟨(List.replicate (N - 2) X).flatten ++ R, ?_⟩
      rw [show N = 2 + (N - 2) by omega, flatten_replicate_add, Nat.add_sub_cancel_left]
      simp only [List.append_assoc]
    have hsuf : ∀ (L R : List α) (N : ℕ), 2 ≤ N →
        (List.replicate 2 X).flatten ++ R <:+: L ++ (List.replicate N X).flatten ++ R := by
      intro L R N hN
      refine List.IsSuffix.isInfix ⟨L ++ (List.replicate (N - 2) X).flatten, ?_⟩
      rw [show N = (N - 2) + 2 by omega, flatten_replicate_add, Nat.add_sub_cancel]
      simp only [List.append_assoc]
    have hmid : (List.replicate 3 X).flatten <:+: L₁ ++ (List.replicate N₁ X).flatten ++ R₁ := by
      refine List.IsInfix.trans ?_ (List.infix_append L₁ _ R₁)
      refine List.IsPrefix.isInfix ⟨(List.replicate (N₁ - 3) X).flatten, ?_⟩
      rw [← flatten_replicate_add, Nat.add_sub_cancel' (by omega)]
    rcases occ_local hC hX hXR ha₀ h47 (by omega) hc hxc hx with h | h | h
    · exact hA.2 c hc x (h.trans (hpre L₁ R₁ N₁ (by omega))) hxc
    · exact hA.2 c hc x (h.trans hmid) hxc
    · exact hB.2 c hc x (h.trans (hsuf L₂ R₂ N₂ (by omega))) hxc

end S71b

end BurnsideOdd
