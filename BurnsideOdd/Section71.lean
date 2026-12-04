import BurnsideOdd.Cost
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find

namespace BurnsideOdd

variable {α : Type*}

def MaxIn (P : List α → Prop) (L u R : List α) : Prop :=
  P u ∧ ∀ x y, x <:+ L → y <+: R → P (x ++ u ++ y) → x = [] ∧ y = []

namespace S71

def ReadsAt (x : List α) (s : ℕ) (l : List α) : Prop :=
  ∀ i, i < l.length → l[i]? = pw x (s + i)

theorem pw_congr {x : List α} {i j : ℕ} (h : i % x.length = j % x.length) :
    pw x i = pw x j := by
  unfold pw
  rw [h]

theorem pw_add_mul (x : List α) (i n : ℕ) : pw x (i + n * x.length) = pw x i :=
  periodic_add_mul (pw_add_length x) i n

theorem getElem?_pow {x : List α} {K j : ℕ} (hj : j < K * x.length) :
    (List.replicate K x).flatten[j]? = pw x j := by
  have hlt : j < (List.replicate K x).flatten.length := by
    rw [length_flatten_replicate]
    exact hj
  rw [List.getElem?_eq_getElem hlt]
  exact (getElem?_flatten_replicate K j (List.getElem?_eq_getElem hlt)).symm

theorem readsAt_of_split {x S u T : List α} {K : ℕ}
    (h : (List.replicate K x).flatten = S ++ u ++ T) : ReadsAt x S.length u := by
  intro i hi
  have h1 : S.length + i < (S ++ u).length := by rw [List.length_append]; omega
  have h2 : S.length ≤ S.length + i := by omega
  have e : (List.replicate K x).flatten[S.length + i]? = some u[i] := by
    rw [h, List.getElem?_append_left h1, List.getElem?_append_right h2,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
  rw [getElem?_flatten_replicate K _ e, List.getElem?_eq_getElem hi]

theorem split_of_readsAt {x u : List α} {K s : ℕ} (h : ReadsAt x s u)
    (hs : s + u.length ≤ K * x.length) :
    ∃ S T, (List.replicate K x).flatten = S ++ u ++ T ∧ S.length = s := by
  obtain ⟨P, hP⟩ : ∃ P, P = (List.replicate K x).flatten := ⟨_, rfl⟩
  have hPl : P.length = K * x.length := by rw [hP, length_flatten_replicate]
  obtain ⟨n, hn⟩ : ∃ n, n = u.length := ⟨_, rfl⟩
  have hu : u = (P.drop s).take n := by
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_drop]
    by_cases hi : i < n
    · have hj : s + i < K * x.length := by omega
      simp only [hi, ↓reduceIte]
      rw [h i (by omega), hP, getElem?_pow hj]
    · simp only [hi, ↓reduceIte]
      exact List.getElem?_eq_none (by omega)
  refine ⟨P.take s, (P.drop s).drop n, ?_, ?_⟩
  · rw [← hP]
    have e : P.take s ++ (P.drop s).take n ++ (P.drop s).drop n = P := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    rw [← hu] at e
    exact e.symm
  · rw [List.length_take, hPl]
    omega

theorem fracPower_of_readsAt {a u : List α} {r : ℕ} (ha : 0 < a.length)
    (h : ReadsAt a r u) : FracPower a u := by
  have hs : r + u.length ≤ (r + u.length) * a.length := Nat.le_mul_of_pos_right _ ha
  obtain ⟨S, T, hST, -⟩ := split_of_readsAt h hs
  exact ⟨r + u.length, S, T, hST.symm⟩

theorem fracPower_infix {a w w' : List α} (h : FracPower a w) (hi : w' <:+: w) :
    FracPower a w' := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hi.trans hn⟩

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

theorem block_of_reads {a l : List α} (hp : 0 < a.length)
    (h : ∀ i, i < l.length → l[i]? = pw a i) :
    l = (List.replicate (l.length / a.length) a).flatten ++ a.take (l.length % a.length) := by
  have hml := Nat.mod_lt l.length hp
  have htl : (a.take (l.length % a.length)).length = l.length % a.length := by
    rw [List.length_take]
    omega
  have hdm := Nat.div_add_mod' l.length a.length
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i l.length with hi | hi
  · have hi' : i < l.length / a.length * a.length +
        (a.take (l.length % a.length)).length := by
      rw [htl]
      omega
    rw [h i hi, getElem?_power_prefix _ (List.take_prefix _ _) hi']
  · have h2 : ((List.replicate (l.length / a.length) a).flatten ++
        a.take (l.length % a.length)).length ≤ i := by
      rw [List.length_append, length_flatten_replicate, htl]
      omega
    rw [List.getElem?_eq_none hi, List.getElem?_eq_none h2]

theorem reverse_pow (x : List α) (n : ℕ) :
    (List.replicate n x).flatten.reverse = (List.replicate n x.reverse).flatten := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.reverse_append, ih,
      flatten_replicate_succ']

theorem primitive_reverse {a : List α} (ha : Primitive a) : Primitive a.reverse := by
  intro v k h
  apply ha v.reverse k
  have h2 := congrArg List.reverse h
  rw [List.reverse_reverse, reverse_pow] at h2
  exact h2

theorem fracPower_reverse {a u : List α} (h : FracPower a u) :
    FracPower a.reverse u.reverse := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [← reverse_pow]
  exact List.reverse_infix.mpr hn

theorem primitive_append_comm {x y : List α} (h : Primitive (x ++ y)) :
    Primitive (y ++ x) := by
  intro v k hv
  have hl := congrArg List.length hv
  rw [length_flatten_replicate, List.length_append] at hl
  have hpos := h.length_pos
  rw [List.length_append] at hpos
  rcases Nat.eq_zero_or_pos v.length with hv0 | hvpos
  · exfalso
    rw [hv0] at hl
    omega
  · apply h (v.rotate y.length) k
    apply eq_pow_of_reads
    · rw [List.length_append, List.length_rotate]
      omega
    · intro i hi
      rw [List.length_append] at hi
      rw [pw_rotate hvpos]
      rcases Nat.lt_or_ge i x.length with hix | hix
      · have e : (y ++ x)[y.length + i]? = x[i]? := by
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have hj : y.length + i < k * v.length := by omega
        rw [List.getElem?_append_left hix, ← e, hv, getElem?_pow hj]
      · have hiy : i - x.length < y.length := by omega
        have e : (y ++ x)[i - x.length]? = y[i - x.length]? :=
          List.getElem?_append_left hiy
        have hj : i - x.length < k * v.length := by omega
        have e2 : y.length + i = (i - x.length) + k * v.length := by omega
        rw [List.getElem?_append_right hix, ← e, hv, getElem?_pow hj, e2, pw_add_mul]

theorem primitive_rotate {a : List α} (ha : Primitive a) (k : ℕ) :
    Primitive (a.rotate k) := by
  rw [List.rotate_eq_drop_append_take_mod]
  apply primitive_append_comm
  rw [List.take_append_drop]
  exact ha

theorem pow_append_comm (a₀ a₁ : List α) (m : ℕ) :
    (List.replicate m (a₀ ++ a₁)).flatten ++ a₀ =
      a₀ ++ (List.replicate m (a₁ ++ a₀)).flatten := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    rw [ih]

theorem fracPower_block {a a₀ : List α} (m : ℕ) (h₀ : a₀ <+: a) :
    FracPower a ((List.replicate m a).flatten ++ a₀) := by
  obtain ⟨t, rfl⟩ := h₀
  exact ⟨m + 1, [], t, by rw [flatten_replicate_succ']; simp⟩

theorem pow_infix_block {a : List α} (a₀ : List α) {τ m : ℕ} (hm : τ ≤ m) :
    (List.replicate τ a).flatten <:+: (List.replicate m a).flatten ++ a₀ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = τ + d := ⟨m - τ, by omega⟩
  exact ⟨[], (List.replicate d a).flatten ++ a₀, by rw [flatten_replicate_add]; simp⟩

theorem fracPower_cons_block {a a₀ : List α} (m : ℕ) {c : α} (h₀ : a₀ <+: a)
    (hc : a.getLast? = some c) :
    FracPower a (c :: ((List.replicate m a).flatten ++ a₀)) := by
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hc
  obtain ⟨t, ht⟩ := h₀
  refine ⟨m + 2, ys, t, ?_⟩
  have e : (List.replicate (m + 2) a).flatten = a ++ ((List.replicate m a).flatten ++ a) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, List.replicate_succ, List.flatten_cons,
      flatten_replicate_succ']
  obtain ⟨P, hP⟩ : ∃ P, P = (List.replicate m a).flatten := ⟨_, rfl⟩
  rw [e, ← hP]
  have e1 : a ++ (P ++ a) = (ys ++ [c]) ++ (P ++ (a₀ ++ t)) := by
    rw [ht, ← hys]
  rw [e1]
  simp [List.append_assoc]

theorem fracPower_block_concat {a a₀ : List α} (m : ℕ) {d : α} (h₀ : a₀ <+: a)
    (hd : a[a₀.length]? = some d) :
    FracPower a ((List.replicate m a).flatten ++ a₀ ++ [d]) := by
  obtain ⟨t, rfl⟩ := h₀
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, ← List.head?_eq_getElem?] at hd
  obtain ⟨t', rfl⟩ := List.head?_eq_some_iff.mp hd
  exact ⟨m + 1, [], t', by rw [flatten_replicate_succ']; simp⟩

theorem getElem?_append_length_head (x y : List α) : (x ++ y)[x.length]? = y.head? := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.head?_eq_getElem?]

theorem getLast?_append_right (x : List α) {y : List α} (hy : y ≠ []) :
    (x ++ y).getLast? = y.getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast hy, Option.some_or]

theorem maxIn_iff_neighbours {P : List α → Prop} (hP : ∀ w w', P w → w' <:+: w → P w')
    {L u R : List α} :
    MaxIn P L u R ↔ P u ∧ (∀ c, L.getLast? = some c → ¬ P (c :: u)) ∧
      (∀ d, R.head? = some d → ¬ P (u ++ [d])) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · intro c hc hPc
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hc
      have hsuf : [c] <:+ L := ⟨ys, hys.symm⟩
      have hpre : ([] : List α) <+: R := List.nil_prefix
      have h3 := (h2 [c] [] hsuf hpre (by simpa using hPc)).1
      exact List.cons_ne_nil _ _ h3
    · intro d hd hPd
      obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hd
      have hpre : [d] <+: R := ⟨ys, by simp [hys]⟩
      have hsuf : ([] : List α) <:+ L := List.nil_suffix
      have h3 := (h2 [] [d] hsuf hpre (by simpa using hPd)).2
      exact List.cons_ne_nil _ _ h3
  · rintro ⟨h1, hl, hr⟩
    refine ⟨h1, ?_⟩
    intro x y hx hy hPxy
    constructor
    · by_contra hne
      obtain ⟨x', c, rfl⟩ : ∃ x' c, x = x' ++ [c] := by
        rcases List.eq_nil_or_concat x with h0 | ⟨x', c, hc⟩
        · exact absurd h0 hne
        · exact ⟨x', c, by rw [hc, List.concat_eq_append]⟩
      obtain ⟨t, ht⟩ := hx
      have hL : L.getLast? = some c := by
        rw [← ht, ← List.append_assoc]
        exact List.getLast?_concat
      have hi : c :: u <:+: x' ++ [c] ++ u ++ y := ⟨x', y, by simp⟩
      exact hl c hL (hP _ _ hPxy hi)
    · by_contra hne
      obtain ⟨d, y', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨t, ht⟩ := hy
      have hR : R.head? = some d := by
        rw [← ht]
        rfl
      have hi : u ++ [d] <:+: x ++ u ++ d :: y' := ⟨x, y', by simp⟩
      exact hr d hR (hP _ _ hPxy hi)

theorem MaxIn.block_letters {a a₀ L R : List α} {m : ℕ} (h₀ : a₀ <+: a)
    (hL : L ≠ []) (hR : R ≠ [])
    (hmax : MaxIn (FracPower a) L ((List.replicate m a).flatten ++ a₀) R) :
    R.head? ≠ a[a₀.length]? ∧ L.getLast? ≠ a.getLast? := by
  obtain ⟨-, hl, hr⟩ := (maxIn_iff_neighbours (fun _ _ => fracPower_infix)).mp hmax
  constructor
  · intro h
    obtain ⟨d, R', rfl⟩ := List.exists_cons_of_ne_nil hR
    exact hr d rfl (fracPower_block_concat m h₀ h.symm)
  · intro h
    have hc := List.getLast?_eq_some_getLast hL
    exact hl _ hc (fracPower_cons_block m h₀ (by rw [← h]; exact hc))

theorem getLast?_left_part {X S u T : List α} (L : List α) {K : ℕ}
    (h : (List.replicate K X).flatten = S ++ u ++ T) (hS : S ≠ []) :
    (L ++ S).getLast? = pw X (S.length - 1) := by
  have hSl := List.length_pos_iff.mpr hS
  have hlen := congrArg List.length h
  rw [length_flatten_replicate] at hlen
  simp only [List.length_append] at hlen
  have h1 : S.length - 1 < S.length := by omega
  have h2 : S.length - 1 < (S ++ u).length := by rw [List.length_append]; omega
  have e : (List.replicate K X).flatten[S.length - 1]? = S[S.length - 1]? := by
    rw [h, List.getElem?_append_left h2, List.getElem?_append_left h1]
  have hj : S.length - 1 < K * X.length := by omega
  rw [getLast?_append_right L hS, List.getLast?_eq_getElem?, ← e, getElem?_pow hj]

theorem head?_right_part {X S u T : List α} (R : List α) {K : ℕ}
    (h : (List.replicate K X).flatten = S ++ u ++ T) (hT : T ≠ []) :
    (T ++ R).head? = pw X (S.length + u.length) := by
  obtain ⟨t, T', rfl⟩ := List.exists_cons_of_ne_nil hT
  have hlen := congrArg List.length h
  rw [length_flatten_replicate] at hlen
  simp only [List.length_append, List.length_cons] at hlen
  have hle : (S ++ u).length ≤ S.length + u.length := by rw [List.length_append]
  have e : (List.replicate K X).flatten[S.length + u.length]? = some t := by
    rw [h, List.getElem?_append_right hle]
    simp
  have hj : S.length + u.length < K * X.length := by omega
  rw [← getElem?_pow hj, e]
  rfl

theorem phase_of_agree {a : List α} (ha : Primitive a) {r : ℕ}
    (h : ∀ i, i < a.length → pw a i = pw a (r + i)) : r % a.length = 0 := by
  by_contra hne
  have hp := ha.length_pos
  have hall : ∀ i, i < a.length → pw a i = pw a (i + r % a.length) := by
    intro i hi
    rw [h i hi]
    apply pw_congr
    rw [Nat.add_mod_mod, Nat.add_comm]
  exact ha.minimal_period (r % a.length) (Nat.pos_of_ne_zero hne) (Nat.mod_lt r hp)
    (eq_of_shift_agree hp (pw_add_length a) hall)

end S71

open S71

theorem remark_7_2_length {x a u : List α} {K : ℕ} (hx : Primitive x) (ha : Primitive a)
    (hne : ∀ k, a ≠ x.rotate k) (hu : u <:+: (List.replicate K x).flatten)
    (hua : FracPower a u) :
    u.length < x.length + a.length - Nat.gcd x.length a.length := by
  by_contra hcon
  obtain ⟨k, hk⟩ := common_frac_power hx ha ⟨K, hu⟩ hua (by omega)
  exact hne k hk

theorem periodic_shift {x S u T : List α} {K s' : ℕ}
    (h : (List.replicate K x).flatten = S ++ u ++ T)
    (hmod : s' % x.length = S.length % x.length) (hs' : s' + u.length ≤ K * x.length) :
    ∃ S' T', (List.replicate K x).flatten = S' ++ u ++ T' ∧ S'.length = s' := by
  have hr : ReadsAt x s' u := by
    intro i hi
    rw [readsAt_of_split h i hi]
    apply pw_congr
    rw [Nat.add_mod, ← hmod, ← Nat.add_mod]
  exact split_of_readsAt hr hs'

theorem remark_7_2_shifts {x a S u T : List α} {K : ℕ} (hx : Primitive x)
    (ha : Primitive a) (hne : ∀ k, a ≠ x.rotate k)
    (h : (List.replicate K x).flatten = S ++ u ++ T)
    (hua : FracPower a u) (h2 : 2 * a.length ≤ u.length) :
    u.length < 2 * x.length ∧ ∀ j, j < K - 2 → ∃ S' T',
      (List.replicate K x).flatten = S' ++ u ++ T' ∧
      S'.length = S.length % x.length + j * x.length := by
  have hlen := remark_7_2_length hx ha hne ⟨S, T, h.symm⟩ hua
  have hxl := hx.length_pos
  have hul : u.length < 2 * x.length := by omega
  refine ⟨hul, fun j hj => ?_⟩
  have hmod : (S.length % x.length + j * x.length) % x.length = S.length % x.length := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hlt := Nat.mod_lt S.length hxl
  have h3 : (j + 3) * x.length ≤ K * x.length := Nat.mul_le_mul_right _ (by omega)
  have e : (j + 3) * x.length = j * x.length + 3 * x.length := by ring
  exact periodic_shift h hmod (by omega)

namespace RankCtx

variable {C : RankCtx α}

theorem maxOcc_iff_maxIn {L u R : List α} : C.MaxOcc L u R ↔ MaxIn C.IsFrac L u R := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x y ⟨L₀, hL⟩ ⟨R₀, hR⟩ hf
    exact h2 x y L₀ R₀ hL.symm hR.symm hf
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro x y L₀ R₀ hL hR hf
    exact h2 x y ⟨L₀, hL.symm⟩ ⟨R₀, hR.symm⟩ hf

theorem maxOcc_iff_neighbours {L u R : List α} :
    C.MaxOcc L u R ↔ C.IsFrac u ∧ (∀ c, L.getLast? = some c → ¬ C.IsFrac (c :: u)) ∧
      (∀ d, R.head? = some d → ¬ C.IsFrac (u ++ [d])) := by
  rw [maxOcc_iff_maxIn]
  apply maxIn_iff_neighbours
  rintro w w' ⟨a, ha, n, hn⟩ hi
  exact ⟨a, ha, n, hi.trans hn⟩

theorem maxOcc_periodic_shift {L R X S u T S' T' : List α} {K : ℕ}
    (h : (List.replicate K X).flatten = S ++ u ++ T)
    (h' : (List.replicate K X).flatten = S' ++ u ++ T')
    (hS : S ≠ []) (hT : T ≠ []) (hS' : S' ≠ []) (hT' : T' ≠ [])
    (hmod : S'.length % X.length = S.length % X.length)
    (hmax : C.MaxOcc (L ++ S) u (T ++ R)) : C.MaxOcc (L ++ S') u (T' ++ R) := by
  rw [maxOcc_iff_neighbours] at hmax ⊢
  obtain ⟨h1, hl, hr⟩ := hmax
  have hSl := List.length_pos_iff.mpr hS
  have hS'l := List.length_pos_iff.mpr hS'
  refine ⟨h1, fun c hc => hl c ?_, fun d hd => hr d ?_⟩
  · rw [getLast?_left_part L h' hS'] at hc
    rw [getLast?_left_part L h hS, ← hc]
    apply pw_congr
    have h'' : (S.length - 1 + 1) % X.length = (S'.length - 1 + 1) % X.length := by
      rw [Nat.sub_add_cancel hSl, Nat.sub_add_cancel hS'l]
      exact hmod.symm
    exact Nat.ModEq.add_right_cancel' 1 h''
  · rw [head?_right_part R h' hT'] at hd
    rw [head?_right_part R h hT, ← hd]
    apply pw_congr
    rw [Nat.add_mod, ← hmod, ← Nat.add_mod]

end RankCtx

namespace S71

theorem length_lt_of_cor_4_6 {a B : List α} {τ : ℕ}
    (h46 : ∀ k, ¬ ((List.replicate τ a).flatten <:+: B.rotate k))
    (hf : FracPower B (List.replicate τ a).flatten) : B.length < τ * a.length := by
  by_contra hcon
  obtain ⟨r, hr⟩ := hf.letters
  rcases Nat.eq_zero_or_pos B.length with hB0 | hBpos
  · apply h46 0
    have h0 : (List.replicate τ a).flatten = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_flatten_replicate]; omega)
    rw [h0]
    exact List.nil_infix
  · apply h46 r
    apply List.IsPrefix.isInfix
    refine prefix_of_getElem? ?_ ?_
    · rw [length_flatten_replicate, List.length_rotate]
      omega
    · intro i hi
      have hiB : i < (B.rotate r).length := by
        rw [length_flatten_replicate] at hi
        rw [List.length_rotate]
        omega
      rw [← pw_of_lt hiB, pw_rotate hBpos]
      exact hr i hi

end S71

theorem lemma_7_6_1_list {a a₀ B u : List α} {τ m : ℕ}
    (ha : Primitive a) (hB : Primitive B) (hne : ∀ k, a ≠ B.rotate k)
    (h₀ : a₀ <+: a) (hτ : 1 ≤ τ) (hm : τ ≤ m)
    (h46 : ∀ k, ¬ ((List.replicate τ a).flatten <:+: B.rotate k))
    (hu : FracPower B u) (hw : (List.replicate m a).flatten ++ a₀ <:+: u) :
    m = τ ∧ ∃ k a₂, B.rotate k = (List.replicate (τ - 1) a).flatten ++ a₂ ∧ a₂ <+: a ∧
      a₀.length < a₂.length ∧ a₂.length < a.length := by
  have hwB : FracPower B ((List.replicate m a).flatten ++ a₀) := fracPower_infix hu hw
  have hwa : FracPower a ((List.replicate m a).flatten ++ a₀) := fracPower_block m h₀
  have hwl : ((List.replicate m a).flatten ++ a₀).length = m * a.length + a₀.length := by
    rw [List.length_append, length_flatten_replicate]
  have h49 : m * a.length + a₀.length < B.length + a.length := by
    by_contra hcon
    obtain ⟨k, hk⟩ := common_frac_power hB ha hwB hwa (by rw [hwl]; omega)
    exact hne k hk
  have hBlen := length_lt_of_cor_4_6 h46 (fracPower_infix hwB (pow_infix_block a₀ hm))
  obtain ⟨v, rfl⟩ : ∃ v, τ = v + 1 := ⟨τ - 1, by omega⟩
  obtain ⟨hmv, s₂, hq, hc, hs₂⟩ := lemma_7_6_1 (p := a.length) (c := a₀.length)
    (q := B.length) hm h49 hBlen
  refine ⟨hmv, ?_⟩
  subst hmv
  obtain ⟨r, hr⟩ := hwB.letters
  have htl : (a.take s₂).length = s₂ := by
    rw [List.length_take]
    omega
  have e3 : (v + 1) * a.length = v * a.length + a.length := by ring
  refine ⟨r, a.take s₂, ?_, List.take_prefix _ _, by omega, by omega⟩
  have hBpos : 0 < B.length := by omega
  rw [Nat.add_sub_cancel]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i B.length with hi | hi
  · have hi1 : i < (B.rotate r).length := by
      rw [List.length_rotate]
      exact hi
    have hi2 : i < v * a.length + (a.take s₂).length := by omega
    have hi3 : i < ((List.replicate (v + 1) a).flatten ++ a₀).length := by omega
    have hi4 : i < (v + 1) * a.length + a₀.length := by omega
    rw [getElem?_power_prefix v (List.take_prefix s₂ a) hi2, ← pw_of_lt hi1,
      pw_rotate hBpos, ← hr i hi3]
    exact getElem?_power_prefix (v + 1) h₀ hi4
  · have h1 : (B.rotate r).length ≤ i := by
      rw [List.length_rotate]
      exact hi
    have h2 : ((List.replicate v a).flatten ++ a.take s₂).length ≤ i := by
      rw [List.length_append, length_flatten_replicate]
      omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem intrusion_list {a a₀ B M y u : List α} {τ m N : ℕ}
    (ha : Primitive a) (h₀ : a₀ <+: a) (h₀lt : a₀.length < a.length)
    (hτ : 2 ≤ τ) (hm : τ ≤ m) (hM : M ≠ [])
    (hfirst : M.head? ≠ a[a₀.length]?) (hlast : M.getLast? ≠ a.getLast?)
    (hC : Primitive ((List.replicate m a).flatten ++ a₀ ++ M))
    (hBlen : B.length < τ * a.length)
    (hy : y <+: (List.replicate N a).flatten) (hylen : a.length + a₀.length < y.length)
    (hu : FracPower B u) :
    ¬ ((List.replicate m a).flatten ++ a₀ ++ M ++ y <:+: u) := by
  intro hW
  obtain ⟨n, hn⟩ := hu
  have hp := ha.length_pos
  have hMl := List.length_pos_iff.mpr hM
  obtain ⟨w, hwdef⟩ : ∃ w, w = (List.replicate m a).flatten ++ a₀ := ⟨_, rfl⟩
  rw [← hwdef] at hC hW
  obtain ⟨r, hr⟩ := (show FracPower B (w ++ M ++ y) from ⟨n, hW.trans hn⟩).letters
  have hwl : w.length = m * a.length + a₀.length := by
    rw [hwdef, List.length_append, length_flatten_replicate]
  have hWl : (w ++ M ++ y).length = w.length + M.length + y.length := by
    simp only [List.length_append]
  rw [hWl] at hr
  have hwa : ∀ i, i < w.length → w[i]? = pw a i := by
    intro i hi
    have hi' : i < m * a.length + a₀.length := by omega
    rw [hwdef]
    exact getElem?_power_prefix m h₀ hi'
  have hW1 : ∀ i, i < w.length → (w ++ M ++ y)[i]? = w[i]? := by
    intro i hi
    have h1 : i < (w ++ M).length := by rw [List.length_append]; omega
    rw [List.getElem?_append_left h1, List.getElem?_append_left hi]
  have hW2 : ∀ i, i < M.length → (w ++ M ++ y)[w.length + i]? = M[i]? := by
    intro i hi
    have h1 : w.length + i < (w ++ M).length := by rw [List.length_append]; omega
    rw [List.getElem?_append_left h1, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have hW3 : ∀ i, i < y.length → (w ++ M ++ y)[w.length + M.length + i]? = pw a i := by
    intro i hi
    have h1 : (w ++ M).length ≤ w.length + M.length + i := by
      rw [List.length_append]
      omega
    rw [List.getElem?_append_right h1, List.length_append, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hi]
    exact (pw_eq_of_prefix hy hi).symm
  have hq : 0 < B.length := by
    have h1 := (hW.trans hn).length_le
    rw [hWl, length_flatten_replicate] at h1
    rcases Nat.eq_zero_or_pos B.length with h0 | h0
    · rw [h0] at h1
      omega
    · exact h0
  have hM0 := hW2 0 hMl
  rw [Nat.add_zero] at hM0
  have h49 : m * a.length + a₀.length < B.length + a.length := by
    by_contra hcon
    have hagree : ∀ i, i < w.length → pw a i = pw B (r + i) := by
      intro i hi
      rw [← hwa i hi, ← hW1 i hi]
      exact hr i (by omega)
    obtain ⟨-, hall⟩ := lemma_4_9 (x := pw a) (y := fun i => pw B (r + i)) (p := a.length)
      (q := B.length) (N := w.length) hp hq (pw_add_length a)
      (fun i => by
        show pw B (r + (i + B.length)) = pw B (r + i)
        rw [← Nat.add_assoc, pw_add_length])
      hagree (by omega)
    apply hfirst
    have e1 := hr w.length (by omega)
    rw [hM0] at e1
    have e2 : pw B (r + w.length) = pw a w.length := (hall w.length).symm
    rw [List.head?_eq_getElem?, e1, e2, hwl, Nat.add_comm (m * a.length) a₀.length,
      pw_add_mul, pw_of_lt h₀lt]
  obtain ⟨v, rfl⟩ : ∃ v, τ = v + 1 := ⟨τ - 1, by omega⟩
  obtain ⟨hmv, s₂, hqs, hcs, hs₂⟩ := lemma_7_6_1 (p := a.length) (c := a₀.length)
    (q := B.length) hm h49 hBlen
  subst hmv
  obtain ⟨V, hV⟩ : ∃ V, V = w.length + M.length := ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → Option α,
      ∀ i, T i = if i < V then (w ++ M)[i]? else pw a (i - V) := ⟨_, fun _ => rfl⟩
  have hT1 : ∀ i, i < V + y.length → T i = (w ++ M ++ y)[i]? := by
    intro i hi
    rw [hTdef i]
    by_cases h : i < V
    · have h1 : i < (w ++ M).length := by rw [List.length_append]; omega
      simp only [h, ↓reduceIte]
      rw [List.getElem?_append_left h1]
    · have h3 := hW3 (i - V) (by omega)
      rw [show w.length + M.length + (i - V) = i by omega] at h3
      simp only [h, ↓reduceIte]
      rw [h3]
  have hTr : ∀ i, i < V + y.length → T i = pw B (r + i) := by
    intro i hi
    rw [hT1 i hi]
    exact hr i (by omega)
  have e1 : (v + 1) * a.length + a₀.length = w.length := hwl.symm
  have A_hw : ∀ i, i < (v + 1) * a.length + a₀.length → T i = pw a i := by
    intro i hi
    rw [e1] at hi
    rw [hT1 i (by omega), hW1 i hi, hwa i hi]
  have A_hmax : T ((v + 1) * a.length + a₀.length) ≠ pw a ((v + 1) * a.length + a₀.length) := by
    intro h
    apply hfirst
    rw [List.head?_eq_getElem?, ← hM0, ← hT1 w.length (by omega), ← e1, h,
      Nat.add_comm ((v + 1) * a.length) a₀.length, pw_add_mul, pw_of_lt h₀lt]
  have A_hV : (v + 1) * a.length + a₀.length < V := by omega
  have A_hlast : T (V - 1) ≠ pw a (a.length - 1) := by
    intro h
    apply hlast
    have h2 := hW2 (M.length - 1) (by omega)
    rw [show w.length + (M.length - 1) = V - 1 by omega, ← hT1 (V - 1) (by omega), h] at h2
    have h3 : a.length - 1 < a.length := by omega
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, ← h2, pw_of_lt h3]
  have A_hnext : ∀ i, i < (v + 1) * a.length + a₀.length → T (V + i) = pw a i := by
    intro i _
    have h : ¬ V + i < V := by omega
    rw [hTdef (V + i)]
    simp only [h, ↓reduceIte]
    rw [Nat.add_sub_cancel_left]
  have A_hper : ∀ i, i + (v * a.length + s₂) < V + y.length →
      T i = T (i + (v * a.length + s₂)) := by
    intro i hi
    rw [hTr i (by omega), hTr (i + (v * a.length + s₂)) hi, ← hqs, ← Nat.add_assoc,
      pw_add_length]
  have e3 : (v + 1) * a.length = v * a.length + a.length := by ring
  have A_hndvd : V % (v * a.length + s₂) ≠ 0 := by
    intro h0
    rw [← hqs] at h0
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    have hpow : w ++ M = (List.replicate k (B.rotate r)).flatten := by
      apply eq_pow_of_reads
      · rw [List.length_append, List.length_rotate, ← hV, hk]
        exact Nat.mul_comm _ _
      · intro i hi
        have hi' : i < w.length + M.length := by
          rw [List.length_append] at hi
          exact hi
        have h2 := hr i (by omega)
        rw [List.getElem?_append_left hi] at h2
        rw [h2, pw_rotate hq]
    have hk1 := hC _ _ hpow
    subst hk1
    omega
  have key := intrusion_le hp (pw_add_length a) ha.minimal_period (show 1 ≤ v by omega) hs₂
    A_hw A_hmax A_hV A_hlast A_hnext A_hper A_hndvd
  omega

theorem lemma_7_6_2_list {a a₀ B M u : List α} {τ m : ℕ}
    (ha : Primitive a) (h₀ : a₀ <+: a) (h₀lt : a₀.length < a.length)
    (hτ : 2 ≤ τ) (hm : τ ≤ m) (hM : M ≠ [])
    (hmax : MaxIn (FracPower a) M ((List.replicate m a).flatten ++ a₀) M)
    (hC : Primitive ((List.replicate m a).flatten ++ a₀ ++ M))
    (h46 : ∀ k, ¬ ((List.replicate τ a).flatten <:+: B.rotate k))
    (hu : FracPower B u) :
    ¬ ((List.replicate m a).flatten ++ a₀ ++ M ++ a ++ a <:+: u) := by
  intro hW
  obtain ⟨hfirst, hlast⟩ := MaxIn.block_letters h₀ hM hM hmax
  have e : (List.replicate m a).flatten ++ a₀ ++ M ++ a ++ a =
      (List.replicate m a).flatten ++ a₀ ++ M ++ (a ++ a) := List.append_assoc _ _ _
  rw [e] at hW
  have hi : (List.replicate τ a).flatten <:+:
      (List.replicate m a).flatten ++ a₀ ++ M ++ (a ++ a) :=
    (pow_infix_block a₀ hm).trans ⟨[], M ++ (a ++ a), by simp⟩
  have hBlen := length_lt_of_cor_4_6 h46 (fracPower_infix hu (hi.trans hW))
  have e2 : (List.replicate 2 a).flatten = a ++ (a ++ []) := rfl
  have hy : a ++ a <+: (List.replicate 2 a).flatten := ⟨[], by rw [e2]; simp⟩
  have hp := ha.length_pos
  exact intrusion_list ha h₀ h₀lt hτ hm hM hfirst hlast hC hBlen hy
    (by rw [List.length_append]; omega) hu hW

theorem lemma_7_6_3_letters {a₀ a₁ B M u : List α} {τ m : ℕ}
    (ha : Primitive (a₀ ++ a₁)) (h₁ : a₁ ≠ [])
    (hτ : 2 ≤ τ) (hm : τ ≤ m) (hM : M ≠ [])
    (hfirst : M.head? ≠ (a₀ ++ a₁)[a₀.length]?) (hlast : M.getLast? ≠ (a₀ ++ a₁).getLast?)
    (hC : Primitive ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀ ++ M))
    (hBlen : B.length < τ * (a₀ ++ a₁).length)
    (hu : FracPower B u) :
    ¬ (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ M ++ ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) <:+: u) := by
  intro hW
  have h₁r : a₁.reverse ≠ [] := fun h => h₁ (List.reverse_eq_nil_iff.mp h)
  have ha' : Primitive (a₀.reverse ++ a₁.reverse) := by
    have h := primitive_reverse (primitive_append_comm ha)
    rw [List.reverse_append] at h
    exact h
  have h₀' : a₀.reverse <+: a₀.reverse ++ a₁.reverse := List.prefix_append _ _
  have h₀lt' : a₀.reverse.length < (a₀.reverse ++ a₁.reverse).length := by
    have := List.length_pos_iff.mpr h₁r
    rw [List.length_append]
    omega
  have hM' : M.reverse ≠ [] := fun h => hM (List.reverse_eq_nil_iff.mp h)
  have hfirst' : M.reverse.head? ≠ (a₀.reverse ++ a₁.reverse)[a₀.reverse.length]? := by
    intro h
    apply hlast
    rw [List.head?_reverse, getElem?_append_length_head, List.head?_reverse] at h
    rw [getLast?_append_right a₀ h₁]
    exact h
  have hlast' : M.reverse.getLast? ≠ (a₀.reverse ++ a₁.reverse).getLast? := by
    intro h
    apply hfirst
    rw [List.getLast?_reverse, getLast?_append_right a₀.reverse h₁r,
      List.getLast?_reverse] at h
    rw [getElem?_append_length_head]
    exact h
  have hC' : Primitive ((List.replicate m (a₀.reverse ++ a₁.reverse)).flatten ++
      a₀.reverse ++ M.reverse) := by
    have h := primitive_reverse (primitive_append_comm hC)
    rw [pow_append_comm, List.reverse_append, List.reverse_append, reverse_pow,
      List.reverse_append] at h
    exact h
  have hBlen' : B.reverse.length < τ * (a₀.reverse ++ a₁.reverse).length := by
    rw [List.length_append] at hBlen
    rw [List.length_reverse, List.length_append, List.length_reverse, List.length_reverse]
    exact hBlen
  have e2 : (List.replicate 2 (a₀.reverse ++ a₁.reverse)).flatten =
      (a₀.reverse ++ a₁.reverse) ++ ((a₀.reverse ++ a₁.reverse) ++ []) := rfl
  have hy : (a₀.reverse ++ a₁.reverse) ++ (a₀.reverse ++ a₁.reverse) <+:
      (List.replicate 2 (a₀.reverse ++ a₁.reverse)).flatten := ⟨[], by rw [e2]; simp⟩
  have hylen : (a₀.reverse ++ a₁.reverse).length + a₀.reverse.length <
      ((a₀.reverse ++ a₁.reverse) ++ (a₀.reverse ++ a₁.reverse)).length := by
    have := List.length_pos_iff.mpr h₁r
    simp only [List.length_append]
    omega
  have e : (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ M ++
      ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀)).reverse =
      (List.replicate m (a₀.reverse ++ a₁.reverse)).flatten ++ a₀.reverse ++ M.reverse ++
        ((a₀.reverse ++ a₁.reverse) ++ (a₀.reverse ++ a₁.reverse)) := by
    rw [pow_append_comm]
    simp only [List.reverse_append, reverse_pow, List.append_assoc]
  apply intrusion_list ha' h₀' h₀lt' hτ hm hM' hfirst' hlast' hC' hBlen' hy hylen
    (fracPower_reverse hu)
  rw [← e]
  exact List.reverse_infix.mpr hW

theorem lemma_7_6_3_list {a₀ a₁ B M u : List α} {τ m : ℕ}
    (ha : Primitive (a₀ ++ a₁)) (h₁ : a₁ ≠ [])
    (hτ : 2 ≤ τ) (hm : τ ≤ m) (hM : M ≠ [])
    (hmax : MaxIn (FracPower (a₀ ++ a₁)) M
      ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) M)
    (hC : Primitive ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀ ++ M))
    (h46 : ∀ k, ¬ ((List.replicate τ (a₀ ++ a₁)).flatten <:+: B.rotate k))
    (hu : FracPower B u) :
    ¬ (a₁ ++ a₀ ++ (a₁ ++ a₀) ++ M ++ ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) <:+: u) := by
  intro hW
  have h₀ : a₀ <+: a₀ ++ a₁ := List.prefix_append _ _
  obtain ⟨hfirst, hlast⟩ := MaxIn.block_letters h₀ hM hM hmax
  have hi : (List.replicate τ (a₀ ++ a₁)).flatten <:+:
      a₁ ++ a₀ ++ (a₁ ++ a₀) ++ M ++ ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) :=
    (pow_infix_block a₀ hm).trans ⟨a₁ ++ a₀ ++ (a₁ ++ a₀) ++ M, [], by simp⟩
  have hBlen := length_lt_of_cor_4_6 h46 (fracPower_infix hu (hi.trans hW))
  exact lemma_7_6_3_letters ha h₁ hτ hm hM hfirst hlast hC hBlen hu hW

namespace S71

theorem getLast?_of_fracPower_cons {a a₀ : List α} {m : ℕ} {c : α} (ha : Primitive a)
    (hm : 1 ≤ m) (h₀ : a₀ <+: a)
    (hf : FracPower a (c :: ((List.replicate m a).flatten ++ a₀))) :
    a.getLast? = some c := by
  have hp := ha.length_pos
  obtain ⟨r, hr⟩ := hf.letters
  obtain ⟨w, hw⟩ : ∃ w, w = (List.replicate m a).flatten ++ a₀ := ⟨_, rfl⟩
  rw [← hw, List.length_cons] at hr
  have hwl : w.length = m * a.length + a₀.length := by
    rw [hw, List.length_append, length_flatten_replicate]
  have hmp : a.length ≤ m * a.length := Nat.le_mul_of_pos_left _ hm
  have hwa : ∀ i, i < w.length → w[i]? = pw a i := by
    intro i hi
    have hi' : i < m * a.length + a₀.length := by omega
    rw [hw]
    exact getElem?_power_prefix m h₀ hi'
  have hph : (r + 1) % a.length = 0 := by
    apply phase_of_agree ha
    intro i hi
    have h1 := hr (i + 1) (by omega)
    rw [List.getElem?_cons_succ, hwa i (by omega)] at h1
    exact h1.trans (congrArg (pw a) (by omega))
  have h0 : pw a (r + 0) = some c := (hr 0 (by omega)).symm
  have h3 : a.length - 1 < a.length := by omega
  have e : pw a (a.length - 1) = pw a (r + 0) := by
    apply pw_congr
    have h'' : (a.length - 1 + 1) % a.length = (r + 0 + 1) % a.length := by
      rw [Nat.sub_add_cancel hp, Nat.mod_self, Nat.add_zero, hph]
    exact Nat.ModEq.add_right_cancel' 1 h''
  rw [List.getLast?_eq_getElem?, ← pw_of_lt h3, e, h0]

theorem getElem?_of_fracPower_concat {a a₀ : List α} {m : ℕ} {d : α} (ha : Primitive a)
    (hm : 1 ≤ m) (h₀ : a₀ <+: a) (h₀lt : a₀.length < a.length)
    (hf : FracPower a ((List.replicate m a).flatten ++ a₀ ++ [d])) :
    a[a₀.length]? = some d := by
  have hp := ha.length_pos
  obtain ⟨r, hr⟩ := hf.letters
  obtain ⟨w, hw⟩ : ∃ w, w = (List.replicate m a).flatten ++ a₀ := ⟨_, rfl⟩
  rw [← hw] at hr
  have hl : (w ++ [d]).length = w.length + 1 := by simp
  rw [hl] at hr
  have hwl : w.length = m * a.length + a₀.length := by
    rw [hw, List.length_append, length_flatten_replicate]
  have hmp : a.length ≤ m * a.length := Nat.le_mul_of_pos_left _ hm
  have hwa : ∀ i, i < w.length → w[i]? = pw a i := by
    intro i hi
    have hi' : i < m * a.length + a₀.length := by omega
    rw [hw]
    exact getElem?_power_prefix m h₀ hi'
  have hph : r % a.length = 0 := by
    apply phase_of_agree ha
    intro i hi
    have hi' : i < w.length := by omega
    have h1 := hr i (by omega)
    rw [List.getElem?_append_left hi', hwa i hi'] at h1
    exact h1
  have h0 := hr w.length (by omega)
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h0
  have h0' : pw a (r + w.length) = some d := h0.symm
  rw [← pw_of_lt h₀lt, ← h0']
  apply pw_congr
  rw [hwl, Nat.add_mod, hph, Nat.zero_add, Nat.mod_mod,
    Nat.add_comm (m * a.length) a₀.length, Nat.add_mul_mod_self_right]

theorem remark_7_8_aux {ahat C : List α} (hahat : Primitive ahat) (hn : 0 < C.length)
    {D s ℓ : ℕ} (hℓ : ℓ ≤ C.length)
    (hag : ∀ i, i < ℓ → pw C (s + i) = pw ahat (s + i + D)) :
    (C.rotate s).take ℓ =
      (List.replicate (ℓ / ahat.length) (ahat.rotate (s + D))).flatten ++
        (ahat.rotate (s + D)).take (ℓ % ahat.length) := by
  have hp := hahat.length_pos
  have hℓ' : ℓ ≤ (C.rotate s).length := by
    rw [List.length_rotate]
    exact hℓ
  have hl : ((C.rotate s).take ℓ).length = ℓ := by
    rw [List.length_take]
    omega
  have hpr : 0 < (ahat.rotate (s + D)).length := by
    rw [List.length_rotate]
    exact hp
  have hreads : ∀ i, i < ((C.rotate s).take ℓ).length →
      ((C.rotate s).take ℓ)[i]? = pw (ahat.rotate (s + D)) i := by
    intro i hi
    rw [hl] at hi
    have hi2 : i < (C.rotate s).length := by omega
    rw [getElem?_take_lt (C.rotate s) hi hℓ', ← pw_of_lt hi2, pw_rotate hn, pw_rotate hp,
      hag i hi]
    exact congrArg (pw ahat) (by omega)
  have h := block_of_reads hpr hreads
  rw [hl, List.length_rotate] at h
  exact h

end S71

theorem remark_7_8 {ahat C : List α} {τ k : ℕ} (hahat : Primitive ahat) (hτ : 1 ≤ τ)
    (hcyc : (List.replicate τ ahat).flatten <:+: C.rotate k) :
    ∃ (j k' m : ℕ) (a₀ a₁ C₁ : List α), ahat.rotate j = a₀ ++ a₁ ∧ a₁ ≠ [] ∧ τ ≤ m ∧
      C.rotate k' = (List.replicate m (a₀ ++ a₁)).flatten ++ a₀ ++ C₁ ∧
      (C₁ = [] ∨ MaxIn (FracPower (a₀ ++ a₁)) C₁
        ((List.replicate m (a₀ ++ a₁)).flatten ++ a₀) C₁) := by
  classical
  have hp := hahat.length_pos
  obtain ⟨S, T, hST⟩ := hcyc
  have hlen := congrArg List.length hST
  rw [List.length_rotate] at hlen
  simp only [List.length_append] at hlen
  rw [length_flatten_replicate] at hlen
  have hτp : ahat.length ≤ τ * ahat.length := Nat.le_mul_of_pos_left _ hτ
  have hn : 0 < C.length := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = k + S.length + C.length := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = t * (ahat.length - 1) := ⟨_, rfl⟩
  have hDt : t + D = t * ahat.length := by
    obtain ⟨q, hq⟩ : ∃ q, ahat.length = q + 1 := ⟨ahat.length - 1, by omega⟩
    rw [hD, hq, Nat.add_sub_cancel]
    ring
  have hocc : ∀ i, i < τ * ahat.length → pw C (t + i) = pw ahat (t + i + D) := by
    intro i hi
    have h1 : pw C (t + i) = pw (C.rotate k) (S.length + i) := by
      have e : t + i = k + (S.length + i) + C.length := by omega
      rw [pw_rotate hn, e, pw_add_length]
    have h2 : S.length + i < (C.rotate k).length := by
      rw [List.length_rotate]
      omega
    have h3 : S.length + i < (S ++ (List.replicate τ ahat).flatten).length := by
      rw [List.length_append, length_flatten_replicate]
      omega
    have h4 : (C.rotate k)[S.length + i]? = pw ahat i := by
      rw [← hST, List.getElem?_append_left h3,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        getElem?_pow hi]
    have e : t + i + D = i + t * ahat.length := by omega
    rw [h1, pw_of_lt h2, h4, e, pw_add_mul]
  by_cases hfull : ∃ s, ∀ i, i < C.length → pw C (s + i) = pw ahat (s + i + D)
  ·
    obtain ⟨s, hs⟩ := hfull
    have haux := remark_7_8_aux hahat hn (Nat.le_refl _) hs
    have hrot : (C.rotate s).take C.length = C.rotate s :=
      List.take_of_length_le (Nat.le_of_eq (List.length_rotate _ _))
    rw [hrot] at haux
    have hmodlt := Nat.mod_lt C.length hp
    refine ⟨s + D, s, C.length / ahat.length,
      (ahat.rotate (s + D)).take (C.length % ahat.length),
      (ahat.rotate (s + D)).drop (C.length % ahat.length), [], ?_, ?_, ?_, ?_, Or.inl rfl⟩
    · rw [List.take_append_drop]
    · apply List.length_pos_iff.mp
      rw [List.length_drop, List.length_rotate]
      omega
    · rw [Nat.le_div_iff_mul_le hp]
      omega
    · rw [List.take_append_drop, List.append_nil]
      exact haux
  ·
    have hno : ∀ s ℓ, C.length ≤ ℓ →
        (∀ i, i < ℓ → pw C (s + i) = pw ahat (s + i + D)) → False :=
      fun s ℓ hℓ h => hfull ⟨s, fun i hi => h i (by omega)⟩
    have hPt : ∃ s, s ≤ t ∧ ∀ i, s ≤ i → i < t → pw C i = pw ahat (i + D) :=
      ⟨t, Nat.le_refl _, fun i h1 h2 => absurd h2 (by omega)⟩
    obtain ⟨s, ⟨hst, hsA⟩, hsmin⟩ : ∃ s,
        (s ≤ t ∧ ∀ i, s ≤ i → i < t → pw C i = pw ahat (i + D)) ∧
        ∀ s', s' < s → ¬ (s' ≤ t ∧ ∀ i, s' ≤ i → i < t → pw C i = pw ahat (i + D)) :=
      ⟨Nat.find hPt, Nat.find_spec hPt, fun s' h => Nat.find_min hPt h⟩
    have hs1 : 1 ≤ s := by
      by_contra h0
      apply hno 0 C.length (Nat.le_refl _)
      intro i hi
      rw [Nat.zero_add]
      exact hsA i (by omega) (by omega)
    have hsL : pw C (s - 1) ≠ pw ahat (s - 1 + D) := by
      intro h
      apply hsmin (s - 1) (by omega)
      refine ⟨by omega, fun i h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with he | hl
      · rw [← he]
        exact h
      · exact hsA i (by omega) h2
    have hQ : ∃ e, t ≤ e ∧ pw C e ≠ pw ahat (e + D) := by
      by_contra hcon
      apply hno t C.length (Nat.le_refl _)
      intro i hi
      by_contra hne
      exact hcon ⟨t + i, by omega, hne⟩
    obtain ⟨e, ⟨hte, heA⟩, hemin⟩ : ∃ e, (t ≤ e ∧ pw C e ≠ pw ahat (e + D)) ∧
        ∀ e', e' < e → ¬ (t ≤ e' ∧ pw C e' ≠ pw ahat (e' + D)) :=
      ⟨Nat.find hQ, Nat.find_spec hQ, fun e' h => Nat.find_min hQ h⟩
    have hmid : ∀ i, s ≤ i → i < e → pw C i = pw ahat (i + D) := by
      intro i h1 h2
      rcases Nat.lt_or_ge i t with h | h
      · exact hsA i h1 h
      · by_contra hne
        exact hemin i h2 ⟨h, hne⟩
    have heτ : t + τ * ahat.length ≤ e := by
      by_contra hcon
      apply heA
      have h1 := hocc (e - t) (by omega)
      rw [show t + (e - t) = e by omega] at h1
      exact h1
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = e - s := ⟨_, rfl⟩
    have hag : ∀ i, i < ℓ → pw C (s + i) = pw ahat (s + i + D) :=
      fun i hi => hmid (s + i) (by omega) (by omega)
    have hℓn : ℓ < C.length := by
      by_contra hcon
      exact hno s ℓ (by omega) hag
    have hℓτ : τ * ahat.length ≤ ℓ := by omega
    have haux := remark_7_8_aux hahat hn (Nat.le_of_lt hℓn) hag
    obtain ⟨a, hadef⟩ : ∃ a, a = ahat.rotate (s + D) := ⟨_, rfl⟩
    rw [← hadef] at haux
    have hal : a.length = ahat.length := by rw [hadef, List.length_rotate]
    have haprim : Primitive a := by
      rw [hadef]
      exact primitive_rotate hahat _
    have hmodlt := Nat.mod_lt ℓ hp
    obtain ⟨m, hm⟩ : ∃ m, m = ℓ / ahat.length := ⟨_, rfl⟩
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = a.take (ℓ % ahat.length) := ⟨_, rfl⟩
    rw [← hm, ← ha₀] at haux
    have ha₀l : a₀.length = ℓ % ahat.length := by
      rw [ha₀, List.length_take]
      omega
    have hsplit : a₀ ++ a.drop (ℓ % ahat.length) = a := by rw [ha₀, List.take_append_drop]
    have h₀ : a₀ <+: a := by
      rw [ha₀]
      exact List.take_prefix _ _
    have hτm : τ ≤ m := by
      rw [hm, Nat.le_div_iff_mul_le hp]
      exact hℓτ
    have hm1 : 1 ≤ m := by omega
    obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (C.rotate s).drop ℓ := ⟨_, rfl⟩
    have hC₀ : C.rotate s = (List.replicate m a).flatten ++ a₀ ++ C₁ := by
      rw [← haux, hC₁, List.take_append_drop]
    have hC₁l : C₁.length = C.length - ℓ := by
      rw [hC₁, List.length_drop, List.length_rotate]
    have hC₁ne : C₁ ≠ [] := List.length_pos_iff.mp (by omega)
    have hfirst : C₁.head? = pw C e := by
      have h1 : ℓ + 0 < (C.rotate s).length := by
        rw [List.length_rotate]
        omega
      rw [List.head?_eq_getElem?, hC₁, List.getElem?_drop, ← pw_of_lt h1, pw_rotate hn]
      exact congrArg (pw C) (by omega)
    have hlastC : C₁.getLast? = pw C (s - 1) := by
      have h1 : ℓ + (C.length - ℓ - 1) < (C.rotate s).length := by
        rw [List.length_rotate]
        omega
      have e1 : s + (ℓ + (C.length - ℓ - 1)) = (s - 1) + C.length := by omega
      rw [List.getLast?_eq_getElem?, hC₁l, hC₁, List.getElem?_drop, ← pw_of_lt h1,
        pw_rotate hn, e1, pw_add_length]
    refine ⟨s + D, s, m, a₀, a.drop (ℓ % ahat.length), C₁, ?_, ?_, hτm, ?_, Or.inr ?_⟩
    · rw [hsplit, hadef]
    · apply List.length_pos_iff.mp
      rw [List.length_drop, hal]
      omega
    · rw [hsplit]
      exact hC₀
    · rw [hsplit, maxIn_iff_neighbours (fun _ _ => fracPower_infix)]
      refine ⟨fracPower_block m h₀, ?_, ?_⟩
      · intro c hc hf
        have h1 := getLast?_of_fracPower_cons haprim hm1 h₀ hf
        apply hsL
        have h3 : ahat.length - 1 < a.length := by omega
        have e1 : s + D + (ahat.length - 1) = (s - 1 + D) + ahat.length := by omega
        rw [← hlastC, hc, ← h1, List.getLast?_eq_getElem?, hal, ← pw_of_lt h3, hadef,
          pw_rotate hp, e1, pw_add_length]
      · intro d hd hf
        have h1 := getElem?_of_fracPower_concat haprim hm1 h₀ (by omega) hf
        apply heA
        have h3 : ℓ % ahat.length < a.length := by omega
        rw [← hfirst, hd, ← h1, ha₀l, ← pw_of_lt h3, hadef, pw_rotate hp]
        apply pw_congr
        rw [Nat.add_mod_mod]
        exact congrArg (fun x => x % ahat.length) (by omega)

end BurnsideOdd
