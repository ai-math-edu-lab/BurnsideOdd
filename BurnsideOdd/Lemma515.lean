import BurnsideOdd.Mirror
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.List.Lex
import Mathlib.Order.Prod.Lex.Basic

namespace BurnsideOdd

variable {α : Type*}

namespace L515

def CycRed (inv : α → α) (a : List α) : Prop :=
  ∀ (i : ℕ) (x y : α), (a ++ a)[i]? = some x → (a ++ a)[i + 1]? = some y → y ≠ inv x

def PwRed (inv : α → α) (a : List α) : Prop :=
  ∀ (i : ℕ) (x y : α), pw a i = some x → pw a (i + 1) = some y → y ≠ inv x

theorem pw_eq_some {a : List α} (h : 0 < a.length) (i : ℕ) :
    pw a i = some (a[i % a.length]'(Nat.mod_lt i h)) := by
  unfold pw
  exact List.getElem?_eq_getElem (Nat.mod_lt i h)

theorem getElem?_pow {a : List α} {n i : ℕ} (hi : i < n * a.length) :
    (List.replicate n a).flatten[i]? = pw a i := by
  have hlt : i < (List.replicate n a).flatten.length := by
    rw [length_flatten_replicate]
    exact hi
  have h := List.getElem?_eq_getElem hlt
  exact h.trans (getElem?_flatten_replicate n i h).symm

theorem PwRed.of_cycRed {inv : α → α} {a : List α} (h : CycRed inv a) : PwRed inv a := by
  intro i x y hx hy
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · have ha : a = [] := List.length_eq_zero_iff.mp h0
    subst ha
    simp [pw] at hx
  · have hj : i % a.length < a.length := Nat.mod_lt i hpos
    have e1 : pw a i = pw a (i % a.length) := periodic_mod (pw_add_length a) i
    have e2 : pw a (i + 1) = pw a (i % a.length + 1) := by
      have hi : i + 1 = i % a.length + 1 + (i / a.length) * a.length := by
        have := Nat.mod_add_div i a.length
        rw [Nat.mul_comm] at this
        omega
      rw [hi]
      exact periodic_add_mul (pw_add_length a) _ _
    rw [e1, pw_of_lt hj] at hx
    rw [e2] at hy
    apply h (i % a.length) x y
    · rw [List.getElem?_append_left hj]
      exact hx
    · rcases Nat.lt_or_ge (i % a.length + 1) a.length with h1 | h1
      · rw [List.getElem?_append_left h1, ← pw_of_lt h1]
        exact hy
      · have h2 : i % a.length + 1 = a.length := by omega
        have e3 : pw a a.length = pw a 0 := by
          have := pw_add_length a 0
          rw [Nat.zero_add] at this
          exact this
        rw [h2, e3, pw_of_lt hpos] at hy
        rw [h2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        exact hy

theorem PwRed.rotate {inv : α → α} {a : List α} (h : PwRed inv a) (k : ℕ) :
    PwRed inv (a.rotate k) := by
  intro i x y hx hy
  rcases Nat.eq_zero_or_pos a.length with h0 | hpos
  · have ha : a = [] := List.length_eq_zero_iff.mp h0
    subst ha
    simp [pw] at hx
  · rw [pw_rotate hpos] at hx
    rw [pw_rotate hpos, ← Nat.add_assoc] at hy
    exact h (k + i) x y hx hy

theorem pow_rotate {a : List α} (hpos : 0 < a.length) (n k : ℕ) :
    ((List.replicate n a).flatten).rotate k = (List.replicate n (a.rotate k)).flatten := by
  apply List.ext_getElem?
  intro i
  have hlen : (List.replicate n a).flatten.length = n * a.length :=
    length_flatten_replicate n a
  rcases Nat.lt_or_ge i (n * a.length) with hi | hi
  · have hi1 : i < (List.replicate n a).flatten.length := by
      rw [hlen]
      exact hi
    have hi2 : i < n * (a.rotate k).length := by
      rw [List.length_rotate]
      exact hi
    have hmod : (i + k) % (n * a.length) < n * a.length := Nat.mod_lt _ (by omega)
    rw [List.getElem?_rotate hi1, hlen, getElem?_pow hmod, getElem?_pow hi2, pw_rotate hpos]
    unfold pw
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left a.length n), Nat.add_comm i k]
  · have h1 : ((List.replicate n a).flatten.rotate k).length ≤ i := by
      rw [List.length_rotate, hlen]
      exact hi
    have h2 : (List.replicate n (a.rotate k)).flatten.length ≤ i := by
      rw [length_flatten_replicate, List.length_rotate]
      exact hi
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem primitive_rotate {a : List α} (ha : Primitive a) (k : ℕ) : Primitive (a.rotate k) := by
  intro u m hm
  obtain ⟨j, hj⟩ : a.rotate k ~r a := List.IsRotated.symm ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos u.length with hu0 | hupos
  · have hl := congrArg List.length hm
    rw [List.length_rotate, length_flatten_replicate, hu0, Nat.mul_zero] at hl
    have := ha.length_pos
    omega
  · apply ha (u.rotate j) m
    rw [← hj, hm, pow_rotate hupos]

theorem not_winv_infix_pow (inv : α → α) (hinv : ∀ x, inv x ≠ x) {a : List α}
    (hpos : 0 < a.length) (hred : PwRed inv a) (k : ℕ) :
    ¬ winv inv a <:+: (List.replicate k a).flatten := by
  rintro ⟨s, t, hst⟩
  have hocc0 : ∀ i, i < a.length →
      pw a (s.length + i) = Option.map inv (pw a (a.length - 1 - i)) := by
    intro i hi
    have hl : (s ++ winv inv a).length = s.length + a.length := by
      rw [List.length_append, winv_length]
    have h1 : s.length + i < (s ++ winv inv a).length := by
      rw [hl]
      omega
    have h2 : s.length ≤ s.length + i := by omega
    have h5 : a.length - 1 - i < a.length := by omega
    have e0 : (winv inv a)[i]? = some (inv a[a.length - 1 - i]) := by
      unfold winv
      rw [List.getElem?_map, List.getElem?_reverse hi, List.getElem?_eq_getElem h5,
        Option.map_some]
    have e1 : (List.replicate k a).flatten[s.length + i]? = some (inv a[a.length - 1 - i]) := by
      rw [← hst, List.getElem?_append_left h1, List.getElem?_append_right h2,
        Nat.add_sub_cancel_left]
      exact e0
    rw [getElem?_flatten_replicate k _ e1, pw_of_lt h5, List.getElem?_eq_getElem h5,
      Option.map_some]
  have hocc : ∀ i, i < a.length →
      pw a (s.length % a.length + i) = Option.map inv (pw a (a.length - 1 - i)) := by
    intro i hi
    rw [← hocc0 i hi]
    have e : s.length + i = s.length % a.length + i + (s.length / a.length) * a.length := by
      have := Nat.mod_add_div s.length a.length
      rw [Nat.mul_comm] at this
      omega
    rw [e]
    exact (periodic_add_mul (pw_add_length a) _ _).symm
  have hsome : ∀ i, ∃ x, pw a i = some x := fun i => ⟨_, pw_eq_some hpos i⟩
  refine lemma_5_14 (Option.map inv) (pw a) a.length a.length (s.length % a.length)
    ?_ (by omega) (Nat.le_refl _) hpos (fun i _ => pw_add_length a i) ?_ ?_ hocc
  · intro i _ h
    obtain ⟨x, hx⟩ := hsome i
    rw [hx, Option.map_some] at h
    exact hinv x (Option.some.inj h)
  · intro i _ h
    obtain ⟨x, hx⟩ := hsome i
    obtain ⟨y, hy⟩ := hsome (i + 1)
    rw [hx, hy, Option.map_some] at h
    exact hred i x y hx hy (Option.some.inj h)
  · have := Nat.mod_lt s.length hpos
    omega

theorem winv_nil (inv : α → α) : winv inv ([] : List α) = [] := rfl

theorem winv_infix (inv : α → α) {x y : List α} (h : x <:+: y) :
    winv inv x <:+: winv inv y := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨winv inv t, winv inv s, by rw [winv_append, winv_append, List.append_assoc]⟩

theorem eq_of_comm_singleton {x : α} :
    ∀ (u : List α), u ++ [x] = [x] ++ u → ∀ y ∈ u, y = x
  | [], _ => by
    intro y hy
    simp at hy
  | z :: u, h => by
    have h' : z :: (u ++ [x]) = x :: z :: u := h
    have hz : z = x := (List.cons.inj h').1
    have ht : u ++ [x] = z :: u := (List.cons.inj h').2
    rw [hz] at ht
    intro y hy
    rcases List.mem_cons.mp hy with e | hy
    · rw [e]
      exact hz
    · exact eq_of_comm_singleton u ht y hy

theorem pow_singleton (k : ℕ) (x : α) :
    (List.replicate k [x]).flatten = List.replicate k x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem not_primitive_of_letters {a : List α} {x : α} (hal : 1 < a.length)
    (h : ∀ y ∈ a, y = x) : ¬ Primitive a := by
  intro ha
  have e : a = (List.replicate a.length [x]).flatten := by
    rw [pow_singleton]
    exact List.eq_replicate_iff.mpr ⟨rfl, h⟩
  have := ha [x] a.length e
  omega

end L515

def sideSetU [DecidableEq (List α)] (inv : α → α) (u₀ c d : List α) : Finset (List α) :=
  {u₀, winv inv u₀, c ++ u₀, u₀ ++ d, winv inv u₀ ++ winv inv c, winv inv d ++ winv inv u₀}

def sideSetV [DecidableEq (List α)] (inv : α → α) (v₀ c d : List α) : Finset (List α) :=
  {v₀, winv inv v₀, winv inv c ++ v₀, v₀ ++ winv inv d, winv inv v₀ ++ c, d ++ winv inv v₀}

namespace L515

local macro "len_contra " h:ident : tactic =>
  `(tactic| (have hl' := congrArg List.length $h
             simp only [List.length_append, List.length_cons, List.length_nil,
               winv_length] at hl'
             omega))

theorem core [DecidableEq (List α)] (inv : α → α) (hinv : ∀ x, inv x ≠ x)
    (hinv2 : ∀ x, inv (inv x) = x) {a u₀ v₀ c d : List α} {n : ℕ}
    (ha : Primitive a) (hn : n % 2 = 1) (hal : 1 < a.length) (hred : PwRed inv a)
    (hc : c.length ≤ 1) (hd : d.length ≤ 1) (hu : 3 ≤ n ∨ a.length ≤ u₀.length)
    (hw : (List.replicate n a).flatten = u₀ ++ d ++ winv inv v₀ ++ c) :
    sideSetU inv u₀ c d ≠ sideSetV inv v₀ c d := by
  intro hUV
  have hpos : 0 < a.length := by omega
  have hmem := Finset.ext_iff.mp hUV
  simp only [sideSetU, sideSetV, Finset.mem_insert, Finset.mem_singleton] at hmem
  have hV := (hmem u₀).mp (Or.inl rfl)
  have hU := (hmem v₀).mpr (Or.inl rfl)
  have hlen : u₀.length = v₀.length := by
    have h1 : v₀.length ≤ u₀.length := by
      rcases hV with h | h | h | h | h | h <;>
      · have hl := congrArg List.length h
        try simp only [List.length_append, winv_length] at hl
        omega
    have h2 : u₀.length ≤ v₀.length := by
      rcases hU with h | h | h | h | h | h <;>
      · have hl := congrArg List.length h
        try simp only [List.length_append, winv_length] at hl
        omega
    omega
  have hu' : a.length ≤ u₀.length := by
    rcases hu with h | h
    · have htot := congrArg List.length hw
      rw [length_flatten_replicate] at htot
      simp only [List.length_append, winv_length] at htot
      have h3 : 3 * a.length ≤ n * a.length := Nat.mul_le_mul_right _ h
      omega
    · exact h
  have hau : a <+: u₀ := by
    have h1 : a <+: (List.replicate n a).flatten := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [List.replicate_succ, List.flatten_cons]
      exact List.prefix_append _ _
    have h2 : u₀ <+: (List.replicate n a).flatten :=
      ⟨d ++ winv inv v₀ ++ c, by rw [hw]; simp only [List.append_assoc]⟩
    exact List.prefix_of_prefix_length_le h1 h2 hu'
  have key : ∀ k, ¬ winv inv u₀ <:+: (List.replicate k a).flatten := by
    intro k h
    exact not_winv_infix_pow inv hinv hpos hred k ((winv_infix inv hau.isInfix).trans h)
  have hcase : u₀ = v₀ ∨ u₀ = winv inv v₀ := by
    rcases hV with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have hl := congrArg List.length h
      simp only [List.length_append, winv_length] at hl
      have hc0 : c = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hc0, winv_nil, List.nil_append] at h
      exact Or.inl h
    · have hl := congrArg List.length h
      simp only [List.length_append, winv_length] at hl
      have hd0 : d = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hd0, winv_nil, List.append_nil] at h
      exact Or.inl h
    · have hl := congrArg List.length h
      simp only [List.length_append, winv_length] at hl
      have hc0 : c = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hc0, List.append_nil] at h
      exact Or.inr h
    · have hl := congrArg List.length h
      simp only [List.length_append, winv_length] at hl
      have hd0 : d = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hd0, List.nil_append] at h
      exact Or.inr h
  have hne : u₀ ≠ v₀ := by
    intro h
    apply key n
    rw [h, hw]
    exact ⟨u₀ ++ d, c, rfl⟩
  have hv : winv inv v₀ = u₀ := (hcase.resolve_left hne).symm
  have hv' : v₀ = winv inv u₀ := by rw [← hv, winv_winv hinv2]
  rw [hv] at hw
  rw [hv', winv_winv hinv2] at hmem
  rcases d with _ | ⟨δ, _ | ⟨δ', d'⟩⟩
  · rcases c with _ | ⟨γ, _ | ⟨γ', c'⟩⟩
    ·
      apply remark_5_13 (Z := u₀) ha hn
      rw [hw]
      simp only [List.append_nil]
    ·
      have h := (hmem ([γ] ++ u₀)).mp (Or.inr (Or.inr (Or.inl rfl)))
      rcases h with h | h | h | h | h | h
      · len_contra h
      · len_contra h
      · have h' : γ :: u₀ = inv γ :: winv inv u₀ := h
        exact hinv γ (List.cons.inj h').1.symm
      · len_contra h
      · have hall := eq_of_comm_singleton u₀ h.symm
        exact not_primitive_of_letters hal (fun y hy => hall y (hau.subset hy)) ha
      · len_contra h
    · simp only [List.length_cons] at hc
      omega
  ·
    have h := (hmem (u₀ ++ [δ])).mp (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hpre : u₀ ++ [δ] <:+: (List.replicate n a).flatten :=
      ⟨[], u₀ ++ c, by rw [hw]; simp only [List.append_assoc, List.nil_append]⟩
    rcases h with h | h | h | h | h | h
    · len_contra h
    · len_contra h
    · have h1 : winv inv u₀ <:+: u₀ ++ [δ] := by
        rw [h]
        exact (List.suffix_append _ _).isInfix
      exact key n (h1.trans hpre)
    · have h1 : winv inv u₀ <:+: u₀ ++ [δ] := by
        rw [h]
        exact (List.prefix_append _ _).isInfix
      exact key n (h1.trans hpre)
    · have hcd : [δ] = c := List.append_cancel_left h
      apply remark_5_13 (Z := u₀ ++ [δ]) ha hn
      rw [hw, ← hcd]
      simp only [List.append_assoc]
    · have hall := eq_of_comm_singleton u₀ h
      exact not_primitive_of_letters hal (fun y hy => hall y (hau.subset hy)) ha
  · simp only [List.length_cons] at hd
    omega

end L515

theorem lemma_5_15 [DecidableEq (List α)] (inv : α → α) (hinv : ∀ x, inv x ≠ x)
    (hinv2 : ∀ x, inv (inv x) = x) {a u₀ v₀ c d : List α} {n : ℕ}
    (ha : Primitive a) (hn : n % 2 = 1) (hal : 1 < a.length) (hred : L515.CycRed inv a)
    (hc : c.length ≤ 1) (hd : d.length ≤ 1) (hu : a.length ≤ u₀.length)
    (hw : (List.replicate n a).flatten = u₀ ++ d ++ winv inv v₀ ++ c) :
    sideSetU inv u₀ c d ≠ sideSetV inv v₀ c d :=
  L515.core inv hinv hinv2 ha hn hal (L515.PwRed.of_cycRed hred) hc hd (Or.inr hu) hw

theorem lemma_5_15_cyclic_aux [DecidableEq (List α)] (inv : α → α) (hinv : ∀ x, inv x ≠ x)
    (hinv2 : ∀ x, inv (inv x) = x) {a u₀ v₀ c d : List α} {n : ℕ} (k : ℕ)
    (ha : Primitive a) (hn : n % 2 = 1) (hal : 1 < a.length) (hred : L515.CycRed inv a)
    (hc : c.length ≤ 1) (hd : d.length ≤ 1) (hu : 3 ≤ n ∨ a.length ≤ u₀.length)
    (hw : ((List.replicate n a).flatten).rotate k = u₀ ++ d ++ winv inv v₀ ++ c) :
    sideSetU inv u₀ c d ≠ sideSetV inv v₀ c d := by
  have hpos : 0 < a.length := by omega
  refine L515.core inv hinv hinv2 (a := a.rotate k) (L515.primitive_rotate ha k) hn
    (by rw [List.length_rotate]; exact hal) ((L515.PwRed.of_cycRed hred).rotate k) hc hd
    (by rw [List.length_rotate]; exact hu) ?_
  rw [← L515.pow_rotate hpos, hw]

theorem lemma_5_15_cyclic_of_three_le [DecidableEq (List α)] (inv : α → α)
    (hinv : ∀ x, inv x ≠ x) (hinv2 : ∀ x, inv (inv x) = x) {a u₀ v₀ c d : List α} {n : ℕ}
    (k : ℕ) (ha : Primitive a) (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hal : 1 < a.length)
    (hred : L515.CycRed inv a) (hc : c.length ≤ 1) (hd : d.length ≤ 1)
    (hw : ((List.replicate n a).flatten).rotate k = u₀ ++ d ++ winv inv v₀ ++ c) :
    sideSetU inv u₀ c d ≠ sideSetV inv v₀ c d :=
  lemma_5_15_cyclic_aux inv hinv hinv2 k ha hn hal hred hc hd (Or.inl hn3) hw

section Deglex

def deglexKey (C : List α) : ℕ ×ₗ List α := toLex (C.length, C)

theorem deglexKey_injective : Function.Injective (deglexKey (α := α)) := by
  intro C₁ C₂ h
  have h2 := congrArg (fun p => (ofLex p).2) h
  exact h2

variable [LinearOrder α]

def DeglexLT (C₁ C₂ : List α) : Prop :=
  C₁.length < C₂.length ∨ (C₁.length = C₂.length ∧ C₁ < C₂)

theorem deglexLT_iff_key {C₁ C₂ : List α} :
    DeglexLT C₁ C₂ ↔ deglexKey C₁ < deglexKey C₂ := by
  unfold DeglexLT deglexKey
  exact (Prod.Lex.toLex_lt_toLex (α := ℕ) (β := List α) (x := (C₁.length, C₁))
    (y := (C₂.length, C₂))).symm

theorem DeglexLT.trans {C₁ C₂ C₃ : List α} (h₁ : DeglexLT C₁ C₂) (h₂ : DeglexLT C₂ C₃) :
    DeglexLT C₁ C₃ :=
  deglexLT_iff_key.mpr (lt_trans (deglexLT_iff_key.mp h₁) (deglexLT_iff_key.mp h₂))

theorem DeglexLT.asymm {C₁ C₂ : List α} (h : DeglexLT C₁ C₂) : ¬ DeglexLT C₂ C₁ :=
  fun h' => lt_asymm (deglexLT_iff_key.mp h) (deglexLT_iff_key.mp h')

def SetDeglexLT (U V : Finset (List α)) : Prop :=
  ∃ w, w ∈ U ∧ w ∉ V ∧
    ∀ w', (w' ∈ U ∧ w' ∉ V) ∨ (w' ∈ V ∧ w' ∉ U) → w' = w ∨ DeglexLT w w'

theorem SetDeglexLT.ne {U V : Finset (List α)} (h : SetDeglexLT U V) : U ≠ V := by
  obtain ⟨w, h1, h2, -⟩ := h
  intro e
  rw [e] at h1
  exact h2 h1

theorem SetDeglexLT.asymm {U V : Finset (List α)} (h : SetDeglexLT U V) :
    ¬ SetDeglexLT V U := by
  rintro ⟨w₂, h2V, h2U, hmin2⟩
  obtain ⟨w₁, h1U, h1V, hmin1⟩ := h
  have hne : w₁ ≠ w₂ := fun e => h2U (e ▸ h1U)
  rcases hmin1 w₂ (Or.inr ⟨h2V, h2U⟩) with e | h12
  · exact hne e.symm
  · rcases hmin2 w₁ (Or.inr ⟨h1U, h1V⟩) with e | h21
    · exact hne e
    · exact h12.asymm h21

theorem setDeglexLT_total {U V : Finset (List α)} (h : U ≠ V) :
    SetDeglexLT U V ∨ SetDeglexLT V U := by
  classical
  have hne : ((U \ V) ∪ (V \ U)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply h
    ext w
    have hw : w ∉ (U \ V) ∪ (V \ U) := by
      rw [hemp]
      simp
    simp only [Finset.mem_union, Finset.mem_sdiff] at hw
    tauto
  obtain ⟨w, hwD, hmin⟩ := Finset.exists_min_image _ deglexKey hne
  have hmin' : ∀ w', w' ∈ (U \ V) ∪ (V \ U) → w' = w ∨ DeglexLT w w' := by
    intro w' hw'
    rcases (hmin w' hw').eq_or_lt with e | l
    · exact Or.inl (deglexKey_injective e).symm
    · exact Or.inr (deglexLT_iff_key.mpr l)
  simp only [Finset.mem_union, Finset.mem_sdiff] at hwD hmin'
  rcases hwD with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨w, h1, h2, hmin'⟩
  · exact Or.inr ⟨w, h1, h2, fun w' hw' => hmin' w' hw'.symm⟩

theorem setDeglexLT_exactly_one {U V : Finset (List α)} (h : U ≠ V) :
    (SetDeglexLT U V ∧ ¬ SetDeglexLT V U) ∨ (SetDeglexLT V U ∧ ¬ SetDeglexLT U V) := by
  rcases setDeglexLT_total h with h1 | h1
  · exact Or.inl ⟨h1, h1.asymm⟩
  · exact Or.inr ⟨h1, h1.asymm⟩

end Deglex

end BurnsideOdd
