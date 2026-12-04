import BurnsideOdd.TowerFull
import BurnsideOdd.RankOfTower
import BurnsideOdd.Lemma515

namespace BurnsideOdd

namespace S41

variable {α : Type*}

theorem pow_one (a : List α) : (List.replicate 1 a).flatten = a := by simp

theorem pow_two (a : List α) : (List.replicate 2 a).flatten = a ++ a := by
  simp [List.replicate_succ]

theorem pow_prefix_pow (a : List α) {j k : ℕ} (h : j ≤ k) :
    (List.replicate j a).flatten <+: (List.replicate k a).flatten := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  rw [flatten_replicate_add]
  exact List.prefix_append _ _

theorem pow_mul (a : List α) (j k : ℕ) :
    (List.replicate k (List.replicate j a).flatten).flatten =
      (List.replicate (k * j) a).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (k + 1) * j = j + k * j := by ring
    rw [List.replicate_succ, List.flatten_cons, ih, e, flatten_replicate_add]

theorem pow_ne_nil {a : List α} (ha : a ≠ []) {k : ℕ} (hk : 1 ≤ k) :
    (List.replicate k a).flatten ≠ [] := by
  intro h
  have hl := congrArg List.length h
  rw [length_flatten_replicate, List.length_nil] at hl
  have hal : 0 < a.length := List.length_pos_iff.mpr ha
  have h2 : 1 * a.length ≤ k * a.length := Nat.mul_le_mul_right _ hk
  omega

theorem comm_common_pow : ∀ (N : ℕ) (a b : List α), a.length + b.length ≤ N →
    a ++ b = b ++ a →
    ∃ (u : List α) (i j : ℕ), a = (List.replicate i u).flatten ∧
      b = (List.replicate j u).flatten := by
  intro N
  induction N with
  | zero =>
    intro a b hN _
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hb : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], 0, 0, by simp [ha], by simp [hb]⟩
  | succ N ih =>
    intro a b hN hab
    by_cases ha : a = []
    · exact ⟨b, 0, 1, by simp [ha], by simp⟩
    by_cases hb : b = []
    · exact ⟨a, 1, 0, by simp, by simp [hb]⟩
    have hal : 0 < a.length := List.length_pos_iff.mpr ha
    have hbl : 0 < b.length := List.length_pos_iff.mpr hb
    rcases Nat.le_total a.length b.length with hle | hle
    · have p1 : a <+: a ++ b := List.prefix_append a b
      have p2 : b <+: a ++ b := by
        rw [hab]
        exact List.prefix_append b a
      obtain ⟨b', rfl⟩ := List.prefix_of_prefix_length_le p1 p2 hle
      have h3 : a ++ (a ++ b') = a ++ (b' ++ a) := by
        rw [← List.append_assoc a b' a]
        exact hab
      have h2 : a ++ b' = b' ++ a := List.append_cancel_left h3
      have hN' : a.length + b'.length ≤ N := by
        simp only [List.length_append] at hN
        omega
      obtain ⟨u, i, j, hi, hj⟩ := ih a b' hN' h2
      exact ⟨u, i, i + j, hi, by rw [flatten_replicate_add, ← hi, ← hj]⟩
    · have p1 : b <+: b ++ a := List.prefix_append b a
      have p2 : a <+: b ++ a := by
        rw [← hab]
        exact List.prefix_append a b
      obtain ⟨a', rfl⟩ := List.prefix_of_prefix_length_le p1 p2 hle
      have h3 : b ++ (a' ++ b) = b ++ (b ++ a') := by
        rw [← List.append_assoc b a' b]
        exact hab
      have h2 : a' ++ b = b ++ a' := List.append_cancel_left h3
      have hN' : a'.length + b.length ≤ N := by
        simp only [List.length_append] at hN
        omega
      obtain ⟨u, i, j, hi, hj⟩ := ih a' b hN' h2
      exact ⟨u, j + i, j, by rw [flatten_replicate_add, ← hi, ← hj], hj⟩

theorem primitive_comm_eq {a b : List α} (ha : Primitive a) (hb : Primitive b)
    (hab : a ++ b = b ++ a) : a = b := by
  obtain ⟨u, i, j, hi, hj⟩ := comm_common_pow _ a b (Nat.le_refl _) hab
  have h1 := ha u i hi
  have h2 := hb u j hj
  rw [hi, hj, h1, h2]

theorem primitive_root_unique {a b : List α} (ha : Primitive a) (hb : Primitive b)
    {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h : (List.replicate k a).flatten = (List.replicate l b).flatten) : a = b := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have e : k = 1 := by omega
    rw [e, pow_one] at h
    have h1 := ha b l h
    rw [h1, pow_one] at h
    exact h
  rcases Nat.lt_or_ge l 2 with hl2 | hl2
  · have e : l = 1 := by omega
    rw [e, pow_one] at h
    have h1 := hb a k h.symm
    rw [h1, pow_one] at h
    exact h
  apply primitive_comm_eq ha hb
  have hcx : (List.replicate k a).flatten <+: (List.replicate k a).flatten := List.prefix_refl _
  have hcy : (List.replicate k a).flatten <+: (List.replicate l b).flatten := by
    rw [h]
  have l1 : (List.replicate k a).flatten.length = k * a.length := length_flatten_replicate _ _
  have l2 : (List.replicate k a).flatten.length = l * b.length := by
    rw [h, length_flatten_replicate]
  have m1 : 2 * a.length ≤ k * a.length := Nat.mul_le_mul_right _ hk2
  have m2 : 2 * b.length ≤ l * b.length := Nat.mul_le_mul_right _ hl2
  exact lemma_4_9_list hcx hcy (by omega)

theorem exists_primitive_root : ∀ (N : ℕ) (w : List α), w.length ≤ N → w ≠ [] →
    ∃ (a : List α) (k : ℕ), Primitive a ∧ 1 ≤ k ∧ w = (List.replicate k a).flatten := by
  intro N
  induction N with
  | zero =>
    intro w hN hw
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hw
  | succ N ih =>
    intro w hN hw
    by_cases hp : Primitive w
    · exact ⟨w, 1, hp, Nat.le_refl _, (pow_one w).symm⟩
    · unfold Primitive at hp
      push_neg at hp
      obtain ⟨u, k, hwk, hk1⟩ := hp
      have hu : u ≠ [] := by
        intro e
        rw [e, TowerGlue.flatten_replicate_nil] at hwk
        exact hw hwk
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with h | h
        · exfalso
          have h0 : k = 0 := by omega
          rw [h0] at hwk
          exact hw (by simpa using hwk)
        · exact h
      have hl := congrArg List.length hwk
      rw [length_flatten_replicate] at hl
      have hul : 0 < u.length := List.length_pos_iff.mpr hu
      have m1 : 2 * u.length ≤ k * u.length := Nat.mul_le_mul_right _ hk2
      obtain ⟨a, j, hpa, hj, hua⟩ := ih u (by omega) hu
      refine ⟨a, k * j, hpa, Nat.mul_pos (by omega) hj, ?_⟩
      rw [hwk, hua, pow_mul]

theorem pow_eq_pow_primitive {A A₁ : List α} {N K : ℕ} (hA : A ≠ []) (hN : 1 ≤ N)
    (hp : Primitive A₁)
    (h : (List.replicate N A).flatten = (List.replicate K A₁).flatten) :
    ∃ t, 1 ≤ t ∧ A = (List.replicate t A₁).flatten := by
  obtain ⟨a, j, hpa, hj, hAa⟩ := exists_primitive_root _ A (Nat.le_refl _) hA
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · exfalso
      rw [h0] at h
      exact pow_ne_nil hA hN (by simpa using h)
    · exact h0
  have h2 : (List.replicate (N * j) a).flatten = (List.replicate K A₁).flatten := by
    rw [← pow_mul, ← hAa]
    exact h
  have e : a = A₁ := primitive_root_unique hpa hp (Nat.mul_pos hN hj) hK h2
  exact ⟨j, hj, by rw [← e]; exact hAa⟩

theorem primitive_of_length_one {a : List α} (h : a.length = 1) : Primitive a := by
  intro u k hk
  have hl := congrArg List.length hk
  rw [length_flatten_replicate, h] at hl
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0] at hl
    omega
  · rcases Nat.lt_or_ge k 2 with h2 | h2
    · omega
    · exfalso
      rcases Nat.eq_zero_or_pos u.length with hu | hu
      · rw [hu] at hl
        omega
      · have m1 : 2 * u.length ≤ k * u.length := Nat.mul_le_mul_right _ h2
        omega

end S41

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace S41

theorem cycRed_pow_isReduced {A : Wd m} (h : CycRed A) (k : ℕ) :
    FreeGroup.IsReduced (List.replicate k A).flatten := by
  by_cases hA : A = []
  · rw [hA, TowerGlue.flatten_replicate_nil]
    exact FreeGroup.IsReduced.nil
  · have h1 : ∀ j, FreeGroup.IsReduced (List.replicate (j + 1) A).flatten := by
      intro j
      induction j with
      | zero =>
        rw [pow_one]
        have i1 : A <:+: A ++ A := ⟨[], A, by simp⟩
        exact FreeGroup.IsReduced.infix h i1
      | succ j ih =>
        rw [flatten_replicate_succ', flatten_replicate_succ']
        exact FreeGroup.IsReduced.append_overlap
          (by rw [← flatten_replicate_succ']; exact ih) h hA
    cases k with
    | zero => exact FreeGroup.IsReduced.nil
    | succ k => exact h1 k

theorem cycRed_pow {A : Wd m} (h : CycRed A) (k : ℕ) : CycRed (List.replicate k A).flatten := by
  unfold CycRed
  rw [← flatten_replicate_add]
  exact cycRed_pow_isReduced h (k + k)

theorem cycRed_of_pow {A : Wd m} {k : ℕ} (hk : 1 ≤ k) (h : CycRed (List.replicate k A).flatten) :
    CycRed A := by
  unfold CycRed at h ⊢
  rw [← flatten_replicate_add] at h
  have p : (List.replicate 2 A).flatten <+: (List.replicate (k + k) A).flatten :=
    pow_prefix_pow A (by omega)
  rw [pow_two] at p
  exact FreeGroup.IsReduced.infix h p.isInfix

end S41

namespace Tower

theorem cycl_cycRed (T : Tower m n τ δ R) {i : ℕ} {A : Wd m} (h : A ∈ T.Cycl i) : CycRed A := by
  cases i with
  | zero => exact h
  | succ i => exact h.1

end Tower

namespace S41

variable {α : Type*}

theorem rotate_infix_double (l : List α) (k : ℕ) : l.rotate k <:+: l ++ l := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨l.take (k % l.length), l.drop (k % l.length), ?_⟩
  have e : l.take (k % l.length) ++ (l.drop (k % l.length) ++ l.take (k % l.length)) ++
      l.drop (k % l.length) =
      (l.take (k % l.length) ++ l.drop (k % l.length)) ++
        (l.take (k % l.length) ++ l.drop (k % l.length)) := by
    simp only [List.append_assoc]
  rw [e, List.take_append_drop]

end S41

theorem CycContains.infix_double {w A : Wd m} (h : CycContains w A) : A <:+: w ++ w := by
  obtain ⟨k, hk⟩ := h
  exact hk.trans (S41.rotate_infix_double w k)

theorem CycContains.length_le {w A : Wd m} (h : CycContains w A) : A.length ≤ w.length := by
  obtain ⟨k, hk⟩ := h
  have hl := hk.length_le
  rw [List.length_rotate] at hl
  exact hl

theorem cycContains_trans {τ : ℕ} (hτ : 2 ≤ τ) {x a u : Wd m}
    (h1 : CycContains x (List.replicate τ a).flatten) (h2 : CycContains a u) :
    CycContains x u := by
  obtain ⟨k, hk⟩ := h1
  have i1 := h2.infix_double
  have p : (List.replicate 2 a).flatten <+: (List.replicate τ a).flatten :=
    S41.pow_prefix_pow a hτ
  rw [S41.pow_two] at p
  exact ⟨k, (i1.trans p.isInfix).trans hk⟩

namespace Tower

theorem mem_cycl_succ (T : Tower m n τ δ R) (i : ℕ) (A : Wd m) :
    A ∈ T.Cycl (i + 1) ↔ (CycRed A ∧
      (∃ B ∈ T.Can (i + 1), (List.replicate τ A).flatten <:+: B) ∧
      ∃ (A₁ : Wd m) (K : ℕ), 1 ≤ K ∧ Primitive A₁ ∧ A = (List.replicate K A₁).flatten ∧
        ∀ j, j ≤ i + 1 → (List.replicate n A₁).flatten ∉ T.Rel j) :=
  Iff.rfl

theorem cycl_succ_subset (T : Tower m n τ δ R) (i : ℕ) (hi : ((i + 1 : ℕ) : ℕ∞) ≤ R) :
    T.Cycl (i + 1) ⊆ T.Cycl i := by
  intro A h
  cases i with
  | zero => exact h.1
  | succ i =>
    obtain ⟨hc, ⟨B, hB, hAB⟩, A₁, K, hK, hp, hA, hrel⟩ := h
    exact (T.mem_cycl_succ i A).mpr
      ⟨hc, ⟨B, T.ih2 (i + 1) hi hB, hAB⟩, A₁, K, hK, hp, hA, fun j hj => hrel j (by omega)⟩

theorem cycl_not_rel (T : Tower m n τ δ R) (hn : 1 ≤ n) {i j : ℕ}
    (hi : ((i + 1 : ℕ) : ℕ∞) ≤ R) {A : Wd m}
    (hA : A ∈ T.Cycl (i + 1)) (hj : j ≤ i + 1) : A ∉ T.Rel j := by
  obtain ⟨-, -, A₁, K, hK, hp, hA1, hrel⟩ := hA
  have hA₁ne : A₁ ≠ [] := List.length_pos_iff.mp hp.length_pos
  intro hm
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · rw [h0, T.ih3_zero] at hm
    have hnil : A = [] := Set.mem_singleton_iff.mp hm
    rw [hnil] at hA1
    exact S41.pow_ne_nil hA₁ne hK hA1.symm
  · obtain ⟨a, hpa, -, ha⟩ := T.ih3_pow j (rk_mono hj hi) h0 A hm
    have e : A₁ = a := S41.primitive_root_unique hp hpa hK hn (by rw [← hA1, ha])
    apply hrel j hj
    rw [e, ← ha]
    exact hm

theorem mem_cycl_of_cycContains (T : Tower m n τ δ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {i : ℕ}
    {x a : Wd m} (hx : x ∈ T.Cycl (i + 1))
    (hcc : CycContains x (List.replicate τ a).flatten) (hca : CycRed a) (hpa : Primitive a)
    (hrel : ∀ j, 1 ≤ j → j ≤ i + 1 → (List.replicate n a).flatten ∉ T.Rel j) :
    a ∈ T.Cycl (i + 1) := by
  obtain ⟨-, ⟨B, hB, hxB⟩, -⟩ := hx
  have hane : a ≠ [] := List.length_pos_iff.mp hpa.length_pos
  refine (T.mem_cycl_succ i a).mpr
    ⟨hca, ⟨B, hB, ?_⟩, a, 1, Nat.le_refl 1, hpa, (S41.pow_one a).symm, ?_⟩
  · have i1 := hcc.infix_double
    have p : (List.replicate 2 x).flatten <+: (List.replicate τ x).flatten :=
      S41.pow_prefix_pow x hτ
    rw [S41.pow_two] at p
    exact (i1.trans p.isInfix).trans hxB
  · intro j hj
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, T.ih3_zero]
      intro hm
      exact S41.pow_ne_nil hane hn (Set.mem_singleton_iff.mp hm)
    · exact hrel j h0 hj

theorem RelSpecUpTo.mono {T : Tower m n τ δ R} {j k : ℕ} (h : T.RelSpecUpTo j) (hk : k ≤ j) :
    T.RelSpecUpTo k :=
  fun t ht => h t (ht.trans hk)

theorem relSpec_ge3 (T : Tower m n τ δ R) (i : ℕ) (hspec : T.RelSpecAt (i + 3)) (w : Wd m) :
    w ∈ T.Rel (i + 3) ↔ ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.Cycl (i + 2) ∧
      Primitive x ∧
      ∀ a : Wd m, CycRed a → Primitive a → CycContains x (List.replicate τ a).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ i + 2 ∧ (List.replicate n a).flatten ∈ T.Rel j := by
  rw [hspec.2.2 (by omega)]
  exact Iff.rfl

theorem lemma_4_5_pow (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r) (hn : 1 ≤ n)
    (hr : 1 ≤ r) {w : Wd m} (hw : w ∈ T.Rel r) :
    ∃ a : Wd m, Primitive a ∧ CycRed a ∧ w = (List.replicate n a).flatten := by
  obtain ⟨h1, h2, h3⟩ := hspec
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      rw [h1 rfl] at hw
      obtain ⟨x, ex, hc, hl⟩ := hw
      refine ⟨x, S41.primitive_of_length_one hl, S41.cycRed_of_pow hn ?_, ex⟩
      rw [← ex]
      exact hc
    · have e : r = 2 := by omega
      subst e
      rw [h2 rfl] at hw
      obtain ⟨x, ex, hc, hp, -, -⟩ := hw
      refine ⟨x, hp, S41.cycRed_of_pow hn ?_, ex⟩
      rw [← ex]
      exact T.cycl_cycRed hc
  · rw [h3 hr3] at hw
    obtain ⟨x, ex, hc, hp, -⟩ := hw
    refine ⟨x, hp, S41.cycRed_of_pow hn ?_, ex⟩
    rw [← ex]
    exact T.cycl_cycRed hc

theorem root_primitive_of_spec (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hn : 1 ≤ n) (hr : 1 ≤ r) {a : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel r) :
    Primitive a := by
  obtain ⟨b, hb, -, e⟩ := T.lemma_4_5_pow hspec hn hr ha
  rw [TowerGlue.flatten_replicate_inj hn e]
  exact hb

theorem lemma_4_5_disj (T : Tower m n τ δ R) {r j : ℕ} (hspec : T.RelSpecAt r) (hn : 1 ≤ n)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hjr : j < r) {w : Wd m} (hw : w ∈ T.Rel r) :
    w ∉ T.Rel j := by
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      have ej : j = 0 := by omega
      rw [hspec.1 rfl] at hw
      obtain ⟨x, ex, -, hl⟩ := hw
      rw [ej, T.ih3_zero]
      intro hm
      have hx : x ≠ [] := by
        intro e
        rw [e] at hl
        simp at hl
      rw [ex] at hm
      exact S41.pow_ne_nil hx hn (Set.mem_singleton_iff.mp hm)
    · have e : r = 2 := by omega
      subst e
      rw [hspec.2.1 rfl] at hw
      obtain ⟨x, -, hc, -⟩ := hw
      exact T.cycl_not_rel hn (rk_mono (by omega) hR) hc (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, r = i + 3 := ⟨r - 3, by omega⟩
    obtain ⟨x, -, hc, -⟩ := (T.relSpec_ge3 i hspec w).mp hw
    exact T.cycl_not_rel hn (rk_mono (by omega) hR) hc (by omega)

theorem ih3At_of_spec (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hshift : ∀ w ∈ T.Rel r, ∀ k, w.rotate k ∈ T.Rel r)
    (hinv : ∀ w ∈ T.Rel r, FreeGroup.invRev w ∈ T.Rel r) : T.IH3At r := by
  refine ⟨fun w hw => ?_, hshift, hinv, fun j hj => ?_⟩
  · obtain ⟨a, hp, hc, e⟩ := T.lemma_4_5_pow hspec hn hr hw
    exact ⟨a, hp, hc, e⟩
  · exact Set.disjoint_left.mpr fun w hwj hwr => T.lemma_4_5_disj hspec hn hR hj hwr hwj

theorem cor_4_6 (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hr : 1 ≤ r) {x y : Wd m} (hx : (List.replicate n x).flatten ∈ T.Rel r)
    (hy : (List.replicate n y).flatten ∈ T.Rel r) :
    ¬ CycContains y (List.replicate τ x).flatten := by
  have hspec0 := hspec
  obtain ⟨h1, h2, h3⟩ := hspec
  have hx0 := hx
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      rw [h1 rfl] at hx hy
      obtain ⟨x', ex, -, hxl⟩ := hx
      obtain ⟨y', ey, -, hyl⟩ := hy
      have ex' := TowerGlue.flatten_replicate_inj hn ex
      have ey' := TowerGlue.flatten_replicate_inj hn ey
      rintro ⟨k, hk⟩
      have hl := hk.length_le
      rw [length_flatten_replicate, List.length_rotate, ex', ey', hxl, hyl] at hl
      omega
    · have e : r = 2 := by omega
      subst e
      rw [h2 rfl] at hx hy
      obtain ⟨x', ex, hxc, -, hxl, -⟩ := hx
      obtain ⟨y', ey, -, -, -, hyn⟩ := hy
      have ex' := TowerGlue.flatten_replicate_inj hn ex
      have ey' := TowerGlue.flatten_replicate_inj hn ey
      rw [← ex'] at hxl
      rw [← ey'] at hyn
      have hcx : CycRed x := S41.cycRed_of_pow hn (T.cycl_cycRed hxc)
      exact hyn x hcx (by
        intro e
        rw [e] at hxl
        simp at hxl)
  · rw [h3 hr3] at hx hy
    obtain ⟨x', ex, hxc, hxp, -⟩ := hx
    obtain ⟨y', ey, -, -, hyc⟩ := hy
    have ex' := TowerGlue.flatten_replicate_inj hn ex
    have ey' := TowerGlue.flatten_replicate_inj hn ey
    rw [← ex'] at hxp
    rw [← ey'] at hyc
    intro hcc
    have hcx : CycRed x := S41.cycRed_of_pow hn (T.cycl_cycRed hxc)
    obtain ⟨j, hj1, hj2, hj⟩ := hyc x hcx hxp hcc
    exact T.lemma_4_5_disj hspec0 hn hR (by omega) hx0 hj

theorem ctx_h46 (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hr : 1 ≤ r) :
    ∀ x ∈ (T.ctx r).Root, ∀ y ∈ (T.ctx r).Root,
      ¬ ((List.replicate (T.ctx r).τ x).flatten <:+: y) := by
  intro x hx y hy hinf
  exact T.cor_4_6 hspec hR hn hτ hr hx hy ⟨0, by rw [List.rotate_zero]; exact hinf⟩

end Tower

namespace TowerFull

theorem cycl_pow (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁)
    (hN₂ : 1 ≤ N₂) (h : (List.replicate N₁ A).flatten ∈ T.toTower.Cycl i) :
    (List.replicate N₂ A).flatten ∈ T.toTower.Cycl i := by
  cases i with
  | zero => exact S41.cycRed_pow (S41.cycRed_of_pow hN₁ h) N₂
  | succ i =>
    obtain ⟨hc, ⟨B, hB, hinf⟩, A₁, K, hK, hp, hA1, hrel⟩ := h
    have hcA : CycRed A := S41.cycRed_of_pow hN₁ hc
    have hA₁ne : A₁ ≠ [] := List.length_pos_iff.mp hp.length_pos
    have hAne : A ≠ [] := by
      intro e
      rw [e, TowerGlue.flatten_replicate_nil] at hA1
      exact S41.pow_ne_nil hA₁ne hK hA1.symm
    obtain ⟨t, ht, hAt⟩ := S41.pow_eq_pow_primitive hAne hN₁ hp hA1
    have hcA₁ : CycRed A₁ := by
      apply S41.cycRed_of_pow hK
      rw [← hA1]
      exact hc
    have e1 : (List.replicate τ (List.replicate N₁ A).flatten).flatten =
        (List.replicate (τ * K) A₁).flatten := by
      rw [hA1]
      exact S41.pow_mul A₁ K τ
    rw [e1] at hinf
    obtain ⟨L, R, hLR⟩ := hinf
    have e2 : τ * K = τ + (τ * K - τ) := by
      have h2 : τ * 1 ≤ τ * K := Nat.mul_le_mul_left _ hK
      omega
    rw [e2, flatten_replicate_add] at hLR
    have hmem : L ++ (List.replicate τ A₁).flatten ++
        ((List.replicate (τ * K - τ) A₁).flatten ++ R) ∈ T.Can (i + 1) := by
      have e3 : L ++ (List.replicate τ A₁).flatten ++
          ((List.replicate (τ * K - τ) A₁).flatten ++ R) = B := by
        rw [← hLR]
        simp [List.append_assoc]
      rw [e3]
      exact hB
    have hbig := T.pow_mem_can hi hp hcA₁ hrel hmem (N := τ + τ * (N₂ * t))
      (Nat.le_add_right _ _)
    have s1 : (List.replicate N₂ A).flatten = (List.replicate (N₂ * t) A₁).flatten := by
      rw [hAt]
      exact S41.pow_mul A₁ t N₂
    refine (T.toTower.mem_cycl_succ i _).mpr
      ⟨S41.cycRed_pow hcA N₂, ⟨_, hbig, ?_⟩, A₁, N₂ * t, Nat.mul_pos hN₂ ht, hp, s1, hrel⟩
    have e4 : (List.replicate τ (List.replicate N₂ A).flatten).flatten =
        (List.replicate (τ * (N₂ * t)) A₁).flatten := by
      rw [s1]
      exact S41.pow_mul A₁ (N₂ * t) τ
    rw [e4, flatten_replicate_add]
    exact ⟨L ++ (List.replicate τ A₁).flatten,
      (List.replicate (τ * K - τ) A₁).flatten ++ R, by simp [List.append_assoc]⟩

theorem lemma_4_7_aux (T : TowerFull m n τ δ R) (i : ℕ) (hspec : T.toTower.RelSpecAt (i + 3))
    (hR : ((i + 2 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) :
    ∀ (N : ℕ) (x : Wd m), x.length ≤ N → x ∈ T.toTower.Cycl (i + 2) → Primitive x →
      (∃ j, 1 ≤ j ∧ j ≤ i + 3 ∧ (List.replicate n x).flatten ∈ T.Rel j) ∨
      (∃ a : Wd m, (List.replicate n a).flatten ∈ T.Rel (i + 3) ∧
        CycContains x (List.replicate τ a).flatten) := by
  intro N
  induction N with
  | zero =>
    intro x hN _ hp
    exfalso
    have h := hp.length_pos
    omega
  | succ N ih =>
    intro x hN hx hp
    by_cases hP : ∀ a : Wd m, CycRed a → Primitive a →
        CycContains x (List.replicate τ a).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ i + 2 ∧ (List.replicate n a).flatten ∈ T.Rel j
    · left
      refine ⟨i + 3, by omega, Nat.le_refl _, ?_⟩
      apply (T.toTower.relSpec_ge3 i hspec _).mpr
      refine ⟨x, rfl, ?_, hp, hP⟩
      apply T.cycl_pow hR (Nat.le_refl 1) hn
      rw [S41.pow_one]
      exact hx
    · push_neg at hP
      obtain ⟨a, hca, hpa, hcc, hrel⟩ := hP
      have ha : a ∈ T.toTower.Cycl (i + 2) :=
        T.toTower.mem_cycl_of_cycContains hn hτ hx hcc hca hpa (fun j h1 h2 => hrel j h1 h2)
      have hlen : a.length < x.length := by
        have h1 := hcc.length_le
        rw [length_flatten_replicate] at h1
        have h2 := hpa.length_pos
        have h3 : 2 * a.length ≤ τ * a.length := Nat.mul_le_mul_right _ hτ
        omega
      rcases ih a (by omega) ha hpa with ⟨j, hj1, hj2, hj⟩ | ⟨b, hb, hbc⟩
      · right
        have ej : j = i + 3 := by
          by_contra hne
          exact hrel j hj1 (by omega) hj
        rw [ej] at hj
        exact ⟨a, hj, hcc⟩
      · right
        exact ⟨b, hb, cycContains_trans hτ hcc hbc⟩

theorem lemma_4_7 (T : TowerFull m n τ δ R) (i : ℕ) (hspec : T.toTower.RelSpecAt (i + 3))
    (hR : ((i + 2 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) {x : Wd m}
    (hx : x ∈ T.toTower.Cycl (i + 2)) (hp : Primitive x) :
    (∃ j, 1 ≤ j ∧ j ≤ i + 3 ∧ (List.replicate n x).flatten ∈ T.Rel j) ∨
    (∃ a : Wd m, (List.replicate n a).flatten ∈ T.Rel (i + 3) ∧
      CycContains x (List.replicate τ a).flatten) :=
  T.lemma_4_7_aux i hspec hR hn hτ x.length x (Nat.le_refl _) hx hp

theorem lemma_4_7_two_aux (T : TowerFull m n τ δ R) (hspec1 : T.toTower.RelSpecAt 1)
    (hspec2 : T.toTower.RelSpecAt 2) (hR : ((1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) :
    ∀ (N : ℕ) (x : Wd m), x.length ≤ N → x ∈ T.toTower.Cycl 1 → Primitive x →
      (∃ j, 1 ≤ j ∧ j ≤ 2 ∧ (List.replicate n x).flatten ∈ T.Rel j) ∨
      (∃ a : Wd m, ((List.replicate n a).flatten ∈ T.Rel 1 ∨
          (List.replicate n a).flatten ∈ T.Rel 2) ∧
        CycContains x (List.replicate τ a).flatten) := by
  have h1 := hspec1.1 rfl
  have h2 := hspec2.2.1 rfl
  have hlet : ∀ b : Wd m, b.length = 1 → CycRed b → (List.replicate n b).flatten ∈ T.Rel 1 := by
    intro b hb hcb
    rw [h1]
    exact ⟨b, rfl, S41.cycRed_pow hcb n, hb⟩
  intro N
  induction N with
  | zero =>
    intro x hN _ hp
    exfalso
    have h := hp.length_pos
    omega
  | succ N ih =>
    intro x hN hx hp
    have hcx := T.toTower.cycl_cycRed hx
    have hx1 : ∀ j, j ≤ 1 → (List.replicate n x).flatten ∉ T.Rel j := by
      obtain ⟨-, -, A₁, K, hK, hpA, hxA, hrelA⟩ := hx
      have eK : K = 1 := hp A₁ K hxA
      rw [eK, S41.pow_one] at hxA
      rw [hxA]
      exact hrelA
    by_cases hP : ∀ a : Wd m, CycRed a → a ≠ [] →
        ¬ CycContains x (List.replicate τ a).flatten
    · left
      have hxl : 1 < x.length := by
        by_contra hcon
        have e : x.length = 1 := by
          have h := hp.length_pos
          omega
        exact hx1 1 (Nat.le_refl 1) (hlet x e hcx)
      refine ⟨2, by omega, Nat.le_refl _, ?_⟩
      rw [h2]
      refine ⟨x, rfl, ?_, hp, hxl, hP⟩
      apply T.cycl_pow hR (Nat.le_refl 1) hn
      rw [S41.pow_one]
      exact hx
    · push_neg at hP
      obtain ⟨a, hca, hane, hcc⟩ := hP
      obtain ⟨b, k, hpb, hk, hab⟩ := S41.exists_primitive_root _ a (Nat.le_refl _) hane
      have hcb : CycRed b := by
        apply S41.cycRed_of_pow hk
        rw [← hab]
        exact hca
      have hccb : CycContains x (List.replicate τ b).flatten := by
        obtain ⟨q, hq⟩ := hcc
        refine ⟨q, List.IsInfix.trans ?_ hq⟩
        have e : (List.replicate τ a).flatten = (List.replicate (τ * k) b).flatten := by
          rw [hab]
          exact S41.pow_mul b k τ
        rw [e]
        exact (S41.pow_prefix_pow b (Nat.le_mul_of_pos_right τ hk)).isInfix
      have hlen : b.length < x.length := by
        have g1 := hccb.length_le
        rw [length_flatten_replicate] at g1
        have g2 := hpb.length_pos
        have g3 : 2 * b.length ≤ τ * b.length := Nat.mul_le_mul_right _ hτ
        omega
      by_cases hb1 : b.length = 1
      · right
        exact ⟨b, Or.inl (hlet b hb1 hcb), hccb⟩
      · have hbl : 1 < b.length := by
          have h := hpb.length_pos
          omega
        have hb : b ∈ T.toTower.Cycl 1 := by
          apply T.toTower.mem_cycl_of_cycContains hn hτ hx hccb hcb hpb
          intro j hj1 hj2 hm
          have ej : j = 1 := by omega
          rw [ej, h1] at hm
          obtain ⟨y, ey, -, hyl⟩ := hm
          have e := TowerGlue.flatten_replicate_inj hn ey
          rw [e] at hbl
          omega
        rcases ih b (by omega) hb hpb with ⟨j, hj1, hj2, hj⟩ | ⟨c, hc, hcc'⟩
        · right
          refine ⟨b, ?_, hccb⟩
          rcases Nat.lt_or_ge j 2 with h | h
          · left
            have ej : j = 1 := by omega
            rw [ej] at hj
            exact hj
          · right
            have ej : j = 2 := by omega
            rw [ej] at hj
            exact hj
        · right
          exact ⟨c, hc, cycContains_trans hτ hccb hcc'⟩

theorem lemma_4_7_two (T : TowerFull m n τ δ R) (hspec1 : T.toTower.RelSpecAt 1)
    (hspec2 : T.toTower.RelSpecAt 2) (hR : ((1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n)
    (hτ : 2 ≤ τ) {x : Wd m} (hx : x ∈ T.toTower.Cycl 1) (hp : Primitive x) :
    (∃ j, 1 ≤ j ∧ j ≤ 2 ∧ (List.replicate n x).flatten ∈ T.Rel j) ∨
    (∃ a : Wd m, ((List.replicate n a).flatten ∈ T.Rel 1 ∨
        (List.replicate n a).flatten ∈ T.Rel 2) ∧
      CycContains x (List.replicate τ a).flatten) :=
  T.lemma_4_7_two_aux hspec1 hspec2 hR hn hτ x.length x (Nat.le_refl _) hx hp

theorem root_mem_cycl (T : TowerFull m n τ δ R) (i : ℕ) (hspec : T.toTower.RelSpecAt (i + 2))
    (hR : ((i + 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n)
    {x : Wd m} (hx : (List.replicate n x).flatten ∈ T.Rel (i + 2)) :
    x ∈ T.toTower.Cycl (i + 1) ∧ Primitive x := by
  have hc : (List.replicate n x).flatten ∈ T.toTower.Cycl (i + 1) ∧ Primitive x := by
    cases i with
    | zero =>
      rw [hspec.2.1 rfl] at hx
      obtain ⟨x', ex, hc, hp, -, -⟩ := hx
      have e := TowerGlue.flatten_replicate_inj hn ex
      rw [← e] at hp
      exact ⟨hc, hp⟩
    | succ i =>
      obtain ⟨x', ex, hc, hp, -⟩ := (T.toTower.relSpec_ge3 i hspec _).mp hx
      have e := TowerGlue.flatten_replicate_inj hn ex
      rw [← e] at hp
      exact ⟨hc, hp⟩
  refine ⟨?_, hc.2⟩
  have h1 := T.cycl_pow (N₂ := 1) hR hn (Nat.le_refl 1) hc.1
  rw [S41.pow_one] at h1
  exact h1

end TowerFull

namespace S41

variable {α : Type*}

theorem pow_three (a : List α) : (List.replicate 3 a).flatten = a ++ a ++ a := by
  simp [List.replicate_succ]

theorem rotate_sq_infix_cube (l : List α) (k : ℕ) :
    l.rotate k ++ l.rotate k <:+: l ++ l ++ l := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨l.take (k % l.length), l.drop (k % l.length), ?_⟩
  have e : l.take (k % l.length) ++
      ((l.drop (k % l.length) ++ l.take (k % l.length)) ++
        (l.drop (k % l.length) ++ l.take (k % l.length))) ++ l.drop (k % l.length) =
      (l.take (k % l.length) ++ l.drop (k % l.length)) ++
        (l.take (k % l.length) ++ l.drop (k % l.length)) ++
        (l.take (k % l.length) ++ l.drop (k % l.length)) := by
    simp only [List.append_assoc]
  rw [e, List.take_append_drop]

theorem cycRed_rotate {A : Wd m} (h : CycRed A) (k : ℕ) : CycRed (A.rotate k) := by
  have h3 := cycRed_pow_isReduced h 3
  rw [pow_three] at h3
  exact FreeGroup.IsReduced.infix h3 (rotate_sq_infix_cube A k)

theorem isReduced_invRev {L : Wd m} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  apply FreeGroup.IsReduced.of_reduce_eq
  rw [FreeGroup.reduce_invRev, h.reduce_eq]

theorem cycRed_invRev {A : Wd m} (h : CycRed A) : CycRed (FreeGroup.invRev A) := by
  unfold CycRed at h ⊢
  rw [← FreeGroup.invRev_append]
  exact isReduced_invRev h

theorem invRev_pow (A : Wd m) (k : ℕ) :
    FreeGroup.invRev (List.replicate k A).flatten =
      (List.replicate k (FreeGroup.invRev A)).flatten := by
  have h := winv_pow (TowerGlue.linv (m := m)) A k
  rw [TowerGlue.winv_linv, TowerGlue.winv_linv] at h
  exact h

theorem primitive_invRev {A : Wd m} (h : Primitive A) : Primitive (FreeGroup.invRev A) := by
  intro u k hk
  apply h (FreeGroup.invRev u) k
  have h2 := congrArg FreeGroup.invRev hk
  rw [FreeGroup.invRev_invRev, invRev_pow] at h2
  exact h2

theorem infix_invRev {A B : Wd m} (h : A <:+: B) :
    FreeGroup.invRev A <:+: FreeGroup.invRev B := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨FreeGroup.invRev t, FreeGroup.invRev s, by
    simp [FreeGroup.invRev_append, List.append_assoc]⟩

end S41

theorem cycContains_rotate {x u : Wd m} {k : ℕ} (h : CycContains (x.rotate k) u) :
    CycContains x u := by
  obtain ⟨q, hq⟩ := h
  rw [List.rotate_rotate] at hq
  exact ⟨k + q, hq⟩

theorem cycContains_invRev {x u : Wd m} (h : CycContains x u) :
    CycContains (FreeGroup.invRev x) (FreeGroup.invRev u) := by
  obtain ⟨q, hq⟩ := h
  have h1 : List.IsRotated (x.rotate q) x := List.IsRotated.symm ⟨q, rfl⟩
  have h2 : List.IsRotated (FreeGroup.invRev (x.rotate q)) (FreeGroup.invRev x) :=
    (h1.map _).reverse
  obtain ⟨q', hq'⟩ := h2.symm
  exact ⟨q', by rw [hq']; exact S41.infix_invRev hq⟩

namespace TowerFull

theorem cycl_root (T : TowerFull m n τ δ R) {i : ℕ} (hi : ((i + 1 : ℕ) : ℕ∞) ≤ R) {A : Wd m}
    (h : A ∈ T.toTower.Cycl (i + 1)) :
    ∃ (A₁ : Wd m) (K : ℕ), 1 ≤ K ∧ Primitive A₁ ∧ CycRed A₁ ∧
      A = (List.replicate K A₁).flatten ∧
      (∀ j, j ≤ i + 1 → (List.replicate n A₁).flatten ∉ T.Rel j) ∧
      ∀ M, ∃ B ∈ T.Can (i + 1), (List.replicate M A₁).flatten <:+: B := by
  obtain ⟨hc, ⟨B, hB, hinf⟩, A₁, K, hK, hp, hA1, hrel⟩ := h
  have hcA₁ : CycRed A₁ := by
    apply S41.cycRed_of_pow hK
    rw [← hA1]
    exact hc
  refine ⟨A₁, K, hK, hp, hcA₁, hA1, hrel, fun M => ?_⟩
  have e1 : (List.replicate τ A).flatten = (List.replicate (τ * K) A₁).flatten := by
    rw [hA1]
    exact S41.pow_mul A₁ K τ
  rw [e1] at hinf
  obtain ⟨L, R, hLR⟩ := hinf
  have e2 : τ * K = τ + (τ * K - τ) := by
    have h2 : τ * 1 ≤ τ * K := Nat.mul_le_mul_left _ hK
    omega
  rw [e2, flatten_replicate_add] at hLR
  have hmem : L ++ (List.replicate τ A₁).flatten ++
      ((List.replicate (τ * K - τ) A₁).flatten ++ R) ∈ T.Can (i + 1) := by
    have e3 : L ++ (List.replicate τ A₁).flatten ++
        ((List.replicate (τ * K - τ) A₁).flatten ++ R) = B := by
      rw [← hLR]
      simp [List.append_assoc]
    rw [e3]
    exact hB
  have hbig := T.pow_mem_can hi hp hcA₁ hrel hmem (N := τ + M) (Nat.le_add_right _ _)
  refine ⟨_, hbig, ?_⟩
  rw [flatten_replicate_add]
  exact ⟨L ++ (List.replicate τ A₁).flatten,
    (List.replicate (τ * K - τ) A₁).flatten ++ R, by simp [List.append_assoc]⟩

theorem cycl_rotate (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    (h : A ∈ T.toTower.Cycl i) (k : ℕ) : A.rotate k ∈ T.toTower.Cycl i := by
  cases i with
  | zero => exact S41.cycRed_rotate h k
  | succ i =>
    have hc := T.toTower.cycl_cycRed h
    obtain ⟨A₁, K, hK, hp, hcA₁, hA1, hrel, hbig⟩ := T.cycl_root hi h
    have hpos := hp.length_pos
    have e_rot : A.rotate k = (List.replicate K (A₁.rotate k)).flatten := by
      rw [hA1]
      exact L515.pow_rotate hpos K k
    obtain ⟨B, hB, hinf⟩ := hbig (τ * K + τ * K)
    refine (T.toTower.mem_cycl_succ i _).mpr
      ⟨S41.cycRed_rotate hc k, ⟨B, hB, ?_⟩, A₁.rotate k, K, hK, L515.primitive_rotate hp k,
        e_rot, ?_⟩
    · have e1 : (List.replicate τ (A.rotate k)).flatten =
          ((List.replicate (τ * K) A₁).flatten).rotate k := by
        rw [e_rot, S41.pow_mul, L515.pow_rotate hpos]
      rw [e1]
      have i1 := S41.rotate_infix_double (List.replicate (τ * K) A₁).flatten k
      rw [← flatten_replicate_add] at i1
      exact i1.trans hinf
    · intro j hj hm
      apply hrel j hj
      have hr : List.IsRotated (A₁.rotate k) A₁ := List.IsRotated.symm ⟨k, rfl⟩
      obtain ⟨k', hk'⟩ := hr
      have hpos' : 0 < (A₁.rotate k).length := by
        rw [List.length_rotate]
        exact hpos
      have e2 : (List.replicate n A₁).flatten =
          ((List.replicate n (A₁.rotate k)).flatten).rotate k' := by
        rw [L515.pow_rotate hpos', hk']
      rw [e2]
      exact T.ih3_shift j (rk_mono hj hi) _ hm k'

theorem cycl_invRev (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    (h : A ∈ T.toTower.Cycl i) : FreeGroup.invRev A ∈ T.toTower.Cycl i := by
  cases i with
  | zero => exact S41.cycRed_invRev h
  | succ i =>
    obtain ⟨hc, ⟨B, hB, hinf⟩, A₁, K, hK, hp, hA1, hrel⟩ := h
    refine (T.toTower.mem_cycl_succ i _).mpr
      ⟨S41.cycRed_invRev hc, ⟨FreeGroup.invRev B, T.invRev_mem_can hi hB, ?_⟩,
        FreeGroup.invRev A₁, K, hK, S41.primitive_invRev hp, ?_, ?_⟩
    · rw [← S41.invRev_pow]
      exact S41.infix_invRev hinf
    · rw [hA1, S41.invRev_pow]
    · intro j hj hm
      apply hrel j hj
      have h2 := T.ih3_inv j (rk_mono hj hi) _ hm
      rw [S41.invRev_pow, FreeGroup.invRev_invRev] at h2
      exact h2

theorem lemma_4_5_shift (T : TowerFull m n τ δ R) {r : ℕ} (hspec : T.toTower.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R)
    (hr : 1 ≤ r) {w : Wd m} (hw : w ∈ T.Rel r) (k : ℕ) : w.rotate k ∈ T.Rel r := by
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      rw [hspec.1 rfl] at hw ⊢
      obtain ⟨x, ex, hc, hl⟩ := hw
      have hpos : 0 < x.length := by omega
      refine ⟨x.rotate k, ?_, ?_, ?_⟩
      · rw [ex]
        exact L515.pow_rotate hpos n k
      · exact S41.cycRed_rotate hc k
      · rw [List.length_rotate]
        exact hl
    · have e : r = 2 := by omega
      subst e
      rw [hspec.2.1 rfl] at hw ⊢
      obtain ⟨x, ex, hc, hp, hl, hno⟩ := hw
      have hpos : 0 < x.length := by omega
      refine ⟨x.rotate k, ?_, T.cycl_rotate (rk_mono (by omega) hR) hc k,
        L515.primitive_rotate hp k, ?_, ?_⟩
      · rw [ex]
        exact L515.pow_rotate hpos n k
      · rw [List.length_rotate]
        exact hl
      · intro a hca hane hcc
        exact hno a hca hane (cycContains_rotate hcc)
  · obtain ⟨i, rfl⟩ : ∃ i, r = i + 3 := ⟨r - 3, by omega⟩
    obtain ⟨x, ex, hc, hp, hcond⟩ := (T.toTower.relSpec_ge3 i hspec w).mp hw
    have hpos := hp.length_pos
    apply (T.toTower.relSpec_ge3 i hspec _).mpr
    refine ⟨x.rotate k, ?_, T.cycl_rotate (rk_mono (by omega) hR) hc k,
      L515.primitive_rotate hp k, ?_⟩
    · rw [ex]
      exact L515.pow_rotate hpos n k
    · intro a hca hpa hcc
      exact hcond a hca hpa (cycContains_rotate hcc)

theorem lemma_4_5_inv (T : TowerFull m n τ δ R) {r : ℕ} (hspec : T.toTower.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R)
    (hr : 1 ≤ r) {w : Wd m} (hw : w ∈ T.Rel r) : FreeGroup.invRev w ∈ T.Rel r := by
  rcases Nat.lt_or_ge r 3 with hr3 | hr3
  · rcases Nat.lt_or_ge r 2 with hr2 | hr2
    · have e : r = 1 := by omega
      subst e
      rw [hspec.1 rfl] at hw ⊢
      obtain ⟨x, ex, hc, hl⟩ := hw
      refine ⟨FreeGroup.invRev x, ?_, ?_, ?_⟩
      · rw [ex]
        exact S41.invRev_pow x n
      · exact S41.cycRed_invRev hc
      · rw [FreeGroup.invRev_length]
        exact hl
    · have e : r = 2 := by omega
      subst e
      rw [hspec.2.1 rfl] at hw ⊢
      obtain ⟨x, ex, hc, hp, hl, hno⟩ := hw
      refine ⟨FreeGroup.invRev x, ?_, T.cycl_invRev (rk_mono (by omega) hR) hc,
        S41.primitive_invRev hp, ?_, ?_⟩
      · rw [ex]
        exact S41.invRev_pow x n
      · rw [FreeGroup.invRev_length]
        exact hl
      · intro a hca hane hcc
        have h2 := cycContains_invRev hcc
        rw [FreeGroup.invRev_invRev, S41.invRev_pow] at h2
        have hne' : FreeGroup.invRev a ≠ [] := by
          intro e
          apply hane
          have hl' := congrArg List.length e
          rw [FreeGroup.invRev_length, List.length_nil] at hl'
          exact List.eq_nil_of_length_eq_zero hl'
        exact hno (FreeGroup.invRev a) (S41.cycRed_invRev hca) hne' h2
  · obtain ⟨i, rfl⟩ : ∃ i, r = i + 3 := ⟨r - 3, by omega⟩
    obtain ⟨x, ex, hc, hp, hcond⟩ := (T.toTower.relSpec_ge3 i hspec w).mp hw
    apply (T.toTower.relSpec_ge3 i hspec _).mpr
    refine ⟨FreeGroup.invRev x, ?_, T.cycl_invRev (rk_mono (by omega) hR) hc,
      S41.primitive_invRev hp, ?_⟩
    · rw [ex]
      exact S41.invRev_pow x n
    · intro a hca hpa hcc
      have h2 := cycContains_invRev hcc
      rw [FreeGroup.invRev_invRev, S41.invRev_pow] at h2
      obtain ⟨j, hj1, hj2, hj⟩ :=
        hcond (FreeGroup.invRev a) (S41.cycRed_invRev hca) (S41.primitive_invRev hpa) h2
      refine ⟨j, hj1, hj2, ?_⟩
      have h3 := T.ih3_inv j (rk_mono (by omega) hR) _ hj
      rw [S41.invRev_pow, FreeGroup.invRev_invRev] at h3
      exact h3

theorem ih3At_of_relSpec (T : TowerFull m n τ δ R) {r : ℕ} (hspec : T.toTower.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hr : 1 ≤ r) : T.toTower.IH3At r :=
  T.toTower.ih3At_of_spec hspec hR hn hr (fun _ hw k => T.lemma_4_5_shift hspec hR hr hw k)
    (fun _ hw => T.lemma_4_5_inv hspec hR hr hw)

end TowerFull

namespace Tower

theorem lemma_4_10 (T : Tower m n τ δ R) {r : ℕ} (hspec : T.RelSpecAt r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hr : 1 ≤ r) {x y c : Wd m} {N M : ℕ}
    (hx : (List.replicate n x).flatten ∈ T.Rel r)
    (hy : (List.replicate n y).flatten ∈ T.Rel r) (hne : x ≠ y)
    (hle : x.length ≤ y.length) (hcx : c <+: (List.replicate N x).flatten)
    (hcy : c <+: (List.replicate M y).flatten) :
    c.length < 2 * y.length ∧ c.length < (τ + 1) * x.length := by
  have px := T.root_primitive_of_spec hspec hn hr hx
  have py := T.root_primitive_of_spec hspec hn hr hy
  have hxl := px.length_pos
  have hagree : ∀ i, i < c.length → pw x i = pw y i := by
    intro i hi
    rw [pw_eq_of_prefix hcx hi, pw_eq_of_prefix hcy hi]
  have hpwne : ¬ ∀ i, pw x i = pw y i := by
    intro h
    rcases Nat.lt_or_ge x.length y.length with hlt | hge
    · refine py.minimal_period x.length hxl hlt (fun i => ?_)
      rw [← h, ← h, pw_add_length]
    · apply hne
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_or_ge i x.length with hi | hi
      · have hiy : i < y.length := by omega
        rw [← pw_of_lt hi, ← pw_of_lt hiy]
        exact h i
      · have hiy : y.length ≤ i := by omega
        rw [List.getElem?_eq_none hi, List.getElem?_eq_none hiy]
  obtain ⟨h2, hτ'⟩ := BurnsideOdd.lemma_4_10 (x := pw x) (y := pw y) (p := x.length)
    (q := y.length) (N := c.length) (v := τ) hxl hle (pw_add_length x) (pw_add_length y)
    hpwne hagree
  refine ⟨h2, ?_⟩
  by_contra hcon
  have e : (τ + 1) * x.length = τ * x.length + x.length := by ring
  have hlt := hτ' (by omega)
  have hl : (List.replicate τ x).flatten.length = τ * x.length :=
    length_flatten_replicate _ _
  have hpre : (List.replicate τ x).flatten <+: y := by
    refine prefix_of_getElem? ?_ ?_
    · rw [hl]
      omega
    · intro i hi
      have hi' : i < τ * x.length := by
        rw [hl] at hi
        exact hi
      have hiy : i < y.length := by omega
      have hic : i < c.length := by omega
      rw [List.getElem?_eq_getElem hi, ← pw_of_lt hiy, ← hagree i hic]
      exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm
  exact T.cor_4_6 hspec hR hn hτ hr hx hy ⟨0, by rw [List.rotate_zero]; exact hpre.isInfix⟩

end Tower

namespace S41

variable {α : Type*}

theorem fracPower_cycle {y u : List α} (h : FracPower y u) (hl : u.length ≤ y.length) :
    ∃ q, u <+: y.rotate q := by
  obtain ⟨r, hr⟩ := h.letters
  refine ⟨r, prefix_of_getElem? (by rw [List.length_rotate]; exact hl) (fun i hi => ?_)⟩
  have hiy : i < y.length := by omega
  rw [hr i hi, List.getElem?_rotate hiy]
  unfold pw
  rw [Nat.add_comm r i]

end S41

namespace Tower

theorem cycl_mono (T : Tower m n τ δ R) {i k : ℕ} (h : i ≤ k) (hk : (k : ℕ∞) ≤ R) :
    T.Cycl k ⊆ T.Cycl i := by
  induction k with
  | zero =>
    have e : i = 0 := by omega
    subst e
    exact fun _ hA => hA
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h1 | h1
    · exact fun A hA => ih (by omega) (rk_pred hk) (T.cycl_succ_subset k hk hA)
    · have e : i = k + 1 := by omega
      subst e
      exact fun _ hA => hA

theorem primitive_cycl_not_rel (T : Tower m n τ δ R) {i : ℕ} {x : Wd m}
    (hx : x ∈ T.Cycl (i + 1)) (hp : Primitive x) :
    ∀ j, j ≤ i + 1 → (List.replicate n x).flatten ∉ T.Rel j := by
  obtain ⟨-, -, A₁, K, hK, hpA, hxA, hrelA⟩ := hx
  have eK : K = 1 := hp A₁ K hxA
  rw [eK, S41.pow_one] at hxA
  rw [hxA]
  exact hrelA

end Tower

namespace TowerFull

theorem cor_4_11 (T : TowerFull m n τ δ R) {i k : ℕ} (hspec : T.toTower.RelSpecUpTo k)
    (hR : (k : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hi : 1 ≤ i) (hik : i ≤ k) {x y c : Wd m} (hpx : Primitive x)
    (hx : x ∈ T.toTower.Cycl k) (hy : (List.replicate n y).flatten ∈ T.Rel i)
    (hcx : c <+: (List.replicate n x).flatten) (hcy : c <+: (List.replicate n y).flatten) :
    c.length < 2 * x.length := by
  by_contra hcon
  have hxi : x ∈ T.toTower.Cycl i := T.toTower.cycl_mono hik hR hx
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hxrel := T.toTower.primitive_cycl_not_rel hxi hpx
  have py : Primitive y :=
    T.toTower.root_primitive (T.toTower.ih3At hi (rk_mono hik hR)) hn hy
  have hxy : x ≠ y := by
    intro e
    rw [e] at hxrel
    exact hxrel (i' + 1) (Nat.le_refl _) hy
  have hnc : x ++ y ≠ y ++ x := fun h => hxy (S41.primitive_comm_eq hpx py h)
  have h49 := lemma_4_9_list' hnc hcx hcy
  have hxl := hpx.length_pos
  have hlt : x.length < y.length := by omega
  have hcl := hcx.length_le
  rw [length_flatten_replicate] at hcl
  have hn2 : 2 ≤ n := by
    by_contra h
    have e : n = 1 := by omega
    rw [e] at hcl
    omega
  have p1 : (List.replicate 2 x).flatten <+: (List.replicate n x).flatten :=
    S41.pow_prefix_pow x hn2
  rw [S41.pow_two] at p1
  have p2 : x ++ x <+: c :=
    List.prefix_of_prefix_length_le p1 hcx (by rw [List.length_append]; omega)
  have p3 : x ++ x <+: (List.replicate n y).flatten := p2.trans hcy
  have key : ∀ a : Wd m, CycContains x (List.replicate τ a).flatten →
      CycContains y (List.replicate τ a).flatten := by
    intro a hcc
    have hal := hcc.length_le
    have hf : FracPower y (List.replicate τ a).flatten :=
      ⟨n, hcc.infix_double.trans p3.isInfix⟩
    obtain ⟨q, hq⟩ := S41.fracPower_cycle hf (by omega)
    exact ⟨q, hq.isInfix⟩
  rcases Nat.lt_or_ge i' 2 with h2 | h2
  · rcases Nat.eq_zero_or_pos i' with h0 | h0
    · subst h0
      have hy1 : (List.replicate n y).flatten ∈ T.Rel 1 := hy
      rw [(hspec 1 (by omega)).1 rfl] at hy1
      obtain ⟨y', ey, -, hyl⟩ := hy1
      have e := TowerGlue.flatten_replicate_inj hn ey
      rw [← e] at hyl
      omega
    · have e2 : i' = 1 := by omega
      subst e2
      have hx1 : x ∈ T.toTower.Cycl 1 :=
        T.toTower.cycl_succ_subset 1 (rk_mono (by omega) hR) hxi
      rcases T.lemma_4_7_two (hspec 1 (by omega)) (hspec 2 (by omega)) (rk_mono (by omega) hR)
          hn hτ hx1 hpx with ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, hcc⟩
      · exact hxrel j (by omega) hj
      · have hy2 : (List.replicate n y).flatten ∈ T.Rel 2 := hy
        rw [(hspec 2 (by omega)).2.1 rfl] at hy2
        obtain ⟨y', ey, -, -, -, hyno⟩ := hy2
        have e := TowerGlue.flatten_replicate_inj hn ey
        rw [← e] at hyno
        have hroot : ∃ a' : Wd m, Primitive a' ∧ CycRed a' ∧
            (List.replicate n a).flatten = (List.replicate n a').flatten := by
          rcases ha with ha | ha
          · exact T.toTower.lemma_4_5_pow (hspec 1 (by omega)) hn (Nat.le_refl 1) ha
          · exact T.toTower.lemma_4_5_pow (hspec 2 (by omega)) hn (by omega) ha
        obtain ⟨a', hpa', hca', ea⟩ := hroot
        have e' := TowerGlue.flatten_replicate_inj hn ea
        rw [← e'] at hpa' hca'
        exact hyno a hca' (List.length_pos_iff.mp hpa'.length_pos) (key a hcc)
  · obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 2 := ⟨i' - 2, by omega⟩
    have hx2 : x ∈ T.toTower.Cycl (i'' + 2) :=
      T.toTower.cycl_succ_subset (i'' + 2) (rk_mono (by omega) hR) hxi
    rcases T.lemma_4_7 i'' (hspec (i'' + 3) (by omega)) (rk_mono (by omega) hR) hn hτ hx2 hpx
      with ⟨j, hj1, hj2, hj⟩ | ⟨a, ha, hcc⟩
    · exact hxrel j (by omega) hj
    · exact T.toTower.cor_4_6 (hspec (i'' + 3) (by omega)) (rk_mono (by omega) hR) hn hτ
        (by omega) ha hy (key a hcc)

theorem cor_4_12 (T : TowerFull m n τ δ R) {i j : ℕ} (hspec : T.toTower.RelSpecUpTo j)
    (hR : ((j - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ)
    (hi : 1 ≤ i) (hij : i ≤ j) {x y c : Wd m}
    (hx : (List.replicate n x).flatten ∈ T.Rel i)
    (hy : (List.replicate n y).flatten ∈ T.Rel j)
    (hcx : c <+: (List.replicate n x).flatten) (hcy : c <+: (List.replicate n y).flatten) :
    (i < j → c.length < 2 * y.length) ∧
      (i = j → x ≠ y → x.length ≤ y.length →
        c.length < min ((τ + 1) * x.length) (2 * y.length)) := by
  constructor
  · intro hlt
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    obtain ⟨hyc, hpy⟩ := T.root_mem_cycl j' (hspec _ le_rfl) (rk_mono (by omega) hR) hn hy
    exact T.cor_4_11 (k := j' + 1) (hspec.mono (by omega)) (rk_mono (by omega) hR) hn hτ hi
      (by omega) hpy hyc hx hcy hcx
  · intro e hne hle
    subst e
    obtain ⟨h1, h2⟩ := T.toTower.lemma_4_10 (hspec _ le_rfl) hR hn hτ hi hx hy hne hle hcx hcy
    exact lt_min h2 h1

end TowerFull

end BurnsideOdd
