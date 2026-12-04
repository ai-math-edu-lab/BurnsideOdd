import BurnsideOdd.Burnside
import BurnsideOdd.CubeFree
import BurnsideOdd.Influence
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.ENat.Basic

namespace BurnsideOdd

abbrev Wd (m : ℕ) : Type := List (Fin m × Bool)

theorem rk_mono {i j : ℕ} {R : ℕ∞} (h : i ≤ j) (hj : (j : ℕ∞) ≤ R) : (i : ℕ∞) ≤ R :=
  le_trans (ENat.natCast_le_natCast.mpr h) hj

theorem rk_pred {i : ℕ} {R : ℕ∞} (h : ((i + 1 : ℕ) : ℕ∞) ≤ R) : (i : ℕ∞) ≤ R :=
  rk_mono (Nat.le_succ i) h

theorem rk_add_left {i k : ℕ} {R : ℕ∞} (h : ((i + k : ℕ) : ℕ∞) ≤ R) : (i : ℕ∞) ≤ R :=
  rk_mono (Nat.le_add_right i k) h

theorem rk_top (i : ℕ) : (i : ℕ∞) ≤ ⊤ := le_top

def relN {m : ℕ} (Rel : ℕ → Set (Wd m)) (i : ℕ) : Subgroup (FreeGroup (Fin m)) :=
  Subgroup.normalClosure (FreeGroup.mk '' {w | ∃ j, j ≤ i ∧ w ∈ Rel j})

def FreeMod {m : ℕ} (n : ℕ) (Rel : ℕ → Set (Wd m)) (α i : ℕ) (A : Wd m) : Prop :=
  FreeGroup.IsReduced A ∧ ∀ a : Wd m, Primitive a →
    (∀ j, 1 ≤ j → j ≤ i → (List.replicate n a).flatten ∉ Rel j) →
    ¬ (List.replicate α a).flatten <:+: A

def CanTriAt {m : ℕ} (n τ : ℕ) (Rel : ℕ → Set (Wd m)) (i k : ℕ) (D₁ D₂ D₃ : Wd m) : Prop :=
  FreeMod n Rel τ k D₁ ∧ FreeMod n Rel τ k D₂ ∧ FreeMod n Rel τ k D₃ ∧
    FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ relN Rel i

structure Dec10 (m : ℕ) where
  A' : Wd m
  D₁ : Wd m
  D₂ : Wd m
  D₃ : Wd m
  B' : Wd m
  X : Wd m

def Dec10.Holds {m : ℕ} (d : Dec10 m) (n τ δ : ℕ) (Rel : ℕ → Set (Wd m))
    (c : Wd m → Wd m) (i : ℕ) (A B : Wd m) : Prop :=
  CanTriAt n τ Rel i (i + δ) d.D₁ d.D₂ d.D₃ ∧ A = d.A' ++ d.D₁ ++ d.X ∧
    B = FreeGroup.invRev d.X ++ d.D₂ ++ d.B' ∧
    FreeGroup.reduce (A ++ B) = (d.A' ++ d.D₁) ++ (d.D₂ ++ d.B') ∧
    c (A ++ B) = d.A' ++ d.D₃ ++ d.B'

def Dec10.Refines {m : ℕ} (d e : Dec10 m) : Prop :=
  d.A' <+: e.A' ∧ d.B' <:+ e.B' ∧ (d.D₁ = e.D₁ → d.D₂ = e.D₂ → d.D₃ = e.D₃)

structure Tower (m n τ δ : ℕ) (R : ℕ∞) where
  Rel : ℕ → Set (Wd m)
  Can : ℕ → Set (Wd m)
  can : ℕ → Wd m → Wd m
  can_zero : ∀ A, can 0 A = FreeGroup.reduce A
  can_succ : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ A, can (i + 1) A = can (i + 1) (can i A)
  ih1_zero : Can 0 = Set.range (can 0)
  ih1 : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → Can (i + 1) = can (i + 1) '' Can i
  ih2 : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → Can (i + 1) ⊆ Can i
  ih3_zero : Rel 0 = {[]}
  ih3_pow : ∀ i : ℕ, (i : ℕ∞) ≤ R → 1 ≤ i → ∀ w ∈ Rel i, ∃ a : Wd m, Primitive a ∧
    FreeGroup.IsReduced (a ++ a) ∧ w = (List.replicate n a).flatten
  ih3_shift : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ w ∈ Rel i, ∀ k, w.rotate k ∈ Rel i
  ih3_inv : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ w ∈ Rel i, FreeGroup.invRev w ∈ Rel i
  ih3_disj : ∀ i j : ℕ, (i : ℕ∞) ≤ R → (j : ℕ∞) ≤ R → i ≠ j → Disjoint (Rel i) (Rel j)
  ih4 : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ A, A ∈ Can i →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ Rel (i + 1) → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ Can (i + 1)
  ih6 : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ A, A ∈ Can i → can i A = A
  ih8 : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ A B,
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN Rel i ↔ can i A = can i B
  dec : ℕ → Wd m → Wd m → Dec10 m
  ih10 : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ A B, A ∈ Can i → B ∈ Can i →
    (dec i A B).Holds n τ δ Rel (can i) i A B
  ih10_succ : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ A B, A ∈ Can (i + 1) → B ∈ Can (i + 1) →
    (dec (i + 1) A B).Refines (dec i A B)

namespace Tower

variable {m n τ δ : ℕ} {R : ℕ∞}

def restrict (T : Tower m n τ δ R) {R' : ℕ∞} (h : R' ≤ R) : Tower m n τ δ R' where
  Rel := T.Rel
  Can := T.Can
  can := T.can
  can_zero := T.can_zero
  can_succ := fun i hi => T.can_succ i (hi.trans h)
  ih1_zero := T.ih1_zero
  ih1 := fun i hi => T.ih1 i (hi.trans h)
  ih2 := fun i hi => T.ih2 i (hi.trans h)
  ih3_zero := T.ih3_zero
  ih3_pow := fun i hi => T.ih3_pow i (hi.trans h)
  ih3_shift := fun i hi => T.ih3_shift i (hi.trans h)
  ih3_inv := fun i hi => T.ih3_inv i (hi.trans h)
  ih3_disj := fun i j hi hj => T.ih3_disj i j (hi.trans h) (hj.trans h)
  ih4 := fun i hi => T.ih4 i (hi.trans h)
  ih6 := fun i hi => T.ih6 i (hi.trans h)
  ih8 := fun i hi => T.ih8 i (hi.trans h)
  dec := T.dec
  ih10 := fun i hi => T.ih10 i (hi.trans h)
  ih10_succ := fun i hi => T.ih10_succ i (hi.trans h)

def N (T : Tower m n τ δ R) (i : ℕ) : Subgroup (FreeGroup (Fin m)) := relN T.Rel i

instance (T : Tower m n τ δ R) (i : ℕ) : (T.N i).Normal := by
  unfold Tower.N relN
  infer_instance

theorem N_mono (T : Tower m n τ δ R) {i j : ℕ} (h : i ≤ j) : T.N i ≤ T.N j := by
  apply Subgroup.normalClosure_mono
  apply Set.image_mono
  rintro w ⟨k, hk, hw⟩
  exact ⟨k, hk.trans h, hw⟩

def K (T : Tower m n τ δ R) : Subgroup (FreeGroup (Fin m)) where
  carrier := {x | ∃ r, x ∈ T.N r}
  mul_mem' := by
    rintro x y ⟨r, hx⟩ ⟨s, hy⟩
    exact ⟨max r s, mul_mem (T.N_mono (Nat.le_max_left r s) hx)
      (T.N_mono (Nat.le_max_right r s) hy)⟩
  one_mem' := ⟨0, one_mem _⟩
  inv_mem' := by
    rintro x ⟨r, hx⟩
    exact ⟨r, inv_mem hx⟩

instance (T : Tower m n τ δ R) : (T.K).Normal :=
  ⟨fun x hx g => by
    obtain ⟨r, hr⟩ := hx
    exact ⟨r, Subgroup.Normal.conj_mem inferInstance x hr g⟩⟩

def Tri (T : Tower m n τ δ R) (i : ℕ) (D₁ D₂ D₃ : Wd m) : Prop :=
  CanTriAt n τ T.Rel i (i + δ) D₁ D₂ D₃

def IH3At (T : Tower m n τ δ R) (r : ℕ) : Prop :=
  (∀ w ∈ T.Rel r, ∃ a : Wd m, Primitive a ∧ FreeGroup.IsReduced (a ++ a) ∧
      w = (List.replicate n a).flatten) ∧
    (∀ w ∈ T.Rel r, ∀ k, w.rotate k ∈ T.Rel r) ∧
    (∀ w ∈ T.Rel r, FreeGroup.invRev w ∈ T.Rel r) ∧
    (∀ j, j < r → Disjoint (T.Rel j) (T.Rel r))

theorem ih3At (T : Tower m n τ δ R) {r : ℕ} (hr : 1 ≤ r) (hR : (r : ℕ∞) ≤ R) : T.IH3At r :=
  ⟨T.ih3_pow r hR hr, T.ih3_shift r hR, T.ih3_inv r hR,
    fun j hj => T.ih3_disj j r (rk_mono (Nat.le_of_lt hj) hR) hR (Nat.ne_of_lt hj)⟩

theorem can_mem (T : Tower m n τ δ R) : ∀ i : ℕ, (i : ℕ∞) ≤ R → ∀ A, T.can i A ∈ T.Can i := by
  intro i
  induction i with
  | zero =>
    intro _ A
    rw [T.ih1_zero]
    exact ⟨A, rfl⟩
  | succ i ih =>
    intro hi A
    rw [T.can_succ i hi, T.ih1 i hi]
    exact ⟨T.can i A, ih (rk_pred hi) A, rfl⟩

theorem can_can (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A : Wd m) :
    T.can i (T.can i A) = T.can i A :=
  T.ih6 i hi _ (T.can_mem i hi A)

theorem can_equiv (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A : Wd m) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk (T.can i A) ∈ T.N i :=
  (T.ih8 i hi A (T.can i A)).mpr (T.can_can hi A).symm

theorem can_mono_mem (T : Tower m n τ δ R) {A : Wd m} {i j : ℕ} (h : i ≤ j)
    (hj : (j : ℕ∞) ≤ R) (hA : A ∈ T.Can j) : A ∈ T.Can i := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
    exact hA
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h1 | h1
    · exact ih (by omega) (rk_pred hj) (T.ih2 j hj hA)
    · have e : i = j + 1 := by omega
      rw [e]
      exact hA

theorem can_append_left (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) (A B : Wd m) :
    T.can i (T.can i A ++ B) = T.can i (A ++ B) := by
  apply (T.ih8 i hi _ _).mp
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have h := T.can_equiv hi A
  have h2 : (FreeGroup.mk (T.can i A) * FreeGroup.mk B)⁻¹ * (FreeGroup.mk A * FreeGroup.mk B) =
      (FreeGroup.mk B)⁻¹ * ((FreeGroup.mk A)⁻¹ * FreeGroup.mk (T.can i A))⁻¹ *
        (FreeGroup.mk B)⁻¹⁻¹ := by
    group
  rw [h2]
  exact Subgroup.Normal.conj_mem inferInstance _ (inv_mem h) _

theorem ih10_exists (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A B : Wd m}
    (hA : A ∈ T.Can i) (hB : B ∈ T.Can i) :
    ∃ A' D₁ D₂ D₃ B' X : Wd m, T.Tri i D₁ D₂ D₃ ∧ A = A' ++ D₁ ++ X ∧
      B = FreeGroup.invRev X ++ D₂ ++ B' ∧
      FreeGroup.reduce (A ++ B) = (A' ++ D₁) ++ (D₂ ++ B') ∧
      T.can i (A ++ B) = A' ++ D₃ ++ B' :=
  ⟨_, _, _, _, _, _, T.ih10 i hi A B hA hB⟩

end Tower

theorem Dec10.length_X {m n τ δ : ℕ} {Rel : ℕ → Set (Wd m)} {c : Wd m → Wd m} {i : ℕ}
    {A B : Wd m} {d : Dec10 m} (h : d.Holds n τ δ Rel c i A B) :
    2 * d.X.length + (FreeGroup.reduce (A ++ B)).length = A.length + B.length := by
  obtain ⟨-, hAe, hBe, hred, -⟩ := h
  have h1 := congrArg List.length hAe
  have h2 := congrArg List.length hBe
  have h3 := congrArg List.length hred
  simp only [List.length_append, FreeGroup.invRev_length] at h1 h2 h3
  omega

namespace Tower

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem fracPower_cube {α : Type*} {a u : List α} (ha : 0 < a.length) (hf : FracPower a u)
    (hu : 3 * a.length ≤ u.length) : ∃ d : List α, d ≠ [] ∧ (d ++ d ++ d) <:+: u := by
  obtain ⟨r, hr⟩ := hf.letters
  obtain ⟨d, hd⟩ : ∃ d, d = a.rotate r := ⟨_, rfl⟩
  have hl' : d.length = a.length := by rw [hd, List.length_rotate]
  obtain ⟨w, hw⟩ : ∃ w, w = u.take (3 * a.length) := ⟨_, rfl⟩
  have hwl : w.length = 3 * a.length := by
    rw [hw, List.length_take]
    omega
  have hpre : w <+: (List.replicate w.length d).flatten := by
    refine prefix_pow_of_letters (by rw [hl']; exact ha) (fun i hi => ?_)
    have h3 := hr i (by omega)
    have h4 : w[i]? = u[i]? := by
      rw [hw]
      exact getElem?_take_lt u (by omega) hu
    rw [h4, h3, hd, pw_rotate ha]
  have hp1 : (List.replicate 3 d).flatten <+: (List.replicate w.length d).flatten := by
    obtain ⟨e, he⟩ : ∃ e, w.length = 3 + e := ⟨w.length - 3, by omega⟩
    rw [he, flatten_replicate_add 3 e]
    exact List.prefix_append _ _
  have hlen : w.length = (List.replicate 3 d).flatten.length := by
    rw [length_flatten_replicate, hl', hwl]
  have hw3 : w = (List.replicate 3 d).flatten :=
    (List.prefix_of_prefix_length_le hpre hp1 (Nat.le_of_eq hlen)).eq_of_length hlen
  refine ⟨d, ?_, ?_⟩
  · intro e
    rw [e] at hl'
    simp only [List.length_nil] at hl'
    omega
  · have e3 : d ++ d ++ d = (List.replicate 3 d).flatten := by
      simp [List.replicate_succ]
    have i1 : w <:+: u := by
      rw [hw]
      exact (List.take_prefix _ _).isInfix
    rw [e3, ← hw3]
    exact i1

theorem mem_can_of_cubeFree (T : Tower m n τ δ R) (hn : 10 * τ + 10 ≤ n) {A : Wd m}
    (hr : FreeGroup.IsReduced A) (hc : CubeFree A) : ∀ i : ℕ, (i : ℕ∞) ≤ R → A ∈ T.Can i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [T.ih1_zero]
    exact ⟨A, by rw [T.can_zero, hr.reduce_eq]⟩
  | succ i ih =>
    intro hi
    apply T.ih4 i hi A (ih (rk_pred hi))
    intro a u _ hf hu
    by_cases ha : a.length = 0
    · obtain ⟨k, hk⟩ := hf
      have h1 := hk.length_le
      rw [length_flatten_replicate, ha] at h1
      rw [ha]
      omega
    · by_contra hcon
      have h1 : (10 * τ + 10) * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hn
      have e1 : (10 * τ + 10) * a.length = (10 * τ + 4) * a.length + 6 * a.length := by ring
      obtain ⟨d, hd, hd3⟩ := fracPower_cube (by omega) hf (by omega)
      exact hc d hd (hd3.trans hu)

def posWord (hm : 2 ≤ m) (w : List Bool) : Wd m :=
  w.map (fun b => ((if b then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩), true))

theorem posWord_injective (hm : 2 ≤ m) : Function.Injective (posWord (m := m) hm) := by
  apply List.map_injective_iff.mpr
  intro b c h
  have h1 := congrArg (fun p : Fin m × Bool => p.1.val) h
  cases b <;> cases c <;> simp at h1 <;> rfl

theorem posWord_isReduced (hm : 2 ≤ m) (w : List Bool) :
    FreeGroup.IsReduced (posWord (m := m) hm w) := by
  induction w with
  | nil => exact FreeGroup.IsReduced.nil
  | cons b w ih =>
    cases w with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons c w =>
      have e : posWord (m := m) hm (b :: c :: w) =
          ((if b then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩), true) ::
            ((if c then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩), true) ::
              posWord (m := m) hm w := rfl
      rw [e, FreeGroup.isReduced_cons_cons]
      exact ⟨fun _ => rfl, ih⟩

theorem posWord_cubeFree (hm : 2 ≤ m) {w : List Bool} (h : CubeFree w) :
    CubeFree (posWord (m := m) hm w) := by
  rintro u hu ⟨s, t, hst⟩
  have h1 : List.map (fun b => ((if b then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩), true)) w =
      s ++ (u ++ u ++ u) ++ t := hst.symm
  obtain ⟨w₁, t', hw, hw₁, -⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨s', w₂, hw', -, hw₂⟩ := List.map_eq_append_iff.mp hw₁
  obtain ⟨w₃, u₃, hw'', hw₃, hu₃⟩ := List.map_eq_append_iff.mp hw₂
  obtain ⟨u₁, u₂, hw''', hu₁, hu₂⟩ := List.map_eq_append_iff.mp hw₃
  have inj := posWord_injective (m := m) hm
  have e12 : u₁ = u₂ := inj (hu₁.trans hu₂.symm)
  have eUpper : u₁ = u₃ := inj (hu₁.trans hu₃.symm)
  have hne : u₁ ≠ [] := by
    intro e
    rw [e] at hu₁
    exact hu (by simpa using hu₁.symm)
  apply h u₁ hne
  refine ⟨s', t', ?_⟩
  rw [hw, hw', hw'', hw''', ← e12, ← eUpper]

theorem infinite_burnside (T : Tower m n τ δ ⊤) (hm : 2 ≤ m) (hn : 10 * τ + 10 ≤ n)
    (h86 : ∀ w : FreeGroup (Fin m), ∃ r, w ^ n ∈ T.N r) : Infinite (Burnside m n) := by
  apply Infinite.of_injective
    (fun k : ℕ => (QuotientGroup.mk (FreeGroup.mk (posWord (m := m) hm (tmWord k))) :
      Burnside m n))
  intro k l h
  have h1 : (FreeGroup.mk (posWord (m := m) hm (tmWord k)))⁻¹ *
      FreeGroup.mk (posWord (m := m) hm (tmWord l)) ∈ Subgroup.normalClosure (powers m n) :=
    QuotientGroup.eq.mp h
  have hle : Subgroup.normalClosure (powers m n) ≤ T.K := by
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨x, rfl⟩
    exact h86 x
  obtain ⟨r, hr⟩ := hle h1
  have h2 := (T.ih8 r le_top _ _).mp hr
  have hk := T.mem_can_of_cubeFree hn (posWord_isReduced hm (tmWord k))
    (posWord_cubeFree hm (tmWord_cubeFree k)) r le_top
  have hl := T.mem_can_of_cubeFree hn (posWord_isReduced hm (tmWord l))
    (posWord_cubeFree hm (tmWord_cubeFree l)) r le_top
  rw [T.ih6 r le_top _ hk, T.ih6 r le_top _ hl] at h2
  have h3 := posWord_injective hm h2
  have h4 := congrArg List.length h3
  simpa [tmWord_length] using h4

end Tower

end BurnsideOdd
