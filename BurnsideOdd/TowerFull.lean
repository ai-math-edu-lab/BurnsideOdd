import BurnsideOdd.TowerLimit
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

def CycRed {m : ℕ} (A : Wd m) : Prop := FreeGroup.IsReduced (A ++ A)

def FreeOf {m : ℕ} (n : ℕ) (Rel : ℕ → Set (Wd m)) (α i : ℕ) (A : Wd m) : Prop :=
  FreeGroup.IsReduced A ∧ ∀ a : Wd m, (List.replicate n a).flatten ∈ Rel i →
    ¬ (List.replicate α a).flatten <:+: A

def CycContains {m : ℕ} (w A : Wd m) : Prop := ∃ k : ℕ, A <:+: w.rotate k

theorem cycRed_of_isCyclicallyReduced {A : Wd m} (h : FreeGroup.IsCyclicallyReduced A) :
    CycRed A := by
  have h2 := h.flatten_replicate 2
  have e : (List.replicate 2 A).flatten = A ++ A := by simp [List.replicate_succ]
  rw [e] at h2
  exact h2.isReduced

structure TowerFull (m n τ δ : ℕ) (R : ℕ∞) extends Tower m n τ δ R where
  ih5 : ∀ (i j : ℕ), (j : ℕ∞) ≤ R → ∀ (x y c : Wd m), 1 ≤ i → i ≤ j →
    (List.replicate n x).flatten ∈ Rel i → (List.replicate n y).flatten ∈ Rel j →
    c <+: (List.replicate n x).flatten → c <+: (List.replicate n y).flatten →
    (i < j → c.length < 2 * y.length) ∧
      (i = j → x ≠ y → x.length ≤ y.length →
        c.length < min ((τ + 1) * x.length) (2 * y.length))
  ih7 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A : Wd m),
    can i (FreeGroup.invRev A) = FreeGroup.invRev (can i A)
  ih9 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A u : Wd m), A ∈ Can i → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN Rel i
  ih11 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ i → (List.replicate n A).flatten ∉ Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ Can i →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ Can i →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ Can i
  ih12 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A A₁ : Wd m), A ∈ Can i → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ Rel i (i + δ) D₁ [] D₃ ∧ A₁ = A₁' ++ D₁ ∧
      can i A₁ = A₁' ++ D₃
  ih13 : ∀ (i : ℕ), (i : ℕ∞) ≤ R → ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN Rel i →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → can i (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN Rel i

namespace Tower

def Cycl (T : Tower m n τ δ R) : ℕ → Set (Wd m)
  | 0 => {A | CycRed A}
  | (i + 1) => {A | CycRed A ∧ (∃ B ∈ T.Can (i + 1), (List.replicate τ A).flatten <:+: B) ∧
      ∃ (A₁ : Wd m) (K : ℕ), 1 ≤ K ∧ Primitive A₁ ∧ A = (List.replicate K A₁).flatten ∧
        ∀ j, j ≤ i + 1 → (List.replicate n A₁).flatten ∉ T.Rel j}

def RelSpecAt (T : Tower m n τ δ R) (r : ℕ) : Prop :=
  (r = 1 → T.Rel 1 = {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.Cycl 0 ∧
      x.length = 1}) ∧
  (r = 2 → T.Rel 2 = {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧ w ∈ T.Cycl 1 ∧
      Primitive x ∧ 1 < x.length ∧
      ∀ a : Wd m, CycRed a → a ≠ [] → ¬ CycContains x (List.replicate τ a).flatten}) ∧
  (3 ≤ r → T.Rel r = {w | ∃ x : Wd m, w = (List.replicate n x).flatten ∧
      w ∈ T.Cycl (r - 1) ∧ Primitive x ∧
      ∀ a : Wd m, CycRed a → Primitive a → CycContains x (List.replicate τ a).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ r - 1 ∧ (List.replicate n a).flatten ∈ T.Rel j})

def RelSpecUpTo (T : Tower m n τ δ R) (r : ℕ) : Prop := ∀ j, j ≤ r → T.RelSpecAt j

def RelSpec (T : Tower m n τ δ R) : Prop := ∀ r, T.RelSpecAt r

def Prop86 (T : Tower m n τ δ R) : Prop :=
  ∀ w : FreeGroup (Fin m), ∃ r, w ^ n ∈ T.N r

def Prop86Lit (T : Tower m n τ δ R) : Prop :=
  ∀ X W : Wd m, X ++ W ++ FreeGroup.invRev X ∈ T.Can 0 → CycRed W →
    ∃ r, FreeGroup.mk W ^ n ∈ T.N r

def Lemma85 (T : Tower m n τ δ R) : Prop :=
  ∀ a : Wd m, Primitive a →
    (∀ i, ∃ A ∈ T.Can i, (List.replicate τ a).flatten <:+: A) →
    ∃ r, (List.replicate n a).flatten ∈ T.Rel r

theorem mem_can_zero_of_isReduced (T : Tower m n τ δ R) {A : Wd m} (h : FreeGroup.IsReduced A) :
    A ∈ T.Can 0 := by
  rw [T.ih1_zero]
  exact ⟨A, by rw [T.can_zero]; exact h.reduce_eq⟩

theorem prop86_of_lit (T : Tower m n τ δ R) (h : T.Prop86Lit) : T.Prop86 := by
  classical
  intro w
  obtain ⟨X, hX⟩ : ∃ X : Wd m, X = FreeGroup.reduceCyclically.conjugator w.toWord :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Wd m, W = FreeGroup.reduceCyclically w.toWord := ⟨_, rfl⟩
  have eq : X ++ W ++ FreeGroup.invRev X = w.toWord := by
    rw [hX, hW]
    exact FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically _
  have hred : FreeGroup.IsReduced (X ++ W ++ FreeGroup.invRev X) := by
    rw [eq]
    exact FreeGroup.isReduced_toWord
  have hcyc : CycRed W := by
    rw [hW]
    exact cycRed_of_isCyclicallyReduced
      (FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord)
  obtain ⟨r, hr⟩ := h X W (T.mem_can_zero_of_isReduced hred) hcyc
  refine ⟨r, ?_⟩
  have e : FreeGroup.mk X * FreeGroup.mk W * (FreeGroup.mk X)⁻¹ = w := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, eq, FreeGroup.mk_toWord]
  have e' : w ^ n = FreeGroup.mk X * FreeGroup.mk W ^ n * (FreeGroup.mk X)⁻¹ := by
    rw [← conj_pow, e]
  rw [e']
  exact Subgroup.Normal.conj_mem inferInstance _ hr _

end Tower

namespace TowerFull

def IH12Suffix (T : TowerFull m n τ δ R) : Prop :=
  ∀ (i : ℕ), ((i + δ : ℕ) : ℕ∞) ≤ R → ∀ (A A₂ : Wd m), A ∈ T.Can i → A₂ <:+ A →
    ∃ A₂' E₂ E₃ : Wd m, T.toTower.Tri i [] E₂ E₃ ∧ A₂ = E₂ ++ A₂' ∧
      T.can i A₂ = E₃ ++ A₂'

def Lemma724 (T : TowerFull m n τ δ R) : Prop :=
  ∀ (i : ℕ), ((i + 1 : ℕ) : ℕ∞) ≤ R → ∀ (X W : Wd m),
    X ++ W ++ FreeGroup.invRev X ∈ T.Can i → CycRed W →
    FreeOf n T.Rel (3 * τ) (i + 1) W → FreeGroup.mk W ^ n ∉ relN T.Rel (i + 1) →
    ∀ (γ : ℕ) (Tw S At : Wd m),
      (∀ K, γ ≤ K → T.can i (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
        Tw ++ (List.replicate (K - γ) At).flatten ++ S) →
      (∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk (X ++ W ++ FreeGroup.invRev X) * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
          relN T.Rel i) →
      (∀ N, 1 ≤ N → FreeOf n T.Rel (11 * τ + 1) (i + 1) (List.replicate N At).flatten) ∧
        ∃ (γ' : ℕ) (Tw' S' : Wd m), ∀ K, γ' ≤ K →
          T.can (i + 1) (List.replicate K (X ++ W ++ FreeGroup.invRev X)).flatten =
            Tw' ++ (List.replicate (K - γ') At).flatten ++ S'

def restrict (T : TowerFull m n τ δ R) {R' : ℕ∞} (h : R' ≤ R) : TowerFull m n τ δ R' :=
  { T.toTower.restrict h with
    ih5 := fun i j hj => T.ih5 i j (hj.trans h)
    ih7 := fun i hi => T.ih7 i (hi.trans h)
    ih9 := fun i hi => T.ih9 i (hi.trans h)
    ih11 := fun i hi => T.ih11 i (hi.trans h)
    ih12 := fun i hi => T.ih12 i (hi.trans h)
    ih13 := fun i hi => T.ih13 i (hi.trans h) }

theorem invRev_mem_can (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A : Wd m}
    (h : A ∈ T.Can i) : FreeGroup.invRev A ∈ T.Can i := by
  have h1 := T.toTower.can_mem i hi (FreeGroup.invRev A)
  rw [T.ih7 i hi, T.ih6 i hi A h] at h1
  exact h1

theorem pow_mem_can (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {A L Rw : Wd m}
    (hA : Primitive A)
    (hc : CycRed A) (hrel : ∀ j, j ≤ i → (List.replicate n A).flatten ∉ T.Rel j)
    (h : L ++ (List.replicate τ A).flatten ++ Rw ∈ T.Can i) {N : ℕ} (hN : τ ≤ N) :
    L ++ (List.replicate N A).flatten ++ Rw ∈ T.Can i :=
  T.ih11 i hi A L Rw L Rw hA hc hrel h h N hN

end TowerFull

end BurnsideOdd
