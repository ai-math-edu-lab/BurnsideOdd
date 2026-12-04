import BurnsideOdd.Section41
import BurnsideOdd.Section44b
import BurnsideOdd.Section72

namespace BurnsideOdd

namespace Ind

variable {m n τ : ℕ}

theorem relN_congr {R1 R2 : ℕ → Set (Wd m)} {i : ℕ} (h : ∀ j, j ≤ i → R1 j = R2 j) :
    relN R1 i = relN R2 i := by
  have e : {w | ∃ j, j ≤ i ∧ w ∈ R1 j} = {w | ∃ j, j ≤ i ∧ w ∈ R2 j} := by
    ext w
    constructor
    · rintro ⟨j, hj, hw⟩
      refine ⟨j, hj, ?_⟩
      rw [← h j hj]
      exact hw
    · rintro ⟨j, hj, hw⟩
      refine ⟨j, hj, ?_⟩
      rw [h j hj]
      exact hw
  unfold relN
  rw [e]

theorem freeMod_congr {R1 R2 : ℕ → Set (Wd m)} {α k : ℕ} (h : ∀ j, j ≤ k → R1 j = R2 j)
    (A : Wd m) : FreeMod n R1 α k A ↔ FreeMod n R2 α k A := by
  constructor
  · rintro ⟨hr, hf⟩
    refine ⟨hr, fun a ha hn => hf a ha (fun j h1 h2 => ?_)⟩
    rw [h j h2]
    exact hn j h1 h2
  · rintro ⟨hr, hf⟩
    refine ⟨hr, fun a ha hn => hf a ha (fun j h1 h2 => ?_)⟩
    rw [← h j h2]
    exact hn j h1 h2

theorem canTriAt_congr {R1 R2 : ℕ → Set (Wd m)} {i k : ℕ} (hi : ∀ j, j ≤ i → R1 j = R2 j)
    (hk : ∀ j, j ≤ k → R1 j = R2 j) (D₁ D₂ D₃ : Wd m) :
    CanTriAt n τ R1 i k D₁ D₂ D₃ ↔ CanTriAt n τ R2 i k D₁ D₂ D₃ := by
  unfold CanTriAt
  rw [freeMod_congr hk, freeMod_congr hk, freeMod_congr hk, relN_congr hi]

theorem holds_congr {R1 R2 : ℕ → Set (Wd m)} {δ i : ℕ} (h : ∀ j, j ≤ i + δ → R1 j = R2 j)
    (d : Dec10 m) (c : Wd m → Wd m) (A B : Wd m) :
    d.Holds n τ δ R1 c i A B ↔ d.Holds n τ δ R2 c i A B := by
  unfold Dec10.Holds
  rw [canTriAt_congr (fun j hj => h j (by omega)) h]

theorem cycl_congr {δ δ' : ℕ} {R R' : ℕ∞} (T : Tower m n τ δ R) (T' : Tower m n τ δ' R')
    {i : ℕ} (hRel : ∀ j, j ≤ i → T.Rel j = T'.Rel j) (hCan : T.Can i = T'.Can i) :
    T.Cycl i = T'.Cycl i := by
  cases i with
  | zero => rfl
  | succ i =>
    ext A
    rw [T.mem_cycl_succ i A, T'.mem_cycl_succ i A, hCan]
    constructor
    · rintro ⟨h1, h2, A₁, K, hK, hp, hA, hr⟩
      refine ⟨h1, h2, A₁, K, hK, hp, hA, fun j hj => ?_⟩
      rw [← hRel j hj]
      exact hr j hj
    · rintro ⟨h1, h2, A₁, K, hK, hp, hA, hr⟩
      refine ⟨h1, h2, A₁, K, hK, hp, hA, fun j hj => ?_⟩
      rw [hRel j hj]
      exact hr j hj

theorem relSpecAt_congr_imp {δ δ' : ℕ} {R R' : ℕ∞} (T : Tower m n τ δ R)
    (T' : Tower m n τ δ' R') {r : ℕ} (hRel : ∀ j, j ≤ r → T.Rel j = T'.Rel j)
    (hCan : ∀ j, j ≤ r → T.Can j = T'.Can j) (h : T.RelSpecAt r) : T'.RelSpecAt r := by
  have hCyc : ∀ i, i ≤ r → T.Cycl i = T'.Cycl i := fun i hi =>
    cycl_congr T T' (fun j hj => hRel j (by omega)) (hCan i hi)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · subst e
    rw [← hRel 1 le_rfl, h1 rfl, hCyc 0 (by omega)]
  · subst e
    rw [← hRel 2 le_rfl, h2 rfl, hCyc 1 (by omega)]
  · rw [← hRel r le_rfl, h3 e, hCyc (r - 1) (by omega)]
    ext w
    constructor
    · rintro ⟨x, hw, hc, hp, ha⟩
      refine ⟨x, hw, hc, hp, fun a h1 h2 h3 => ?_⟩
      obtain ⟨j, hj1, hj2, hj⟩ := ha a h1 h2 h3
      refine ⟨j, hj1, hj2, ?_⟩
      rw [← hRel j (by omega)]
      exact hj
    · rintro ⟨x, hw, hc, hp, ha⟩
      refine ⟨x, hw, hc, hp, fun a h1 h2 h3 => ?_⟩
      obtain ⟨j, hj1, hj2, hj⟩ := ha a h1 h2 h3
      refine ⟨j, hj1, hj2, ?_⟩
      rw [hRel j (by omega)]
      exact hj

theorem relSpecAt_congr {δ δ' : ℕ} {R R' : ℕ∞} (T : Tower m n τ δ R)
    (T' : Tower m n τ δ' R') {r : ℕ} (hRel : ∀ j, j ≤ r → T.Rel j = T'.Rel j)
    (hCan : ∀ j, j ≤ r → T.Can j = T'.Can j) : T.RelSpecAt r ↔ T'.RelSpecAt r :=
  ⟨relSpecAt_congr_imp T T' hRel hCan,
    relSpecAt_congr_imp T' T (fun j hj => (hRel j hj).symm) (fun j hj => (hCan j hj).symm)⟩

theorem relSpecAt_zero {δ : ℕ} {R : ℕ∞} (T : Tower m n τ δ R) : T.RelSpecAt 0 :=
  ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

theorem relSpecUpTo_zero {δ : ℕ} {R : ℕ∞} (T : Tower m n τ δ R) : T.RelSpecUpTo 0 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  exact relSpecAt_zero T

end Ind

namespace Tower

variable {m n τ δ : ℕ}

def ExtendsBelow {R R' : ℕ∞} (T' : Tower m n τ δ R') (T : Tower m n τ δ R) (r : ℕ) : Prop :=
  ∀ i, i < r → T'.Rel i = T.Rel i ∧ T'.Can i = T.Can i ∧ T'.can i = T.can i ∧
    T'.dec i = T.dec i

namespace ExtendsBelow

variable {R R' R'' : ℕ∞}

theorem refl (T : Tower m n τ δ R) (r : ℕ) : T.ExtendsBelow T r :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

theorem trans {T'' : Tower m n τ δ R''} {T' : Tower m n τ δ R'} {T : Tower m n τ δ R}
    {r s : ℕ} (h1 : T''.ExtendsBelow T' r) (h2 : T'.ExtendsBelow T s) :
    T''.ExtendsBelow T (min r s) := fun i hi => by
  obtain ⟨a, b, c, d⟩ := h1 i (lt_of_lt_of_le hi (min_le_left r s))
  obtain ⟨a', b', c', d'⟩ := h2 i (lt_of_lt_of_le hi (min_le_right r s))
  exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

theorem rel_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.Rel i = T.Rel i := (h i hi).1

theorem can_set_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.Can i = T.Can i := (h i hi).2.1

theorem can_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.can i = T.can i := (h i hi).2.2.1

theorem dec_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.dec i = T.dec i := (h i hi).2.2.2

theorem tri_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i + δ < r) : T'.Tri i = T.Tri i := by
  funext D₁ D₂ D₃
  apply propext
  exact Ind.canTriAt_congr (fun j hj => h.rel_eq (by omega)) (fun j hj => h.rel_eq (by omega))
    D₁ D₂ D₃

theorem cycl_eq {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.Cycl i = T.Cycl i :=
  Ind.cycl_congr T' T (fun j hj => h.rel_eq (by omega)) (h.can_set_eq hi)

theorem relSpecAt_iff {T' : Tower m n τ δ R'} {T : Tower m n τ δ R} {r : ℕ}
    (h : T'.ExtendsBelow T r) {i : ℕ} (hi : i < r) : T'.RelSpecAt i ↔ T.RelSpecAt i :=
  Ind.relSpecAt_congr T' T (fun j hj => h.rel_eq (by omega))
    (fun j hj => h.can_set_eq (by omega))

end ExtendsBelow

end Tower

namespace TowerFull

variable {m n τ δ : ℕ}

def ExtendsBelow {R R' : ℕ∞} (T' : TowerFull m n τ δ R') (T : TowerFull m n τ δ R)
    (r : ℕ) : Prop :=
  T'.toTower.ExtendsBelow T.toTower r

theorem ExtendsBelow.refl {R : ℕ∞} (T : TowerFull m n τ δ R) (r : ℕ) : T.ExtendsBelow T r :=
  Tower.ExtendsBelow.refl _ r

theorem ExtendsBelow.trans {R R' R'' : ℕ∞} {T'' : TowerFull m n τ δ R''}
    {T' : TowerFull m n τ δ R'} {T : TowerFull m n τ δ R} {r s : ℕ}
    (h1 : T''.ExtendsBelow T' r) (h2 : T'.ExtendsBelow T s) : T''.ExtendsBelow T (min r s) :=
  Tower.ExtendsBelow.trans h1 h2

end TowerFull

namespace Ind

variable {m n τ : ℕ}

theorem zero_le_cast (R : ℕ∞) : ((0 : ℕ) : ℕ∞) ≤ R :=
  (bot_le : (⊥ : ℕ∞) ≤ R)

def build (R : ℕ∞) (Rel : ℕ → Set (Wd m)) (Can : ℕ → Set (Wd m))
    (can : ℕ → Wd m → Wd m) (dec : ℕ → Wd m → Wd m → Dec10 m)
    (S : ∀ k : ℕ, (k : ℕ∞) ≤ R → TowerFull m n τ 0 (k : ℕ∞))
    (hRel : ∀ k hk j, j ≤ k → (S k hk).Rel j = Rel j)
    (hCan : ∀ k hk j, j ≤ k → (S k hk).Can j = Can j)
    (hcan : ∀ k hk j, j ≤ k → (S k hk).can j = can j)
    (hdec : ∀ k hk j, j ≤ k → (S k hk).dec j = dec j) : TowerFull m n τ 0 R where
  Rel := Rel
  Can := Can
  can := can
  can_zero := fun A => by
    rw [← hcan 0 (zero_le_cast R) 0 le_rfl]
    exact (S 0 (zero_le_cast R)).can_zero A
  can_succ := fun i hi A => by
    rw [← hcan (i + 1) hi (i + 1) le_rfl, ← hcan (i + 1) hi i (by omega)]
    exact (S (i + 1) hi).can_succ i le_rfl A
  ih1_zero := by
    rw [← hCan 0 (zero_le_cast R) 0 le_rfl, ← hcan 0 (zero_le_cast R) 0 le_rfl]
    exact (S 0 (zero_le_cast R)).ih1_zero
  ih1 := fun i hi => by
    rw [← hCan (i + 1) hi (i + 1) le_rfl, ← hCan (i + 1) hi i (by omega),
      ← hcan (i + 1) hi (i + 1) le_rfl]
    exact (S (i + 1) hi).ih1 i le_rfl
  ih2 := fun i hi => by
    rw [← hCan (i + 1) hi (i + 1) le_rfl, ← hCan (i + 1) hi i (by omega)]
    exact (S (i + 1) hi).ih2 i le_rfl
  ih3_zero := by
    rw [← hRel 0 (zero_le_cast R) 0 le_rfl]
    exact (S 0 (zero_le_cast R)).ih3_zero
  ih3_pow := fun i hi hi1 => by
    rw [← hRel i hi i le_rfl]
    exact (S i hi).ih3_pow i le_rfl hi1
  ih3_shift := fun i hi => by
    rw [← hRel i hi i le_rfl]
    exact (S i hi).ih3_shift i le_rfl
  ih3_inv := fun i hi => by
    rw [← hRel i hi i le_rfl]
    exact (S i hi).ih3_inv i le_rfl
  ih3_disj := fun i j hi hj hne => by
    rcases le_total i j with h | h
    · rw [← hRel j hj i h, ← hRel j hj j le_rfl]
      exact (S j hj).ih3_disj i j (rk_mono h le_rfl) le_rfl hne
    · rw [← hRel i hi i le_rfl, ← hRel i hi j h]
      exact (S i hi).ih3_disj i j le_rfl (rk_mono h le_rfl) hne
  ih4 := fun i hi A hA hfrac => by
    rw [← hCan (i + 1) hi (i + 1) le_rfl]
    refine (S (i + 1) hi).ih4 i le_rfl A (by rw [hCan (i + 1) hi i (by omega)]; exact hA) ?_
    intro a u hrel hf hu
    refine hfrac a u ?_ hf hu
    rw [← hRel (i + 1) hi (i + 1) le_rfl]
    exact hrel
  ih6 := fun i hi A hA => by
    rw [← hcan i hi i le_rfl]
    exact (S i hi).ih6 i le_rfl A (by rw [hCan i hi i le_rfl]; exact hA)
  ih8 := fun i hi A B => by
    rw [← relN_congr (hRel i hi), ← hcan i hi i le_rfl]
    exact (S i hi).ih8 i le_rfl A B
  dec := dec
  ih10 := fun i hi A B hA hB => by
    have h := (S i hi).ih10 i le_rfl A B (by rw [hCan i hi i le_rfl]; exact hA)
      (by rw [hCan i hi i le_rfl]; exact hB)
    rw [hdec i hi i le_rfl, hcan i hi i le_rfl] at h
    exact (holds_congr (fun j hj => hRel i hi j (by omega)) _ _ _ _).mp h
  ih10_succ := fun i hi A B hA hB => by
    rw [← hdec (i + 1) hi (i + 1) le_rfl, ← hdec (i + 1) hi i (by omega)]
    exact (S (i + 1) hi).ih10_succ i le_rfl A B
      (by rw [hCan (i + 1) hi (i + 1) le_rfl]; exact hA)
      (by rw [hCan (i + 1) hi (i + 1) le_rfl]; exact hB)
  ih5 := fun i j hj x y c hi hij hx hy => by
    rw [← hRel j hj i hij] at hx
    rw [← hRel j hj j le_rfl] at hy
    exact (S j hj).ih5 i j le_rfl x y c hi hij hx hy
  ih7 := fun i hi A => by
    rw [← hcan i hi i le_rfl]
    exact (S i hi).ih7 i le_rfl A
  ih9 := fun i hi A u hA hu hne => by
    rw [← relN_congr (hRel i hi)]
    exact (S i hi).ih9 i le_rfl A u (by rw [hCan i hi i le_rfl]; exact hA) hu hne
  ih11 := fun i hi A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN => by
    rw [← hCan i hi i le_rfl] at h1 h2 ⊢
    refine (S i hi).ih11 i le_rfl A L₁ R₁ L₂ R₂ hp hc (fun j hj => ?_) h1 h2 N hN
    rw [hRel i hi j hj]
    exact hrel j hj
  ih12 := fun i hi A A₁ hA hpre => by
    obtain ⟨A₁', D₁, D₃, ht, he, hc⟩ :=
      (S i hi).ih12 i le_rfl A A₁ (by rw [hCan i hi i le_rfl]; exact hA) hpre
    refine ⟨A₁', D₁, D₃, ?_, he, ?_⟩
    · exact (canTriAt_congr (hRel i hi) (fun j hj => hRel i hi j (by omega)) _ _ _).mp ht
    · rw [← hcan i hi i le_rfl]
      exact hc
  ih13 := fun i hi A hA => by
    have e := relN_congr (hRel i hi)
    rw [← e] at hA
    rw [← e, ← hcan i hi i le_rfl]
    exact (S i hi).ih13 i le_rfl A hA

structure RankData (m : ℕ) where
  Rel : Set (Wd m)
  Can : Set (Wd m)
  can : Wd m → Wd m
  dec : Wd m → Wd m → Dec10 m

theorem cast_le_succ_cases {i k : ℕ} (h : (i : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞)) :
    (i : ℕ∞) ≤ (k : ℕ∞) ∨ i = k + 1 := by
  have h' := ENat.natCast_le_natCast.mp h
  rcases Nat.lt_or_ge i (k + 1) with h1 | h1
  · left
    exact ENat.natCast_le_natCast.mpr (by omega)
  · right
    omega

theorem cast_le_cast {i k : ℕ} (h : (i : ℕ∞) ≤ (k : ℕ∞)) : i ≤ k :=
  ENat.natCast_le_natCast.mp h

variable {k : ℕ}

def setData (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : TowerFull m n τ 0 (k : ℕ∞) :=
  build (k : ℕ∞) (fun j => if j = k + 1 then D.Rel else T.Rel j)
    (fun j => if j = k + 1 then D.Can else T.Can j)
    (fun j => if j = k + 1 then D.can else T.can j)
    (fun j => if j = k + 1 then D.dec else T.dec j)
    (fun j hj => T.restrict hj)
    (fun j hj i hi => by
      have := cast_le_cast hj
      show T.Rel i = _
      exact (ite_eq_right (by omega)).symm)
    (fun j hj i hi => by
      have := cast_le_cast hj
      show T.Can i = _
      exact (ite_eq_right (by omega)).symm)
    (fun j hj i hi => by
      have := cast_le_cast hj
      show T.can i = _
      exact (ite_eq_right (by omega)).symm)
    (fun j hj i hi => by
      have := cast_le_cast hj
      show T.dec i = _
      exact (ite_eq_right (by omega)).symm)

section SetData

variable (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)

theorem setData_rel_succ : (setData T D).Rel (k + 1) = D.Rel := ite_eq_left rfl
theorem setData_Can_succ : (setData T D).Can (k + 1) = D.Can := ite_eq_left rfl
theorem setData_can_succ : (setData T D).can (k + 1) = D.can := ite_eq_left rfl
theorem setData_dec_succ : (setData T D).dec (k + 1) = D.dec := ite_eq_left rfl

theorem setData_rel_of_le {j : ℕ} (h : j ≤ k) : (setData T D).Rel j = T.Rel j :=
  ite_eq_right (by omega)
theorem setData_Can_of_le {j : ℕ} (h : j ≤ k) : (setData T D).Can j = T.Can j :=
  ite_eq_right (by omega)
theorem setData_can_of_le {j : ℕ} (h : j ≤ k) : (setData T D).can j = T.can j :=
  ite_eq_right (by omega)
theorem setData_dec_of_le {j : ℕ} (h : j ≤ k) : (setData T D).dec j = T.dec j :=
  ite_eq_right (by omega)

theorem setData_extends : (setData T D).ExtendsBelow T (k + 1) := fun j hj =>
  ⟨setData_rel_of_le T D (by omega), setData_Can_of_le T D (by omega),
    setData_can_of_le T D (by omega), setData_dec_of_le T D (by omega)⟩

end SetData

structure RankStep (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m) : Prop where
  relSpec : (setData T D).toTower.RelSpecAt (k + 1)
  can_ext : ∀ A, D.can A = D.can (T.can k A)
  ih1 : D.Can = D.can '' T.Can k
  ih2 : D.Can ⊆ T.Can k
  ih4 : ∀ A, A ∈ T.Can k →
    (∀ a u : Wd m, (List.replicate n a).flatten ∈ D.Rel → FracPower a u → u <:+: A →
      2 * u.length + (10 * τ + 4) * a.length ≤ n * a.length) → A ∈ D.Can
  ih6 : ∀ A, A ∈ D.Can → D.can A = A
  ih7 : ∀ A, D.can (FreeGroup.invRev A) = FreeGroup.invRev (D.can A)
  ih8 : ∀ A B, (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T D).Rel (k + 1) ↔
    D.can A = D.can B
  ih9 : ∀ A u, A ∈ D.Can → u <:+: A → u ≠ [] →
    FreeGroup.mk u ∉ relN (setData T D).Rel (k + 1)
  ih10 : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    (D.dec A B).Holds n τ 0 (setData T D).Rel D.can (k + 1) A B
  ih10_succ : ∀ A B, A ∈ D.Can → B ∈ D.Can → (D.dec A B).Refines (T.dec k A B)
  ih11 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ k + 1 → (List.replicate n A).flatten ∉ (setData T D).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ D.Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ D.Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ D.Can
  ih12 : ∀ (A A₁ : Wd m), A ∈ D.Can → A₁ <+: A →
    ∃ A₁' D₁ D₃ : Wd m, CanTriAt n τ (setData T D).Rel (k + 1) (k + 1) D₁ [] D₃ ∧
      A₁ = A₁' ++ D₁ ∧ D.can A₁ = A₁' ++ D₃
  ih13 : ∀ (A : Wd m), FreeGroup.mk A ^ n ∉ relN (setData T D).Rel (k + 1) →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → D.can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m),
        g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈ relN (setData T D).Rel (k + 1)

section Assembly

theorem setData_relSpecUpTo (T : TowerFull m n τ 0 (k : ℕ∞)) (hT : T.toTower.RelSpecUpTo k)
    (D : RankData m) (hD : (setData T D).toTower.RelSpecAt (k + 1)) :
    (setData T D).toTower.RelSpecUpTo (k + 1) := by
  intro j hj
  rcases Nat.lt_or_ge j (k + 1) with h | h
  · exact ((setData_extends T D).relSpecAt_iff h).mpr (hT j (by omega))
  · obtain rfl : j = k + 1 := by omega
    exact hD

theorem sub_cast (k : ℕ) : (((k + 1) - 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) :=
  le_of_eq (by rw [Nat.add_sub_cancel])

theorem setData_ih3 (hn : 1 ≤ n) (T : TowerFull m n τ 0 (k : ℕ∞)) (D : RankData m)
    (hD : (setData T D).toTower.RelSpecAt (k + 1)) :
    (setData T D).toTower.IH3At (k + 1) :=
  (setData T D).ih3At_of_relSpec hD (sub_cast k) hn (by omega)

def assemble (hn : 1 ≤ n) (hτ : 2 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (hT : T.toTower.RelSpecUpTo k) (D : RankData m) (C : RankStep T D) :
    TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞) where
  Rel := (setData T D).Rel
  Can := (setData T D).Can
  can := (setData T D).can
  can_zero := (setData T D).can_zero
  can_succ := fun i hi A => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).can_succ i h A
    · obtain rfl : i = k := by omega
      rw [setData_can_succ, setData_can_of_le T D le_rfl]
      exact C.can_ext A
  ih1_zero := (setData T D).ih1_zero
  ih1 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih1 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih1
  ih2 := fun i hi => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih2 i h
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ, setData_Can_of_le T D le_rfl]
      exact C.ih2
  ih3_zero := (setData T D).ih3_zero
  ih3_pow := fun i hi hi1 => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_pow i h hi1
    · exact (setData_ih3 hn T D C.relSpec).1
  ih3_shift := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_shift i h
    · exact (setData_ih3 hn T D C.relSpec).2.1
  ih3_inv := fun i hi => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih3_inv i h
    · exact (setData_ih3 hn T D C.relSpec).2.2.1
  ih3_disj := fun i j hi hj hne => by
    rcases cast_le_succ_cases hi with h | rfl <;> rcases cast_le_succ_cases hj with h' | rfl
    · exact (setData T D).ih3_disj i j h h' hne
    · exact (setData_ih3 hn T D C.relSpec).2.2.2 i (by have := cast_le_cast h; omega)
    · exact ((setData_ih3 hn T D C.relSpec).2.2.2 j
        (by have := cast_le_cast h'; omega)).symm
    · exact absurd rfl hne
  ih4 := fun i hi A hA hfrac => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih4 i h A hA hfrac
    · obtain rfl : i = k := by omega
      rw [setData_Can_succ]
      rw [setData_Can_of_le T D le_rfl] at hA
      refine C.ih4 A hA (fun a u hrel hf hu => hfrac a u ?_ hf hu)
      rw [setData_rel_succ]
      exact hrel
  ih6 := fun i hi A hA => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih6 i h A hA
    · rw [setData_can_succ]
      rw [setData_Can_succ] at hA
      exact C.ih6 A hA
  ih8 := fun i hi A B => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih8 i h A B
    · rw [setData_can_succ]
      exact C.ih8 A B
  dec := (setData T D).dec
  ih10 := fun i hi A B hA hB => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih10 i h A B hA hB
    · rw [setData_can_succ, setData_dec_succ]
      rw [setData_Can_succ] at hA hB
      exact C.ih10 A B hA hB
  ih10_succ := fun i hi A B hA hB => by
    rcases cast_le_succ_cases hi with h | h
    · exact (setData T D).ih10_succ i h A B hA hB
    · obtain rfl : i = k := by omega
      rw [setData_dec_succ, setData_dec_of_le T D le_rfl]
      rw [setData_Can_succ] at hA hB
      exact C.ih10_succ A B hA hB
  ih5 := fun i j hj x y c hi hij hx hy hcx hcy => by
    rcases cast_le_succ_cases hj with h | rfl
    · exact (setData T D).ih5 i j h x y c hi hij hx hy hcx hcy
    · exact (setData T D).cor_4_12 (setData_relSpecUpTo T hT D C.relSpec) (sub_cast k) hn hτ
        hi hij hx hy hcx hcy
  ih7 := fun i hi A => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih7 i h A
    · rw [setData_can_succ]
      exact C.ih7 A
  ih9 := fun i hi A u hA hu hne => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih9 i h A u hA hu hne
    · rw [setData_Can_succ] at hA
      exact C.ih9 A u hA hu hne
  ih11 := fun i hi A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih11 i h A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
    · rw [setData_Can_succ] at h1 h2 ⊢
      exact C.ih11 A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  ih12 := fun i hi A A₁ hA hpre => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih12 i h A A₁ hA hpre
    · rw [setData_Can_succ] at hA
      obtain ⟨A₁', D₁, D₃, ht, he, hc⟩ := C.ih12 A A₁ hA hpre
      refine ⟨A₁', D₁, D₃, ht, he, ?_⟩
      rw [setData_can_succ]
      exact hc
  ih13 := fun i hi A hA => by
    rcases cast_le_succ_cases hi with h | rfl
    · exact (setData T D).ih13 i h A hA
    · rw [setData_can_succ]
      exact C.ih13 A hA

theorem assemble_extends (hn : 1 ≤ n) (hτ : 2 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (hT : T.toTower.RelSpecUpTo k) (D : RankData m) (C : RankStep T D) :
    (assemble hn hτ T hT D C).ExtendsBelow T (k + 1) :=
  setData_extends T D

theorem assemble_relSpecUpTo (hn : 1 ≤ n) (hτ : 2 ≤ τ) (T : TowerFull m n τ 0 (k : ℕ∞))
    (hT : T.toTower.RelSpecUpTo k) (D : RankData m) (C : RankStep T D) :
    (assemble hn hτ T hT D C).toTower.RelSpecUpTo (k + 1) := fun j hj =>
  (relSpecAt_congr (setData T D).toTower (assemble hn hτ T hT D C).toTower
    (fun _ _ => rfl) (fun _ _ => rfl)).mp (setData_relSpecUpTo T hT D C.relSpec j hj)

end Assembly

end Ind

end BurnsideOdd
