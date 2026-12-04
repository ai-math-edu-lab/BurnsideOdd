import BurnsideOdd.Prop719ActE
import BurnsideOdd.Rank2Q
import BurnsideOdd.Rank2R

namespace BurnsideOdd

namespace Final5

open P719a Ind S71d

set_option linter.unusedSectionVars false

variable {m : ℕ}

section Induction

variable {n τ : ℕ}

def Inv3 {k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞)) : Prop :=
  Inv2 T ∧ (k = 1 → ∀ X, T.can 1 X = Low.can1 n X)

abbrev Stage3 (m n τ k : ℕ) : Type :=
  {T : TowerFull m n τ 0 (k : ℕ∞) // T.toTower.RelSpecUpTo k ∧ Inv3 T}

def Step3 (m n τ : ℕ) : Prop :=
  ∀ (k : ℕ) (s : Stage3 m n τ k), ∃ T' : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞),
    (T'.toTower.RelSpecUpTo (k + 1) ∧ Inv3 T') ∧ T'.ExtendsBelow s.1 (k + 1)

noncomputable def stage03 (hτ : 1 ≤ τ) : Stage3 m n τ 0 :=
  ⟨towerZeroTriv n τ hτ, relSpecUpTo_zero _,
    ⟨⟨fun _ => towerZeroTriv_decTriv n τ hτ, fun h => absurd h (by omega)⟩,
      fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩

noncomputable def stageNext3 (hstep : Step3 m n τ) (k : ℕ) (s : Stage3 m n τ k) :
    Stage3 m n τ (k + 1) :=
  ⟨Classical.choose (hstep k s), (Classical.choose_spec (hstep k s)).1⟩

theorem stageNext3_extends (hstep : Step3 m n τ) (k : ℕ) (s : Stage3 m n τ k) :
    (stageNext3 hstep k s).1.ExtendsBelow s.1 (k + 1) :=
  (Classical.choose_spec (hstep k s)).2

noncomputable def stages3 (hτ : 1 ≤ τ) (hstep : Step3 m n τ) : (k : ℕ) → Stage3 m n τ k
  | 0 => stage03 hτ
  | k + 1 => stageNext3 hstep k (stages3 hτ hstep k)

theorem stages3_extends (hτ : 1 ≤ τ) (hstep : Step3 m n τ) :
    ∀ k j, j ≤ k → (stages3 hτ hstep k).1.ExtendsBelow (stages3 hτ hstep j).1 (j + 1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact TowerFull.ExtendsBelow.refl _ _
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · have h1 := TowerFull.ExtendsBelow.trans (stageNext3_extends hstep k (stages3 hτ hstep k))
        (ih j (by omega))
      have e : min (k + 1) (j + 1) = j + 1 := by omega
      rw [e] at h1
      exact h1
    · obtain rfl : j = k + 1 := by omega
      exact TowerFull.ExtendsBelow.refl _ _

noncomputable def globalTower3 (hτ : 1 ≤ τ) (hstep : Step3 m n τ) : TowerFull m n τ 0 ⊤ :=
  build ⊤ (fun i => (stages3 hτ hstep i).1.Rel i) (fun i => (stages3 hτ hstep i).1.Can i)
    (fun i => (stages3 hτ hstep i).1.can i) (fun i => (stages3 hτ hstep i).1.dec i)
    (fun k _ => (stages3 hτ hstep k).1)
    (fun k _ j hj => (stages3_extends hτ hstep k j hj).rel_eq (Nat.lt_succ_self j))
    (fun k _ j hj => (stages3_extends hτ hstep k j hj).can_set_eq (Nat.lt_succ_self j))
    (fun k _ j hj => (stages3_extends hτ hstep k j hj).can_eq (Nat.lt_succ_self j))
    (fun k _ j hj => (stages3_extends hτ hstep k j hj).dec_eq (Nat.lt_succ_self j))

theorem globalTower3_extends (hτ : 1 ≤ τ) (hstep : Step3 m n τ) (k : ℕ) :
    (globalTower3 hτ hstep).ExtendsBelow (stages3 hτ hstep k).1 (k + 1) := by
  intro j hj
  have h := stages3_extends hτ hstep k j (by omega) j (Nat.lt_succ_self j)
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem globalTower3_relSpec (hτ : 1 ≤ τ) (hstep : Step3 m n τ) :
    (globalTower3 hτ hstep).toTower.RelSpec := fun r =>
  ((globalTower3_extends hτ hstep r).relSpecAt_iff (Nat.lt_succ_self r)).mpr
    ((stages3 hτ hstep r).2.1 r le_rfl)

theorem infinite_of_step3 (hm : 2 ≤ m) (hτ : 2 ≤ τ) (hn : 34 * τ + 6 ≤ n)
    (hstep : Step3 m n τ) : Infinite (Burnside m n) :=
  S72.infinite_burnside (globalTower3 (by omega) hstep) hm hτ hn
    (globalTower3_relSpec (by omega) hstep)

theorem step_rank1_3 (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1)
    (s : Stage3 m n τ 0) : ∃ T' : TowerFull m n τ 0 ((0 + 1 : ℕ) : ℕ∞),
      (T'.toTower.RelSpecUpTo (0 + 1) ∧ Inv3 T') ∧ T'.ExtendsBelow s.1 (0 + 1) := by
  have hn1 : 1 ≤ n := by omega
  set T := s.1 with hTdef
  have hT : T.toTower.RelSpecUpTo 0 := s.2.1
  have hD : DecTriv T := s.2.2.1.1.1 rfl
  have R := Low.remaining_rank1 T hτ hn hodd hT
  have ih2 := Final.comp_ih2 T (T.dec 0) hτ (by omega)
  have can_ext := Final.comp_can_ext T (T.dec 0)
  have hQF : ∀ u, Lr u → Fr T (Final.DF T) u := fun u hu => freeMod_lr T _ rfl (by omega) hu
  obtain ⟨C, hS⟩ := rankStepL T (Final.DF T) hT (Final.comp_relSpec T (T.dec 0)) can_ext
    (Final.comp_ih1 T (T.dec 0)) ih2 (Final.comp_ih4 T (T.dec 0) hτ hn hodd hT)
    (Final.comp_ih6 T (T.dec 0) hτ hn hodd hT) (Final.comp_ih7 T (T.dec 0) hτ hn hodd hT)
    (Final.comp_ih8 T (T.dec 0) hτ hn hodd hT) (Final.comp_ihBase T (T.dec 0) hτ hn hodd hT)
    R.ih11 R.ih13 (R.tail rfl) hQF
    (dec719_of_nil T _ hD can_ext ih2 (prop719NilL_rank1 T (T.dec 0) hτ hn hodd hT))
    (fun A B _ _ => by rw [(hD A B).1, (hD A B).2.1]; exact ⟨lr_nil, lr_nil⟩)
    (fun A B _ _ => ⟨fun y x _ => by rw [(hD A B).1]; exact lr_single x,
      fun x y _ => by rw [(hD A B).2.1, List.nil_append]; exact lr_single x⟩)
  refine ⟨assemble hn1 (by omega) T hT _ C,
    ⟨assemble_relSpecUpTo hn1 (by omega) T hT _ C,
      ⟨⟨fun h => absurd h (by omega), fun _ => ?_⟩, fun _ => thin1_assemble T _ hn1 (by omega) hT C hS⟩,
      fun _ => Rank2.hcan1_assemble hn1 (by omega) T hT (withDecL T (Final.DF T)) rfl C hτ hn
        hodd⟩,
    assemble_extends hn1 (by omega) T hT _ C⟩
  refine sidesFree_assemble hn1 (by omega) T hT _ C fun A B hA hB => ?_
  obtain ⟨l1, l2, -⟩ := hS A B hA hB
  exact ⟨freeMod_lr T _ rfl (by omega) l1, freeMod_lr T _ rfl (by omega) l2⟩

theorem step3_of_remaining'' (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1)
    (h : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Inv3 T → Remaining'' T) : Step3 m n τ := by
  intro k s
  cases k with
  | zero => exact step_rank1_3 hτ hn hodd s
  | succ k =>
    have hn1 : 1 ≤ n := by omega
    have R := h k s.1 s.2.1 s.2.2
    have hT := s.2.1
    have C := rankStep_act hn1 (by omega) s.1 (Final.DF s.1) hT
      (fun h1 => s.2.2.1.1.2 (by omega)) (Final.comp_relSpec s.1 (s.1.dec (k + 1)))
      (Final.comp_can_ext s.1 (s.1.dec (k + 1))) (Final.comp_ih1 s.1 (s.1.dec (k + 1)))
      (Final.comp_ih2 s.1 (s.1.dec (k + 1)) hτ (by omega))
      (Final.comp_ih4 s.1 (s.1.dec (k + 1)) hτ hn hodd hT)
      (Final.comp_ih6 s.1 (s.1.dec (k + 1)) hτ hn hodd hT)
      (Final.comp_ih7 s.1 (s.1.dec (k + 1)) hτ hn hodd hT)
      (Final.comp_ih8 s.1 (s.1.dec (k + 1)) hτ hn hodd hT)
      (Final.comp_ihBase s.1 (s.1.dec (k + 1)) hτ hn hodd hT) R.ih11 R.ih13 R.prop719
    exact ⟨assemble hn1 (by omega) s.1 hT _ C,
      ⟨assemble_relSpecUpTo hn1 (by omega) s.1 hT _ C,
        ⟨⟨⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩,
        fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩⟩,
        assemble_extends hn1 (by omega) s.1 hT _ C⟩

theorem infinite_of_remaining_act3 {n τ : ℕ} (hm : 2 ≤ m) (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n)
    (hodd : n % 2 = 1)
    (h : ∀ (k : ℕ) (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)), T.toTower.RelSpecUpTo (k + 1) →
      Inv3 T → Remaining'' T) : Infinite (Burnside m n) :=
  infinite_of_step3 hm (by omega) (by omega) (step3_of_remaining'' hτ hn hodd h)

end Induction

section Top

variable {n τ : ℕ}

structure RemainingMid5 {k : ℕ} (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)) : Prop where
  mid : GapMidAct T (Final.DF T) (CyclFree T (Final.DF T))
  cor714Letter : Cor714LetterAt T

theorem ih11Two_of_inv3 {k : ℕ} (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞))
    (hτ : 15 ≤ τ) (hn : 38 * τ + 18 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo (k + 1))
    (hI : Inv3 T) : k = 0 → Final.IH11C T := by
  intro h0
  subst h0
  exact Rank2.ih11_rank2_final T hT (hI.2 rfl) hodd hτ hn

def Cor714LetterAll (m n τ : ℕ) : Prop :=
  ∀ T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞), T.toTower.RelSpecUpTo 1 →
    (∀ X, T.can 1 X = Low.can1 n X) → Final.Cor714Letter T

theorem cor714LetterAt_of {k : ℕ} (hL : Cor714LetterAll m n τ)
    (T : TowerFull m n τ 0 ((k + 1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo (k + 1))
    (hI : Inv3 T) : Cor714LetterAt T := by
  cases k with
  | zero => exact hL T hT (hI.2 rfl)
  | succ k => trivial

end Top

end Final5

end BurnsideOdd
