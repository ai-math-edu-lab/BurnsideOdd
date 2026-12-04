import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import BurnsideOdd.Burnside

namespace BurnsideOdd.Sec6

open FreeGroup

abbrev Wrd (m : ℕ) : Type := List (Fin m × Bool)

structure Ctx (m : ℕ) where
  n : ℕ
  τ : ℕ
  RelPrev : Set (Wrd m)
  RelTop : Set (Wrd m)
  CanPrev : Set (Wrd m)
  canPrev : Wrd m → Wrd m
  canR : Wrd m → Wrd m
  SCan : ℚ → Set (Wrd m)
  turn : Wrd m → Wrd m → ℚ → Prop
  prod : Wrd m → Wrd m → Wrd m
  stab : Wrd m → Set (Wrd m)
  Free : Wrd m → Prop
  lam : ℚ
  mu : ℚ
  lamR : ℚ
  pe : ℚ

def Eqv {m : ℕ} (G : Subgroup (FreeGroup (Fin m))) (A B : Wrd m) : Prop :=
  (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ G

namespace Ctx

variable {m : ℕ} (C : Ctx m)

def eps : ℚ := 2 * (C.τ : ℚ) + 1
def kap : ℚ := C.lam + C.τ
def kapE : ℚ := C.kap + C.eps

def Nprev : Subgroup (FreeGroup (Fin m)) :=
  Subgroup.normalClosure (FreeGroup.mk '' C.RelPrev)

def N : Subgroup (FreeGroup (Fin m)) :=
  Subgroup.normalClosure (FreeGroup.mk '' (C.RelPrev ∪ C.RelTop))

def Step (P : ℚ → Prop) (S : Set (Wrd m)) (A B : Wrd m) : Prop :=
  A ∈ S ∧ B ∈ S ∧ ∃ k, P k ∧ C.turn A B k

def Path (P : ℚ → Prop) (S : Set (Wrd m)) : Wrd m → Wrd m → Prop :=
  Relation.ReflTransGen (C.Step P S)

def PathBase : Wrd m → Wrd m → Prop :=
  C.Path (fun k => 9 * (C.τ : ℚ) + 5 ≤ k) Set.univ

def Sim : Wrd m → Wrd m → Prop :=
  C.Path (fun k => (C.τ : ℚ) ≤ k) (C.SCan C.kapE)

end Ctx

def Desc {m : ℕ} (C : Ctx m) (E F : Wrd m) : Prop :=
  ∃ V ∈ C.SCan ((C.n : ℚ) - 7 * C.τ - 3), C.PathBase E V ∧ C.PathBase F V

def X69d {m : ℕ} (C : Ctx m) : Prop :=
  ∀ A B D k k₁, A ∈ C.SCan C.kapE → B ∈ C.SCan C.kapE → D ∈ C.SCan C.kap →
    C.turn A B k → (C.τ : ℚ) ≤ k →
    C.turn (C.canPrev (A ++ D)) (C.canPrev (B ++ D)) k₁ → (C.n : ℚ) / 2 - C.τ < k₁ →
    Desc C (C.prod A D) (C.prod B D)

structure Consts {m : ℕ} (C : Ctx m) : Prop where
  lam_lo : (C.n : ℚ) / 2 + 3 * C.τ + 1 ≤ C.lam
  lam_hi : C.lam + 14 * C.τ + 6 ≤ C.n
  mu_lo : C.lam + 3 * C.τ + 1 ≤ C.mu
  mu_hi : C.mu ≤ C.n - 5 * C.τ - 2
  pe_lo : C.lam + 3 * C.τ + 1 ≤ C.pe
  pe_hi : C.pe ≤ C.n - 7 * C.τ - 3
  pe_mu : C.pe ≤ C.mu
  lamR_lo : (C.n : ℚ) / 2 ≤ C.lamR
  lamR_hi : C.lamR + 9 * C.τ + 3 ≤ C.n
  lam_lamR : C.lam ≤ C.lamR + 2 * C.τ

theorem Consts.iface_lam {m : ℕ} (C : Ctx m) (hn : 36 * C.τ + 14 ≤ C.n)
    (hl : C.lam = (C.n : ℚ) / 2 + 3 * C.τ + 1) (hm : C.mu = (C.n : ℚ) - (8 * C.τ + 5))
    (hr : C.lamR = (C.n : ℚ) / 2 + 3 * C.τ + 1) (hp : C.pe = C.kapE + 4 * C.τ) : Consts C := by
  have h : (36 * (C.τ : ℚ) + 14) ≤ C.n := by exact_mod_cast hn
  have t0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  simp only [Ctx.kapE, Ctx.kap, Ctx.eps] at hp
  constructor <;> (try rw [hr]) <;> (try rw [hp]) <;> (try rw [hm]) <;> (try rw [hl]) <;> linarith

structure Hyp {m : ℕ} (C : Ctx m) : Prop where
  cst : Consts C
  canPrev_mem : ∀ A, C.canPrev A ∈ C.CanPrev
  ih6 : ∀ A ∈ C.CanPrev, C.canPrev A = A
  ih8 : ∀ A B, C.canPrev A = C.canPrev B ↔ Eqv C.Nprev A B
  ih9 : ∀ A L U R, A ∈ C.CanPrev → A = L ++ U ++ R → U ≠ [] → ¬ Eqv C.Nprev [] U
  ih12 : ∀ A A₁, A ∈ C.CanPrev → A₁ <+: A →
    ∃ A₁' D, A₁' <+: A₁ ∧ C.Free D ∧ C.canPrev A₁ = A₁' ++ D
  ih10 : ∀ A x, A ∈ C.CanPrev →
    ∃ A' D z, A' <+: A ∧ C.Free D ∧ z.length ≤ 1 ∧ C.canPrev (A ++ [x]) = A' ++ D ++ z
  sub_scan : ∀ (κ : ℚ) A L U R, (C.n : ℚ) / 2 ≤ κ → A ∈ C.SCan κ → A = L ++ U ++ R →
    C.canPrev U ∈ C.SCan (κ + 2 * C.τ)
  scan_sub : ∀ κ, C.SCan κ ⊆ C.CanPrev
  scan_mono : ∀ κ κ', κ ≤ κ' → C.SCan κ ⊆ C.SCan κ'
  bounded : ∀ κ A B k, A ∈ C.SCan κ → C.turn A B k → k ≤ κ
  nil_mem : [] ∈ C.SCan C.lam
  letter_mem : ∀ x, [x] ∈ C.SCan C.lam
  no_turn_nil : ∀ B k, ¬ C.turn [] B k
  scan_inv : ∀ κ A, A ∈ C.SCan κ → invRev A ∈ C.SCan κ
  turn_inv : ∀ A B k, C.turn A B k → C.turn (invRev A) (invRev B) k
  prod_inv : ∀ A B, A ∈ C.SCan C.kapE → B ∈ C.SCan C.kapE →
    C.prod (invRev B) (invRev A) = invRev (C.prod A B)
  turn_equiv : ∀ A B k, C.turn A B k → Eqv C.N A B
  inv_turn : ∀ A B k, C.turn A B k → (C.τ : ℚ) ≤ k → k < (C.n : ℚ) - (3 * C.τ + 1) →
    ∃ k', C.turn B A k' ∧ (C.n : ℚ) - k - 2 * C.τ < k'
  lem470 : ∀ A B, A ∈ C.SCan C.kapE → B ∈ C.SCan C.kapE → C.prod A B ∈ C.SCan C.pe
  prod_triv : ∀ A B, A ∈ C.SCan C.kapE → B ∈ C.SCan C.kapE →
    C.canPrev (A ++ B) ∈ C.SCan C.kapE → C.prod A B = C.canPrev (A ++ B)
  seam_first : ∀ A B Y k, A ∈ C.SCan C.kapE → B ∈ C.SCan C.kapE →
    C.turn (C.canPrev (A ++ B)) Y k → C.kapE + C.eps < k → Y ∈ C.SCan C.kapE →
    C.prod A B = Y
  lem471 : ∀ (μ₁ μ₂ : ℚ) A, (C.n : ℚ) / 2 + 3 * C.τ + 1 ≤ μ₂ → μ₂ ≤ μ₁ →
    μ₁ ≤ (C.n : ℚ) - 7 * C.τ - 3 → A ∈ C.SCan μ₁ →
    ∃ B ∈ C.SCan μ₂, C.Path (fun k => μ₂ - C.eps < k) (C.SCan (μ₁ + C.eps)) A B
  cor472 : ∀ A ∈ C.CanPrev, ∃ A' ∈ C.SCan C.lam, Eqv C.N A A'
  stab_finite : ∀ A, (C.stab A).Finite
  cor474 : ∀ A B, A ∈ C.SCan C.mu → C.PathBase A B → B ∈ C.stab A
  lemXp : ∀ A A₁ A₂, A ∈ C.SCan C.mu → A₁ ∈ C.SCan C.kap → A₂ ∈ C.SCan C.kap →
    C.PathBase A A₁ → C.PathBase A A₂ →
    C.Path (fun k => (C.τ : ℚ) + 1 ≤ k) (C.SCan C.kapE) A₂ A₁
  lem476 : ∀ A B D k, C.turn A B k → k < C.n → (C.n : ℚ) / 2 - 3 * C.τ - 1 ≤ k →
    D ∈ C.CanPrev →
    (∃ k', (C.τ : ℚ) + 1 ≤ k' ∧ C.turn (C.canPrev (A ++ D)) (C.canPrev (B ++ D)) k') ∨
    (∃ k', (C.n : ℚ) - (3 * C.τ + 1) < k' ∧ C.turn (C.canPrev (B ++ D)) (C.canPrev (A ++ D)) k')
  lem519 : ∀ A ∈ C.SCan C.mu, C.canR A ∈ C.SCan C.lamR
  prop520 : ∀ A B k, A ∈ C.SCan C.mu → B ∈ C.SCan C.mu → C.turn A B k →
    (C.τ : ℚ) + 1 ≤ k → C.canR A = C.canR B
  canR_turns : ∀ A ∈ C.SCan C.mu,
    Relation.ReflTransGen (fun X Y => ∃ k, C.turn X Y k) A (C.canR A)
  rel_cyc : ∀ P T, P ++ T ∈ C.RelPrev ∪ C.RelTop → T ++ P ∈ C.RelPrev ∪ C.RelTop
  bk1 : ∀ (κ : ℚ) A A' D z, (C.n : ℚ) / 2 ≤ κ → A ∈ C.SCan κ → A' <+: A → C.Free D →
    z.length ≤ 1 → A' ++ D ++ z ∈ C.CanPrev → A' ++ D ++ z ∈ C.SCan (κ + C.τ)
  x69d : X69d C
  x612 : ∀ A B X x, A ∈ C.SCan C.kap → B ∈ C.SCan C.lam → X ∈ C.SCan C.kap →
    C.Path (fun k => (C.n : ℚ) / 2 + 2 * C.τ < k) Set.univ (C.prod A B) X →
    ∃ W ∈ C.SCan C.mu, C.PathBase W (C.canPrev (X ++ [x])) ∧
      C.PathBase W (C.prod A (C.canPrev (B ++ [x])))

structure Lemma617Input {m : ℕ} (C : Ctx m) : Prop where
  pref : ∀ R s, R ∈ C.RelPrev ∪ C.RelTop → s ≤ (R.length + 1) / 2 →
    C.canPrev (R.take s) ∈ C.SCan C.kap
  top : ∀ R, R ∈ C.RelTop → ∃ k, C.kapE + C.eps < k ∧ C.turn (C.canPrev R) (C.canPrev []) k

syntax "arith6" "[" term,* "]" : tactic
macro_rules
  | `(tactic| arith6 [$ts,*]) =>
    `(tactic| ((try simp only [Ctx.kap, Ctx.kapE, Ctx.eps] at *); linarith [$ts,*]))

set_option hygiene false in
macro "arith6H" : tactic =>
  `(tactic| arith6 [Nat.cast_nonneg (α := ℚ) C.τ, Nat.cast_nonneg (α := ℚ) C.n, H.cst.lam_lo,
    H.cst.lam_hi, H.cst.mu_lo, H.cst.mu_hi, H.cst.pe_lo, H.cst.pe_hi, H.cst.pe_mu,
    H.cst.lamR_lo, H.cst.lamR_hi, H.cst.lam_lamR])

namespace Hyp

variable {m : ℕ} {C : Ctx m} (H : Hyp C)
include H

theorem hnQ : (34 * (C.τ : ℚ) + 14) ≤ C.n := by
  have := H.cst.lam_lo; have := H.cst.lam_hi; linarith

omit H in
omit H in
theorem rtg_symm {α : Type*} {r : α → α → Prop} (h : ∀ a b, r a b → r b a) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (h _ _ hbc) ih

omit H in
theorem path_mono {P P' : ℚ → Prop} {S S' : Set (Wrd m)} (hP : ∀ k, P k → P' k)
    (hS : S ⊆ S') {A B : Wrd m} (h : C.Path P S A B) : C.Path P' S' A B :=
  Relation.ReflTransGen.mono (fun _ _ ⟨hX, hY, k, hk, ht⟩ => ⟨hS hX, hS hY, k, hP k hk, ht⟩) _ _ h

omit H in
theorem path_trans {P : ℚ → Prop} {S : Set (Wrd m)} {A B D : Wrd m}
    (h₁ : C.Path P S A B) (h₂ : C.Path P S B D) : C.Path P S A D :=
  Relation.ReflTransGen.trans h₁ h₂

theorem path_inv {P : ℚ → Prop} {S : Set (Wrd m)} (hS : ∀ X ∈ S, invRev X ∈ S)
    {A B : Wrd m} (h : C.Path P S A B) : C.Path P S (invRev A) (invRev B) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨hX, hY, k, hk, ht⟩ := hst
    exact Relation.ReflTransGen.tail ih ⟨hS _ hX, hS _ hY, k, hk, H.turn_inv _ _ _ ht⟩

omit H in
theorem eqv_refl (G : Subgroup (FreeGroup (Fin m))) (A : Wrd m) : Eqv G A A := by
  unfold Eqv; rw [inv_mul_cancel]; exact G.one_mem

omit H in
theorem eqv_symm {G : Subgroup (FreeGroup (Fin m))} {A B : Wrd m} (h : Eqv G A B) :
    Eqv G B A := by
  unfold Eqv at *
  have := G.inv_mem h
  rwa [mul_inv_rev, inv_inv] at this

omit H in
theorem eqv_trans {G : Subgroup (FreeGroup (Fin m))} {A B D : Wrd m} (h₁ : Eqv G A B)
    (h₂ : Eqv G B D) : Eqv G A D := by
  unfold Eqv at *
  have := G.mul_mem h₁ h₂
  rwa [mul_assoc, mul_inv_cancel_left] at this

omit H in
theorem eqv_mono {G G' : Subgroup (FreeGroup (Fin m))} (hG : G ≤ G') {A B : Wrd m}
    (h : Eqv G A B) : Eqv G' A B := hG h

omit H in
theorem Nprev_le_N : C.Nprev ≤ C.N :=
  Subgroup.normalClosure_mono (Set.image_mono Set.subset_union_left)

omit H in
theorem Nprev_normal : C.Nprev.Normal := by unfold Ctx.Nprev; infer_instance

omit H in
theorem N_normal : C.N.Normal := by unfold Ctx.N; infer_instance

theorem canPrev_eqv (A : Wrd m) : Eqv C.Nprev (C.canPrev A) A :=
  (H.ih8 (C.canPrev A) A).1 (H.ih6 _ (H.canPrev_mem A))

theorem nil_canPrev : [] ∈ C.CanPrev := H.scan_sub _ H.nil_mem

theorem canPrev_nil : C.canPrev [] = [] := H.ih6 [] H.nil_canPrev

theorem cor35_left (A B : Wrd m) : C.canPrev (C.canPrev A ++ B) = C.canPrev (A ++ B) := by
  rw [H.ih8]
  have h := H.canPrev_eqv A
  unfold Eqv at *
  have := Nprev_normal.conj_mem _ h (FreeGroup.mk B)⁻¹
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have e : (FreeGroup.mk (C.canPrev A) * FreeGroup.mk B)⁻¹ * (FreeGroup.mk A * FreeGroup.mk B)
      = (FreeGroup.mk B)⁻¹ * ((FreeGroup.mk (C.canPrev A))⁻¹ * FreeGroup.mk A) *
        (FreeGroup.mk B)⁻¹⁻¹ := by group
  rw [e]; exact this

theorem cor35_right (A B : Wrd m) : C.canPrev (A ++ C.canPrev B) = C.canPrev (A ++ B) := by
  rw [H.ih8]
  have h := H.canPrev_eqv B
  unfold Eqv at *
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have e : (FreeGroup.mk A * FreeGroup.mk (C.canPrev B))⁻¹ * (FreeGroup.mk A * FreeGroup.mk B)
      = (FreeGroup.mk (C.canPrev B))⁻¹ * FreeGroup.mk B := by group
  rw [e]; exact h

theorem canPrev_eqvN (A : Wrd m) : Eqv C.N A (C.canPrev A) :=
  eqv_mono Nprev_le_N (eqv_symm (H.canPrev_eqv A))

theorem path_eqvN {P : ℚ → Prop} {S : Set (Wrd m)} {A B : Wrd m} (h : C.Path P S A B) :
    Eqv C.N A B := by
  induction h with
  | refl => exact eqv_refl _ _
  | tail _ hst ih =>
    obtain ⟨_, _, k, _, ht⟩ := hst
    exact eqv_trans ih (H.turn_equiv _ _ _ ht)

theorem rtg_eqvN {A B : Wrd m}
    (h : Relation.ReflTransGen (fun X Y => ∃ k, C.turn X Y k) A B) : Eqv C.N A B := by
  induction h with
  | refl => exact eqv_refl _ _
  | tail _ hst ih =>
    obtain ⟨k, ht⟩ := hst
    exact eqv_trans ih (H.turn_equiv _ _ _ ht)

theorem lam_kap : C.SCan C.lam ⊆ C.SCan C.kap :=
  H.scan_mono _ _ (by arith6H)

theorem kap_kapE : C.SCan C.kap ⊆ C.SCan C.kapE :=
  H.scan_mono _ _ (by arith6H)

theorem kapE_mu : C.SCan C.kapE ⊆ C.SCan C.mu :=
  H.scan_mono _ _ (by arith6H)

theorem prod_mu : C.SCan C.pe ⊆ C.SCan C.mu :=
  H.scan_mono _ _ (by arith6H)

theorem nil_kap : [] ∈ C.SCan C.kap := H.lam_kap H.nil_mem

theorem letter_kap (x : Fin m × Bool) : [x] ∈ C.SCan C.kap := H.lam_kap (H.letter_mem x)

theorem lem469 {κ : ℚ} (hκ : κ < (C.n : ℚ) - (3 * C.τ + 1)) {A B : Wrd m} {k : ℚ}
    (hA : A ∈ C.SCan κ) (hB : B ∈ C.SCan κ) (ht : C.turn A B k) (hk : (C.τ : ℚ) ≤ k) :
    (C.n : ℚ) - κ - 2 * C.τ < k ∧ k ≤ κ := by
  have h1 := H.bounded _ _ _ _ hA ht
  obtain ⟨k', ht', hk'⟩ := H.inv_turn _ _ _ ht hk (by linarith)
  have h2 := H.bounded _ _ _ _ hB ht'
  exact ⟨by linarith, h1⟩

theorem sim_step_meas {A B : Wrd m} {k : ℚ} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE)
    (ht : C.turn A B k) (hk : (C.τ : ℚ) ≤ k) : (C.n : ℚ) - C.kapE - 2 * C.τ < k :=
  (H.lem469 (by arith6H) hA hB ht hk).1

theorem sim_step_symm {A B : Wrd m}
    (h : C.Step (fun k => (C.τ : ℚ) ≤ k) (C.SCan C.kapE) A B) :
    C.Step (fun k => (C.τ : ℚ) ≤ k) (C.SCan C.kapE) B A := by
  obtain ⟨hA, hB, k, hk, ht⟩ := h
  have h1 := H.bounded _ _ _ _ hA ht
  obtain ⟨k', ht', hk'⟩ := H.inv_turn _ _ _ ht hk (by arith6H)
  exact ⟨hB, hA, k', by arith6H, ht'⟩

theorem sim_symm {A B : Wrd m} (h : C.Sim A B) : C.Sim B A :=
  rtg_symm (fun _ _ => H.sim_step_symm) h

omit H in
theorem sim_trans {A B D : Wrd m} (h₁ : C.Sim A B) (h₂ : C.Sim B D) : C.Sim A D :=
  Relation.ReflTransGen.trans h₁ h₂

theorem cor63_equiv' : Equivalence (fun A B : {A : Wrd m // A ∈ C.SCan C.kap} => C.Sim A.1 B.1) :=
  ⟨fun _ => Relation.ReflTransGen.refl, fun h => H.sim_symm h, fun h₁ h₂ => sim_trans h₁ h₂⟩

theorem cor63_rep {A : Wrd m} (hA : A ∈ C.SCan C.kap) : ∃ B ∈ C.SCan C.lam, C.Sim A B := by
  obtain ⟨B, hB, hp⟩ := H.lem471 C.kap C.lam A H.cst.lam_lo
    (by arith6H) (by arith6H) hA
  refine ⟨B, hB, path_mono (fun k hk => ?_) subset_rfl hp⟩
  arith6H

theorem cor64 {A₁ A₂ : Wrd m} (h : C.Sim A₁ A₂) : C.canR A₁ = C.canR A₂ := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨hX, hY, k, hk, ht⟩ := hst
    have := H.sim_step_meas hX hY ht hk
    exact ih.trans (H.prop520 _ _ _ (H.kapE_mu hX) (H.kapE_mu hY) ht
      (by arith6H))

def setoid : Setoid {A : Wrd m // A ∈ C.SCan C.kap} where
  r A B := C.Sim A.1 B.1
  iseqv := H.cor63_equiv'

abbrev Q : Type := Quotient H.setoid

open Classical in
noncomputable def toQ (A : Wrd m) : H.Q :=
  if h : A ∈ C.SCan C.kap then ⟦⟨A, h⟩⟧ else ⟦⟨[], H.nil_kap⟩⟧

theorem toQ_of {A : Wrd m} (h : A ∈ C.SCan C.kap) : H.toQ A = ⟦⟨A, h⟩⟧ := by
  unfold toQ; rw [dite_eq_left h]

theorem toQ_eq {A B : Wrd m} (hA : A ∈ C.SCan C.kap) (hB : B ∈ C.SCan C.kap)
    (h : C.Sim A B) : H.toQ A = H.toQ B := by
  rw [H.toQ_of hA, H.toQ_of hB]; exact Quotient.sound h

theorem sim_of_toQ {A B : Wrd m} (hA : A ∈ C.SCan C.kap) (hB : B ∈ C.SCan C.kap)
    (h : H.toQ A = H.toQ B) : C.Sim A B := by
  rw [H.toQ_of hA, H.toQ_of hB] at h; exact Quotient.exact h

theorem rep_lam (q : H.Q) : ∃ B ∈ C.SCan C.lam, q = H.toQ B := by
  induction q using Quotient.inductionOn with
  | h a =>
    obtain ⟨B, hB, hs⟩ := H.cor63_rep a.2
    refine ⟨B, hB, ?_⟩
    rw [H.toQ_of (H.lam_kap hB)]; exact Quotient.sound hs

theorem exists_form {A B : Wrd m} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE) :
    ∃ Z, Z ∈ C.SCan C.kap ∧
      C.Path (fun k => (C.n : ℚ) / 2 + 2 * C.τ < k) Set.univ (C.prod A B) Z := by
  obtain ⟨Z, hZ, hp⟩ := H.lem471 C.pe C.kap (C.prod A B)
    (by arith6H) (by arith6H)
    (by arith6H) (H.lem470 A B hA hB)
  refine ⟨Z, hZ, path_mono (fun k hk => ?_) (Set.subset_univ _) hp⟩
  arith6H

open Classical in
noncomputable def mulW (A B : Wrd m) : H.Q :=
  if h : A ∈ C.SCan C.kapE ∧ B ∈ C.SCan C.kapE then
    H.toQ (Classical.choose (H.exists_form h.1 h.2))
  else H.toQ []

theorem mulW_spec {A B : Wrd m} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE) :
    ∃ Z, Z ∈ C.SCan C.kap ∧
      C.Path (fun k => (C.n : ℚ) / 2 + 2 * C.τ < k) Set.univ (C.prod A B) Z ∧
      H.mulW A B = H.toQ Z := by
  have hs := Classical.choose_spec (H.exists_form hA hB)
  refine ⟨_, hs.1, hs.2, ?_⟩
  unfold mulW; rw [dite_eq_left ⟨hA, hB⟩]

theorem path_toBase {X Y : Wrd m}
    (h : C.Path (fun k => (C.n : ℚ) / 2 + 2 * C.τ < k) Set.univ X Y) : C.PathBase X Y :=
  path_mono (fun k hk => by arith6H) subset_rfl h

theorem mulW_eq {A B Z : Wrd m} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE)
    (hZ : Z ∈ C.SCan C.kap) (hp : C.PathBase (C.prod A B) Z) : H.mulW A B = H.toQ Z := by
  obtain ⟨Z₀, hZ₀, hp₀, he⟩ := H.mulW_spec hA hB
  rw [he]
  have := H.lemXp (C.prod A B) Z₀ Z (H.prod_mu (H.lem470 A B hA hB)) hZ₀ hZ
    (H.path_toBase hp₀) hp
  exact (H.toQ_eq hZ hZ₀ (path_mono (fun k hk => by linarith) subset_rfl this)).symm

theorem mulW_common {A B A' B' W : Wrd m} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE)
    (hA' : A' ∈ C.SCan C.kapE) (hB' : B' ∈ C.SCan C.kapE) (hW : W ∈ C.SCan C.mu)
    (h₁ : C.PathBase W (C.prod A B)) (h₂ : C.PathBase W (C.prod A' B')) :
    H.mulW A B = H.mulW A' B' := by
  obtain ⟨Z₁, hZ₁, hp₁, he₁⟩ := H.mulW_spec hA hB
  obtain ⟨Z₂, hZ₂, hp₂, he₂⟩ := H.mulW_spec hA' hB'
  rw [he₁, he₂]
  have := H.lemXp W Z₁ Z₂ hW hZ₁ hZ₂ (path_trans h₁ (H.path_toBase hp₁))
    (path_trans h₂ (H.path_toBase hp₂))
  exact (H.toQ_eq hZ₂ hZ₁ (path_mono (fun k hk => by linarith) subset_rfl this)).symm

theorem mulW_triv {A B : Wrd m} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE)
    (hZ : C.canPrev (A ++ B) ∈ C.SCan C.kap) : H.mulW A B = H.toQ (C.canPrev (A ++ B)) := by
  apply H.mulW_eq hA hB hZ
  rw [H.prod_triv A B hA hB (H.kap_kapE hZ)]
  exact Relation.ReflTransGen.refl

theorem rem67_one {A : Wrd m} (hA : A ∈ C.SCan C.kap) : H.mulW A [] = H.toQ A := by
  have e : C.canPrev (A ++ []) = A := by
    rw [List.append_nil]; exact H.ih6 _ (H.scan_sub _ hA)
  have := H.mulW_triv (H.kap_kapE hA) (H.kap_kapE H.nil_kap) (by rw [e]; exact hA)
  rwa [e] at this

theorem rem67_one_left {A : Wrd m} (hA : A ∈ C.SCan C.kap) : H.mulW [] A = H.toQ A := by
  have e : C.canPrev ([] ++ A) = A := by
    rw [List.nil_append]; exact H.ih6 _ (H.scan_sub _ hA)
  have := H.mulW_triv (H.kap_kapE H.nil_kap) (H.kap_kapE hA) (by rw [e]; exact hA)
  rwa [e] at this

theorem rem67_inv {A : Wrd m} (hA : A ∈ C.SCan C.kap) : H.mulW A (invRev A) = H.toQ [] := by
  have e : C.canPrev (A ++ invRev A) = [] := by
    rw [← H.canPrev_nil, H.ih8]
    unfold Eqv
    rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel, inv_one, one_mul,
      ← FreeGroup.one_eq_mk]
    exact Subgroup.one_mem _
  have := H.mulW_triv (H.kap_kapE hA) (H.kap_kapE (H.scan_inv _ _ hA))
    (by rw [e]; exact H.nil_kap)
  rwa [e] at this

theorem sim_inv {A B : Wrd m} (h : C.Sim A B) : C.Sim (invRev A) (invRev B) :=
  H.path_inv (fun X hX => H.scan_inv _ X hX) h

noncomputable def invQ : H.Q → H.Q :=
  Quotient.lift (fun a => H.toQ (invRev a.1)) (fun a b (h : C.Sim a.1 b.1) =>
    H.toQ_eq (H.scan_inv _ _ a.2) (H.scan_inv _ _ b.2) (H.sim_inv h))

theorem invQ_toQ {A : Wrd m} (hA : A ∈ C.SCan C.kap) : H.invQ (H.toQ A) = H.toQ (invRev A) := by
  rw [H.toQ_of hA]; rfl

theorem rem67_three {A B : Wrd m} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE) :
    H.mulW A B = H.invQ (H.mulW (invRev B) (invRev A)) := by
  obtain ⟨Z, hZ, hp, he⟩ := H.mulW_spec hA hB
  have h2 : H.mulW (invRev B) (invRev A) = H.toQ (invRev Z) := by
    apply H.mulW_eq (H.scan_inv _ _ hB) (H.scan_inv _ _ hA) (H.scan_inv _ _ hZ)
    rw [H.prod_inv A B hA hB]
    exact H.path_inv (fun X _ => Set.mem_univ _) (H.path_toBase hp)
  rw [he, h2, H.invQ_toQ (H.scan_inv _ _ hZ), FreeGroup.invRev_invRev]

theorem mulW_desc {A B A' B' : Wrd m} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE)
    (hA' : A' ∈ C.SCan C.kapE) (hB' : B' ∈ C.SCan C.kapE)
    (hd : Desc C (C.prod A B) (C.prod A' B')) : H.mulW A B = H.mulW A' B' := by
  obtain ⟨V, hV, h1, h2⟩ := hd
  obtain ⟨Z, hZ, hp⟩ := H.lem471 _ C.kap V (by arith6H)
    (by arith6H) (by arith6H) hV
  have hpBase : C.PathBase V Z := path_mono (fun k hk => by arith6H)
    (Set.subset_univ _) hp
  rw [H.mulW_eq hA hB hZ (Relation.ReflTransGen.trans h1 hpBase),
    H.mulW_eq hA' hB' hZ (Relation.ReflTransGen.trans h2 hpBase)]

theorem lemma69_big_d (hd : X69d C) {A B D : Wrd m} {k : ℚ} (hA : A ∈ C.SCan C.kapE)
    (hB : B ∈ C.SCan C.kapE) (ht : C.turn A B k) (hk : (C.n : ℚ) / 2 - C.τ < k)
    (hD : D ∈ C.SCan C.kap) : H.mulW A D = H.mulW B D := by
  have hk0 : (C.τ : ℚ) ≤ k := by arith6H
  have hkb := H.bounded _ _ _ _ hA ht
  obtain ⟨k', ht', hk'⟩ := H.inv_turn _ _ _ ht hk0 (by arith6H)
  have hk'0 : (C.τ : ℚ) ≤ k' := by arith6H
  rcases H.lem476 A B D k ht (by arith6H) (by arith6H) (H.scan_sub _ hD) with
    ⟨k₁, hk₁, ht₁⟩ | ⟨k₁, hk₁, ht₁⟩
  ·
    by_cases hbig : (C.n : ℚ) / 2 - C.τ < k₁
    · exact H.mulW_desc hA (H.kap_kapE hD) hB (H.kap_kapE hD)
        (hd A B D k k₁ hA hB hD ht hk0 ht₁ hbig)
    · replace hbig := not_lt.mp hbig
      obtain ⟨k₂, ht₂, hk₂⟩ := H.inv_turn _ _ _ ht₁ (by linarith) (by arith6H)
      exact (H.mulW_desc hB (H.kap_kapE hD) hA (H.kap_kapE hD)
        (hd B A D k' k₂ hB hA hD ht' hk'0 ht₂ (by arith6H))).symm
  ·
    exact (H.mulW_desc hB (H.kap_kapE hD) hA (H.kap_kapE hD)
      (hd B A D k' k₁ hB hA hD ht' hk'0 ht₁ (by arith6H))).symm

theorem lemma69_of_x69d (hd : X69d C) {A B D : Wrd m} {k : ℚ} (hA : A ∈ C.SCan C.kapE)
    (hB : B ∈ C.SCan C.kapE) (ht : C.turn A B k) (hk : (C.τ : ℚ) ≤ k)
    (hD : D ∈ C.SCan C.kap) : H.mulW A D = H.mulW B D := by
  have hkb := H.bounded _ _ _ _ hA ht
  obtain ⟨k', ht', hk'⟩ := H.inv_turn _ _ _ ht hk (by arith6H)
  by_cases hbig : (C.n : ℚ) / 2 - C.τ < k
  · exact H.lemma69_big_d hd hA hB ht hbig hD
  · replace hbig := not_lt.mp hbig
    exact (H.lemma69_big_d hd hB hA ht' (by linarith) hD).symm

theorem lemma69 {A B D : Wrd m} {k : ℚ} (hA : A ∈ C.SCan C.kapE) (hB : B ∈ C.SCan C.kapE)
    (ht : C.turn A B k) (hk : (C.τ : ℚ) ≤ k) (hD : D ∈ C.SCan C.kap) :
    H.mulW A D = H.mulW B D :=
  H.lemma69_of_x69d H.x69d hA hB ht hk hD

theorem mulW_left {A A' D : Wrd m} (hD : D ∈ C.SCan C.kap) (h : C.Sim A A') :
    H.mulW A D = H.mulW A' D := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨hX, hY, k, hk, ht⟩ := hst
    exact ih.trans (H.lemma69 hX hY ht hk hD)

theorem mulW_right {A D D' : Wrd m} (hA : A ∈ C.SCan C.kap) (hD : D ∈ C.SCan C.kap)
    (hD' : D' ∈ C.SCan C.kap) (h : C.Sim D D') : H.mulW A D = H.mulW A D' := by
  rw [H.rem67_three (H.kap_kapE hA) (H.kap_kapE hD), H.rem67_three (H.kap_kapE hA) (H.kap_kapE hD'),
    H.mulW_left (H.scan_inv _ _ hA) (H.sim_inv h)]

noncomputable def mulQ : H.Q → H.Q → H.Q :=
  Quotient.lift₂ (fun a b => H.mulW a.1 b.1) (fun a₁ b₁ a₂ b₂ (ha : C.Sim a₁.1 a₂.1)
    (hb : C.Sim b₁.1 b₂.1) =>
    (H.mulW_left b₁.2 ha).trans (H.mulW_right a₂.2 b₁.2 b₂.2 hb))

noncomputable instance : Mul H.Q := ⟨H.mulQ⟩
noncomputable instance : One H.Q := ⟨H.toQ []⟩
noncomputable instance : Inv H.Q := ⟨H.invQ⟩

theorem toQ_mul {A B : Wrd m} (hA : A ∈ C.SCan C.kap) (hB : B ∈ C.SCan C.kap) :
    H.toQ A * H.toQ B = H.mulW A B := by
  rw [H.toQ_of hA, H.toQ_of hB]; rfl

theorem one_def : (1 : H.Q) = H.toQ [] := rfl

theorem inv_def (q : H.Q) : q⁻¹ = H.invQ q := rfl

theorem q_mul_one (q : H.Q) : q * 1 = q := by
  induction q using Quotient.inductionOn with
  | h a => rw [one_def, ← H.toQ_of a.2, H.toQ_mul a.2 H.nil_kap, H.rem67_one a.2]

theorem q_one_mul (q : H.Q) : 1 * q = q := by
  induction q using Quotient.inductionOn with
  | h a => rw [one_def, ← H.toQ_of a.2, H.toQ_mul H.nil_kap a.2, H.rem67_one_left a.2]

theorem q_inv_mul (q : H.Q) : q⁻¹ * q = 1 := by
  induction q using Quotient.inductionOn with
  | h a =>
    rw [inv_def, ← H.toQ_of a.2, H.invQ_toQ a.2, H.toQ_mul (H.scan_inv _ _ a.2) a.2, one_def]
    have := H.rem67_inv (H.scan_inv _ _ a.2)
    rwa [FreeGroup.invRev_invRev] at this

theorem rem610i {κ : ℚ} (hκ : (C.n : ℚ) / 2 ≤ κ) {D D₁ : Wrd m} (hD : D ∈ C.SCan κ)
    (hp : D₁ <+: D) : C.canPrev D₁ ∈ C.SCan (κ + C.τ) := by
  obtain ⟨D₁', E, h1, hE, heq⟩ := H.ih12 D D₁ (H.scan_sub κ hD) hp
  have hmem : D₁' ++ E ++ [] ∈ C.CanPrev := by
    rw [List.append_nil, ← heq]; exact H.canPrev_mem _
  have := H.bk1 κ D D₁' E [] hκ hD (h1.trans hp) hE (by simp) hmem
  rwa [List.append_nil, ← heq] at this

theorem rem610ii {κ : ℚ} (hκ : (C.n : ℚ) / 2 ≤ κ) {D : Wrd m} (hD : D ∈ C.SCan κ)
    (x : Fin m × Bool) : C.canPrev (D ++ [x]) ∈ C.SCan (κ + C.τ) := by
  obtain ⟨D', E, z, h1, hE, hz, heq⟩ := H.ih10 D x (H.scan_sub κ hD)
  have hmem : D' ++ E ++ z ∈ C.CanPrev := by rw [← heq]; exact H.canPrev_mem _
  rw [heq]; exact H.bk1 κ D D' E z hκ hD h1 hE hz hmem

theorem mul_letter {B : Wrd m} (hB : B ∈ C.SCan C.kap) (x : Fin m × Bool)
    (hz : C.canPrev (B ++ [x]) ∈ C.SCan C.kap) :
    H.toQ B * H.toQ [x] = H.toQ (C.canPrev (B ++ [x])) := by
  rw [H.toQ_mul hB (H.letter_kap x)]
  exact H.mulW_triv (H.kap_kapE hB) (H.kap_kapE (H.letter_kap x)) hz

theorem lemma611 (D : Wrd m) (h : ∀ s ≤ D.length, C.canPrev (D.take s) ∈ C.SCan C.kap) :
    D.foldl (fun q x => q * H.toQ [x]) 1 = H.toQ (C.canPrev D) := by
  induction D using List.reverseRecOn with
  | nil => rw [H.canPrev_nil]; rfl
  | append_singleton L x ih =>
    have hL : ∀ s ≤ L.length, C.canPrev (L.take s) ∈ C.SCan C.kap := by
      intro s hs
      have := h s (by simp; omega)
      rwa [List.take_append_of_le_length hs] at this
    have hLx : C.canPrev (L ++ [x]) ∈ C.SCan C.kap := by
      have := h (L ++ [x]).length le_rfl
      rwa [List.take_length] at this
    have hcL : C.canPrev L ∈ C.SCan C.kap := by
      have := hL L.length le_rfl
      rwa [List.take_length] at this
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hL,
      H.mul_letter hcL x (by rw [H.cor35_left]; exact hLx), H.cor35_left]

theorem foldl_lam {D : Wrd m} (hD : D ∈ C.SCan C.lam) :
    D.foldl (fun q x => q * H.toQ [x]) 1 = H.toQ D := by
  rw [H.lemma611 D (fun s _ => H.rem610i (by arith6H) hD
    (List.take_prefix s D)), H.ih6 _ (H.scan_sub _ hD)]

theorem assoc_letter (a b : H.Q) (x : Fin m × Bool) :
    (a * b) * H.toQ [x] = a * (b * H.toQ [x]) := by
  obtain ⟨A, hA, rfl⟩ := H.rep_lam a
  obtain ⟨B, hB, rfl⟩ := H.rep_lam b
  have hAk := H.lam_kap hA
  have hBk := H.lam_kap hB
  have hBz : C.canPrev (B ++ [x]) ∈ C.SCan C.kap :=
    H.rem610ii (by arith6H) hB x
  rw [H.mul_letter hBk x hBz]
  obtain ⟨X, hX, hpX, heX⟩ := H.mulW_spec (H.kap_kapE hAk) (H.kap_kapE hBk)
  rw [H.toQ_mul hAk hBk, heX, H.toQ_mul hX (H.letter_kap x), H.toQ_mul hAk hBz]
  have hXz : C.canPrev (X ++ [x]) ∈ C.SCan C.kapE :=
    H.scan_mono _ _ (by arith6H)
      (H.rem610ii (by arith6H) hX x)
  obtain ⟨W, hW, h₁, h₂⟩ := H.x612 A B X x hAk hB hX hpX
  apply H.mulW_common (H.kap_kapE hX) (H.kap_kapE (H.letter_kap x)) (H.kap_kapE hAk)
    (H.kap_kapE hBz) hW _ h₂
  rw [H.prod_triv X [x] (H.kap_kapE hX) (H.kap_kapE (H.letter_kap x)) hXz]
  exact h₁

theorem assoc_fold (a b : H.Q) (L : List (Fin m × Bool)) :
    a * b * L.foldl (fun q x => q * H.toQ [x]) 1 =
      a * (b * L.foldl (fun q x => q * H.toQ [x]) 1) := by
  induction L using List.reverseRecOn with
  | nil => simp only [List.foldl_nil, H.q_mul_one]
  | append_singleton L x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← H.assoc_letter (a * b), ih, H.assoc_letter, H.assoc_letter]

theorem lemma612 (a b c : H.Q) : a * b * c = a * (b * c) := by
  obtain ⟨D, hD, rfl⟩ := H.rep_lam c
  rw [← H.foldl_lam hD]
  exact H.assoc_fold a b D

noncomputable instance instGroup : Group H.Q :=
  Group.ofLeftAxioms H.lemma612 H.q_one_mul H.q_inv_mul

noncomputable def phi : FreeGroup (Fin m) →* H.Q :=
  FreeGroup.lift (fun i => H.toQ [(i, true)])

theorem toQ_letter_inv (i : Fin m) : (H.toQ [(i, true)])⁻¹ = H.toQ [(i, false)] := by
  apply inv_eq_of_mul_eq_one_right
  have e : invRev [(i, true)] = [(i, false)] := rfl
  have := H.rem67_inv (H.letter_kap (i, true))
  rw [e] at this
  rw [H.toQ_mul (H.letter_kap _) (H.letter_kap _), this]
  rfl

theorem phi_mk (L : Wrd m) : H.phi (FreeGroup.mk L) = (L.map fun x => H.toQ [x]).prod := by
  unfold phi
  rw [FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  cases b
  · exact H.toQ_letter_inv i
  · rfl

theorem foldl_eq_prod (L : Wrd m) :
    L.foldl (fun q x => q * H.toQ [x]) 1 = (L.map fun x => H.toQ [x]).prod := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton]

theorem phi_prefix (D : Wrd m) (h : ∀ s ≤ D.length, C.canPrev (D.take s) ∈ C.SCan C.kap) :
    H.phi (FreeGroup.mk D) = H.toQ (C.canPrev D) := by
  rw [H.phi_mk, ← H.foldl_eq_prod, H.lemma611 D h]

theorem rem615 {D : Wrd m} (hD : D ∈ C.SCan C.lam) : H.phi (FreeGroup.mk D) = H.toQ D := by
  rw [H.phi_mk, ← H.foldl_eq_prod, H.foldl_lam hD]

theorem cor618 (L6 : Lemma617Input C) {R : Wrd m} (hR : R ∈ C.RelPrev ∪ C.RelTop) {s : ℕ}
    (hs : s ≤ (R.length + 1) / 2) :
    H.phi (FreeGroup.mk (R.take s)) = H.toQ (C.canPrev (R.take s)) := by
  apply H.phi_prefix
  intro j _
  rw [List.take_take]
  exact L6.pref R _ hR (le_trans (min_le_right _ _) hs)

theorem phi_rel (L6 : Lemma617Input C) {R : Wrd m} (hR : R ∈ C.RelPrev ∪ C.RelTop) :
    H.phi (FreeGroup.mk R) = 1 := by
  have hRPT : R = R.take ((R.length + 1) / 2) ++ R.drop ((R.length + 1) / 2) :=
    (List.take_append_drop _ R).symm
  generalize hs : (R.length + 1) / 2 = s at hRPT
  generalize hP : R.take s = P at hRPT
  generalize hT : R.drop s = T at hRPT
  have hTlen : T.length = R.length - s := by rw [← hT, List.length_drop]
  have hlen : (T ++ P).length = R.length := by
    rw [List.length_append, add_comm, ← List.length_append, ← hRPT]
  have hTP : T ++ P ∈ C.RelPrev ∪ C.RelTop := H.rel_cyc P T (hRPT ▸ hR)
  have hPe : H.phi (FreeGroup.mk P) = H.toQ (C.canPrev P) := by
    rw [← hP]; exact H.cor618 L6 hR hs.ge
  have hTe : H.phi (FreeGroup.mk T) = H.toQ (C.canPrev T) := by
    apply H.phi_prefix
    intro j hj
    rw [← List.take_append_of_le_length (l₂ := P) hj]
    exact L6.pref _ _ hTP (by rw [hlen]; omega)
  have hPk : C.canPrev P ∈ C.SCan C.kap := by rw [← hP]; exact L6.pref R s hR hs.ge
  have hTk : C.canPrev T ∈ C.SCan C.kap := by
    have := L6.pref (T ++ P) T.length hTP (by rw [hlen]; omega)
    rwa [List.take_left] at this
  have hprod : C.canPrev (C.canPrev P ++ C.canPrev T) = C.canPrev R := by
    rw [H.cor35_left, H.cor35_right, ← hRPT]
  have hZ : C.prod (C.canPrev P) (C.canPrev T) = [] := by
    rcases hR with hR | hR
    ·
      have hc : C.canPrev R = [] := by
        rw [← H.canPrev_nil, H.ih8]
        unfold Eqv
        rw [← FreeGroup.one_eq_mk, mul_one]
        exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure ⟨R, hR, rfl⟩)
      rw [H.prod_triv _ _ (H.kap_kapE hPk) (H.kap_kapE hTk)
        (by rw [hprod, hc]; exact H.kap_kapE H.nil_kap), hprod, hc]
    ·
      obtain ⟨k, hk, ht⟩ := L6.top R hR
      rw [H.canPrev_nil, ← hprod] at ht
      exact H.seam_first _ _ _ k (H.kap_kapE hPk) (H.kap_kapE hTk) ht hk
        (H.kap_kapE H.nil_kap)
  rw [hRPT, ← FreeGroup.mul_mk, _root_.map_mul, hPe, hTe, H.toQ_mul hPk hTk,
    H.mulW_eq (H.kap_kapE hPk) (H.kap_kapE hTk) H.nil_kap
      (by rw [hZ]; exact Relation.ReflTransGen.refl)]
  rfl

theorem lemma619 (L6 : Lemma617Input C) : C.N ≤ H.phi.ker := by
  unfold Ctx.N
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨R, hR, rfl⟩
  exact MonoidHom.mem_ker.2 (H.phi_rel L6 hR)

theorem sim_eqvN {A B : Wrd m} (h : C.Sim A B) : Eqv C.N A B := H.path_eqvN h

theorem canR_eqvN {A : Wrd m} (hA : A ∈ C.SCan C.mu) : Eqv C.N A (C.canR A) :=
  H.rtg_eqvN (H.canR_turns A hA)

theorem eqvN_sim (L6 : Lemma617Input C) {A₁ A₂ : Wrd m} (hA₁ : A₁ ∈ C.SCan C.kap)
    (hA₂ : A₂ ∈ C.SCan C.kap) (h : Eqv C.N A₁ A₂) : C.Sim A₁ A₂ := by
  obtain ⟨B₁, hB₁, hs₁⟩ := H.cor63_rep hA₁
  obtain ⟨B₂, hB₂, hs₂⟩ := H.cor63_rep hA₂
  have hB : Eqv C.N B₁ B₂ :=
    eqv_trans (eqv_trans (eqv_symm (H.sim_eqvN hs₁)) h) (H.sim_eqvN hs₂)
  have hphi : H.phi (FreeGroup.mk B₁) = H.phi (FreeGroup.mk B₂) := by
    have := H.lemma619 L6 hB
    rw [MonoidHom.mem_ker, _root_.map_mul, _root_.map_inv, inv_mul_eq_one] at this
    exact this
  rw [H.rem615 hB₁, H.rem615 hB₂] at hphi
  apply H.sim_of_toQ hA₁ hA₂
  rw [H.toQ_eq hA₁ (H.lam_kap hB₁) hs₁, hphi, ← H.toQ_eq hA₂ (H.lam_kap hB₂) hs₂]

theorem prop614 (L6 : Lemma617Input C) {A₁ A₂ : Wrd m} (hA₁ : A₁ ∈ C.SCan C.kap)
    (hA₂ : A₂ ∈ C.SCan C.kap) :
    (C.Sim A₁ A₂ ↔ Eqv C.N A₁ A₂) ∧ (Eqv C.N A₁ A₂ ↔ C.canR A₁ = C.canR A₂) := by
  have h21 := H.eqvN_sim L6 hA₁ hA₂
  have h32 : C.canR A₁ = C.canR A₂ → Eqv C.N A₁ A₂ := fun h => by
    have e1 := H.canR_eqvN (H.kapE_mu (H.kap_kapE hA₁))
    have e2 := H.canR_eqvN (H.kapE_mu (H.kap_kapE hA₂))
    rw [h] at e1
    exact eqv_trans e1 (eqv_symm e2)
  exact ⟨⟨H.sim_eqvN, h21⟩, ⟨fun h => H.cor64 (h21 h), h32⟩⟩

theorem cor620 (L6 : Lemma617Input C) {A B D : Wrd m} (hA : A ∈ C.SCan C.lam)
    (hB : B ∈ C.SCan C.lam) (hDA : Eqv C.N D A) (hDB : Eqv C.N D B) : C.canR A = C.canR B :=
  ((H.prop614 L6 (H.lam_kap hA) (H.lam_kap hB)).2).1 (eqv_trans (eqv_symm hDA) hDB)

theorem lam_mu : C.SCan C.lam ⊆ C.SCan C.mu := fun _ h => H.kapE_mu (H.kap_kapE (H.lam_kap h))

open Classical in
noncomputable def lamForm (A : Wrd m) : Wrd m :=
  if h : A ∈ C.CanPrev then Classical.choose (H.cor472 A h) else []

theorem lamForm_spec (A : Wrd m) : H.lamForm (C.canPrev A) ∈ C.SCan C.lam ∧
    Eqv C.N (C.canPrev A) (H.lamForm (C.canPrev A)) := by
  have h := H.canPrev_mem A
  unfold lamForm
  rw [dite_eq_left h]
  exact Classical.choose_spec (H.cor472 _ h)

noncomputable def canFull (A : Wrd m) : Wrd m := C.canR (H.lamForm (C.canPrev A))

theorem canFull_eq (L6 : Lemma617Input C) {A A' : Wrd m} (hA' : A' ∈ C.SCan C.lam)
    (h : Eqv C.N A A') : H.canFull A = C.canR A' := by
  obtain ⟨h1, h2⟩ := H.lamForm_spec A
  exact H.cor620 L6 h1 hA' h2 (eqv_trans (eqv_symm (H.canPrev_eqvN A)) h)

theorem path_canR {P : ℚ → Prop} (hP : ∀ k, P k → (C.τ : ℚ) + 1 ≤ k) {A B : Wrd m}
    (h : C.Path P (C.SCan C.mu) A B) : C.canR A = C.canR B := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
    obtain ⟨hX, hY, k, hk, ht⟩ := hst
    exact ih.trans (H.prop520 _ _ _ hX hY ht (hP k hk))

theorem lemma622 (L6 : Lemma617Input C) {A : Wrd m} (hA : A ∈ C.SCan (C.mu - C.eps)) :
    H.canFull A = C.canR A := by
  obtain ⟨A', hA', hp⟩ := H.lem471 (C.mu - C.eps) C.lam A H.cst.lam_lo
    (by arith6H) (by arith6H) hA
  rw [sub_add_cancel] at hp
  rw [H.canFull_eq L6 hA' (H.path_eqvN hp)]
  exact (H.path_canR (fun k hk => by arith6H) hp).symm

theorem lemma623 (A : Wrd m) : Eqv C.N A (H.canFull A) := by
  obtain ⟨h1, h2⟩ := H.lamForm_spec A
  exact eqv_trans (eqv_trans (H.canPrev_eqvN A) h2) (H.canR_eqvN (H.lam_mu h1))

theorem prop624_ih8 (L6 : Lemma617Input C) (A B : Wrd m) :
    H.canFull A = H.canFull B ↔ Eqv C.N A B := by
  constructor
  · intro h
    have e1 := H.lemma623 A
    have e2 := H.lemma623 B
    rw [h] at e1
    exact eqv_trans e1 (eqv_symm e2)
  · intro h
    obtain ⟨hA1, hA2⟩ := H.lamForm_spec A
    obtain ⟨hB1, hB2⟩ := H.lamForm_spec B
    unfold canFull
    have : Eqv C.N (H.lamForm (C.canPrev A)) (H.lamForm (C.canPrev B)) :=
      eqv_trans (eqv_symm hA2) (eqv_trans (eqv_symm (H.canPrev_eqvN A))
        (eqv_trans h (eqv_trans (H.canPrev_eqvN B) hB2)))
    exact ((H.prop614 L6 (H.lam_kap hA1) (H.lam_kap hB1)).2).1 this

theorem prop624_ih6 (L6 : Lemma617Input C) {A : Wrd m} (hA : A ∈ Set.range H.canFull) :
    H.canFull A = A := by
  obtain ⟨X, rfl⟩ := hA
  exact (H.prop624_ih8 L6 _ _).2 (eqv_symm (H.lemma623 X))

theorem sim_nil {A : Wrd m} (h : C.Sim [] A) : A = [] := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨B, ⟨_, _, k, _, ht⟩, _⟩
  · exact h.symm
  · exact absurd ht (H.no_turn_nil _ _)

theorem lemma627 (L6 : Lemma617Input C) {A : Wrd m} (hA : A ∈ C.SCan C.kap) (hne : A ≠ []) :
    FreeGroup.mk A ∉ C.N := by
  intro hmem
  have h : Eqv C.N A [] := by
    unfold Eqv
    rw [← FreeGroup.one_eq_mk, mul_one]
    exact Subgroup.inv_mem _ hmem
  have hs := ((H.prop614 L6 hA H.nil_kap).1).2 h
  exact hne (H.sim_nil (H.sim_symm hs))

theorem path_ne_nil {X Y : Wrd m} (hX : X ≠ []) (μ₁ μ₂ : ℚ) (h1 : (C.τ : ℚ) ≤ μ₂ - C.eps)
    (h2 : μ₁ + C.eps < (C.n : ℚ) - (3 * C.τ + 1))
    (h : C.Path (fun k => μ₂ - C.eps < k) (C.SCan (μ₁ + C.eps)) X Y) : Y ≠ [] := by
  rintro rfl
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨Z, _, hZ, _, k, hk, ht⟩
  · exact hX h.symm
  · have hb := H.bounded _ _ _ _ hZ ht
    obtain ⟨k', ht', _⟩ := H.inv_turn _ _ _ ht (by linarith) (by linarith)
    exact H.no_turn_nil _ _ ht'

theorem cor628 (L6 : Lemma617Input C) {A : Wrd m} (hA : A ∈ Set.range H.canFull)
    {L U R : Wrd m} (hLUR : A = L ++ U ++ R) (hU : U ≠ []) : FreeGroup.mk U ∉ C.N := by
  obtain ⟨X, rfl⟩ := hA
  obtain ⟨hX1, _⟩ := H.lamForm_spec X
  have hAl : H.canFull X ∈ C.SCan C.lamR := H.lem519 _ (H.lam_mu hX1)
  have hcU : C.canPrev U ≠ [] := by
    intro h0
    apply H.ih9 _ L U R (H.scan_sub _ hAl) hLUR hU
    have : C.canPrev U = C.canPrev [] := by rw [h0, H.canPrev_nil]
    exact eqv_symm ((H.ih8 U []).1 this)
  have hcm : C.canPrev U ∈ C.SCan (C.lamR + 2 * C.τ) :=
    H.sub_scan C.lamR _ L U R H.cst.lamR_lo hAl hLUR
  obtain ⟨U₁, hU₁, hp⟩ := H.lem471 (C.lamR + 2 * C.τ) C.lam _ H.cst.lam_lo
    (by arith6H) (by arith6H) hcm
  have hU₁ne : U₁ ≠ [] := H.path_ne_nil hcU _ _ (by arith6H)
    (by arith6H) hp
  have hnot := H.lemma627 L6 (H.lam_kap hU₁) hU₁ne
  intro hmem
  apply hnot
  have hUU₁ : Eqv C.N U U₁ := eqv_trans (H.canPrev_eqvN U) (H.path_eqvN hp)
  unfold Eqv at hUU₁
  have := C.N.mul_mem hmem hUU₁
  rwa [mul_inv_cancel_left] at this

end Hyp

end BurnsideOdd.Sec6
