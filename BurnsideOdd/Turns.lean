import BurnsideOdd.ListForms
import Mathlib.Data.Set.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.Tactic.Group

namespace BurnsideOdd

variable {α : Type*}

def winv (inv : α → α) (w : List α) : List α := (w.reverse).map inv

theorem winv_length (inv : α → α) (w : List α) : (winv inv w).length = w.length := by
  simp [winv]

theorem winv_append (inv : α → α) (x y : List α) :
    winv inv (x ++ y) = winv inv y ++ winv inv x := by
  simp [winv]

theorem flatten_replicate_succ' (n : ℕ) (x : List α) :
    (List.replicate (n + 1) x).flatten = (List.replicate n x).flatten ++ x := by
  rw [List.replicate_succ', List.flatten_append]
  simp

theorem flatten_replicate_add (m n : ℕ) (x : List α) :
    (List.replicate (m + n) x).flatten =
      (List.replicate m x).flatten ++ (List.replicate n x).flatten := by
  rw [List.replicate_add, List.flatten_append]

theorem winv_pow (inv : α → α) (a : List α) (n : ℕ) :
    winv inv (List.replicate n a).flatten = (List.replicate n (winv inv a)).flatten := by
  induction n with
  | zero => simp [winv]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, winv_append, ih, flatten_replicate_succ']

structure RankCtx (α : Type*) where
  inv : α → α
  n : ℕ
  τ : ℕ
  S : ℕ
  Root : Set (List α)
  Can : Set (List α)
  can : List α → List α
  Tri : List α → List α → List α → Prop
  G : Type
  grp : Group G
  cls : List α → G

namespace RankCtx

variable (C : RankCtx α)

instance instGroup : Group C.G := C.grp

def Side (D : List α) : Prop :=
  ∃ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ ∧ (D = D₁ ∨ D = D₂ ∨ D = D₃)

def IsFrac (u : List α) : Prop := ∃ a ∈ C.Root, FracPower a u

def MaxOcc (L u R : List α) : Prop :=
  C.IsFrac u ∧ ∀ x y L₀ R₀, L = L₀ ++ x → R = y ++ R₀ → C.IsFrac (x ++ u ++ y) →
    x = [] ∧ y = []

def IsCompl (a u v : List α) : Prop :=
  ∃ w, u ++ w = (List.replicate C.n a).flatten ∧ v = winv C.inv w

structure Type2 (L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α) : Prop where
  hL : L = L' ++ D₁
  hR : R = E₂ ++ R'
  hv : v = D₂ ++ v' ++ E₁
  hres : C.can (L ++ v ++ R) = L' ++ D₃ ++ v' ++ E₃ ++ R'
  hne : v' ≠ []
  triD : C.Tri D₁ D₂ D₃
  triE : C.Tri E₁ E₂ E₃

structure Axioms : Prop where
  inv_inv : ∀ x, C.inv (C.inv x) = x
  inv_ne : ∀ x, C.inv x ≠ x
  root_primitive : ∀ a ∈ C.Root, Primitive a
  root_rotate : ∀ a ∈ C.Root, ∀ k, a.rotate k ∈ C.Root
  root_inv : ∀ a ∈ C.Root, winv C.inv a ∈ C.Root
  cor_4_6 : ∀ x ∈ C.Root, ∀ y ∈ C.Root, ¬ ((List.replicate C.τ x).flatten <:+: y)
  side_runs : ∀ D, C.Side D → ∀ a ∈ C.Root,
    ¬ ((List.replicate C.S a).flatten <:+: D)
  lemma_4_25 : ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R →
    C.IsCompl a u v → C.τ * a.length ≤ u.length →
    u.length + 2 * (C.τ * a.length) ≤ C.n * a.length →
    ∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R'
  lemma_4_35_left : ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R →
    C.IsCompl a u v → C.τ * a.length ≤ u.length → u.length < C.n * a.length →
    ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
    ∀ x N, x <:+ L' ++ D₃ → x <:+ (List.replicate N (winv C.inv a)).flatten ++ D₂ →
      x.length ≤ max D₂.length D₃.length
  lemma_4_35_right : ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R →
    C.IsCompl a u v → C.τ * a.length ≤ u.length → u.length < C.n * a.length →
    ∀ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' →
    ∀ y N, y <+: E₃ ++ R' →
      y <+: E₁ ++ winv C.inv u ++ (List.replicate N (winv C.inv a)).flatten →
      y.length ≤ max E₁.length E₃.length
  cls_nil : C.cls [] = 1
  cls_append : ∀ x y, C.cls (x ++ y) = C.cls x * C.cls y
  cls_inv : ∀ x, C.cls [C.inv x] = (C.cls [x])⁻¹
  can_cls : ∀ A, C.cls (C.can A) = C.cls A
  can_eq_of_cls : ∀ A B, C.cls A = C.cls B → C.can A = C.can B
  can_of_mem : ∀ A ∈ C.Can, C.can A = A
  tri_cls : ∀ D₁ D₂ D₃, C.Tri D₁ D₂ D₃ → C.cls D₁ * C.cls D₂ = C.cls D₃
  can_mem : ∀ A, C.can A ∈ C.Can
  ih_11 : ∀ a ∈ C.Root, ∀ L₁ R₁ L₂ R₂ N, C.τ ≤ N →
    L₁ ++ (List.replicate C.τ a).flatten ++ R₁ ∈ C.Can →
    L₂ ++ (List.replicate C.τ a).flatten ++ R₂ ∈ C.Can →
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ C.Can

end RankCtx

end BurnsideOdd
