import BurnsideOdd.Sp12EG
import BurnsideOdd.Tau11.AssemblyGeometry

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.CLPREP

open RankCtx RankR Ind Final GapMid RunCls Sp12C S71 S47h Sp12D Sp12E AssemblyGeometry

section Defs

open Classical

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

def Slot (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (P wd S a v W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  Sp12E.PrepSlot s.val w.A w.B w.left w.side w.right w.V w.a₀ w.a₁ w.G w.L w.R w.kr w.mm
    g.X g.left g.middle g.right g.s₀ g.s₃ g.pp g.qq g.sL g.sR P wd S a v W₁ W₂ W₃ W₄ ∧
  Sp12E.Shape s.val P g.left g.middle g.right wd S a v W₁ W₂ W₃ W₄

def cutAt {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (x : ℕ) : ℕ := mPos g.s₀ g.pp g.qq g.sL x

noncomputable def cw11 (w : AssemblyGeometry.Window s) (x : ℕ) : ℕ := clamp w.q (w.q + 11*w.V.length) x

def c0 {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) : ℕ := cutAt g g.left.length
def c1 {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (W₁ : Wd m) : ℕ := cutAt g (g.left.length + W₁.length)
def c2 {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ : Wd m) : ℕ :=
  cutAt g (g.left.length + W₁.length + W₂.length)
def c3 {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ : Wd m) : ℕ :=
  cutAt g (g.left.length + W₁.length + W₂.length + W₃.length)
def c4 {w : AssemblyGeometry.Window s} (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  cutAt g (g.left.length + W₁.length + W₂.length + W₃.length + W₄.length)

noncomputable def cntL (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) : ℕ :=
  (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 10
    (max w.q g.raw) (min (w.q + 11*w.V.length) (c0 g))).card
noncomputable def cntR (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (inside (fun j => w.q + w.kr % w.V.length + j*w.V.length) w.mark.length 10
    (max w.q (c4 g W₁ W₂ W₃ W₄)) (min (w.q + 11*w.V.length) g.rawEnd)).card

def LE (w : AssemblyGeometry.Window s) : Prop :=
  LeftEnd s.val (s.val.dec (k+1)) w.left w.side w.right w.V w.a₀ w.a₁ w.L w.kr w.mm
def RE (w : AssemblyGeometry.Window s) : Prop :=
  RightEnd s.val (s.val.dec (k+1)) w.left w.side w.right w.V w.L w.kr

def MMidR (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  max w.q (c4 g W₁ W₂ W₃ W₄) ≤ w.q + w.kr % w.V.length + 10*w.V.length ∧
    w.q + w.kr % w.V.length + 10*w.V.length + w.mark.length ≤ min (w.q + 11*w.V.length) g.rawEnd

def REx (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  RE w ∨ MMidR w g W₁ W₂ W₃ W₄

def ClipL (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) : Prop := g.raw < w.q ∧ w.q < c0 g
def ClipR (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : Prop :=
  c4 g W₁ W₂ W₃ W₄ < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd

noncomputable def natFlanks (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) : ℕ :=
  (if w.q < g.s₀ then 1 else 0) + (if g.s₃ < w.q + 11*w.V.length then 1 else 0)
noncomputable def natClips (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (if g.raw < w.q ∧ w.q < c0 g then 1 else 0) +
    (if c4 g W₁ W₂ W₃ W₄ < w.q + 11*w.V.length ∧ w.q + 11*w.V.length < g.rawEnd then 1 else 0)
noncomputable def natArms (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (if max w.q g.raw < min (w.q + 11*w.V.length) (c0 g) then 1 else 0) +
    (if max w.q (c4 g W₁ W₂ W₃ W₄) < min (w.q + 11*w.V.length) g.rawEnd then 1 else 0)
noncomputable def natSides (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ : Wd m) : ℕ :=
  (if cw11 w (c0 g) < cw11 w (c1 g W₁) then 1 else 0) +
    (if cw11 w (c2 g W₁ W₂) < cw11 w (c3 g W₁ W₂ W₃) then 1 else 0)
noncomputable def natPeriodic (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (if cw11 w (c1 g W₁) < cw11 w (c2 g W₁ W₂) then 1 else 0) +
    (if cw11 w (c3 g W₁ W₂ W₃) < cw11 w (c4 g W₁ W₂ W₃ W₄) then 1 else 0)
noncomputable def natCharge (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  (if ClipL w g ∧ LE w ∧ 0 < cntL w g then 1 else 0) +
    (if ClipR w g W₁ W₂ W₃ W₄ ∧ REx w g W₁ W₂ W₃ W₄ ∧ 0 < cntR w g W₁ W₂ W₃ W₄ then 1 else 0)
noncomputable def natMarks (w : AssemblyGeometry.Window s) (g : AssemblyGeometry.ProductCuts w) (W₁ W₂ W₃ W₄ : Wd m) : ℕ :=
  cntL w g + cntR w g W₁ W₂ W₃ W₄ - natCharge w g W₁ W₂ W₃ W₄

def Caps (f e k s j M : ℕ) (sat : Prop) : Prop :=
  (k ≤ 1 → M ≤ 2*k+2*e ∧ (f+e=2 → 0<j → 0<s → M≤2*e) ∧ (s=2 → j=1 → M≤2*e)) ∧
  (k=2 → M≤2*e ∨ (s≤1 ∧ j=0 ∧ M≤2+2*e)) ∧
  (k=2 → f+e=2 → s=2 → j=1 → M=2*e → sat)

end Defs

abbrev SatP (m n : ℕ) : Type :=
  ∀ (k : ℕ) (s : Final5.Stage3 m n 11 (k+1)) (w : AssemblyGeometry.Window s), AssemblyGeometry.ProductCuts w → Prop

def PreparedGeometryWith (m n : ℕ) (Sat : SatP m n) : Prop :=
  ∀ k (s : Final5.Stage3 m n 11 (k+1+1)) (w : AssemblyGeometry.Window s), Nonempty (AssemblyGeometry.ProductCuts w) →
    Tight s.val w.V → ¬w.passing → w.prepared →
    MarkGrid w ∨ ∃ (g : AssemblyGeometry.ProductCuts w) (b : Budget) (l r : ℕ), ActualArms w g b l r ∧
      (b.arms ≤ 1 → b.marks ≤ 2*b.arms+2*b.clips ∧
        (b.flanks+b.clips=2 → 0<b.periodic → 0<b.sides → b.marks≤2*b.clips) ∧
        (b.sides=2 → b.periodic=1 → b.marks≤2*b.clips)) ∧
      (b.arms=2 → b.marks≤2*b.clips ∨
        (b.sides≤1 ∧ b.periodic=0 ∧ b.marks≤2+2*b.clips)) ∧
      (b.arms=2 → b.flanks+b.clips=2 → b.sides=2 → b.periodic=1 → b.marks=2*b.clips →
        Sat (k+1) s w g)

section Proofs

variable {m n k : ℕ} {s : Final5.Stage3 m n 11 (k+1)}

theorem shape_nil {T : RankCtx (Fin m × Bool)} {P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ : Wd m}
    (h : ShapeA T P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨ ShapeB3 T P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨
      ShapeB4 T P L₀ M R₀ w S a v W₁ W₂ W₃ W₄ ∨ ShapeC T P L₀ M R₀ w S a v W₁ W₂ W₃ W₄) :
    W₂ = [] ∨ W₄ = [] := by
  rcases h with (h | h | h) | h | h | h
  · exact Or.inr h.2.2.2.2.2.2.2.2
  · obtain ⟨_,_,_,_,_,_,_⟩ := h; exact Or.inr (by assumption)
  · obtain ⟨_,_,_,h2,_⟩ := h; exact Or.inl h2
  · obtain ⟨_,_,_,_,_,_,_,_,h2,h4,_⟩ := h; exact Or.inl h2
  · obtain ⟨_,_,_,_,_,_,_,_,_,h1,h2,h4,_⟩ := h; exact Or.inl h2
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,h1,h2,h4,_⟩ := h; exact Or.inl h2

theorem inside_clamp_le {z : ℕ → ℕ} {ℓ N N' q e c l : ℕ} (hN : N ≤ N') (hℓ : 0 < ℓ) :
    (inside z ℓ N (clamp q e c) (clamp q e l)).card ≤ (inside z ℓ N' (max q c) (min e l)).card := by
  apply Finset.card_le_card
  intro j hj
  simp only [inside, Finset.mem_filter, Finset.mem_range] at hj ⊢
  obtain ⟨h1, h2, h3⟩ := hj
  simp only [clamp] at h2 h3
  refine ⟨by omega, by omega, by omega⟩

theorem inside_clamp_succ {z : ℕ → ℕ} {ℓ N q e c l x : ℕ} (hℓ : 0 < ℓ) (hx : x ≤ 1)
    (hit : x = 1 → max q c ≤ z (N+1) ∧ z (N+1) + ℓ ≤ min e l) :
    (inside z ℓ N (clamp q e c) (clamp q e l)).card ≤ (inside z ℓ (N+1) (max q c) (min e l)).card - x ∧
      x ≤ (inside z ℓ (N+1) (max q c) (min e l)).card := by
  have base := inside_clamp_le (z := z) (q := q) (e := e) (c := c) (l := l) (Nat.le_succ N) hℓ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
  · simp only [Nat.sub_zero, Nat.zero_le, and_true]; exact base
  obtain ⟨h1, h2⟩ := hit rfl
  have notin : N+1 ∉ inside z ℓ N (clamp q e c) (clamp q e l) := by
    simp [inside]
  have sub : insert (N+1) (inside z ℓ N (clamp q e c) (clamp q e l)) ⊆
      inside z ℓ (N+1) (max q c) (min e l) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [inside, Finset.mem_filter, Finset.mem_range]; omega
    · have := Finset.card_le_card (s := {j}) (t := inside z ℓ (N+1) (max q c) (min e l))
      simp only [inside, Finset.mem_filter, Finset.mem_range] at hj ⊢
      obtain ⟨a1, a2, a3⟩ := hj
      simp only [clamp] at a2 a3
      refine ⟨by omega, by omega, by omega⟩
  have := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem notin] at this
  omega

end Proofs

section Arith

theorem ind {p : Prop} {d : Decidable p} : @ite ℕ p d 1 0 ≤ 1 ∧ (@ite ℕ p d 1 0 = 1 ↔ p) := by
  split <;> simp_all

theorem pair {p q : Prop} {d : Decidable p} {e : Decidable q} :
    ∃ x y : ℕ, @ite ℕ p d 1 0 + @ite ℕ q e 1 0 = x + y ∧ x ≤ 1 ∧ y ≤ 1 ∧ (x = 1 ↔ p) ∧
      (y = 1 ↔ q) :=
  ⟨_, _, rfl, ind.1, ind.1, ind.2, ind.2⟩

end Arith

end BurnsideOdd.CLPREP
