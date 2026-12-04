import BurnsideOdd.Section44b
import BurnsideOdd.CorrespondingRight
import BurnsideOdd.Maximal
import BurnsideOdd.GenInv
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

namespace BurnsideOdd

namespace S47

variable {α : Type*}

theorem frac_sub {a w w' : List α} (h : FracPower a w) (hi : w' <:+: w) : FracPower a w' := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hi.trans hk⟩

theorem infix2_cases {x P M : List α} (h : x <:+: P ++ M) :
    x <:+: P ∨ x <:+: M ∨ ∃ x₁ x₂, x = x₁ ++ x₂ ∧ x₁ <:+ P ∧ x₂ <+: M := by
  obtain ⟨s, t, hst⟩ := h
  have e : s ++ (x ++ t) = P ++ M := by rw [← List.append_assoc]; exact hst
  rcases List.append_eq_append_iff.mp e with ⟨a', hP, hxt⟩ | ⟨c', hs, hM⟩
  · rcases List.append_eq_append_iff.mp hxt with ⟨a'', ha', ht⟩ | ⟨c'', hx, hM⟩
    · exact Or.inl ⟨s, a'', by rw [hP, ha']; simp⟩
    · exact Or.inr (Or.inr ⟨a', c'', hx, ⟨s, hP.symm⟩, ⟨t, hM.symm⟩⟩)
  · exact Or.inr (Or.inl ⟨c', t, by rw [hM]; simp⟩)

theorem infix3_cases {x X Y Z : List α} (h : x <:+: X ++ Y ++ Z) :
    x <:+: X ∨ x <:+: Y ∨ x <:+: Z ∨
    (∃ x₁ x₂, x = x₁ ++ x₂ ∧ x₁ <:+ X ∧ x₂ <+: Y) ∨
    (∃ x₂ x₃, x = x₂ ++ x₃ ∧ x₂ <:+ Y ∧ x₃ <+: Z) ∨
    (∃ x₁ x₃, x = x₁ ++ Y ++ x₃ ∧ x₁ <:+ X ∧ x₃ <+: Z) := by
  rw [List.append_assoc] at h
  rcases infix2_cases h with h1 | h1 | ⟨x₁, x₂, hx, h1, h2⟩
  · exact Or.inl h1
  · rcases infix2_cases h1 with h3 | h3 | ⟨y₂, y₃, hy, h4, h5⟩
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y₂, y₃, hy, h4, h5⟩))))
  · obtain ⟨t, ht⟩ := h2
    rcases List.append_eq_append_iff.mp ht with ⟨a', hY, -⟩ | ⟨c', hx₂, hZ⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x₁, x₂, hx, h1, ⟨a', hY.symm⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨x₁, c', by rw [hx, hx₂, List.append_assoc],
        h1, ⟨t, hZ.symm⟩⟩))))

theorem cut2 {P₁ w S₁ X Y : List α} (h : P₁ ++ w ++ S₁ = X ++ Y) :
    (∃ X₂, X = P₁ ++ w ++ X₂ ∧ S₁ = X₂ ++ Y) ∨ (∃ Y₁, P₁ = X ++ Y₁ ∧ Y = Y₁ ++ w ++ S₁) ∨
    (∃ w₁ w₂, w = w₁ ++ w₂ ∧ X = P₁ ++ w₁ ∧ Y = w₂ ++ S₁) := by
  have e : P₁ ++ (w ++ S₁) = X ++ Y := by rw [← List.append_assoc]; exact h
  rcases List.append_eq_append_iff.mp e with ⟨a', hX, hwS⟩ | ⟨c', hP, hY⟩
  · rcases List.append_eq_append_iff.mp hwS with ⟨a'', ha', hS⟩ | ⟨c'', hw, hY⟩
    · exact Or.inl ⟨a'', by rw [hX, ha', List.append_assoc], hS⟩
    · exact Or.inr (Or.inr ⟨a', c'', hw, hX, hY⟩)
  · exact Or.inr (Or.inl ⟨c', hP, by rw [hY, List.append_assoc]⟩)

theorem periodic_agree {β : Type*} {f g : ℕ → β} {p : ℕ} (hp : 0 < p)
    (hf : ∀ i, f (i + p) = f i) (hg : ∀ i, g (i + p) = g i)
    (h : ∀ i, i < p → f i = g i) : ∀ i, f i = g i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rcases Nat.lt_or_ge i p with hi | hi
    · exact h i hi
    · have e : i = (i - p) + p := by omega
      rw [e, hf, hg]
      exact ih _ (by omega)

theorem frac_glue {c d x₁ x₂ y : List α} (hc : 0 < c.length) (hcd : c.length = d.length)
    (h1 : FracPower c (x₁ ++ x₂)) (h2 : FracPower d (x₂ ++ y)) (hl : c.length ≤ x₂.length) :
    FracPower c (x₁ ++ x₂ ++ y) := by
  obtain ⟨ρ, hρ⟩ := h1.letters
  obtain ⟨ρ', hρ'⟩ := h2.letters
  have hagree : ∀ i, pw c (ρ + x₁.length + i) = pw d (ρ' + i) := by
    refine periodic_agree (p := c.length) hc (fun i => ?_) (fun i => ?_) (fun i hi => ?_)
    · show pw c (ρ + x₁.length + (i + c.length)) = pw c (ρ + x₁.length + i)
      rw [← Nat.add_assoc, pw_add_length]
    · show pw d (ρ' + (i + c.length)) = pw d (ρ' + i)
      rw [← Nat.add_assoc, hcd, pw_add_length]
    · have hi2 : i < x₂.length := by omega
      have e1 := hρ (x₁.length + i) (by rw [List.length_append]; omega)
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at e1
      have e2 := hρ' i (by rw [List.length_append]; omega)
      rw [List.getElem?_append_left hi2] at e2
      rw [Nat.add_assoc, ← e1, e2]
  refine fracPower_of_letters hc (ρ := ρ) (fun i hi => ?_)
  rcases Nat.lt_or_ge i x₁.length with h | h
  · have e := hρ i (by rw [List.length_append]; omega)
    rw [List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_left h]
    rw [List.getElem?_append_left h] at e
    exact e
  · rw [List.append_assoc, List.getElem?_append_right h]
    have hi' : i - x₁.length < (x₂ ++ y).length := by
      simp only [List.length_append] at hi ⊢
      omega
    rw [hρ' _ hi', ← hagree, show ρ + x₁.length + (i - x₁.length) = ρ + i by omega]

def eps (C : RankCtx α) : ℚ := 2 * (C.τ : ℚ) + 1

def Bounded (C : RankCtx α) (κ : ℚ) (X : List α) : Prop :=
  ∀ c ∈ C.Root, ∀ x : List α, x <:+: X → FracPower c x → (x.length : ℚ) ≤ κ * c.length

def SCan (C : RankCtx α) (κ : ℚ) : Set (List α) := {X | X ∈ C.Can ∧ Bounded C κ X}

def Short (C : RankCtx α) (k : ℕ) (X : List α) : Prop :=
  ∀ c ∈ C.Root, ∀ x : List α, x <:+: X → FracPower c x → x.length < k * c.length

def Free (C : RankCtx α) (k : ℕ) (X : List α) : Prop :=
  ∀ c ∈ C.Root, ¬ ((List.replicate k c).flatten <:+: X)

def Big (C : RankCtx α) (k : ℚ) (w : List α) : Prop :=
  ∃ c ∈ C.Root, FracPower c w ∧ k * c.length ≤ w.length

def BigS (C : RankCtx α) (k : ℚ) (w : List α) : Prop :=
  ∃ c ∈ C.Root, FracPower c w ∧ k * c.length < w.length

variable {C : RankCtx α}

theorem Bounded.infix {κ : ℚ} {X Y : List α} (h : Bounded C κ X) (hY : Y <:+: X) :
    Bounded C κ Y :=
  fun c hc x hx hf => h c hc x (hx.trans hY) hf

theorem Bounded.mono {κ κ' : ℚ} {X : List α} (h : Bounded C κ X) (hk : κ ≤ κ') :
    Bounded C κ' X := by
  intro c hc x hx hf
  have h1 := h c hc x hx hf
  have h2 : κ * (c.length : ℚ) ≤ κ' * c.length :=
    mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
  linarith

theorem Bounded.append {k₁ k₂ : ℚ} {X Y : List α} (h₁ : Bounded C k₁ X) (h₂ : Bounded C k₂ Y) :
    Bounded C (k₁ + k₂) (X ++ Y) := by
  intro c hc x hx hf
  obtain ⟨x₁, x₂, rfl, i1, i2⟩ := S44b.infix_append_split hx
  have b1 := h₁ c hc x₁ i1 (frac_sub hf ⟨[], x₂, by simp⟩)
  have b2 := h₂ c hc x₂ i2 (frac_sub hf ⟨x₁, [], by simp⟩)
  rw [List.length_append, Nat.cast_add]
  linarith

theorem Short.infix {k : ℕ} {X Y : List α} (h : Short C k X) (hY : Y <:+: X) : Short C k Y :=
  fun c hc x hx hf => h c hc x (hx.trans hY) hf

theorem Short.mono {k k' : ℕ} {X : List α} (h : Short C k X) (hk : k ≤ k') : Short C k' X := by
  intro c hc x hx hf
  have h1 := h c hc x hx hf
  have h2 : k * c.length ≤ k' * c.length := Nat.mul_le_mul_right _ hk
  omega

theorem Short.bounded {k : ℕ} {X : List α} (h : Short C k X) : Bounded C k X := by
  intro c hc x hx hf
  have h1 := h c hc x hx hf
  exact_mod_cast h1.le

theorem short_nil (hC : C.Axioms) {k : ℕ} (hk : 1 ≤ k) : Short C k [] := by
  intro c hc x hx hf
  have := hx.length_le
  have hcl := (hC.root_primitive c hc).length_pos
  have : 1 * c.length ≤ k * c.length := Nat.mul_le_mul_right _ hk
  simp only [List.length_nil] at *
  omega

theorem cast_mul_le {k k' : ℚ} (h : k ≤ k') (n : ℕ) : k * n ≤ k' * n :=
  mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)

theorem root_pos (hC : C.Axioms) {c : List α} (hc : c ∈ C.Root) : 0 < c.length :=
  (hC.root_primitive c hc).length_pos

theorem free_iff_short (hC : C.Axioms) (k : ℕ) (X : List α) : Free C k X ↔ Short C k X := by
  constructor
  · intro h c hc x hx hf
    by_contra hn
    obtain ⟨j, hj⟩ := S44.rot_pow_prefix (root_pos hC hc) hf (k := k) (by omega)
    exact h _ (hC.root_rotate c hc j) (hj.isInfix.trans hx)
  · intro h c hc hin
    have := h c hc _ hin ⟨k, List.infix_refl _⟩
    rw [length_flatten_replicate] at this
    omega

theorem side_short (hC : C.Axioms) {D : List α} (hD : C.Side D) : Short C C.S D :=
  fun _ hc _ hx hf => hC.runs hD hc hf hx

theorem scan_mono {κ κ' : ℚ} (h : κ ≤ κ') : SCan C κ ⊆ SCan C κ' :=
  fun _ hX => ⟨hX.1, hX.2.mono h⟩

theorem nil_mem {κ : ℚ} (hκ : 0 ≤ κ) (hnil : [] ∈ C.Can) : ([] : List α) ∈ SCan C κ := by
  refine ⟨hnil, fun c hc x hx hf => ?_⟩
  have := hx.length_le
  simp only [List.length_nil, Nat.le_zero] at this
  rw [this, Nat.cast_zero]
  exact mul_nonneg hκ (Nat.cast_nonneg _)

theorem letter_mem (hC : C.Axioms) {κ : ℚ} (hκ : 1 ≤ κ) {z : α} (hz : [z] ∈ C.Can) :
    [z] ∈ SCan C κ := by
  refine ⟨hz, fun c hc x hx hf => ?_⟩
  have h1 := hx.length_le
  have h2 := root_pos hC hc
  simp only [List.length_singleton] at h1
  have h3 : (x.length : ℚ) ≤ 1 := by exact_mod_cast h1
  have h4 : (1 : ℚ) ≤ c.length := by exact_mod_cast h2
  nlinarith

theorem winv_infix (inv : α → α) {x X : List α} (h : x <:+: X) : winv inv x <:+: winv inv X := by
  obtain ⟨s, t, rfl⟩ := h
  exact ⟨winv inv t, winv inv s, by rw [winv_append, winv_append, List.append_assoc]⟩

theorem Bounded.inv (hC : C.Axioms) {κ : ℚ} {X : List α} (h : Bounded C κ X) :
    Bounded C κ (BurnsideOdd.winv C.inv X) := by
  intro c hc x hx hf
  have hx' : winv C.inv x <:+: X := by
    have := winv_infix C.inv hx
    rwa [winv_winv hC.inv_inv] at this
  have hf' := fracPower_winv C.inv hf
  have := h _ (hC.root_inv c hc) _ hx' hf'
  rwa [winv_length, winv_length] at this

theorem scan_inv (hC : C.Axioms) (hinv : ∀ X ∈ C.Can, winv C.inv X ∈ C.Can) {κ : ℚ}
    {X : List α} (h : X ∈ SCan C κ) : winv C.inv X ∈ SCan C κ :=
  ⟨hinv X h.1, h.2.inv hC⟩

theorem bounded_iff_max (hC : C.Axioms) {κ : ℚ} (hκ : (C.τ : ℚ) + 1 ≤ κ) (X : List α) :
    Bounded C κ X ↔ ∀ P w S, X = P ++ w ++ S → C.MaxOcc P w S → ∀ c ∈ C.Root,
      FracPower c w → (w.length : ℚ) ≤ κ * c.length := by
  constructor
  · intro h P w S hX _ c hc hf
    exact h c hc w ⟨P, S, hX.symm⟩ hf
  · intro h c hc x hx hf
    have hcl := root_pos hC hc
    by_cases hl : (C.τ + 1) * c.length ≤ x.length
    · obtain ⟨s, t, hst⟩ := hx
      obtain ⟨P₀, x₀, w₀, S₀, hP, hS, hM⟩ := C.exists_maxOcc ⟨c, hc, hf⟩ s t
      obtain ⟨c', hc', hf'⟩ := hM.1
      have hxc' : FracPower c' x := frac_sub hf' ⟨x₀, w₀, rfl⟩
      have hlen : c'.length = c.length := hC.root_length_eq hc hc' hf hxc' hl
      have hb := h P₀ (x₀ ++ x ++ w₀) S₀ (by rw [← hst, hP, hS]; simp [List.append_assoc])
        hM c' hc' hf'
      rw [hlen] at hb
      have : (x.length : ℚ) ≤ (x₀ ++ x ++ w₀).length := by
        simp only [List.length_append, Nat.cast_add]
        have := Nat.cast_nonneg (α := ℚ) x₀.length
        have := Nat.cast_nonneg (α := ℚ) w₀.length
        linarith
      linarith
    · have h1 : (x.length : ℚ) < (C.τ + 1) * c.length := by exact_mod_cast (by omega :
        x.length < (C.τ + 1) * c.length)
      have h2 := cast_mul_le hκ c.length
      linarith

structure TurnData (C : RankCtx α) (A B L u R a v : List α) : Prop where
  hA : A = L ++ u ++ R
  can : A ∈ C.Can
  max : C.MaxOcc L u R
  root : a ∈ C.Root
  compl : C.IsCompl a u v
  hB : B = C.can (L ++ v ++ R)

section Type2

variable {κ : ℚ} {L u R a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem type2_core (hC : C.Axioms) (hκ : (C.n : ℚ) / 2 + C.S ≤ κ)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hlo : κ * a.length ≤ u.length) (hhi : u.length < C.n * a.length)
    (hτu : C.τ * a.length ≤ u.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') (hv' : (C.τ + 1) * a.length ≤ v'.length)
    {X Z : List α} {kX kZ : ℚ} (hX : X <:+ L' ++ D₃) (hZ : Z <+: E₃ ++ R')
    (bX : Bounded C kX X) (bZ : Bounded C kZ Z) :
    Bounded C (max κ (max (kX + C.τ + 1) (kZ + C.τ + 1))) (X ++ v' ++ Z) := by
  have hb := hC.root_inv a ha
  have hbl : (winv C.inv a).length = a.length := winv_length _ _
  have hvl := hv.length
  have hvl2 := T.length_v
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hv'f : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  have key : (v'.length : ℚ) + 2 * (C.S * a.length) ≤ κ * a.length := by
    have e1 : (u.length : ℚ) + v.length = C.n * a.length := by exact_mod_cast hvl
    have e2 : (v.length : ℚ) = D₂.length + v'.length + E₁.length := by exact_mod_cast hvl2
    have e3 := cast_mul_le hκ a.length
    have : (0 : ℚ) ≤ D₂.length := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ E₁.length := Nat.cast_nonneg _
    nlinarith
  set M := max κ (max (kX + C.τ + 1) (kZ + C.τ + 1)) with hM
  have m1 : κ ≤ M := le_max_left _ _
  have m2 : kX + C.τ + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have m3 : kZ + C.τ + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hτ0 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  have hlenA : ∀ c ∈ C.Root, ∀ y, FracPower c y → y <:+: v' → (C.τ + 1) * c.length ≤ y.length →
      c.length = a.length := by
    intro c hc y hyc hyv hl
    have := hC.root_length_eq hc hb hyc (frac_sub hv'f hyv) hl
    rw [hbl] at this
    exact this.symm
  intro c hc x hx hf
  have hcl := root_pos hC hc
  have c0 : (0 : ℚ) ≤ c.length := Nat.cast_nonneg _
  have cS : (0 : ℚ) ≤ C.S * c.length := by positivity
  have viaK : ∀ (k : ℕ), c.length = a.length → k ≤ v'.length + 2 * (C.S * a.length) →
      (k : ℚ) ≤ M * c.length := by
    intro k hca hk
    have h1 : (k : ℚ) ≤ v'.length + 2 * (C.S * a.length) := by exact_mod_cast hk
    have h2 := cast_mul_le m1 c.length
    rw [hca] at h2
    rw [hca]
    linarith
  rcases infix3_cases hx with h | h | h | ⟨x₁, x₂, rfl, h1, h2⟩ | ⟨x₂, x₃, rfl, h2, h3⟩ |
      ⟨x₁, x₃, rfl, h1, h3⟩
  · have := bX c hc x h hf
    have := cast_mul_le (le_trans (by linarith) m2 : kX ≤ M) c.length
    linarith
  · by_cases hl : (C.τ + 1) * c.length ≤ x.length
    · exact viaK _ (hlenA c hc x hf h hl) (by have := h.length_le; omega)
    · have h1 : (x.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x.length < (C.τ + 1) * c.length)
      have := cast_mul_le m2 c.length
      have h0 := bX c hc [] List.nil_infix ⟨0, List.nil_infix⟩
      simp only [List.length_nil, Nat.cast_zero] at h0
      linarith
  · have := bZ c hc x h hf
    have := cast_mul_le (le_trans (by linarith) m3 : kZ ≤ M) c.length
    linarith
  ·
    have hf2 : FracPower c x₂ := frac_sub hf ⟨x₁, [], by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have hca := hlenA c hc x₂ hf2 h2.isInfix hl
      obtain ⟨y, hy⟩ := h2
      have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      have hg := frac_glue (d := winv C.inv a) hcl (by rw [hca, hbl]) hf (by rw [hy]; exact hv'f)
        (by omega)
      have hfr : C.IsFrac (x₁ ++ v') := ⟨c, hc, by rw [← hy, ← List.append_assoc]; exact hg⟩
      have hs := hC.no_swallow ha hA hmax hv hτu hhi T hv' (h1.trans hX) hfr
      have := congrArg List.length hy
      rw [List.length_append] at this
      exact viaK _ hca (by rw [List.length_append]; omega)
    · have h1' : (x₂.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x₂.length < (C.τ + 1) * c.length)
      have b1 := bX c hc x₁ h1.isInfix (frac_sub hf ⟨[], x₂, by simp⟩)
      have := cast_mul_le m2 c.length
      rw [List.length_append, Nat.cast_add]
      linarith
  ·
    have hf2 : FracPower c x₂ := frac_sub hf ⟨[], x₃, by simp⟩
    by_cases hl : (C.τ + 1) * c.length ≤ x₂.length
    · have hca := hlenA c hc x₂ hf2 h2.isInfix hl
      obtain ⟨p, hp⟩ := h2
      have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
      have hg := frac_glue (c := winv C.inv a) (d := c) (x₁ := p) (x₂ := x₂) (y := x₃)
        (by rw [hbl]; exact (root_pos hC ha)) (by rw [hca, hbl]) (by rw [hp]; exact hv'f) hf
        (by rw [hbl, ← hca]; omega)
      have hfr : C.IsFrac (v' ++ x₃) := ⟨winv C.inv a, hb, by rw [← hp]; exact hg⟩
      have hs := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' (h3.trans hZ) hfr
      have := congrArg List.length hp
      rw [List.length_append] at this
      exact viaK _ hca (by rw [List.length_append]; omega)
    · have h1' : (x₂.length : ℚ) < (C.τ + 1) * c.length := by
        exact_mod_cast (by omega : x₂.length < (C.τ + 1) * c.length)
      have b1 := bZ c hc x₃ h3.isInfix (frac_sub hf ⟨x₂, [], by simp⟩)
      have := cast_mul_le m3 c.length
      rw [List.length_append, Nat.cast_add]
      linarith
  ·
    have hfv : FracPower c v' := frac_sub hf ⟨x₁, x₃, rfl⟩
    have hl : (C.τ + 1) * (winv C.inv a).length ≤ v'.length := by rw [hbl]; exact hv'
    have hca : c.length = a.length := by
      have := hC.root_length_eq hb hc hv'f hfv hl
      rw [hbl] at this
      exact this
    have hfr1 : C.IsFrac (x₁ ++ v') := ⟨c, hc, frac_sub hf ⟨[], x₃, rfl⟩⟩
    have hfr2 : C.IsFrac (v' ++ x₃) := ⟨c, hc, frac_sub hf ⟨x₁, [], by simp⟩⟩
    have hs1 := hC.no_swallow ha hA hmax hv hτu hhi T hv' (h1.trans hX) hfr1
    have hs2 := hC.no_swallow_right ha hA hmax hv hτu hhi T hv' (h3.trans hZ) hfr2
    exact viaK _ hca (by simp only [List.length_append]; omega)

end Type2

section L465

variable {κ : ℚ} {L u R a v : List α}

theorem tau_le_of_kappa {κ : ℚ} {u a : List α} (hκ : (C.τ : ℚ) ≤ κ)
    (hlo : κ * a.length ≤ u.length) : C.τ * a.length ≤ u.length := by
  have h := cast_mul_le hκ a.length
  have : ((C.τ * a.length : ℕ) : ℚ) ≤ u.length := by push_cast; linarith
  exact_mod_cast this

theorem lemma_4_65_i_sharp (hC : C.Axioms) (hκ : (C.n : ℚ) / 2 + C.S ≤ κ) (hτκ : (C.τ : ℚ) ≤ κ)
    (hA : L ++ u ++ R ∈ C.Can) (bL : Bounded C κ L) (bR : Bounded C κ R)
    (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (hlo : κ * a.length ≤ u.length) (hhi : u.length < C.n * a.length)
    {L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) :
    C.can (L ++ v ++ R) ∈ SCan C (κ + C.S + C.τ + 1) := by
  refine ⟨hC.can_mem _, ?_⟩
  have bL' : Bounded C κ L' := bL.infix ⟨[], D₁, by rw [T.hL]; simp⟩
  have bR' : Bounded C κ R' := bR.infix ⟨E₂, [], by rw [T.hR]; simp⟩
  have bX : Bounded C (κ + C.S) (L' ++ D₃) := bL'.append (side_short hC T.side_D₃).bounded
  have bZ : Bounded C (C.S + κ) (E₃ ++ R') := (side_short hC T.side_E₃).bounded.append bR'
  have h := type2_core hC hκ hA hmax ha hv hlo hhi (tau_le_of_kappa hτκ hlo) T hv'
    (List.suffix_refl _) (List.prefix_refl _) bX bZ
  rw [T.hres]
  have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    simp only [List.append_assoc]
  rw [e]
  refine h.mono ?_
  have h0 : (0 : ℚ) ≤ C.S := Nat.cast_nonneg _
  have h1 : (0 : ℚ) ≤ C.τ := Nat.cast_nonneg _
  refine max_le (by linarith) (max_le (by linarith) (by linarith))

theorem lemma_4_65_i (hC : C.Axioms) (hS : C.S ≤ C.τ) (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hA : L ++ u ++ R ∈ C.Can) (bL : Bounded C κ L) (bR : Bounded C κ R)
    (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (hlo : κ * a.length ≤ u.length) (hhi : u.length < C.n * a.length)
    {L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) :
    C.can (L ++ v ++ R) ∈ SCan C (κ + eps C) := by
  have hS' : (C.S : ℚ) ≤ C.τ := by exact_mod_cast hS
  have hn : (0 : ℚ) ≤ C.n := Nat.cast_nonneg _
  refine scan_mono ?_ (lemma_4_65_i_sharp hC (by linarith) (by linarith) hA bL bR hmax ha hv hlo
    hhi T hv')
  unfold eps
  linarith

theorem lemma_4_65_ii (hC : C.Axioms) (hS : C.S ≤ C.τ) (hκ : (C.n : ℚ) / 2 + C.τ ≤ κ)
    (hA : L ++ u ++ R ∈ C.Can) (bL : Bounded C κ L) (bR : Bounded C κ R)
    (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (hlo : κ * a.length ≤ u.length) (hhi : u.length < C.n * a.length)
    (hB : C.can (L ++ v ++ R) ∉ SCan C (κ + eps C)) :
    C.n * a.length < u.length + (3 * C.τ + 1) * a.length := by
  by_contra hcon
  have hτu : C.τ * a.length ≤ u.length :=
    tau_le_of_kappa (by have := Nat.cast_nonneg (α := ℚ) C.n; linarith) hlo
  have e : (3 * C.τ + 1) * a.length = 3 * (C.τ * a.length) + a.length := by ring
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T, hc⟩ :=
    hC.lemma_cost_a ha hA hmax hv hτu (by omega)
  have hSa : C.S * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hS
  have e2 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
  exact hB (lemma_4_65_i hC hS hκ hA bL bR hmax ha hv hlo hhi T (by omega))

end L465

section Uniq

theorem uniq_left (hC : C.Axioms) {X Y P₁ w₁ w₂ S₁ P₂ w₁' w₂' S₂ c c' : List α}
    (h₁ : C.MaxOcc P₁ (w₁ ++ w₂) S₁) (h₂ : C.MaxOcc P₂ (w₁' ++ w₂') S₂)
    (e₁ : X = P₁ ++ w₁) (f₁ : Y = w₂ ++ S₁) (e₂ : X = P₂ ++ w₁') (f₂ : Y = w₂' ++ S₂)
    (hc : c ∈ C.Root) (hfc : FracPower c (w₁ ++ w₂)) (hl : (C.τ + 1) * c.length ≤ w₁.length)
    (hc' : c' ∈ C.Root) (hfc' : FracPower c' (w₁' ++ w₂'))
    (hl' : (C.τ + 1) * c'.length ≤ w₁'.length) :
    P₁ = P₂ ∧ w₁ = w₁' ∧ w₂ = w₂' ∧ S₁ = S₂ := by
  have hS : w₂ ++ S₁ = w₂' ++ S₂ := f₁.symm.trans f₂
  have hX : P₁ ++ w₁ = P₂ ++ w₁' := e₁.symm.trans e₂
  have fin : w₂ = w₂' → P₁ = P₂ → w₁ = w₁' → P₁ = P₂ ∧ w₁ = w₁' ∧ w₂ = w₂' ∧ S₁ = S₂ := by
    intro a b c
    refine ⟨b, c, a, ?_⟩
    rw [a] at hS
    exact List.append_cancel_left hS
  rcases List.append_eq_append_iff.mp hX with ⟨a', hP₂, hw₁⟩ | ⟨c'', hP₁, hw₁'⟩
  · have g₁ : C.MaxOcc P₁ (a' ++ w₁' ++ w₂) S₁ := by rw [← hw₁]; exact h₁
    have g₂ : C.MaxOcc P₂ ([] ++ w₁' ++ w₂') S₂ := by simpa using h₂
    obtain ⟨ha', hw⟩ := hC.maxOcc_unique g₁ g₂ (by rw [hP₂]; simp) hS hc'
      (frac_sub hfc' ⟨[], w₂', by simp⟩) hl'
    subst ha'
    exact fin hw (by rw [hP₂]; simp) (by rw [hw₁]; simp)
  · have g₁ : C.MaxOcc P₁ ([] ++ w₁ ++ w₂) S₁ := by simpa using h₁
    have g₂ : C.MaxOcc P₂ (c'' ++ w₁ ++ w₂') S₂ := by rw [← hw₁']; exact h₂
    obtain ⟨hc'', hw⟩ := hC.maxOcc_unique g₁ g₂ (by rw [hP₁]; simp) hS hc
      (frac_sub hfc ⟨[], w₂, by simp⟩) hl
    subst hc''
    exact fin hw (by rw [hP₁]; simp) (by rw [hw₁']; simp)

theorem uniq_right (hC : C.Axioms) {X Y P₁ w₁ w₂ S₁ P₂ w₁' w₂' S₂ c c' : List α}
    (h₁ : C.MaxOcc P₁ (w₁ ++ w₂) S₁) (h₂ : C.MaxOcc P₂ (w₁' ++ w₂') S₂)
    (e₁ : X = P₁ ++ w₁) (f₁ : Y = w₂ ++ S₁) (e₂ : X = P₂ ++ w₁') (f₂ : Y = w₂' ++ S₂)
    (hc : c ∈ C.Root) (hfc : FracPower c (w₁ ++ w₂)) (hl : (C.τ + 1) * c.length ≤ w₂.length)
    (hc' : c' ∈ C.Root) (hfc' : FracPower c' (w₁' ++ w₂'))
    (hl' : (C.τ + 1) * c'.length ≤ w₂'.length) :
    P₁ = P₂ ∧ w₁ = w₁' ∧ w₂ = w₂' ∧ S₁ = S₂ := by
  have hS : w₂ ++ S₁ = w₂' ++ S₂ := f₁.symm.trans f₂
  have hX : P₁ ++ w₁ = P₂ ++ w₁' := e₁.symm.trans e₂
  have fin : w₁ = w₁' → w₂ = w₂' → P₁ = P₂ ∧ w₁ = w₁' ∧ w₂ = w₂' ∧ S₁ = S₂ := by
    intro a b
    refine ⟨?_, a, b, ?_⟩
    · rw [a] at hX
      exact List.append_cancel_right hX
    · rw [b] at hS
      exact List.append_cancel_left hS
  rcases List.append_eq_append_iff.mp hS with ⟨a', hw₂', hS₁⟩ | ⟨d, hw₂, hS₂⟩
  ·
    have g₁ : C.MaxOcc P₁ (w₁ ++ w₂ ++ []) S₁ := by simpa using h₁
    have g₂ : C.MaxOcc P₂ (w₁' ++ w₂ ++ a') S₂ := by
      rw [List.append_assoc, ← hw₂']; exact h₂
    obtain ⟨hw, ha'⟩ := hC.maxOcc_unique g₁ g₂ hX (by rw [hS₁]; simp) hc
      (frac_sub hfc ⟨w₁, [], by simp⟩) hl
    subst ha'
    exact fin hw (by rw [hw₂']; simp)
  · have g₁ : C.MaxOcc P₁ (w₁ ++ w₂' ++ d) S₁ := by
      rw [List.append_assoc, ← hw₂]; exact h₁
    have g₂ : C.MaxOcc P₂ (w₁' ++ w₂' ++ []) S₂ := by simpa using h₂
    obtain ⟨hw, hd⟩ := hC.maxOcc_unique g₁ g₂ hX (by rw [hS₂]; simp) hc'
      (frac_sub hfc' ⟨w₁', [], by simp⟩) hl'
    subst hd
    exact fin hw (by rw [hw₂]; simp)

end Uniq

theorem Short.append {k₁ k₂ : ℕ} {X Y : List α} (h₁ : Short C k₁ X) (h₂ : Short C k₂ Y) :
    Short C (k₁ + k₂) (X ++ Y) := by
  intro c hc x hx hf
  obtain ⟨x₁, x₂, rfl, i1, i2⟩ := S44b.infix_append_split hx
  have b1 := h₁ c hc x₁ i1 (frac_sub hf ⟨[], x₂, by simp⟩)
  have b2 := h₂ c hc x₂ i2 (frac_sub hf ⟨x₁, [], by simp⟩)
  rw [List.length_append, Nat.add_mul]
  omega

theorem lt_bounded_short {κ : ℚ} {k : ℕ} {X Y x c : List α} (bX : Bounded C κ X)
    (sY : Short C k Y) (hc : c ∈ C.Root) (hx : x <:+: X ++ Y) (hf : FracPower c x) :
    (x.length : ℚ) < (κ + k) * c.length := by
  obtain ⟨x₁, x₂, rfl, i1, i2⟩ := S44b.infix_append_split hx
  have b1 := bX c hc x₁ i1 (frac_sub hf ⟨[], x₂, by simp⟩)
  have b2 : (x₂.length : ℚ) < k * c.length := by
    exact_mod_cast sY c hc x₂ i2 (frac_sub hf ⟨x₁, [], by simp⟩)
  rw [List.length_append, Nat.cast_add]
  linarith

theorem lt_short_bounded {κ : ℚ} {k : ℕ} {X Y x c : List α} (sX : Short C k X)
    (bY : Bounded C κ Y) (hc : c ∈ C.Root) (hx : x <:+: X ++ Y) (hf : FracPower c x) :
    (x.length : ℚ) < (κ + k) * c.length := by
  obtain ⟨x₁, x₂, rfl, i1, i2⟩ := S44b.infix_append_split hx
  have b1 : (x₁.length : ℚ) < k * c.length := by
    exact_mod_cast sX c hc x₁ i1 (frac_sub hf ⟨[], x₂, by simp⟩)
  have b2 := bY c hc x₂ i2 (frac_sub hf ⟨x₁, [], by simp⟩)
  rw [List.length_append, Nat.cast_add]
  linarith

theorem nat_le_of_rat {m k : ℕ} (h : (m : ℚ) ≤ k) : m ≤ k := by exact_mod_cast h

def HeavyL (C : RankCtx α) (X Y P w S c : List α) : Prop :=
  ∃ w₁ w₂, w = w₁ ++ w₂ ∧ X = P ++ w₁ ∧ Y = w₂ ++ S ∧ (C.τ + 1) * c.length ≤ w₁.length

def HeavyR (C : RankCtx α) (X Y P w S c : List α) : Prop :=
  ∃ w₁ w₂, w = w₁ ++ w₂ ∧ X = P ++ w₁ ∧ Y = w₂ ++ S ∧ (C.τ + 1) * c.length ≤ w₂.length

theorem HeavyL.uniq (hC : C.Axioms) {X Y P₁ w S₁ c P₂ w' S₂ c' : List α}
    (h₁ : C.MaxOcc P₁ w S₁) (h₂ : C.MaxOcc P₂ w' S₂) (hc : c ∈ C.Root) (hfc : FracPower c w)
    (hc' : c' ∈ C.Root) (hfc' : FracPower c' w') (H₁ : HeavyL C X Y P₁ w S₁ c)
    (H₂ : HeavyL C X Y P₂ w' S₂ c') : P₁ = P₂ ∧ w = w' := by
  obtain ⟨w₁, w₂, rfl, e₁, f₁, l₁⟩ := H₁
  obtain ⟨w₁', w₂', rfl, e₂, f₂, l₂⟩ := H₂
  obtain ⟨a, b, c, -⟩ := uniq_left hC h₁ h₂ e₁ f₁ e₂ f₂ hc hfc l₁ hc' hfc' l₂
  exact ⟨a, by rw [b, c]⟩

theorem HeavyR.uniq (hC : C.Axioms) {X Y P₁ w S₁ c P₂ w' S₂ c' : List α}
    (h₁ : C.MaxOcc P₁ w S₁) (h₂ : C.MaxOcc P₂ w' S₂) (hc : c ∈ C.Root) (hfc : FracPower c w)
    (hc' : c' ∈ C.Root) (hfc' : FracPower c' w') (H₁ : HeavyR C X Y P₁ w S₁ c)
    (H₂ : HeavyR C X Y P₂ w' S₂ c') : P₁ = P₂ ∧ w = w' := by
  obtain ⟨w₁, w₂, rfl, e₁, f₁, l₁⟩ := H₁
  obtain ⟨w₁', w₂', rfl, e₂, f₂, l₂⟩ := H₂
  obtain ⟨a, b, c, -⟩ := uniq_right hC h₁ h₂ e₁ f₁ e₂ f₂ hc hfc l₁ hc' hfc' l₂
  exact ⟨a, by rw [b, c]⟩

theorem exists_max_bigS (hC : C.Axioms) {k : ℚ} (hk : (C.τ : ℚ) + 1 ≤ k) {X : List α}
    (h : ¬ Bounded C k X) :
    ∃ P w S c, X = P ++ w ++ S ∧ C.MaxOcc P w S ∧ c ∈ C.Root ∧ FracPower c w ∧
      k * c.length < w.length := by
  unfold Bounded at h
  push Not at h
  obtain ⟨c, hc, x, ⟨s, t, hst⟩, hf, hlt⟩ := h
  have hcl := root_pos hC hc
  have hl : (C.τ + 1) * c.length ≤ x.length := by
    apply nat_le_of_rat
    push_cast
    have := cast_mul_le hk c.length
    linarith
  obtain ⟨P₀, x₀, w₀, S₀, hP, hS, hM⟩ := C.exists_maxOcc ⟨c, hc, hf⟩ s t
  obtain ⟨c', hc', hf'⟩ := hM.1
  have hxc' : FracPower c' x := frac_sub hf' ⟨x₀, w₀, rfl⟩
  have hlen : c'.length = c.length := hC.root_length_eq hc hc' hf hxc' hl
  refine ⟨P₀, x₀ ++ x ++ w₀, S₀, c', by rw [← hst, hP, hS]; simp [List.append_assoc], hM, hc',
    hf', ?_⟩
  rw [hlen]
  simp only [List.length_append, Nat.cast_add]
  have := Nat.cast_nonneg (α := ℚ) x₀.length
  have := Nat.cast_nonneg (α := ℚ) w₀.length
  linarith

structure SmallMid (C : RankCtx α) (Q₁ Q₂ Q₃ : List α) : Prop where
  s1 : Short C C.τ Q₁
  s2 : Short C (C.τ + 1) Q₂
  s3 : Short C (C.τ + 1) Q₃
  s23 : Short C C.τ Q₂ ∨ Short C C.τ Q₃

theorem SmallMid.short23 {Q₁ Q₂ Q₃ : List α} (h : SmallMid C Q₁ Q₂ Q₃) :
    Short C (2 * C.τ + 1) (Q₂ ++ Q₃) := by
  rcases h.s23 with h2 | h3
  · have := h2.append h.s3
    rwa [show C.τ + (C.τ + 1) = 2 * C.τ + 1 by ring] at this
  · have := h.s2.append h3
    rwa [show C.τ + 1 + C.τ = 2 * C.τ + 1 by ring] at this

theorem SmallMid.short {Q₁ Q₂ Q₃ : List α} (h : SmallMid C Q₁ Q₂ Q₃) :
    Short C (3 * C.τ + 1) (Q₁ ++ Q₂ ++ Q₃) := by
  have := h.s1.append h.short23
  rw [List.append_assoc]
  rwa [show C.τ + (2 * C.τ + 1) = 3 * C.τ + 1 by ring] at this

def Classif (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → C.IsCompl a u v →
    C.τ * a.length ≤ u.length →
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' Q₁ Q₂ s R', C.can (L ++ v ++ R) = L' ++ (Q₁ ++ Q₂ ++ s) ++ R' ∧ L' <+: L ∧
      R' <:+ R ∧ (∃ D, C.Side D ∧ Q₁ <:+: D) ∧ C.Side Q₂ ∧ s <:+ u ∧
      s.length < C.τ * a.length)

theorem turn_cases (hC : C.Axioms) (hS : C.S ≤ C.τ) (hcl : Classif C) {L u R a v : List α}
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (ha : a ∈ C.Root)
    (hv : C.IsCompl a u v) (hτu : C.τ * a.length ≤ u.length) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      (C.τ + 1) * a.length ≤ v'.length) ∨
    (∃ L' Q₁ Q₂ Q₃ R', C.can (L ++ v ++ R) = L' ++ (Q₁ ++ Q₂ ++ Q₃) ++ R' ∧ L' <+: L ∧
      R' <:+ R ∧ SmallMid C Q₁ Q₂ Q₃) := by
  have hS1 : C.S ≤ C.τ + 1 := by omega
  rcases hcl a ha L u R v hA hmax hv hτu with
    ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ |
    ⟨L', Q₁, Q₂, s, R', hres, hL', hR', ⟨D, hD, hQ₁⟩, hQ₂, hs, hsl⟩
  · by_cases hl : (C.τ + 1) * a.length ≤ v'.length
    · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T, hl⟩
    · right
      refine ⟨L', D₃, v', E₃, R', by rw [T.hres]; simp [List.append_assoc], ⟨D₁, T.hL.symm⟩,
        ⟨E₂, T.hR.symm⟩, ⟨(side_short hC T.side_D₃).mono hS, ?_,
          (side_short hC T.side_E₃).mono hS1, Or.inr ((side_short hC T.side_E₃).mono hS)⟩⟩
      have hb := hC.root_inv a ha
      have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
      have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
      intro c hc x hx hf
      by_contra hn
      have hxa : FracPower (winv C.inv a) x := ⟨C.n, hx.trans (hv'v.trans hvb.isInfix)⟩
      have := hC.root_length_eq hc hb hf hxa (by omega)
      rw [winv_length] at this
      have := hx.length_le
      rw [← ‹a.length = c.length›] at hn
      omega
  · right
    refine ⟨L', Q₁, Q₂, s, R', hres, hL', hR', ⟨((side_short hC hD).infix hQ₁).mono hS,
      (side_short hC hQ₂).mono hS1, ?_, Or.inl ((side_short hC hQ₂).mono hS)⟩⟩
    intro c hc x hx hf
    by_contra hn
    have hxa : FracPower a x := frac_sub (RankCtx.IsCompl.fracPower hv) (hx.trans hs.isInfix)
    have := hC.root_length_eq hc ha hf hxa (by omega)
    have := hx.length_le
    have e : (C.τ + 1) * c.length = C.τ * c.length + c.length := by ring
    rw [‹a.length = c.length›] at hsl
    omega

end S47

end BurnsideOdd
