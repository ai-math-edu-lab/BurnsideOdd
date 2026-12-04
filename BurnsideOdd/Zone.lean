import BurnsideOdd.Occ

namespace BurnsideOdd

variable {α ι : Type*}

namespace RankCtx

variable {C : RankCtx α}

def HatOcc (C : RankCtx α) (P u S P' w S' : List α) : Prop :=
  ∃ a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' x₁ w₁, a ∈ C.Root ∧ C.IsCompl a u v ∧
    C.Type2 P S v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧ L' ++ D₃ = P' ++ x₁ ∧ E₃ ++ R' = w₁ ++ S' ∧
    w = x₁ ++ v' ++ w₁ ∧ C.MaxOcc P' w S'

theorem HatOcc.word {P u S P' w S' : List α} (h : C.HatOcc P u S P' w S') :
    ∃ a v, a ∈ C.Root ∧ C.IsCompl a u v ∧ C.can (P ++ v ++ S) = P' ++ w ++ S' := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hL, hR, hw, -⟩ := h
  refine ⟨a, v, ha, hv, ?_⟩
  have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    simp [List.append_assoc]
  rw [T.hres, hw, e, hL, hR]
  simp [List.append_assoc]

theorem Axioms.hatOcc_exists (hC : C.Axioms) {P u S b : List α}
    (hA : P ++ u ++ S ∈ C.Can) (hmax : C.MaxOcc P u S) (hb : b ∈ C.Root) (hfb : FracPower b u)
    (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + 2 * (C.τ * b.length) ≤ C.n * b.length) :
    ∃ P' w S', C.HatOcc P u S P' w S' := by
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  obtain ⟨a, ha, hal, v, hv⟩ := hC.exists_compl hb hfb (by omega)
  obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T⟩ :=
    hC.lemma_4_25 a ha P u S v hA hmax hv (by rw [hal]; omega) (by rw [hal]; omega)
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfr : C.IsFrac v' := ⟨winv C.inv a, hC.root_inv a ha, C.n, hv'v.trans hvb.isInfix⟩
  obtain ⟨P₀, x₁, w₁, S₀, hP, hS, hM⟩ := C.exists_maxOcc hfr (L' ++ D₃) (E₃ ++ R')
  exact ⟨P₀, x₁ ++ v' ++ w₁, S₀, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T,
    hP, hS, rfl, hM⟩

theorem Axioms.hatOcc_length (hC : C.Axioms) {P u S P' w S' b : List α}
    (hA : P ++ u ++ S ∈ C.Can) (hmax : C.MaxOcc P u S) (hb : b ∈ C.Root) (hfb : FracPower b u)
    (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (h : C.HatOcc P u S P' w S') :
    C.n * b.length < u.length + w.length + 2 * (C.S * b.length) ∧
      u.length + w.length < C.n * b.length + 2 * (C.S * b.length) := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hL, hR, hw, hM⟩ := h
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e2 : (2 * C.S + C.τ + 1) * b.length =
      2 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  have hvl := T.length_v
  rw [hal] at hlen hcost
  have h1a : C.τ * a.length ≤ u.length := by rw [hal]; omega
  have h2a : u.length < C.n * a.length := by rw [hal]; omega
  have hv' : (C.τ + 1) * a.length ≤ v'.length := by rw [hal]; omega
  have hx₁ : x₁.length < C.S * a.length :=
    hC.no_swallow ha hA hmax hv h1a h2a T hv' ⟨P', hL.symm⟩
      (isFrac_infix hM.1 ⟨[], w₁, by rw [hw]; simp⟩)
  have hw₁ : w₁.length < C.S * a.length :=
    hC.no_swallow_right ha hA hmax hv h1a h2a T hv' ⟨S', hR.symm⟩
      (isFrac_infix hM.1 ⟨x₁, [], by rw [hw]; simp⟩)
  rw [hal] at hx₁ hw₁
  have hwl : w.length = x₁.length + v'.length + w₁.length := by
    rw [hw]
    simp only [List.length_append]
  constructor <;> omega

end RankCtx

theorem occAux_data [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t →
      C.MaxOcc P (x ++ k ++ y) S ∧ b ∈ C.Root ∧ FracPower b (x ++ k ++ y) ∧
        (C.τ + 1) * b.length ≤ k.length := by
  intro t
  induction t with
  | nil =>
    intro pre g h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g h
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at h
      exact h.2.2.2
    · rw [occAux_tail C hℓ] at h
      exact ih _ _ h

theorem turnWord_of_occ [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t →
      turnWord C m pre g t = C.turnAt (P ++ x) k (y ++ S) := by
  intro t
  induction t with
  | nil =>
    intro pre g h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g h
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at h
      obtain ⟨hP, hk, hS, -⟩ := h
      simp only [turnWord, ↓reduceIte]
      rw [hP, hk, hS]
    · rw [occAux_tail C hℓ] at h
      simp only [turnWord, hℓ, ↓reduceIte]
      exact ih _ _ h

theorem TState.step_word_of_occ [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {m : ι} (s : TState ι α) (hs : s.InvG C) {P x k y S b a v : List α}
    (h : s.Occ C m P x k y S b) (ha : a ∈ C.Root) (hv : C.IsCompl a (x ++ k ++ y) v) :
    (s.step C m).word = C.can (P ++ v ++ S) := by
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  obtain ⟨hw, yp, cl, hi⟩ := hs
  have hcan : [] ++ s.head ++ flat s.tail ∈ C.Can := by simpa [TState.word] using hw
  obtain ⟨hshape, -⟩ := BurnsideOdd.invG_step hC hS1 hSle hτS m s.tail [] s.head yp [] [] [] cl 0 hcan hi
    (fun h => absurd rfl h)
  rw [TState.step_word C m s hshape, turnWord_of_occ _ _ _ h]
  exact hC.turnAt_of_maxOcc hb (RankCtx.fracPower_core hfb) hkb hM ha hv

theorem occAux_coreG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {m : ι}
    {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool),
      InvG C pre g yp cl t → OccAux C m P x k y S b pre g t →
      ∃ c, C.CoreG (P ++ x) k (y ++ S) x y c := by
  intro t
  induction t with
  | nil =>
    intro pre g yp cl _ h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g yp cl hinv hocc
    simp only [InvG] at hinv
    obtain ⟨xc, yc, cr, hcore, -, -, -, -, hi⟩ := hinv
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at hocc
      obtain ⟨hP, hk', hS, hM, hb, hf, hk⟩ := hocc
      subst hk'
      obtain ⟨hx, hy⟩ := hC.coreG_occ_eq hcore hP hS hM hb hf hk
      refine ⟨cl.toNat + cr.toNat, ?_⟩
      rw [← hP, ← hS, hx, hy]
      exact hcore
    · rw [occAux_tail C hℓ] at hocc
      exact ih _ _ _ _ hi hocc

theorem TState.occ_budget [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {s : TState ι α}
    (hs : s.InvG C) {m : ι} {P x k y S b : List α} (h : s.Occ C m P x k y S b) :
    (x ++ k ++ y).length + (2 * C.S + C.τ + 2) * b.length ≤ C.n * b.length := by
  obtain ⟨-, yp, cl, hi⟩ := hs
  obtain ⟨c, hcore⟩ := occAux_coreG hC s.tail [] s.head yp cl hi h
  obtain ⟨P₁, S₁, a, v, -, -, -, ha, hv, -, hbud⟩ := hcore
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  have hal : a.length = b.length :=
    hC.root_length_eq hb ha hfb (RankCtx.IsCompl.fracPower hv)
      (by simp only [List.length_append]; omega)
  rw [hal] at hbud
  have e : (2 * C.S + C.τ + 2) * b.length = 2 * (C.S * b.length) + (C.τ + 2) * b.length := by
    ring
  omega

theorem budget_le {u c c' b n : ℕ} (hc : c ≤ c') (h : u + c' * b ≤ n) : u + c * b ≤ n :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _) h

end BurnsideOdd
