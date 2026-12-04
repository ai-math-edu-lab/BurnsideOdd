import BurnsideOdd.GenCut
import BurnsideOdd.Occ

namespace BurnsideOdd

namespace Stb

open RankCtx

variable {α ι : Type*}

def IsoWord (C : RankCtx α) (W : List α) : Prop :=
  ∃ a ∈ C.Root, (List.replicate C.τ a).flatten <:+: W

def IsoPos (C : RankCtx α) (P₁ u₁ P₂ : List α) : Prop :=
  ∃ W, P₂ = P₁ ++ u₁ ++ W ∧ IsoWord C W

def TurnA (C : RankCtx α) (pre g k G rest : List α) : Prop :=
  ∃ P₁ x y S₁ c v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' H₁ H₂ : List α,
    pre ++ g = P₁ ++ x ∧ G ++ rest = y ++ S₁ ∧ C.MaxOcc P₁ (x ++ k ++ y) S₁ ∧
    c ∈ C.Root ∧ C.IsCompl c (x ++ k ++ y) v ∧ (C.τ + 1) * c.length ≤ k.length ∧
    C.Type2 P₁ S₁ v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧ L' = pre ++ H₁ ∧ R' = H₂ ++ rest

def OccA (C : RankCtx α) (pre g k G rest : List α) : Prop :=
  ∃ P₁ x y S₁ b : List α, pre ++ g = P₁ ++ x ∧ G ++ rest = y ++ S₁ ∧
    C.MaxOcc P₁ (x ++ k ++ y) S₁ ∧ b ∈ C.Root ∧ FracPower b (x ++ k ++ y) ∧
    (C.τ + 1) * b.length ≤ k.length

def SolA (C : RankCtx α) (l : List ι) :
    List α → List α → List (ι × List α × List α) → Prop
  | _, _, [] => True
  | pre, g, (ℓ, k, G) :: t =>
    OccA C pre g k G (flat t) ∧ (ℓ ∈ l → TurnA C pre g k G (flat t)) ∧
      SolA C l (pre ++ g ++ k) G t

def C1 [DecidableEq ι] (C : RankCtx α) (l : List ι) (s : TState ι α) : Prop :=
  l.Nodup ∧ ∀ σ : List ι, σ.Nodup → (∀ i ∈ σ, i ∈ l) →
    SolA C l [] (s.run C σ).head (s.run C σ).tail

def Isolated [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (m m' : ι) : Prop :=
  ∀ P x k y S b P' x' k' y' S' b' : List α, s.Occ C m P x k y S b →
    s.Occ C m' P' x' k' y' S' b' →
      IsoPos C P (x ++ k ++ y) P' ∨ IsoPos C P' (x' ++ k' ++ y') P

def Close [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (m m' : ι) : Prop :=
  ¬ Isolated C s m m'

open Classical in
noncomputable def closeCount [DecidableEq ι] (C : RankCtx α) (l : List ι) (s : TState ι α)
    (m : ι) : ℕ :=
  (l.filter (fun m' => decide (m' ≠ m ∧ Close C s m m'))).length

def C2 [DecidableEq ι] (C : RankCtx α) (l : List ι) (s : TState ι α) : Prop :=
  ∀ m ∈ l, ∀ P x k y S b : List α, s.Occ C m P x k y S b →
    (C.τ + 1) * b.length ≤ (x ++ k ++ y).length ∧
      (x ++ k ++ y).length + (4 * C.τ + 1 + closeCount C l s m * (2 * C.τ + 1)) * b.length ≤
        C.n * b.length

def Stable [DecidableEq ι] (C : RankCtx α) (l : List ι) (s : TState ι α) : Prop :=
  C1 C l s ∧ C2 C l s

theorem run_append [DecidableEq ι] (C : RankCtx α) (σ τ' : List ι) (s : TState ι α) :
    s.run C (σ ++ τ') = (s.run C σ).run C τ' := by
  unfold TState.run
  rw [List.foldl_append]

theorem run_concat [DecidableEq ι] (C : RankCtx α) (σ : List ι) (x : ι) (s : TState ι α) :
    s.run C (σ ++ [x]) = (s.run C σ).step C x := by
  rw [run_append]
  rfl

theorem run_cons [DecidableEq ι] (C : RankCtx α) (x : ι) (σ : List ι) (s : TState ι α) :
    s.run C (x :: σ) = (s.step C x).run C σ := rfl

theorem pow_ne_nil {C : RankCtx α} (hC : C.Axioms) {a : List α} (ha : a ∈ C.Root) :
    (List.replicate C.τ a).flatten ≠ [] := by
  have hal := (hC.root_primitive a ha).length_pos
  intro h0
  have h1 := congrArg List.length h0
  rw [length_flatten_replicate, List.length_nil] at h1
  have h2 : 0 < C.τ * a.length := Nat.mul_pos (hC.tau_pos ha) hal
  omega

theorem blocking {C : RankCtx α} (hC : C.Axioms) {b k : List α} (hb : b ∈ C.Root)
    (hkb : FracPower b k) (hk : C.τ * b.length ≤ k.length) :
    ∃ a ∈ C.Root, a.length = b.length ∧ ∃ kb, k = (List.replicate C.τ a).flatten ++ kb := by
  have hal := (hC.root_primitive b hb).length_pos
  obtain ⟨ρ, hρ⟩ := hkb.letters
  have hl' : (b.rotate ρ).length = b.length := List.length_rotate _ _
  have hpre : k <+: (List.replicate k.length (b.rotate ρ)).flatten :=
    prefix_pow_of_letters (by rw [hl']; exact hal)
      (fun i hi => by rw [hρ i hi, pw_rotate hal])
  have h2 : C.τ * 1 ≤ C.τ * b.length := Nat.mul_le_mul_left _ hal
  have hτk : C.τ ≤ k.length := by omega
  have hp1 : (List.replicate C.τ (b.rotate ρ)).flatten <+:
      (List.replicate k.length (b.rotate ρ)).flatten := by
    obtain ⟨d, hd⟩ : ∃ d, k.length = C.τ + d := ⟨k.length - C.τ, by omega⟩
    rw [hd, flatten_replicate_add]
    exact List.prefix_append _ _
  have hlen : (List.replicate C.τ (b.rotate ρ)).flatten.length ≤ k.length := by
    rw [length_flatten_replicate, hl']
    exact hk
  obtain ⟨kb, hkb⟩ := List.prefix_of_prefix_length_le hp1 hpre hlen
  exact ⟨b.rotate ρ, hC.root_rotate b hb ρ, hl', kb, hkb.symm⟩

section TurnA

variable {C : RankCtx α}

theorem OccA.root {pre g k G rest : List α} (h : OccA C pre g k G rest) :
    ∃ b ∈ C.Root, FracPower b k ∧ (C.τ + 1) * b.length ≤ k.length := by
  obtain ⟨P₁, x, y, S₁, b, -, -, -, hb, hf, hk⟩ := h
  exact ⟨b, hb, fracPower_core hf, hk⟩

theorem TurnA.witness {pre g k G rest : List α} (h : TurnA C pre g k G rest) :
    ∃ P₁ x₁ y₁ S₁ a v, C.TurnWitness (pre ++ g) k (G ++ rest) P₁ x₁ y₁ S₁ a v := by
  obtain ⟨P₁, x, y, S₁, c, v, -, -, -, -, -, -, -, -, -, -, -, hP, hS, hM, hc, hv, -⟩ := h
  exact ⟨P₁, x, y, S₁, c, v, hP, hS, hM, hc, hv⟩

theorem TurnA.shape (hC : C.Axioms) {pre g k G rest : List α} (h : TurnA C pre g k G rest) :
    ∃ H, C.turnAt (pre ++ g) k (G ++ rest) = pre ++ H ++ rest := by
  obtain ⟨P₁, x, y, S₁, c, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', H₁, H₂, hP, hS, hM, hc, hv,
    hk, T, hL', hR'⟩ := h
  have e := hC.turnAt_eq ⟨hP, hS, hM, hc, hv⟩ hc (fracPower_core (IsCompl.fracPower hv)) hk
  refine ⟨H₁ ++ D₃ ++ v' ++ E₃ ++ H₂, ?_⟩
  rw [e, T.hres, hL', hR']
  simp [List.append_assoc]

theorem TurnA.turnable (hC : C.Axioms) {pre g k G rest : List α} (h : TurnA C pre g k G rest) :
    ∀ P₀ x' y' S₀, pre ++ g = P₀ ++ x' → G ++ rest = y' ++ S₀ →
      C.MaxOcc P₀ (x' ++ k ++ y') S₀ → ∃ c ∈ C.Root, ∃ v, C.IsCompl c (x' ++ k ++ y') v := by
  obtain ⟨P₁, x, y, S₁, c, v, -, -, -, -, -, -, -, -, -, -, -, hP, hS, hM, hc, hv, hk, -⟩ := h
  intro P₀ x' y' S₀ hP' hS' hM'
  obtain ⟨hx, hy⟩ := hC.maxOcc_unique hM hM' (hP.symm.trans hP') (hS.symm.trans hS') hc
    (fracPower_core (IsCompl.fracPower hv)) hk
  refine ⟨c, hc, v, ?_⟩
  rw [← hx, ← hy]
  exact hv

theorem TurnA.right_end {pre g k G rest : List α} (h : TurnA C pre g k G rest) :
    ∃ P₁ x y N c v, pre ++ g = P₁ ++ x ∧ G = y ++ N ∧ C.MaxOcc P₁ (x ++ k ++ y) (N ++ rest) ∧
      c ∈ C.Root ∧ C.IsCompl c (x ++ k ++ y) v ∧ (C.τ + 1) * c.length ≤ k.length := by
  obtain ⟨P₁, x, y, S₁, c, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', H₁, H₂, hP, hS, hM, hc, hv,
    hk, T, -, hR'⟩ := h
  have hS₁ : S₁ = (E₂ ++ H₂) ++ rest := by rw [T.hR, hR']; simp [List.append_assoc]
  have hG : G = y ++ (E₂ ++ H₂) := by
    rw [hS₁] at hS
    have h2 : G ++ rest = (y ++ (E₂ ++ H₂)) ++ rest := by rw [hS]; simp [List.append_assoc]
    exact List.append_cancel_right h2
  exact ⟨P₁, x, y, E₂ ++ H₂, c, v, hP, hG, by rw [← hS₁]; exact hM, hc, hv, hk⟩

theorem TurnA.left_end {pre g k G rest : List α} (h : TurnA C pre g k G rest) :
    ∃ x y S₁ N c v, g = N ++ x ∧ G ++ rest = y ++ S₁ ∧ C.MaxOcc (pre ++ N) (x ++ k ++ y) S₁ ∧
      c ∈ C.Root ∧ C.IsCompl c (x ++ k ++ y) v ∧ (C.τ + 1) * c.length ≤ k.length := by
  obtain ⟨P₁, x, y, S₁, c, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', H₁, H₂, hP, hS, hM, hc, hv,
    hk, T, hL', -⟩ := h
  have hP₁ : P₁ = pre ++ (H₁ ++ D₁) := by rw [T.hL, hL']; simp [List.append_assoc]
  have hg : g = (H₁ ++ D₁) ++ x := by
    rw [hP₁] at hP
    have h2 : pre ++ g = pre ++ ((H₁ ++ D₁) ++ x) := by rw [hP]; simp [List.append_assoc]
    exact List.append_cancel_left h2
  exact ⟨x, y, S₁, H₁ ++ D₁, c, v, hg, hS, by rw [← hP₁]; exact hM, hc, hv, hk⟩

end TurnA

section Local

variable {C : RankCtx α}

theorem turnAt_local_right' (hC : C.Axioms)
    {a b P k N₁ Z Z' W W' P₁ x y c v : List α}
    (ha : a ∈ C.Root) (hb : b ∈ C.Root) (hkb : FracPower b k)
    (hlen : (C.τ + 1) * b.length ≤ k.length) (hP : P = P₁ ++ x)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) (N₁ ++ ((List.replicate C.τ a).flatten ++ Z)))
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x ++ k ++ y) v)
    (h₁ : C.turnAt P k (y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ Z))) =
      W ++ (List.replicate C.τ a).flatten ++ Z)
    (h₂ : C.turnAt P k (y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ Z'))) =
      W' ++ (List.replicate C.τ a).flatten ++ Z') : W = W' := by
  subst hP
  have hM' : C.MaxOcc P₁ (x ++ k ++ y) (N₁ ++ ((List.replicate C.τ a).flatten ++ Z')) := by
    have h0 : C.MaxOcc P₁ (x ++ k ++ y) ((N₁ ++ (List.replicate C.τ a).flatten) ++ Z) := by
      rw [List.append_assoc N₁]
      exact hM
    have h1 := h0.change_right (Q := Z')
      (fun h => pow_ne_nil hC ha (List.append_eq_nil_iff.mp h).2)
    rw [List.append_assoc N₁] at h1
    exact h1
  have e₁ := hC.turnAt_of_maxOcc hb hkb hlen hM hc hv
  have e₂ := hC.turnAt_of_maxOcc hb hkb hlen hM' hc hv
  have q₁ : C.can (P₁ ++ v ++ (N₁ ++ (List.replicate C.τ a).flatten ++ Z)) =
      W ++ (List.replicate C.τ a).flatten ++ Z := by
    rw [List.append_assoc N₁, ← e₁]
    exact h₁
  have q₂ : C.can (P₁ ++ v ++ (N₁ ++ (List.replicate C.τ a).flatten ++ Z')) =
      W' ++ (List.replicate C.τ a).flatten ++ Z' := by
    rw [List.append_assoc N₁, ← e₂]
    exact h₂
  exact hC.turn_local_right ha q₁ q₂

theorem turnAt_local_left' (hC : C.Axioms)
    {a b S k N₁ Z Z' W W' S₁ x y c v : List α}
    (ha : a ∈ C.Root) (hb : b ∈ C.Root) (hkb : FracPower b k)
    (hlen : (C.τ + 1) * b.length ≤ k.length) (hS : S = y ++ S₁)
    (hM : C.MaxOcc ((Z ++ (List.replicate C.τ a).flatten) ++ N₁) (x ++ k ++ y) S₁)
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x ++ k ++ y) v)
    (h₁ : C.turnAt ((Z ++ (List.replicate C.τ a).flatten ++ N₁) ++ x) k S =
      Z ++ (List.replicate C.τ a).flatten ++ W)
    (h₂ : C.turnAt ((Z' ++ (List.replicate C.τ a).flatten ++ N₁) ++ x) k S =
      Z' ++ (List.replicate C.τ a).flatten ++ W') : W = W' := by
  subst hS
  have hM' : C.MaxOcc ((Z' ++ (List.replicate C.τ a).flatten) ++ N₁) (x ++ k ++ y) S₁ := by
    have h0 : C.MaxOcc (Z ++ ((List.replicate C.τ a).flatten ++ N₁)) (x ++ k ++ y) S₁ := by
      rw [← List.append_assoc Z]
      exact hM
    have h1 := h0.change_left (Q := Z')
      (fun h => pow_ne_nil hC ha (List.append_eq_nil_iff.mp h).1)
    rw [← List.append_assoc Z'] at h1
    exact h1
  have e₁ := hC.turnAt_of_maxOcc hb hkb hlen hM hc hv
  have e₂ := hC.turnAt_of_maxOcc hb hkb hlen hM' hc hv
  have q₁ : C.can ((Z ++ (List.replicate C.τ a).flatten ++ N₁) ++ v ++ S₁) =
      Z ++ (List.replicate C.τ a).flatten ++ W := by
    rw [← e₁]
    exact h₁
  have q₂ : C.can ((Z' ++ (List.replicate C.τ a).flatten ++ N₁) ++ v ++ S₁) =
      Z' ++ (List.replicate C.τ a).flatten ++ W' := by
    rw [← e₂]
    exact h₂
  exact hC.turn_local_left ha q₁ q₂

theorem gap_local_right' (hC : C.Axioms)
    {a b c pre g k G ka kb km H₁ H₂ P₁ x y N₁ v Gm Gm' : List α} {m m' : ι}
    {t t' : List (ι × List α × List α)}
    (ha : a ∈ C.Root) (hkm : km = ka ++ (List.replicate C.τ a).flatten ++ kb)
    (hb : b ∈ C.Root) (hkb : FracPower b k) (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hpre : pre ++ g = P₁ ++ x) (hGk : G ++ ka = y ++ N₁)
    (hM : C.MaxOcc P₁ (x ++ k ++ y)
      (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (Gm ++ flat t)))))
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x ++ k ++ y) v)
    (s₁ : C.turnAt (pre ++ g) k (G ++ flat ((m, km, Gm) :: t)) =
      pre ++ H₁ ++ flat ((m, km, Gm) :: t))
    (s₂ : C.turnAt (pre ++ g) k (G ++ flat ((m', km, Gm') :: t')) =
      pre ++ H₂ ++ flat ((m', km, Gm') :: t')) : H₁ = H₂ := by
  have eS : ∀ (mm : ι) (GG : List α) (tt : List (ι × List α × List α)),
      G ++ flat ((mm, km, GG) :: tt) =
        y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (GG ++ flat tt)))) := by
    intro mm GG tt
    have h0 : G ++ flat ((mm, km, GG) :: tt) =
        (G ++ ka) ++ ((List.replicate C.τ a).flatten ++ (kb ++ (GG ++ flat tt))) := by
      simp [flat, hkm, List.append_assoc]
    rw [h0, hGk, List.append_assoc]
  have eR : ∀ (H : List α) (mm : ι) (GG : List α) (tt : List (ι × List α × List α)),
      pre ++ H ++ flat ((mm, km, GG) :: tt) =
        (pre ++ H ++ ka) ++ (List.replicate C.τ a).flatten ++ (kb ++ (GG ++ flat tt)) := by
    intro H mm GG tt
    simp [flat, hkm, List.append_assoc]
  have h₁ : C.turnAt (pre ++ g) k
      (y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (Gm ++ flat t))))) =
      (pre ++ H₁ ++ ka) ++ (List.replicate C.τ a).flatten ++ (kb ++ (Gm ++ flat t)) := by
    rw [← eS m Gm t, ← eR H₁ m Gm t]
    exact s₁
  have h₂ : C.turnAt (pre ++ g) k
      (y ++ (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (Gm' ++ flat t'))))) =
      (pre ++ H₂ ++ ka) ++ (List.replicate C.τ a).flatten ++ (kb ++ (Gm' ++ flat t')) := by
    rw [← eS m' Gm' t', ← eR H₂ m' Gm' t']
    exact s₂
  have hW := turnAt_local_right' hC ha hb hkb hlen hpre hM hc hv h₁ h₂
  exact List.append_cancel_left (List.append_cancel_right hW)

theorem gap_local_left' (hC : C.Axioms)
    {a b c Z₁ Z₂ N g k G H₁ H₂ N₁ x y S₁ v : List α} {t : List (ι × List α × List α)}
    (ha : a ∈ C.Root) (hb : b ∈ C.Root) (hkb : FracPower b k)
    (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hNg : N ++ g = N₁ ++ x) (hS : G ++ flat t = y ++ S₁)
    (hM : C.MaxOcc ((Z₁ ++ (List.replicate C.τ a).flatten) ++ N₁) (x ++ k ++ y) S₁)
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x ++ k ++ y) v)
    (s₁ : C.turnAt ((Z₁ ++ (List.replicate C.τ a).flatten ++ N) ++ g) k (G ++ flat t) =
      (Z₁ ++ (List.replicate C.τ a).flatten ++ N) ++ H₁ ++ flat t)
    (s₂ : C.turnAt ((Z₂ ++ (List.replicate C.τ a).flatten ++ N) ++ g) k (G ++ flat t) =
      (Z₂ ++ (List.replicate C.τ a).flatten ++ N) ++ H₂ ++ flat t) : H₁ = H₂ := by
  have eP : ∀ Zz : List α, (Zz ++ (List.replicate C.τ a).flatten ++ N) ++ g =
      (Zz ++ (List.replicate C.τ a).flatten ++ N₁) ++ x := by
    intro Zz
    rw [List.append_assoc (Zz ++ (List.replicate C.τ a).flatten), hNg, ← List.append_assoc]
  have eR : ∀ Zz H : List α, (Zz ++ (List.replicate C.τ a).flatten ++ N) ++ H ++ flat t =
      Zz ++ (List.replicate C.τ a).flatten ++ (N ++ H ++ flat t) := by
    intro Zz H
    simp [List.append_assoc]
  have h₁ : C.turnAt ((Z₁ ++ (List.replicate C.τ a).flatten ++ N₁) ++ x) k (G ++ flat t) =
      Z₁ ++ (List.replicate C.τ a).flatten ++ (N ++ H₁ ++ flat t) := by
    rw [← eP Z₁, ← eR Z₁ H₁]
    exact s₁
  have h₂ : C.turnAt ((Z₂ ++ (List.replicate C.τ a).flatten ++ N₁) ++ x) k (G ++ flat t) =
      Z₂ ++ (List.replicate C.τ a).flatten ++ (N ++ H₂ ++ flat t) := by
    rw [← eP Z₂, ← eR Z₂ H₂]
    exact s₂
  have hW := turnAt_local_left' hC ha hb hkb hlen hS hM hc hv h₁ h₂
  exact List.append_cancel_left (List.append_cancel_right hW)

theorem stepComm_between_of_local' [DecidableEq ι] (hC : C.Axioms)
    {x y m : ι} (hxy : x ≠ y) (hmy : m ≠ y)
    {a b c pre g k G ka kb km H₁ H₂ P₁ x₁ y₁ N₁ v Gm : List α}
    {t : List (ι × List α × List α)}
    (ha : a ∈ C.Root) (hkm : km = ka ++ (List.replicate C.τ a).flatten ++ kb)
    (hb : b ∈ C.Root) (hkb : FracPower b k) (hlen : (C.τ + 1) * b.length ≤ k.length)
    (hpre : pre ++ g = P₁ ++ x₁) (hGk : G ++ ka = y₁ ++ N₁)
    (hM : C.MaxOcc P₁ (x₁ ++ k ++ y₁)
      (N₁ ++ ((List.replicate C.τ a).flatten ++ (kb ++ (Gm ++ flat t)))))
    (hc : c ∈ C.Root) (hv : C.IsCompl c (x₁ ++ k ++ y₁) v)
    (s₁ : C.turnAt (pre ++ g) k (G ++ flat ((m, km, Gm) :: t)) =
      pre ++ H₁ ++ flat ((m, km, Gm) :: t))
    (s₂ : C.turnAt (pre ++ g) k
        (G ++ flat ((m, km, (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).1) ::
          (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).2)) =
      pre ++ H₂ ++ flat ((m, km, (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).1) ::
        (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).2))
    (hleft : LeftHyp C y (pre ++ H₁ ++ km) (pre ++ g ++ k ++ G ++ km) Gm t) :
    StepComm C x y pre g ((x, k, G) :: (m, km, Gm) :: t) := by
  have hH : H₁ = H₂ :=
    gap_local_right' hC ha hkm hb hkb hlen hpre hGk hM hc hv s₁ s₂
  have hHx : gapOf C pre g k G ((m, km, Gm) :: t) = H₁ := by
    unfold gapOf
    rw [s₁, drop_take_mid]
  have hloc : gapOf C pre g k G
      ((m, km, (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).1) ::
        (stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t).2) = H₁ := by
    unfold gapOf
    rw [s₂, drop_take_mid, hH]
  have hl := stepAux_left_indep C y t _ _ Gm hleft
  exact stepComm_between C hxy hmy hHx rfl hloc hl

end Local

theorem leftHyp_of_solA [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    (y : ι) (hyl : y ∈ l) {a : List α} (ha : a ∈ C.Root) (Z₁ Z₂ : List α) :
    ∀ (t : List (ι × List α × List α)) (N g : List α),
      SolA C l (Z₁ ++ (List.replicate C.τ a).flatten ++ N) g t →
      SolA C l (Z₂ ++ (List.replicate C.τ a).flatten ++ N) g t →
      LeftHyp C y (Z₁ ++ (List.replicate C.τ a).flatten ++ N)
        (Z₂ ++ (List.replicate C.τ a).flatten ++ N) g t := by
  intro t
  induction t with
  | nil =>
    intro N g _ _
    simp only [LeftHyp]
  | cons p t ih =>
    obtain ⟨ℓ', u, G⟩ := p
    intro N g h₁ h₂
    simp only [SolA] at h₁ h₂
    obtain ⟨-, hT₁, hi₁⟩ := h₁
    obtain ⟨-, hT₂, hi₂⟩ := h₂
    by_cases hℓ : ℓ' = y
    · simp only [LeftHyp, hℓ, ↓reduceIte]
      have t₁ := hT₁ (hℓ ▸ hyl)
      have t₂ := hT₂ (hℓ ▸ hyl)
      obtain ⟨H₁, hH₁⟩ := t₁.shape hC
      obtain ⟨H₂, hH₂⟩ := t₂.shape hC
      have g1 : gapOf C (Z₁ ++ (List.replicate C.τ a).flatten ++ N) g u G t = H₁ := by
        unfold gapOf
        rw [hH₁, drop_take_mid]
      have g2 : gapOf C (Z₂ ++ (List.replicate C.τ a).flatten ++ N) g u G t = H₂ := by
        unfold gapOf
        rw [hH₂, drop_take_mid]
      rw [g1, g2]
      obtain ⟨x₁, y₁, S₁, N₂, c, v, hg, hS, hMo, hc, hv, hk⟩ := t₁.left_end
      have hMo' : C.MaxOcc ((Z₁ ++ (List.replicate C.τ a).flatten) ++ (N ++ N₂))
          (x₁ ++ u ++ y₁) S₁ := by
        have e : (Z₁ ++ (List.replicate C.τ a).flatten) ++ (N ++ N₂) =
            Z₁ ++ (List.replicate C.τ a).flatten ++ N ++ N₂ := by simp [List.append_assoc]
        rw [e]
        exact hMo
      exact gap_local_left' hC ha hc (fracPower_core (IsCompl.fracPower hv)) hk
        (by rw [hg]; simp [List.append_assoc] : N ++ g = (N ++ N₂) ++ x₁) hS hMo' hc hv hH₁ hH₂
    · simp only [LeftHyp, hℓ, ↓reduceIte]
      have e₁ : (Z₁ ++ (List.replicate C.τ a).flatten ++ N) ++ g ++ u =
          Z₁ ++ (List.replicate C.τ a).flatten ++ (N ++ g ++ u) := by
        simp [List.append_assoc]
      have e₂ : (Z₂ ++ (List.replicate C.τ a).flatten ++ N) ++ g ++ u =
          Z₂ ++ (List.replicate C.τ a).flatten ++ (N ++ g ++ u) := by
        simp [List.append_assoc]
      rw [e₁, e₂]
      rw [e₁] at hi₁
      rw [e₂] at hi₂
      exact ih (N ++ g ++ u) G hi₁ hi₂

theorem stepComm_head_of_solA [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {x y : ι} (hxy : x ≠ y) (hxl : x ∈ l) (hyl : y ∈ l) {pre g k G : List α}
    {t' : List (ι × List α × List α)}
    (h : SolA C l pre g ((x, k, G) :: t'))
    (hX : SolA C l pre (stepAux C x pre g ((x, k, G) :: t')).1
      (stepAux C x pre g ((x, k, G) :: t')).2)
    (hY : SolA C l pre (stepAux C y pre g ((x, k, G) :: t')).1
      (stepAux C y pre g ((x, k, G) :: t')).2) :
    StepComm C x y pre g ((x, k, G) :: t') := by
  cases t' with
  | nil => exact stepComm_absent C hxy (by intro p hp; cases hp)
  | cons p t'' =>
    obtain ⟨m, km, Gm⟩ := p
    have h0 := h
    simp only [SolA] at h0
    obtain ⟨hocc, hTx, hoccm, hTm, hrest⟩ := h0
    have tx := hTx hxl
    obtain ⟨H₁, hH₁⟩ := tx.shape hC
    have hgap₁ : gapOf C pre g k G ((m, km, Gm) :: t'') = H₁ := by
      unfold gapOf
      rw [hH₁, drop_take_mid]
    have sx : stepAux C x pre g ((x, k, G) :: (m, km, Gm) :: t'') =
        (H₁, (m, km, Gm) :: t'') := by
      rw [stepAux_head, hgap₁]
    rw [sx] at hX
    have hX' : SolA C l pre H₁ ((m, km, Gm) :: t'') := hX
    simp only [SolA] at hX'
    obtain ⟨b₁, hb₁, hf₁, hl₁⟩ := hocc.root
    by_cases hmy : m = y
    · subst hmy
      have tm := hTm hyl
      obtain ⟨H₂, hH₂⟩ := tm.shape hC
      have hgap₂ : gapOf C (pre ++ g ++ k) G km Gm t'' = H₂ := by
        unfold gapOf
        rw [hH₂, drop_take_mid]
      have sy : stepAux C m pre g ((x, k, G) :: (m, km, Gm) :: t'') =
          (g, (x, k, H₂) :: t'') := by
        rw [stepAux_tail C hxy, stepAux_head, hgap₂]
      rw [sy] at hY
      have hY' : SolA C l pre g ((x, k, H₂) :: t'') := hY
      simp only [SolA] at hY'
      obtain ⟨-, hTx', -⟩ := hY'
      obtain ⟨-, hTm', -⟩ := hX'
      obtain ⟨b₂, hb₂, hf₂, hl₂⟩ := hoccm.root
      have eS : G ++ flat ((m, km, Gm) :: t'') = G ++ km ++ (Gm ++ flat t'') := by
        simp [flat, List.append_assoc]
      obtain ⟨P₁, x₁, y₁, S₁, a₁, v₁, hw₁⟩ := tx.witness
      exact stepComm_adjacent_of_turns hC hxy hH₁ hH₂ hb₁ hf₁ hl₁ hb₂ hf₂ hl₂
        ⟨P₁, x₁, y₁, S₁, a₁, v₁, by rw [← eS]; exact hw₁⟩ tm.witness
        ((hTm' hyl).turnable hC) ((hTx' hxl).turnable hC)
    · by_cases ht'' : t'' = []
      · subst ht''
        refine stepComm_absent C hxy ?_
        intro p hp
        rw [List.mem_singleton.mp hp]
        exact hmy
      · obtain ⟨b₂, hb₂, hf₂, hl₂⟩ := hoccm.root
        have hτk : C.τ * b₂.length ≤ km.length := by
          have e : (C.τ + 1) * b₂.length = C.τ * b₂.length + b₂.length := by ring
          omega
        obtain ⟨am, ham, -, kb, hkmb⟩ := blocking hC hb₂ hf₂ hτk
        have hkm : km = [] ++ (List.replicate C.τ am).flatten ++ kb := by simpa using hkmb
        obtain ⟨P₁, x₁, y₁, N₁, c₁, v₁, hP, hG, hM, hc₁, hv₁, -⟩ := tx.right_end
        have hM' : C.MaxOcc P₁ (x₁ ++ k ++ y₁)
            (N₁ ++ ((List.replicate C.τ am).flatten ++ (kb ++ (Gm ++ flat t'')))) := by
          have e : flat ((m, km, Gm) :: t'') =
              (List.replicate C.τ am).flatten ++ (kb ++ (Gm ++ flat t'')) := by
            rw [hkmb]
            simp [flat, List.append_assoc]
          rw [← e]
          exact hM
        obtain ⟨r, hr⟩ : ∃ r, stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t'' = r := ⟨_, rfl⟩
        have sy : stepAux C y pre g ((x, k, G) :: (m, km, Gm) :: t'') =
            (g, (x, k, G) :: (m, km, r.1) :: r.2) := by
          rw [stepAux_tail C hxy, stepAux_tail C hmy, hr]
        rw [sy] at hY
        have hY' : SolA C l pre g ((x, k, G) :: (m, km, r.1) :: r.2) := hY
        simp only [SolA] at hY'
        obtain ⟨-, hTxy, -⟩ := hY'
        obtain ⟨H₂, hH₂⟩ := (hTxy hxl).shape hC
        obtain ⟨-, -, hX''⟩ := hX'
        have eZ₁ : pre ++ H₁ ++ km = (pre ++ H₁) ++ (List.replicate C.τ am).flatten ++ kb := by
          rw [hkmb]
          simp [List.append_assoc]
        have eZ₂ : pre ++ g ++ k ++ G ++ km =
            (pre ++ g ++ k ++ G) ++ (List.replicate C.τ am).flatten ++ kb := by
          rw [hkmb]
          simp [List.append_assoc]
        rw [eZ₁] at hX''
        rw [eZ₂] at hrest
        have hleft0 := leftHyp_of_solA hC y hyl ham (pre ++ H₁) (pre ++ g ++ k ++ G) t'' kb Gm
          hX'' hrest
        have hleft : LeftHyp C y (pre ++ H₁ ++ km) (pre ++ g ++ k ++ G ++ km) Gm t'' := by
          rw [eZ₁, eZ₂]
          exact hleft0
        subst hr
        exact stepComm_between_of_local' hC hxy hmy ham hkm hb₁ hf₁ hl₁ hP
          (by rw [List.append_nil]; exact hG) hM' hc₁ hv₁ hH₁ hH₂ hleft

theorem firstHyp_of_solA [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {x y : ι} (hxy : x ≠ y) (hxl : x ∈ l) (hyl : y ∈ l) :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      SolA C l pre g t → SolA C l pre (stepAux C x pre g t).1 (stepAux C x pre g t).2 →
      SolA C l pre (stepAux C y pre g t).1 (stepAux C y pre g t).2 →
      FirstHyp C x y pre g t := by
  intro t
  induction t with
  | nil =>
    intro pre g _ _ _
    simp only [FirstHyp]
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre g h hX hY
    by_cases hx : ℓ' = x
    · subst hx
      simp only [FirstHyp, true_or, ↓reduceIte]
      exact stepComm_head_of_solA hC hxy hxl hyl h hX hY
    · by_cases hy : ℓ' = y
      · subst hy
        simp only [FirstHyp, or_true, ↓reduceIte]
        exact (stepComm_head_of_solA hC (Ne.symm hxy) hyl hxl h hY hX).symm
      · have hcond : ¬ (ℓ' = x ∨ ℓ' = y) := by
          intro h'
          rcases h' with h' | h'
          · exact hx h'
          · exact hy h'
        simp only [FirstHyp, hcond, ↓reduceIte]
        have hX' : SolA C l pre g ((ℓ', k, (stepAux C x (pre ++ g ++ k) G t).1) ::
            (stepAux C x (pre ++ g ++ k) G t).2) := by
          rw [stepAux_tail C hx] at hX
          exact hX
        have hY' : SolA C l pre g ((ℓ', k, (stepAux C y (pre ++ g ++ k) G t).1) ::
            (stepAux C y (pre ++ g ++ k) G t).2) := by
          rw [stepAux_tail C hy] at hY
          exact hY
        simp only [SolA] at h hX' hY'
        exact ih _ _ h.2.2 hX'.2.2 hY'.2.2

theorem nodup_concat' {σ : List ι} {x : ι} (hσ : σ.Nodup) (hx : x ∉ σ) :
    (σ ++ [x]).Nodup := by
  have h := List.Nodup.concat hx hσ
  simpa using h

theorem heredComm_of_c1 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l : List ι}
    {s : TState ι α} (h : C1 C l s) : HeredComm C l s := by
  refine ⟨h.1, ?_⟩
  intro σ hσ hsub x hx y hy hxy hxσ hyσ
  have h0 := h.2 σ hσ hsub
  have hX := h.2 (σ ++ [x]) (nodup_concat' hσ hxσ)
    (fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · exact hsub i hi
      · rw [List.mem_singleton.mp hi]; exact hx)
  have hY := h.2 (σ ++ [y]) (nodup_concat' hσ hyσ)
    (fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · exact hsub i hi
      · rw [List.mem_singleton.mp hi]; exact hy)
  rw [run_concat] at hX hY
  exact firstHyp_of_solA hC hxy hx hy _ [] _ h0 hX hY

theorem prop_4_54 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {l₁ l₂ : List ι}
    (h : l₁.Perm l₂) (s : TState ι α) (hs : C1 C l₁ s) : s.run C l₁ = s.run C l₂ :=
  TState.run_perm C h s (heredComm_of_c1 hC hs)

theorem solA_of_invG {C : RankCtx α} (hC : C.Axioms) (hτS : C.τ ≤ 2 * C.S + 2) (l : List ι) :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool),
      pre ++ g ++ flat t ∈ C.Can → InvG C pre g yp cl t → SolA C l pre g t := by
  intro t
  induction t with
  | nil =>
    intro _ _ _ _ _ _
    simp only [SolA]
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro pre g yp cl hcan h
    simp only [InvG] at h
    obtain ⟨x, y, cr, hcore, hN₂, -, hN₁, -, hi⟩ := h
    have hA : (pre ++ g) ++ k ++ (G ++ flat t) ∈ C.Can := by
      rw [flat_cons_assoc pre g k G ℓ t]
      exact hcan
    have hcan' : (pre ++ g ++ k) ++ G ++ flat t ∈ C.Can := by
      rw [flat_cons_assoc' pre g k G ℓ t]
      exact hcan
    simp only [SolA]
    refine ⟨?_, fun _ => ?_, ih (pre ++ g ++ k) G y cr hcan' hi⟩
    · obtain ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, -⟩ := hcore
      exact ⟨P₁, x, y, S₁, a, hP, hS, hM, ha, IsCompl.fracPower hv, hk⟩
    · have hcore' := hcore
      obtain ⟨P₀, S₀, a₀, v₀, -, -, -, ha₀, hv₀, hk₀, -⟩ := hcore'
      obtain ⟨P₁, S₁, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hP, hS, -, hM, ha, hv, -, -, T,
        -, -, -, -, -⟩ := hC.turnG hτS hA hcore
      have hk : (C.τ + 1) * a.length ≤ k.length := by
        have hl := hC.root_length_eq ha₀ ha (fracPower_core (IsCompl.fracPower hv₀))
          (fracPower_core (IsCompl.fracPower hv)) hk₀
        rw [hl]
        exact hk₀
      have hL' : ∃ H₁, L' = pre ++ H₁ := by
        by_cases hpre : pre = []
        · exact ⟨L', by simp [hpre]⟩
        · obtain ⟨N₂, hg, hsep⟩ := hN₂ hpre
          obtain ⟨w, b, hb, hw, hwN, hlen⟩ := hsep
          have hP₁ : P₁ = pre ++ N₂ := by
            have h3 : (pre ++ N₂) ++ x = P₁ ++ x := by
              rw [← hP, hg]
              simp [List.append_assoc]
            exact (List.append_cancel_right h3).symm
          have T' := T
          rw [hP₁] at T'
          obtain ⟨M', -, -, hL'⟩ := hC.isolated_left T' hb hw hwN hlen
          exact ⟨M', hL'⟩
      have hR' : ∃ H₂, R' = H₂ ++ flat t := by
        by_cases ht : t = []
        · exact ⟨R', by simp [ht, flat]⟩
        · obtain ⟨N₁, hG, hsep⟩ := hN₁ ht
          obtain ⟨w, b, hb, hw, hwN, hlen⟩ := hsep
          have hS₁ : S₁ = N₁ ++ flat t := by
            have h3 : y ++ (N₁ ++ flat t) = y ++ S₁ := by
              rw [← hS, hG]
              simp [List.append_assoc]
            exact (List.append_cancel_left h3).symm
          have T' := T
          rw [hS₁] at T'
          obtain ⟨M', -, -, hR'⟩ := hC.isolated_right T' hb hw hwN hlen
          exact ⟨M', hR'⟩
      obtain ⟨H₁, hH₁⟩ := hL'
      obtain ⟨H₂, hH₂⟩ := hR'
      exact ⟨P₁, x, y, S₁, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', H₁, H₂, hP, hS, hM, ha, hv,
        hk, T, hH₁, hH₂⟩

theorem c1_of_invG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSle : C.S ≤ C.τ + 1) (hτS : C.τ ≤ 2 * C.S + 2) {l : List ι} (hl : l.Nodup)
    (s : TState ι α) (hs : s.InvG C) : C1 C l s := by
  refine ⟨hl, fun σ _ _ => ?_⟩
  obtain ⟨hw, yp, cl, hi⟩ := TState.invG_run hC hS1 hSle hτS σ s hs
  exact solA_of_invG hC hτS l _ [] _ yp cl (by simpa [TState.word] using hw) hi

def OccART (C : RankCtx α) (A : List α) (o : OccData α) : Prop :=
  A = o.P ++ o.u ++ o.S ∧ C.MaxOcc o.P o.u o.S ∧ o.a ∈ C.Root ∧ C.IsCompl o.a o.u o.v ∧
    (5 * C.τ + 3) * o.a.length ≤ o.u.length ∧
    o.u.length + (8 * C.τ + 3) * o.a.length ≤ C.n * o.a.length

theorem occOK_of_art {C : RankCtx α} (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {A : List α}
    {o : OccData α} (h : OccART C A o) : OccOK C A o := by
  obtain ⟨hA, hM, ha, hv, hlow, hhigh⟩ := h
  have hτ := hC.tau_pos ha
  have h0 := Nat.mul_le_mul_right o.a.length hSτ
  have h1 := Nat.mul_le_mul_right o.a.length hτ
  have e3 : (2 * C.S + 3 * C.τ + 3) * o.a.length =
      2 * (C.S * o.a.length) + 3 * (C.τ * o.a.length) + 3 * o.a.length := by ring
  have e4 : (4 * C.S + 3 * C.τ + 4) * o.a.length =
      4 * (C.S * o.a.length) + 3 * (C.τ * o.a.length) + 4 * o.a.length := by ring
  have e5 : (5 * C.τ + 3) * o.a.length = 5 * (C.τ * o.a.length) + 3 * o.a.length := by ring
  have e6 : (8 * C.τ + 3) * o.a.length = 8 * (C.τ * o.a.length) + 3 * o.a.length := by ring
  simp only [one_mul] at h1
  exact ⟨hA, hM, ha, hv, by omega, by omega⟩

def Ident (O : List (ι × OccData α)) :
    List α → List α → List (ι × List α × List α) → Prop
  | _, _, [] => True
  | pre, g, (ℓ, k, G) :: t =>
    (∃ o x y, (ℓ, o) ∈ O ∧ pre ++ g = o.P ++ x ∧ o.u = x ++ k ++ y ∧ G ++ flat t = y ++ o.S) ∧
      Ident O (pre ++ g ++ k) G t

theorem Ident.mono {O O' : List (ι × OccData α)} (hO : ∀ p ∈ O, p ∈ O') :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), Ident O pre g t → Ident O' pre g t := by
  intro t
  induction t with
  | nil => intro _ _ _; simp only [Ident]
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro pre g h
    simp only [Ident] at h ⊢
    obtain ⟨⟨o, x, y, ho, h1, h2, h3⟩, hr⟩ := h
    exact ⟨⟨o, x, y, hO _ ho, h1, h2, h3⟩, ih _ _ hr⟩

theorem cutAuxI {C : RankCtx α} (hC : C.Axioms) :
    ∀ (O : List (ι × OccData α)) (pre W : List α),
      (∀ p ∈ O, OccOK C (pre ++ W) p.2) →
      O.Pairwise (fun p q => p.2.P.length < q.2.P.length) →
      (∀ p ∈ O.head?, pre.length ≤ p.2.P.length) →
      ∃ g t, W = g ++ flat t ∧ t.map (fun p => p.1) = O.map (fun p => p.1) ∧
        InitG C pre g t ∧ Ident O pre g t ∧
        (∀ p ∈ O.head?, pre.length + g.length =
          p.2.P.length + (C.S * p.2.a.length + (C.τ + 1) * p.2.a.length)) := by
  intro O
  induction O with
  | nil =>
    intro pre W _ _ _
    exact ⟨W, [], by simp [flat], rfl, by simp only [InitG], by simp only [Ident], by simp⟩
  | cons p O ih =>
    obtain ⟨ℓ, o⟩ := p
    intro pre W hok hsort hhead
    have hoko : OccOK C (pre ++ W) o := hok (ℓ, o) (by simp)
    obtain ⟨hA, hM, ha, hv, hlow, hhigh⟩ := hoko
    have hpl : pre.length ≤ o.P.length := hhead (ℓ, o) (by simp)
    have hfa := RankCtx.IsCompl.fracPower hv
    have hal := (hC.root_primitive o.a ha).length_pos
    have e5 : (2 * C.S + 3 * C.τ + 3) * o.a.length =
        2 * (C.S * o.a.length + (C.τ + 1) * o.a.length) + (C.τ + 1) * o.a.length := by ring
    obtain ⟨x, k, y, hu, hxl, hyl⟩ :=
      split3 o.u (C.S * o.a.length + (C.τ + 1) * o.a.length) (by omega)
    have hpp : pre <+: o.P := by
      have h1 : pre <+: pre ++ W := List.prefix_append _ _
      have h2 : o.P <+: pre ++ W := by
        rw [hA, List.append_assoc]
        exact List.prefix_append _ _
      exact List.prefix_of_prefix_length_le h1 h2 hpl
    obtain ⟨d, hd⟩ := hpp
    have hdl := congrArg List.length hd
    rw [List.length_append] at hdl
    have hW : W = d ++ o.u ++ o.S := by
      have h3 : pre ++ W = pre ++ (d ++ o.u ++ o.S) := by
        rw [hA, ← hd]
        simp [List.append_assoc]
      exact List.append_cancel_left h3
    have hul := congrArg List.length hu
    simp only [List.length_append] at hul
    have hkl : (C.τ + 1) * o.a.length ≤ k.length := by omega
    have hword : (pre ++ (d ++ x) ++ k) ++ (y ++ o.S) = pre ++ W := by
      rw [hW, hu]
      simp [List.append_assoc]
    have hprel : (pre ++ (d ++ x) ++ k).length = o.P.length + x.length + k.length := by
      rw [← hd]
      simp only [List.length_append]
      omega
    have hnext : ∀ p ∈ O,
        o.P.length + o.u.length ≤ p.2.P.length + (C.S * o.a.length + (C.τ + 1) * o.a.length) ∧
        o.P.length + o.u.length ≤
          p.2.P.length + (C.S * p.2.a.length + (C.τ + 1) * p.2.a.length) := by
      intro p hpO
      obtain ⟨hA₂, hM₂, ha₂, hv₂, -, -⟩ := hok p (List.mem_cons_of_mem _ hpO)
      have hlt : o.P.length < p.2.P.length := (List.pairwise_cons.mp hsort).1 p hpO
      have hov := hC.occ_overlap (hA.symm.trans hA₂) hM ha hfa hM₂ ha₂
        (RankCtx.IsCompl.fracPower hv₂) hlt
      have h4 : (C.τ + 1) * min o.a.length p.2.a.length ≤ (C.τ + 1) * o.a.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
      have h5 : (C.τ + 1) * min o.a.length p.2.a.length ≤ (C.τ + 1) * p.2.a.length :=
        Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
      constructor <;> omega
    obtain ⟨g', t', hW', hlab, hinit, hident, hheadout⟩ := ih (pre ++ (d ++ x) ++ k) (y ++ o.S)
      (by
        intro p hp
        rw [hword]
        exact hok p (List.mem_cons_of_mem _ hp))
      (List.Pairwise.of_cons hsort)
      (by
        intro p hp
        have h6 := (hnext p (List.mem_of_mem_head? hp)).1
        rw [hprel]
        omega)
    refine ⟨d ++ x, (ℓ, k, g') :: t', ?_, ?_, ?_, ?_, ?_⟩
    · have e : flat ((ℓ, k, g') :: t') = k ++ (y ++ o.S) := by
        rw [hW']
        simp [flat, List.append_assoc]
      rw [e, hW, hu]
      simp [List.append_assoc]
    · simp [hlab]
    · simp only [InitG]
      refine ⟨⟨x, y, o.P, o.S, o.a, o.v, ?_, hW'.symm, ?_, ha, ?_, hkl, ?_,
        fun _ => ⟨by omega, ⟨d, rfl⟩⟩, ?_⟩, hinit⟩
      · rw [← hd]
        simp [List.append_assoc]
      · rw [← hu]
        exact hM
      · rw [← hu]
        exact hv
      · rw [← hu]
        exact hhigh
      · intro ht'
        refine ⟨by omega, ?_⟩
        rcases O with _ | ⟨p₂, O''⟩
        · simp at hlab
          exact absurd hlab ht'
        · have h7 := hheadout p₂ (by simp)
          have h8 := (hnext p₂ (by simp)).2
          have h1 : y <+: y ++ o.S := List.prefix_append _ _
          have h2 : g' <+: y ++ o.S := by
            rw [hW']
            exact List.prefix_append _ _
          exact List.prefix_of_prefix_length_le h1 h2 (by omega)
    · simp only [Ident]
      refine ⟨⟨o, x, y, by simp, ?_, hu, hW'.symm⟩,
        Ident.mono (fun q hq => List.mem_cons_of_mem _ hq) _ _ _ hident⟩
      rw [← hd]
      simp [List.append_assoc]
    · intro p hp
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      subst hp
      simp only [List.length_append]
      omega

theorem occAux_ident [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    {O : List (ι × OccData α)}
    (hok : ∀ p ∈ O, C.MaxOcc p.2.P p.2.u p.2.S ∧ p.2.a ∈ C.Root ∧ C.IsCompl p.2.a p.2.u p.2.v)
    {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), Ident O pre g t →
      OccAux C m P x k y S b pre g t →
      ∃ o, (m, o) ∈ O ∧ P = o.P ∧ x ++ k ++ y = o.u ∧ S = o.S ∧ b.length = o.a.length := by
  intro t
  induction t with
  | nil => intro _ _ _ h; simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g hI h
    simp only [Ident] at hI
    obtain ⟨⟨o, x', y', ho, h1, h2, h3⟩, hr⟩ := hI
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at h
      obtain ⟨hP, hk, hS, hM, hb, hfb, hkb⟩ := h
      subst hk
      obtain ⟨hMo, hao, hvo⟩ := hok (ℓ, o) ho
      have hMo' : C.MaxOcc o.P (x' ++ k' ++ y') o.S := by rw [← h2]; exact hMo
      obtain ⟨hx, hy⟩ := hC.maxOcc_unique hM hMo' (hP.symm.trans h1) (hS.symm.trans h3) hb
        (fracPower_core hfb) hkb
      subst hx
      subst hy
      have hPo : P = o.P := List.append_cancel_right (hP.symm.trans h1)
      have hSo : S = o.S := List.append_cancel_left (hS.symm.trans h3)
      have hfo : FracPower o.a (x ++ k' ++ y) := by rw [← h2]; exact IsCompl.fracPower hvo
      have hlb := hC.root_length_eq hb hao (fracPower_core hfb) (fracPower_core hfo) hkb
      exact ⟨o, ho, hPo, h2.symm, hSo, hlb.symm⟩
    · rw [occAux_tail C hℓ] at h
      exact ih _ _ hr h

theorem iso_of_between {C : RankCtx α} (hC : C.Axioms) {A : List α} {o o' r : OccData α}
    (ho : OccART C A o) (ho' : OccART C A o') (hr : OccART C A r)
    (h1 : o.P.length < r.P.length) (h2 : r.P.length < o'.P.length) :
    IsoPos C o.P o.u o'.P := by
  obtain ⟨hA, hM, ha, hv, -, -⟩ := ho
  obtain ⟨hA', hM', ha', hv', -, -⟩ := ho'
  obtain ⟨hAr, hMr, har, hvr, hlowr, -⟩ := hr
  have hal := (hC.root_primitive r.a har).length_pos
  have hτ := hC.tau_pos har
  have ov1 := hC.occ_overlap (hA.symm.trans hAr) hM ha (IsCompl.fracPower hv) hMr har
    (IsCompl.fracPower hvr) h1
  have ov2 := hC.occ_overlap (hAr.symm.trans hA') hMr har (IsCompl.fracPower hvr) hM' ha'
    (IsCompl.fracPower hv') h2
  have m1 : (C.τ + 1) * min o.a.length r.a.length ≤ (C.τ + 1) * r.a.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have m2 : (C.τ + 1) * min r.a.length o'.a.length ≤ (C.τ + 1) * r.a.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have e1 : (C.τ + 1) * r.a.length = C.τ * r.a.length + r.a.length := by ring
  have e5 : (5 * C.τ + 3) * r.a.length = 5 * (C.τ * r.a.length) + 3 * r.a.length := by ring
  have hT1 : r.a.length ≤ C.τ * r.a.length := Nat.le_mul_of_pos_left _ hτ
  obtain ⟨u₁, w, u₂, hru, hu₁, hw⟩ : ∃ u₁ w u₂, r.u = u₁ ++ w ++ u₂ ∧
      u₁.length = (C.τ + 1) * r.a.length ∧ w.length = C.τ * r.a.length := by
    refine ⟨r.u.take ((C.τ + 1) * r.a.length),
      (r.u.drop ((C.τ + 1) * r.a.length)).take (C.τ * r.a.length),
      (r.u.drop ((C.τ + 1) * r.a.length)).drop (C.τ * r.a.length), ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · rw [List.length_take]
      omega
    · rw [List.length_take, List.length_drop]
      omega
  have hfw : FracPower r.a w := by
    obtain ⟨nr, hnr⟩ := IsCompl.fracPower hvr
    have i1 : w <:+: r.u := ⟨u₁, u₂, by rw [hru]⟩
    exact ⟨nr, i1.trans hnr⟩
  obtain ⟨c, hc, hcl, kb, hwk⟩ := blocking hC har hfw (by rw [hw])
  have hkb : kb = [] := by
    have hl := congrArg List.length hwk
    rw [List.length_append, length_flatten_replicate, hcl, hw] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  have hwc : w = (List.replicate C.τ c).flatten := by rw [hwk, hkb, List.append_nil]
  have pA1 : o.P ++ o.u <+: A := by
    rw [hA]
    exact List.prefix_append _ _
  have pA2 : r.P ++ u₁ <+: A := by
    rw [hAr, hru]
    exact ⟨w ++ u₂ ++ r.S, by simp [List.append_assoc]⟩
  have pA3 : r.P ++ u₁ ++ w <+: A := by
    rw [hAr, hru]
    exact ⟨u₂ ++ r.S, by simp [List.append_assoc]⟩
  have pA4 : o'.P <+: A := by
    rw [hA']
    exact ⟨o'.u ++ o'.S, by simp [List.append_assoc]⟩
  have hrul := congrArg List.length hru
  simp only [List.length_append] at hrul
  obtain ⟨Y, hY⟩ := List.prefix_of_prefix_length_le pA1 pA2
    (by simp only [List.length_append]; omega)
  obtain ⟨Z, hZ⟩ := List.prefix_of_prefix_length_le pA3 pA4
    (by simp only [List.length_append]; omega)
  refine ⟨Y ++ w ++ Z, ?_, ⟨c, hc, ⟨Y, Z, by rw [hwc]⟩⟩⟩
  rw [← hZ, ← hY]
  simp [List.append_assoc]

theorem start_ne {O : List (ι × OccData α)}
    (hsort : O.Pairwise (fun p q => p.2.P.length < q.2.P.length)) :
    ∀ p ∈ O, ∀ q ∈ O, p ≠ q → p.2.P.length ≠ q.2.P.length := by
  induction O with
  | nil => intro p hp; cases hp
  | cons a O ih =>
    intro p hp q hq hpq
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact absurd rfl hpq
    · exact Nat.ne_of_lt (hsort.1 q hq')
    · exact Nat.ne_of_gt (hsort.1 p hp')
    · exact ih hsort.2 p hp' q hq' hpq

theorem base_of_art {C : RankCtx α} {A : List α} {O : List (ι × OccData α)}
    (hart : ∀ p ∈ O, OccART C A p.2) :
    ∀ p ∈ O, C.MaxOcc p.2.P p.2.u p.2.S ∧ p.2.a ∈ C.Root ∧ C.IsCompl p.2.a p.2.u p.2.v := by
  intro p hp
  obtain ⟨-, hM, ha, hv, -, -⟩ := hart p hp
  exact ⟨hM, ha, hv⟩

theorem isolated_of_between [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {A : List α}
    {O : List (ι × OccData α)} (hart : ∀ p ∈ O, OccART C A p.2)
    (hnd : (O.map (fun p => p.1)).Nodup) {s : TState ι α} (hI : Ident O [] s.head s.tail)
    {m m' : ι} {o o' r : OccData α} (ho : (m, o) ∈ O) (ho' : (m', o') ∈ O)
    (hr : r ∈ O.map (fun p => p.2))
    (hbet : (o.P.length < r.P.length ∧ r.P.length < o'.P.length) ∨
      (o'.P.length < r.P.length ∧ r.P.length < o.P.length)) :
    Isolated C s m m' := by
  intro P x k y S b P' x' k' y' S' b' h₁ h₂
  obtain ⟨o₁, ho₁, hP₁, hu₁, -, -⟩ := occAux_ident hC (base_of_art hart) s.tail [] s.head hI h₁
  obtain ⟨o₂, ho₂, hP₂, hu₂, -, -⟩ := occAux_ident hC (base_of_art hart) s.tail [] s.head hI h₂
  have e₁ : (m, o₁) = (m, o) := List.inj_on_of_nodup_map hnd ho₁ ho rfl
  have e₂ : (m', o₂) = (m', o') := List.inj_on_of_nodup_map hnd ho₂ ho' rfl
  simp only [Prod.mk.injEq, true_and] at e₁ e₂
  subst e₁
  subst e₂
  obtain ⟨r', hr', hrr⟩ := List.mem_map.mp hr
  subst hrr
  rw [hP₁, hu₁, hP₂, hu₂]
  rcases hbet with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact Or.inl (iso_of_between hC (hart _ ho₁) (hart _ ho₂) (hart _ hr') b1 b2)
  · exact Or.inr (iso_of_between hC (hart _ ho₂) (hart _ ho₁) (hart _ hr') b1 b2)

theorem closeCount_le_two [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {A : List α}
    {O : List (ι × OccData α)} (hart : ∀ p ∈ O, OccART C A p.2)
    (hsort : O.Pairwise (fun p q => p.2.P.length < q.2.P.length))
    (hnd : (O.map (fun p => p.1)).Nodup) {s : TState ι α} (hI : Ident O [] s.head s.tail)
    (m : ι) : closeCount C (O.map (fun p => p.1)) s m ≤ 2 := by
  classical
  unfold closeCount
  generalize hF : (O.map (fun p => p.1)).filter
    (fun m' => decide (m' ≠ m ∧ Close C s m m')) = F
  have hFnd : F.Nodup := by
    rw [← hF]
    exact hnd.filter _
  have hmem : ∀ m' ∈ F, (∃ o', (m', o') ∈ O) ∧ m' ≠ m ∧ Close C s m m' := by
    intro m' hm'
    rw [← hF, List.mem_filter] at hm'
    obtain ⟨h1, h2⟩ := hm'
    have h2' := of_decide_eq_true h2
    obtain ⟨p, hp, hpm⟩ := List.mem_map.mp h1
    subst hpm
    exact ⟨⟨p.2, by simpa using hp⟩, h2'.1, h2'.2⟩
  by_contra hcon
  have hcon' : 2 < F.length := by omega
  obtain ⟨f₁, f₂, f₃, rest, hFe⟩ : ∃ f₁ f₂ f₃ rest, F = f₁ :: f₂ :: f₃ :: rest := by
    match F, hcon' with
    | f₁ :: f₂ :: f₃ :: rest, _ => exact ⟨f₁, f₂, f₃, rest, rfl⟩
  subst hFe
  obtain ⟨⟨o₁, ho₁⟩, hn₁, hc₁⟩ := hmem f₁ (by simp)
  obtain ⟨⟨o₂, ho₂⟩, hn₂, hc₂⟩ := hmem f₂ (by simp)
  obtain ⟨⟨o₃, ho₃⟩, hn₃, hc₃⟩ := hmem f₃ (by simp)
  have hd := hFnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hd
  obtain ⟨⟨h12, hUpper, -⟩, ⟨h23, -⟩, -⟩ := hd
  obtain ⟨o₀, ho₀⟩ : ∃ o₀, (m, o₀) ∈ O := by
    by_contra hno
    apply hc₁
    intro P x k y S b P' x' k' y' S' b' h₁ _
    obtain ⟨o, ho, -⟩ := occAux_ident hC (base_of_art hart) s.tail [] s.head hI h₁
    exact (hno ⟨o, ho⟩).elim
  have key : ∀ f f' : ι, ∀ o o' : OccData α, (f, o) ∈ O → (f', o') ∈ O → Close C s m f' →
      ¬ ((o₀.P.length < o.P.length ∧ o.P.length < o'.P.length) ∨
        (o'.P.length < o.P.length ∧ o.P.length < o₀.P.length)) := by
    intro f f' o o' ho ho' hc hb
    exact hc (isolated_of_between hC hart hnd hI ho₀ ho' (List.mem_map.mpr ⟨(f, o), ho, rfl⟩) hb)
  have k12 := key f₁ f₂ o₁ o₂ ho₁ ho₂ hc₂
  have kUpper := key f₁ f₃ o₁ o₃ ho₁ ho₃ hc₃
  have k21 := key f₂ f₁ o₂ o₁ ho₂ ho₁ hc₁
  have k23 := key f₂ f₃ o₂ o₃ ho₂ ho₃ hc₃
  have k31 := key f₃ f₁ o₃ o₁ ho₃ ho₁ hc₁
  have k32 := key f₃ f₂ o₃ o₂ ho₃ ho₂ hc₂
  have d01 := start_ne hsort _ ho₀ _ ho₁ (fun h => hn₁ (congrArg Prod.fst h).symm)
  have d02 := start_ne hsort _ ho₀ _ ho₂ (fun h => hn₂ (congrArg Prod.fst h).symm)
  have d03 := start_ne hsort _ ho₀ _ ho₃ (fun h => hn₃ (congrArg Prod.fst h).symm)
  have d12 := start_ne hsort _ ho₁ _ ho₂ (fun h => h12 (congrArg Prod.fst h))
  have dUpper := start_ne hsort _ ho₁ _ ho₃ (fun h => hUpper (congrArg Prod.fst h))
  have d23 := start_ne hsort _ ho₂ _ ho₃ (fun h => h23 (congrArg Prod.fst h))
  simp only at d01 d02 d03 d12 dUpper d23
  omega

theorem c2_arith {τ n K A U : ℕ} (hK : K ≤ 2) (hlow : (5 * τ + 3) * A ≤ U)
    (hhigh : U + (8 * τ + 3) * A ≤ n * A) :
    (τ + 1) * A ≤ U ∧ U + (4 * τ + 1 + K * (2 * τ + 1)) * A ≤ n * A := by
  have hle := Nat.mul_le_mul_right ((2 * τ + 1) * A) hK
  have e1 : (4 * τ + 1 + K * (2 * τ + 1)) * A = (4 * τ + 1) * A + K * ((2 * τ + 1) * A) := by
    ring
  have e2 : (8 * τ + 3) * A = (4 * τ + 1) * A + 2 * ((2 * τ + 1) * A) := by ring
  have e3 : (5 * τ + 3) * A = (τ + 1) * A + (4 * τ + 2) * A := by ring
  constructor <;> omega

theorem remark_4_56 [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hSτ : C.S ≤ C.τ) (hτS : C.τ ≤ 2 * C.S + 2) {A : List α} (hA : A ∈ C.Can)
    (O : List (ι × OccData α)) (hart : ∀ p ∈ O, OccART C A p.2)
    (hsort : O.Pairwise (fun p q => p.2.P.length < q.2.P.length))
    (hnd : (O.map (fun p => p.1)).Nodup) :
    ∃ s : TState ι α, s.word = A ∧ s.labels = O.map (fun p => p.1) ∧
      (∀ m P x k y S b, s.Occ C m P x k y S b →
        ∃ o, (m, o) ∈ O ∧ P = o.P ∧ x ++ k ++ y = o.u ∧ S = o.S) ∧
      Stable C (O.map (fun p => p.1)) s := by
  obtain ⟨g, t, hW, hlab, hinit, hI, -⟩ := cutAuxI hC O [] A
    (fun p hp => by simpa using occOK_of_art hC hSτ (hart p hp)) hsort (by intro p _; simp)
  have hsw : (⟨g, t⟩ : TState ι α).word = A := hW.symm
  have hsI : (⟨g, t⟩ : TState ι α).InitG C := ⟨by rw [hsw]; exact hA, hinit⟩
  have hinv := TState.invG_of_initG hC _ hsI
  refine ⟨⟨g, t⟩, hsw, hlab, ?_, c1_of_invG hC hS1 (by omega) hτS hnd _ hinv, ?_⟩
  · intro m P x k y S b h
    obtain ⟨o, ho, hP, hu, hS, -⟩ := occAux_ident hC (base_of_art hart) t [] g hI h
    exact ⟨o, ho, hP, hu, hS⟩
  · intro m _ P x k y S b h
    obtain ⟨o, ho, -, hu, -, hb⟩ := occAux_ident hC (base_of_art hart) t [] g hI h
    obtain ⟨-, -, -, -, hlow, hhigh⟩ := hart _ ho
    have hk2 := closeCount_le_two hC hart hsort hnd (s := ⟨g, t⟩) hI m
    rw [hu, hb]
    exact c2_arith hk2 hlow hhigh

theorem solA_mono {C : RankCtx α} {l l' : List ι} (h : ∀ i ∈ l', i ∈ l) :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), SolA C l pre g t → SolA C l' pre g t := by
  intro t
  induction t with
  | nil => intro _ _ _; simp only [SolA]
  | cons p t ih =>
    obtain ⟨ℓ, k, G⟩ := p
    intro pre g hs
    simp only [SolA] at hs ⊢
    exact ⟨hs.1, fun hℓ => hs.2.1 (h ℓ hℓ), ih _ _ hs.2.2⟩

theorem cor_4_58_c1 [DecidableEq ι] {C : RankCtx α} {l : List ι} {s : TState ι α}
    (h : C1 C l s) {i : ι} (hi : i ∈ l) : C1 C (l.erase i) (s.step C i) := by
  refine ⟨h.1.erase i, fun σ hσ hsub => ?_⟩
  have hiσ : i ∉ σ := fun h' => h.1.not_mem_erase (hsub i h')
  have hnd : (i :: σ).Nodup := List.nodup_cons.mpr ⟨hiσ, hσ⟩
  have hsub' : ∀ j ∈ i :: σ, j ∈ l := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact List.mem_of_mem_erase (hsub j hj)
  have h0 := h.2 (i :: σ) hnd hsub'
  rw [run_cons] at h0
  exact solA_mono (fun j hj => List.mem_of_mem_erase hj) _ _ _ h0

theorem occAux_of_solA [DecidableEq ι] {C : RankCtx α} {l : List ι} (m : ι) :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), SolA C l pre g t →
      m ∈ t.map (fun p => p.1) → ∃ P x k y S b, OccAux C m P x k y S b pre g t := by
  intro t
  induction t with
  | nil =>
    intro _ _ _ hm
    simp at hm
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g hs hm
    simp only [SolA] at hs
    by_cases hℓ : ℓ = m
    · subst hℓ
      obtain ⟨P₁, x, y, S₁, b, hP, hS, hM, hb, hf, hk⟩ := hs.1
      exact ⟨P₁, x, k', y, S₁, b, (occAux_head C ℓ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hP, rfl, hS, hM, hb, hf, hk⟩⟩
    · have hm' : m ∈ t.map (fun p => p.1) := by
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with h | h
        · exact absurd h.symm hℓ
        · exact h
      obtain ⟨P, x, k, y, S, b, h⟩ := ih _ _ hs.2.2 hm'
      exact ⟨P, x, k, y, S, b, (occAux_tail C hℓ _ _ _ _ _ _ _ _ _ _ _).mpr h⟩

end Stb

end BurnsideOdd
