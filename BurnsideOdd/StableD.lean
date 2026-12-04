import BurnsideOdd.StableC
import BurnsideOdd.HatEnds
import BurnsideOdd.Lemma65
import BurnsideOdd.Zone

namespace BurnsideOdd

namespace Stb

open RankCtx

variable {α ι : Type*}

section Window

variable {C : RankCtx α}

theorem mid_determined (hC : C.Axioms) {a b X₁ M₁ Y₁ X₂ M₂ Y₂ : List α}
    (ha : a ∈ C.Root) (hb : b ∈ C.Root)
    (h₁ : X₁ ++ (List.replicate C.τ a).flatten ++ M₁ ++ (List.replicate C.τ b).flatten ++ Y₁ ∈
      C.Can)
    (h₂ : X₂ ++ (List.replicate C.τ a).flatten ++ M₂ ++ (List.replicate C.τ b).flatten ++ Y₂ ∈
      C.Can)
    (hcls : C.cls M₁ = C.cls M₂) : M₁ = M₂ := by
  have g₁ : X₁ ++ (List.replicate C.τ a).flatten ++
      (M₁ ++ (List.replicate C.τ b).flatten ++ Y₁) ∈ C.Can := by
    simpa [List.append_assoc] using h₁
  have g₂ : X₂ ++ (List.replicate C.τ a).flatten ++
      (M₂ ++ (List.replicate C.τ b).flatten ++ Y₂) ∈ C.Can := by
    simpa [List.append_assoc] using h₂
  have h₃ := hC.ih_11 a ha X₁ _ X₂ _ C.τ (le_refl _) g₁ g₂
  have g₃ : (X₁ ++ (List.replicate C.τ a).flatten ++ M₂) ++ (List.replicate C.τ b).flatten ++
      Y₂ ∈ C.Can := by
    simpa [List.append_assoc] using h₃
  have g₁' : (X₁ ++ (List.replicate C.τ a).flatten ++ M₁) ++ (List.replicate C.τ b).flatten ++
      Y₁ ∈ C.Can := by
    simpa [List.append_assoc] using h₁
  have h₄ := hC.ih_11 b hb _ Y₂ _ Y₁ C.τ (le_refl _) g₃ g₁'
  have e : C.can ((X₁ ++ (List.replicate C.τ a).flatten ++ M₁) ++
      (List.replicate C.τ b).flatten ++ Y₁) =
      C.can ((X₁ ++ (List.replicate C.τ a).flatten ++ M₂) ++
        (List.replicate C.τ b).flatten ++ Y₁) := by
    apply hC.can_eq_of_cls
    simp only [hC.cls_append, hcls]
  rw [hC.can_of_mem _ g₁', hC.can_of_mem _ h₄] at e
  have e2 := List.append_cancel_right (List.append_cancel_right e)
  exact List.append_cancel_left e2

end Window

section Words

theorem split_mid {A M B D X E : List α} (h : A ++ M ++ B = D ++ X ++ E)
    (hD : D.length ≤ A.length) (hE : E.length ≤ B.length) :
    ∃ A' B', A = D ++ A' ∧ B = B' ++ E ∧ X = A' ++ M ++ B' := by
  have p1 : D <+: A := by
    have h1 : D <+: A ++ M ++ B := ⟨X ++ E, by rw [h]; simp [List.append_assoc]⟩
    have h2 : A <+: A ++ M ++ B := ⟨M ++ B, by simp [List.append_assoc]⟩
    exact List.prefix_of_prefix_length_le h1 h2 hD
  have p2 : E <:+ B := by
    have h1 : E <:+ A ++ M ++ B := ⟨D ++ X, by rw [h]⟩
    have h2 : B <:+ A ++ M ++ B := ⟨A ++ M, rfl⟩
    exact List.suffix_of_suffix_length_le h1 h2 hE
  obtain ⟨A', hA'⟩ := p1
  obtain ⟨B', hB'⟩ := p2
  refine ⟨A', B', hA'.symm, hB'.symm, ?_⟩
  rw [← hA', ← hB'] at h
  have h3 : D ++ (A' ++ M ++ B') ++ E = D ++ X ++ E := by
    rw [← h]
    simp [List.append_assoc]
  exact (List.append_cancel_left (List.append_cancel_right h3)).symm

theorem prefix_split {P x X M : List α} (h : P ++ x = X ++ M) (hl : X.length ≤ P.length) :
    ∃ M₀, P = X ++ M₀ ∧ M = M₀ ++ x := by
  have p1 : X <+: P := by
    have h1 : X <+: P ++ x := ⟨M, h.symm⟩
    exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hl
  obtain ⟨M₀, hM₀⟩ := p1
  refine ⟨M₀, hM₀.symm, ?_⟩
  rw [← hM₀, List.append_assoc] at h
  exact (List.append_cancel_left h).symm

theorem suffix_split {y S M Z : List α} (h : y ++ S = M ++ Z) (hl : y.length ≤ M.length) :
    ∃ N₀, M = y ++ N₀ ∧ S = N₀ ++ Z := by
  have p1 : y <+: M := by
    have h1 : y <+: M ++ Z := ⟨S, h⟩
    exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hl
  obtain ⟨N₀, hN₀⟩ := p1
  refine ⟨N₀, hN₀.symm, ?_⟩
  rw [← hN₀, List.append_assoc] at h
  exact List.append_cancel_left h

theorem pw_add_mod (c : List α) (r j : ℕ) : pw c (r + j) = pw c (r + j % c.length) := by
  unfold pw
  congr 1
  rw [Nat.add_mod, Nat.add_mod r (j % c.length), Nat.mod_mod]

theorem common_cont {c₁ c₂ X₁ X₂ K w₁ w₂ : List α} {n₁ n₂ m : ℕ}
    (hpos : 0 < c₁.length) (hl : c₁.length = c₂.length) (hK : c₁.length ≤ K.length)
    (h₁ : X₁ ++ K ++ w₁ = (List.replicate n₁ c₁).flatten)
    (h₂ : X₂ ++ K ++ w₂ = (List.replicate n₂ c₂).flatten)
    (hm₁ : m ≤ w₁.length) (hm₂ : m ≤ w₂.length) : w₁.take m = w₂.take m := by
  have f₁ : FracPower c₁ (K ++ w₁) := ⟨n₁, X₁, [], by rw [← h₁]; simp [List.append_assoc]⟩
  have f₂ : FracPower c₂ (K ++ w₂) := ⟨n₂, X₂, [], by rw [← h₂]; simp [List.append_assoc]⟩
  obtain ⟨r₁, hr₁⟩ := f₁.letters
  obtain ⟨r₂, hr₂⟩ := f₂.letters
  have hKeq : ∀ j, j < c₁.length → pw c₁ (r₁ + j) = pw c₂ (r₂ + j) := by
    intro j hj
    have e1 := hr₁ j (by simp only [List.length_append]; omega)
    have e2 := hr₂ j (by simp only [List.length_append]; omega)
    rw [List.getElem?_append_left (by omega)] at e1 e2
    rw [← e1, ← e2]
  have hall : ∀ j, pw c₁ (r₁ + j) = pw c₂ (r₂ + j) := by
    intro j
    rw [pw_add_mod c₁, pw_add_mod c₂, ← hl]
    exact hKeq _ (Nat.mod_lt _ hpos)
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i m with hi | hi
  · rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi]
    have e1 := hr₁ (K.length + i) (by simp only [List.length_append]; omega)
    have e2 := hr₂ (K.length + i) (by simp only [List.length_append]; omega)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at e1 e2
    rw [e1, e2]
    exact hall _
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
      List.getElem?_eq_none (by rw [List.length_take]; omega)]

end Words

section Rem460

variable {C : RankCtx α}

theorem side_short (hC : C.Axioms) {c v D : List α} (hc : c ∈ C.Root) (hD : C.Side D)
    {n : ℕ} (hv : v <+: (List.replicate n (winv C.inv c)).flatten) (hDv : D <:+: v) :
    D.length < C.S * c.length := by
  have h := hC.runs hD (hC.root_inv c hc) ⟨n, hDv.trans hv.isInfix⟩ (List.infix_refl _)
  rwa [winv_length] at h

theorem left_end_local (hC : C.Axioms)
    {pre₁ g₁ pre₂ g₂ kp Gp kw R₁ R₂ rest₁ rest₂ : List α}
    (d₁ : TurnData C pre₁ g₁ kp Gp rest₁) (d₂ : TurnData C pre₂ g₂ kp Gp rest₂)
    (hr₁ : rest₁ = kw ++ R₁) (hr₂ : rest₂ = kw ++ R₂)
    (hy : d₁.y = d₂.y)
    (hv₁ : (2 * C.S + 2 * C.τ + 1) * d₁.c.length ≤ d₁.v.length)
    (hv₂ : (2 * C.S + 2 * C.τ + 1) * d₂.c.length ≤ d₂.v.length)
    (hcan₁ : pre₁ ++ d₁.H ++ rest₁ ∈ C.Can) (hcan₂ : pre₂ ++ d₂.H ++ rest₂ ∈ C.Can)
    {bw : List α} (hbw : bw ∈ C.Root) (hkw : FracPower bw kw)
    (hkwl : (C.τ + 1) * bw.length ≤ kw.length)
    {P₁ x₁ y₁ S₁ P₂ x₂ y₂ S₂ : List α}
    (hM₁ : C.MaxOcc P₁ (x₁ ++ kw ++ y₁) S₁) (hM₂ : C.MaxOcc P₂ (x₂ ++ kw ++ y₂) S₂)
    (hPx₁ : P₁ ++ x₁ = pre₁ ++ d₁.H) (hPx₂ : P₂ ++ x₂ = pre₂ ++ d₂.H)
    (ho₁ : ∃ ov, ov < (C.τ + 1) * d₁.c.length ∧
      (d₁.L' ++ d₁.D₃ ++ d₁.v').length ≤ P₁.length + ov)
    (ho₂ : ∃ ov, ov < (C.τ + 1) * d₂.c.length ∧
      (d₂.L' ++ d₂.D₃ ++ d₂.v').length ≤ P₂.length + ov) :
    x₁ = x₂ := by
  obtain ⟨Q₁, xp₁, yp₁, Sd₁, c₁, v₁, L₁, D₁₁, D₂₁, D₃₁, v'₁, E₁₁, E₂₁, E₃₁, R'₁, H₁₁, H₂₁,
    hP_1, hS_1, hM_1, hc_1, hv_1, hk_1, T_1, hL_1, hR_1⟩ := d₁
  obtain ⟨Q₂, xp₂, yp₂, Sd₂, c₂, v₂, L₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, H₁₂, H₂₂,
    hP_2, hS_2, hM_2, hc_2, hv_2, hk_2, T_2, hL_2, hR_2⟩ := d₂
  simp only [TurnData.H] at hcan₁ hcan₂ hPx₁ hPx₂
  dsimp only at hy hv₁ hv₂ ho₁ ho₂
  subst hy
  rw [hr₁] at hS_1 hR_1 hcan₁
  rw [hr₂] at hS_2 hR_2 hcan₂
  have hcl : c₂.length = c₁.length := hC.root_length_eq hc_1 hc_2
    (fracPower_core (IsCompl.fracPower hv_1)) (fracPower_core (IsCompl.fracPower hv_2)) hk_1
  have hcpos := (hC.root_primitive c₁ hc_1).length_pos
  have hτ := hC.tau_pos hc_1
  have hwv₁ := IsCompl.append_winv hv_1
  have hwv₂ := IsCompl.append_winv hv_2
  obtain ⟨w₁, hw₁, hv₁e⟩ := hv_1
  obtain ⟨w₂, hw₂, hv₂e⟩ := hv_2
  set L₀ := (C.S + 2 * C.τ + 1) * c₁.length with hL₀
  have hl₁ : w₁.length = v₁.length := by rw [hv₁e, winv_length]
  have hl₂ : w₂.length = v₂.length := by rw [hv₂e, winv_length]
  have e2 : (2 * C.S + 2 * C.τ + 1) * c₁.length = L₀ + C.S * c₁.length := by rw [hL₀]; ring
  rw [hcl] at hv₂
  have hk₁ : c₁.length ≤ kp.length := by
    have : c₁.length ≤ (C.τ + 1) * c₁.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have htake : w₁.take L₀ = w₂.take L₀ :=
    common_cont (X₁ := xp₁) (X₂ := xp₂) (K := kp ++ yp₁) hcpos hcl.symm (by simp only [List.length_append]; omega)
      (by rw [← hw₁]; simp [List.append_assoc]) (by rw [← hw₂]; simp [List.append_assoc])
      (by omega) (by omega)
  set T := winv C.inv (w₁.take L₀) with hTdef
  have hvT₁ : v₁ = winv C.inv (w₁.drop L₀) ++ T := by
    rw [hv₁e, hTdef, ← winv_append, List.take_append_drop]
  have hvT₂ : v₂ = winv C.inv (w₂.drop L₀) ++ T := by
    rw [hv₂e, hTdef, htake, ← winv_append, List.take_append_drop]
  have hTl : T.length = L₀ := by
    rw [hTdef, winv_length, List.length_take]
    omega
  have hcinv := hC.root_inv c₁ hc_1
  have hcinvl : (winv C.inv c₁).length = c₁.length := winv_length _ _
  have hfT : FracPower (winv C.inv c₁) T :=
    ⟨C.n, ⟨winv C.inv (w₁.drop L₀), winv C.inv (xp₁ ++ kp ++ yp₁),
      by rw [← hwv₁, hvT₁]⟩⟩
  obtain ⟨c'', hc'', hc''l, T₁, hTe⟩ := blocking hC hcinv hfT
    (by rw [hTl, hcinvl, hL₀]; exact Nat.mul_le_mul_right _ (by omega))
  rw [hcinvl] at hc''l
  have hT₁l : T₁.length = (C.S + C.τ + 1) * c₁.length := by
    have h0 := congrArg List.length hTe
    rw [List.length_append, length_flatten_replicate, hc''l, hTl, hL₀] at h0
    have e3 : (C.S + 2 * C.τ + 1) * c₁.length =
        C.τ * c₁.length + (C.S + C.τ + 1) * c₁.length := by ring
    omega
  have hD₂₁ : D₂₁.length < C.S * c₁.length :=
    side_short hC hc_1 T_1.side_D₂ ⟨_, hwv₁⟩
      ⟨[], v'₁ ++ E₁₁, by rw [T_1.hv]; simp [List.append_assoc]⟩
  have hE₁₁ : E₁₁.length < C.S * c₁.length :=
    side_short hC hc_1 T_1.side_E₁ ⟨_, hwv₁⟩ ⟨D₂₁ ++ v'₁, [], by rw [T_1.hv]; simp⟩
  have hD₂₂ : D₂₂.length < C.S * c₁.length := by
    have h0 := side_short hC hc_2 T_2.side_D₂ ⟨_, hwv₂⟩
      ⟨[], v'₂ ++ E₁₂, by rw [T_2.hv]; simp [List.append_assoc]⟩
    rwa [hcl] at h0
  have hE₁₂ : E₁₂.length < C.S * c₁.length := by
    have h0 := side_short hC hc_2 T_2.side_E₁ ⟨_, hwv₂⟩ ⟨D₂₂ ++ v'₂, [], by rw [T_2.hv]; simp⟩
    rwa [hcl] at h0
  have hlv₁ : (winv C.inv (w₁.drop L₀)).length + L₀ = v₁.length := by
    have h0 := congrArg List.length hvT₁
    rw [List.length_append, hTl] at h0
    omega
  have hlv₂ : (winv C.inv (w₂.drop L₀)).length + L₀ = v₂.length := by
    have h0 := congrArg List.length hvT₂
    rw [List.length_append, hTl] at h0
    omega
  have eT : (C.S + C.τ + 1) * c₁.length = C.S * c₁.length + (C.τ + 1) * c₁.length := by ring
  obtain ⟨V₁, U₁, -, hTU₁, hv'₁⟩ := split_mid (A := winv C.inv (w₁.drop L₀))
    (M := (List.replicate C.τ c'').flatten) (B := T₁) (D := D₂₁) (X := v'₁) (E := E₁₁)
    (by rw [List.append_assoc, ← hTe, ← hvT₁, T_1.hv]) (by omega) (by omega)
  obtain ⟨V₂, U₂, -, hTU₂, hv'₂⟩ := split_mid (A := winv C.inv (w₂.drop L₀))
    (M := (List.replicate C.τ c'').flatten) (B := T₁) (D := D₂₂) (X := v'₂) (E := E₁₂)
    (by rw [List.append_assoc, ← hTe, ← hvT₂, T_2.hv]) (by omega) (by omega)
  have hU₁l : (C.τ + 1) * c₁.length < U₁.length := by
    have h0 := congrArg List.length hTU₁
    rw [List.length_append] at h0
    omega
  have hU₂l : (C.τ + 1) * c₁.length < U₂.length := by
    have h0 := congrArg List.length hTU₂
    rw [List.length_append] at h0
    omega
  obtain ⟨bw', hbw', -, kbw, hkwe⟩ := blocking hC hbw hkw (by
    have : C.τ * bw.length ≤ (C.τ + 1) * bw.length := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hGp₁ : Gp = yp₁ ++ (E₂₁ ++ H₂₁) := by
    have h0 : Gp ++ (kw ++ R₁) = (yp₁ ++ (E₂₁ ++ H₂₁)) ++ (kw ++ R₁) := by
      rw [hS_1, T_1.hR, hR_1]
      simp [List.append_assoc]
    exact List.append_cancel_right h0
  have hGp₂ : Gp = yp₁ ++ (E₂₂ ++ H₂₂) := by
    have h0 : Gp ++ (kw ++ R₂) = (yp₁ ++ (E₂₂ ++ H₂₂)) ++ (kw ++ R₂) := by
      rw [hS_2, T_2.hR, hR_2]
      simp [List.append_assoc]
    exact List.append_cancel_right h0
  have hEH : E₂₁ ++ H₂₁ = E₂₂ ++ H₂₂ := List.append_cancel_left (hGp₁.symm.trans hGp₂)
  have k₁ : C.cls (U₁ ++ E₃₁ ++ H₂₁) = C.cls T₁ * C.cls (E₂₁ ++ H₂₁) := by
    rw [hTU₁]
    simp only [hC.cls_append, ← hC.tri_cls _ _ _ T_1.triE, mul_assoc]
  have k₂ : C.cls (U₂ ++ E₃₂ ++ H₂₂) = C.cls T₁ * C.cls (E₂₂ ++ H₂₂) := by
    rw [hTU₂]
    simp only [hC.cls_append, ← hC.tri_cls _ _ _ T_2.triE, mul_assoc]
  have g₁ : (pre₁ ++ H₁₁ ++ D₃₁ ++ V₁) ++ (List.replicate C.τ c'').flatten ++
      (U₁ ++ E₃₁ ++ H₂₁) ++ (List.replicate C.τ bw').flatten ++ (kbw ++ R₁) ∈ C.Can := by
    rw [hv'₁, hkwe] at hcan₁
    simpa [List.append_assoc] using hcan₁
  have g₂ : (pre₂ ++ H₁₂ ++ D₃₂ ++ V₂) ++ (List.replicate C.τ c'').flatten ++
      (U₂ ++ E₃₂ ++ H₂₂) ++ (List.replicate C.τ bw').flatten ++ (kbw ++ R₂) ∈ C.Can := by
    rw [hv'₂, hkwe] at hcan₂
    simpa [List.append_assoc] using hcan₂
  have hMM : U₁ ++ E₃₁ ++ H₂₁ = U₂ ++ E₃₂ ++ H₂₂ :=
    mid_determined hC hc'' hbw' g₁ g₂ (by rw [k₁, k₂, hEH])
  have hcτl : (List.replicate C.τ c'').flatten.length = C.τ * c₁.length := by
    rw [length_flatten_replicate, hc''l]
  obtain ⟨ov₁, hov₁, hpos₁⟩ := ho₁
  obtain ⟨ov₂, hov₂, hpos₂⟩ := ho₂
  rw [hcl] at hov₂
  have hPx₁' : P₁ ++ x₁ = (pre₁ ++ H₁₁ ++ D₃₁ ++ V₁ ++ (List.replicate C.τ c'').flatten) ++
      (U₁ ++ E₃₁ ++ H₂₁) := by
    rw [hPx₁, hv'₁]
    simp [List.append_assoc]
  have hPx₂' : P₂ ++ x₂ = (pre₂ ++ H₁₂ ++ D₃₂ ++ V₂ ++ (List.replicate C.τ c'').flatten) ++
      (U₂ ++ E₃₂ ++ H₂₂) := by
    rw [hPx₂, hv'₂]
    simp [List.append_assoc]
  have hlen₁ : (pre₁ ++ H₁₁ ++ D₃₁ ++ V₁ ++ (List.replicate C.τ c'').flatten).length ≤
      P₁.length := by
    rw [hL_1, hv'₁] at hpos₁
    simp only [List.length_append] at hpos₁ ⊢
    omega
  have hlen₂ : (pre₂ ++ H₁₂ ++ D₃₂ ++ V₂ ++ (List.replicate C.τ c'').flatten).length ≤
      P₂.length := by
    rw [hL_2, hv'₂] at hpos₂
    simp only [List.length_append] at hpos₂ ⊢
    omega
  obtain ⟨M₀₁, hP₁e, hM₁e⟩ := prefix_split hPx₁' hlen₁
  obtain ⟨M₀₂, hP₂e, hM₂e⟩ := prefix_split hPx₂' hlen₂
  have hM₂' : C.MaxOcc ((pre₁ ++ H₁₁ ++ D₃₁ ++ V₁) ++ ((List.replicate C.τ c'').flatten ++ M₀₂))
      (x₂ ++ kw ++ y₂) S₂ := by
    have h0 : C.MaxOcc ((pre₂ ++ H₁₂ ++ D₃₂ ++ V₂) ++ ((List.replicate C.τ c'').flatten ++ M₀₂))
        (x₂ ++ kw ++ y₂) S₂ := by
      rw [hP₂e] at hM₂
      simpa [List.append_assoc] using hM₂
    exact h0.change_left (by simp [pow_ne_nil hC hc''])
  have hx : M₀₁ ++ x₁ = M₀₂ ++ x₂ := hM₁e.symm.trans (hMM.trans hM₂e)
  refine hC.maxOcc_left_unique hM₁ hM₂' ?_ hbw hkw hkwl
  rw [hP₁e, List.append_assoc _ M₀₁ x₁, hx]
  simp [List.append_assoc]

theorem right_end_local (hC : C.Axioms)
    {PW₁ PW₂ kw Gw kq G₁ G₂ R₁ R₂ pre₁ pre₂ g₁ g₂ : List α}
    (d₁ : TurnData C pre₁ g₁ kq G₁ R₁) (d₂ : TurnData C pre₂ g₂ kq G₂ R₂)
    (hp₁ : pre₁ = PW₁ ++ kw) (hp₂ : pre₂ = PW₂ ++ kw) (hg₁ : g₁ = Gw) (hg₂ : g₂ = Gw)
    (hx : d₁.x = d₂.x)
    (hv₁ : (2 * C.S + 2 * C.τ + 1) * d₁.c.length ≤ d₁.v.length)
    (hv₂ : (2 * C.S + 2 * C.τ + 1) * d₂.c.length ≤ d₂.v.length)
    (hcan₁ : pre₁ ++ d₁.H ++ R₁ ∈ C.Can) (hcan₂ : pre₂ ++ d₂.H ++ R₂ ∈ C.Can)
    {bw : List α} (hbw : bw ∈ C.Root) (hkw : FracPower bw kw)
    (hkwl : (C.τ + 1) * bw.length ≤ kw.length)
    {P₁ x₁ y₁ S₁ P₂ x₂ y₂ S₂ : List α}
    (hM₁ : C.MaxOcc P₁ (x₁ ++ kw ++ y₁) S₁) (hM₂ : C.MaxOcc P₂ (x₂ ++ kw ++ y₂) S₂)
    (hPx₁ : P₁ ++ x₁ = PW₁) (hPx₂ : P₂ ++ x₂ = PW₂)
    (hyS₁ : y₁ ++ S₁ = d₁.H ++ R₁) (hyS₂ : y₂ ++ S₂ = d₂.H ++ R₂)
    (ho₁ : ∃ ov, ov < (C.τ + 1) * d₁.c.length ∧
      (P₁ ++ x₁ ++ kw ++ y₁).length ≤ (d₁.L' ++ d₁.D₃).length + ov)
    (ho₂ : ∃ ov, ov < (C.τ + 1) * d₂.c.length ∧
      (P₂ ++ x₂ ++ kw ++ y₂).length ≤ (d₂.L' ++ d₂.D₃).length + ov) :
    y₁ = y₂ := by
  obtain ⟨Q₁, xq₁, yq₁, Sd₁, c₁, v₁, L₁, D₁₁, D₂₁, D₃₁, v'₁, E₁₁, E₂₁, E₃₁, R'₁, H₁₁, H₂₁,
    hP_1, hS_1, hM_1, hc_1, hv_1, hk_1, T_1, hL_1, hR_1⟩ := d₁
  obtain ⟨Q₂, xq₂, yq₂, Sd₂, c₂, v₂, L₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, H₁₂, H₂₂,
    hP_2, hS_2, hM_2, hc_2, hv_2, hk_2, T_2, hL_2, hR_2⟩ := d₂
  simp only [TurnData.H] at hcan₁ hcan₂ hyS₁ hyS₂
  dsimp only at hx hv₁ hv₂ ho₁ ho₂
  subst hx
  rw [hp₁, hg₁] at hP_1
  rw [hp₁] at hL_1 hcan₁
  rw [hp₂, hg₂] at hP_2
  rw [hp₂] at hL_2 hcan₂
  have hcpos := (hC.root_primitive c₁ hc_1).length_pos
  have hτ := hC.tau_pos hc_1
  have hwv₁ := IsCompl.append_winv hv_1
  have hwv₂ := IsCompl.append_winv hv_2
  obtain ⟨w₁, hw₁, hv₁e⟩ := hv_1
  obtain ⟨w₂, hw₂, hv₂e⟩ := hv_2
  have hcc : c₂ = c₁ := by
    have h0 := hC.rotate_eq_of_common (X := []) (Y := []) (u'' := xq₁ ++ kq) hc_1 hc_2
      ⟨yq₁ ++ w₁, by rw [← hw₁]; simp [List.append_assoc]⟩
      ⟨yq₂ ++ w₂, by rw [← hw₂]; simp [List.append_assoc]⟩
      (by simp only [List.length_append]; omega)
    simpa using h0
  subst hcc
  set L₀ := (C.S + 2 * C.τ + 1) * c₂.length with hL₀
  have hl₁ : w₁.length = v₁.length := by rw [hv₁e, winv_length]
  have hl₂ : w₂.length = v₂.length := by rw [hv₂e, winv_length]
  have e2 : (2 * C.S + 2 * C.τ + 1) * c₂.length = L₀ + C.S * c₂.length := by rw [hL₀]; ring
  have hdrop : w₁.drop (w₁.length - L₀) = w₂.drop (w₂.length - L₀) := by
    have h1 : ((xq₁ ++ kq ++ yq₁) ++ w₁).drop ((xq₁ ++ kq ++ yq₁).length + (w₁.length - L₀)) =
        w₁.drop (w₁.length - L₀) := by
      rw [List.drop_append]; simp
    have h2 : ((xq₁ ++ kq ++ yq₂) ++ w₂).drop ((xq₁ ++ kq ++ yq₂).length + (w₂.length - L₀)) =
        w₂.drop (w₂.length - L₀) := by
      rw [List.drop_append]; simp
    have l1 := congrArg List.length hw₁
    have l2 := congrArg List.length hw₂
    rw [← h1, ← h2, hw₁, hw₂]
    congr 1
    simp only [List.length_append] at l1 l2 ⊢
    omega
  set T := winv C.inv (w₁.drop (w₁.length - L₀)) with hTdef
  have hvT₁ : v₁ = T ++ winv C.inv (w₁.take (w₁.length - L₀)) := by
    rw [hv₁e, hTdef, ← winv_append, List.take_append_drop]
  have hvT₂ : v₂ = T ++ winv C.inv (w₂.take (w₂.length - L₀)) := by
    rw [hv₂e, hTdef, hdrop, ← winv_append, List.take_append_drop]
  have hTl : T.length = L₀ := by
    rw [hTdef, winv_length, List.length_drop]
    omega
  have hcinv := hC.root_inv c₂ hc_1
  have hcinvl : (winv C.inv c₂).length = c₂.length := winv_length _ _
  set m₁ := (C.S + C.τ + 1) * c₂.length with hm₁
  have hfT2 : FracPower (winv C.inv c₂) (T.drop m₁) :=
    ⟨C.n, ⟨T.take m₁, winv C.inv (w₁.take (w₁.length - L₀)) ++ winv C.inv (xq₁ ++ kq ++ yq₁),
      by rw [← hwv₁, hvT₁, ← List.append_assoc, List.take_append_drop]⟩⟩
  have hT2l : (T.drop m₁).length = C.τ * c₂.length := by
    rw [List.length_drop, hTl, hL₀, hm₁]
    have e3 : (C.S + 2 * C.τ + 1) * c₂.length =
        C.τ * c₂.length + (C.S + C.τ + 1) * c₂.length := by ring
    omega
  obtain ⟨c'', hc'', hc''l, kb, hkb⟩ := blocking hC hcinv hfT2 (by rw [hT2l, hcinvl])
  rw [hcinvl] at hc''l
  have hkbnil : kb = [] := by
    have h0 := congrArg List.length hkb
    rw [List.length_append, length_flatten_replicate, hc''l, hT2l] at h0
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hkbnil
  rw [List.append_nil] at hkb
  have hTe : T = T.take m₁ ++ (List.replicate C.τ c'').flatten := by
    rw [← hkb, List.take_append_drop]
  have hT₁l : (T.take m₁).length = m₁ := by
    rw [List.length_take, hTl, hL₀, hm₁]
    have : (C.S + C.τ + 1) * c₂.length ≤ (C.S + 2 * C.τ + 1) * c₂.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hD₂₁ : D₂₁.length < C.S * c₂.length :=
    side_short hC hc_1 T_1.side_D₂ ⟨_, hwv₁⟩
      ⟨[], v'₁ ++ E₁₁, by rw [T_1.hv]; simp [List.append_assoc]⟩
  have hE₁₁ : E₁₁.length < C.S * c₂.length :=
    side_short hC hc_1 T_1.side_E₁ ⟨_, hwv₁⟩ ⟨D₂₁ ++ v'₁, [], by rw [T_1.hv]; simp⟩
  have hD₂₂ : D₂₂.length < C.S * c₂.length :=
    side_short hC hc_2 T_2.side_D₂ ⟨_, hwv₂⟩
      ⟨[], v'₂ ++ E₁₂, by rw [T_2.hv]; simp [List.append_assoc]⟩
  have hE₁₂ : E₁₂.length < C.S * c₂.length :=
    side_short hC hc_2 T_2.side_E₁ ⟨_, hwv₂⟩ ⟨D₂₂ ++ v'₂, [], by rw [T_2.hv]; simp⟩
  have hlv₁ : L₀ + (winv C.inv (w₁.take (w₁.length - L₀))).length = v₁.length := by
    have h0 := congrArg List.length hvT₁
    rw [List.length_append, hTl] at h0
    omega
  have hlv₂ : L₀ + (winv C.inv (w₂.take (w₂.length - L₀))).length = v₂.length := by
    have h0 := congrArg List.length hvT₂
    rw [List.length_append, hTl] at h0
    omega
  have eT : (C.S + C.τ + 1) * c₂.length = C.S * c₂.length + (C.τ + 1) * c₂.length := by ring
  obtain ⟨U₁, V₁, hTU₁, -, hv'₁⟩ := split_mid (A := T.take m₁)
    (M := (List.replicate C.τ c'').flatten) (B := winv C.inv (w₁.take (w₁.length - L₀)))
    (D := D₂₁) (X := v'₁) (E := E₁₁)
    (by rw [← hTe, ← hvT₁, T_1.hv]) (by omega) (by omega)
  obtain ⟨U₂, V₂, hTU₂, -, hv'₂⟩ := split_mid (A := T.take m₁)
    (M := (List.replicate C.τ c'').flatten) (B := winv C.inv (w₂.take (w₂.length - L₀)))
    (D := D₂₂) (X := v'₂) (E := E₁₂)
    (by rw [← hTe, ← hvT₂, T_2.hv]) (by omega) (by omega)
  have hU₁l : (C.τ + 1) * c₂.length < U₁.length := by
    have h0 := congrArg List.length hTU₁
    rw [List.length_append, hT₁l] at h0
    omega
  have hU₂l : (C.τ + 1) * c₂.length < U₂.length := by
    have h0 := congrArg List.length hTU₂
    rw [List.length_append, hT₁l] at h0
    omega
  obtain ⟨bw', hbw', -, kbw, hkwe⟩ := blocking hC hbw hkw (by
    have : C.τ * bw.length ≤ (C.τ + 1) * bw.length := Nat.mul_le_mul_right _ (by omega)
    omega)
  have hGw₁ : Gw = (H₁₁ ++ D₁₁) ++ xq₁ := by
    have h0 : (PW₁ ++ kw) ++ Gw = (PW₁ ++ kw) ++ ((H₁₁ ++ D₁₁) ++ xq₁) := by
      rw [hP_1, T_1.hL, hL_1]
      simp [List.append_assoc]
    exact List.append_cancel_left h0
  have hGw₂ : Gw = (H₁₂ ++ D₁₂) ++ xq₁ := by
    have h0 : (PW₂ ++ kw) ++ Gw = (PW₂ ++ kw) ++ ((H₁₂ ++ D₁₂) ++ xq₁) := by
      rw [hP_2, T_2.hL, hL_2]
      simp [List.append_assoc]
    exact List.append_cancel_left h0
  have hHD : H₁₁ ++ D₁₁ = H₁₂ ++ D₁₂ := List.append_cancel_right (hGw₁.symm.trans hGw₂)
  have k₁ : C.cls (kbw ++ H₁₁ ++ D₃₁ ++ U₁) =
      C.cls kbw * C.cls (H₁₁ ++ D₁₁) * C.cls (T.take m₁) := by
    rw [hTU₁]
    simp only [hC.cls_append, ← hC.tri_cls _ _ _ T_1.triD, mul_assoc]
  have k₂ : C.cls (kbw ++ H₁₂ ++ D₃₂ ++ U₂) =
      C.cls kbw * C.cls (H₁₂ ++ D₁₂) * C.cls (T.take m₁) := by
    rw [hTU₂]
    simp only [hC.cls_append, ← hC.tri_cls _ _ _ T_2.triD, mul_assoc]
  have g₁ : PW₁ ++ (List.replicate C.τ bw').flatten ++ (kbw ++ H₁₁ ++ D₃₁ ++ U₁) ++
      (List.replicate C.τ c'').flatten ++ (V₁ ++ E₃₁ ++ H₂₁ ++ R₁) ∈ C.Can := by
    rw [hv'₁, hkwe] at hcan₁
    simpa [List.append_assoc] using hcan₁
  have g₂ : PW₂ ++ (List.replicate C.τ bw').flatten ++ (kbw ++ H₁₂ ++ D₃₂ ++ U₂) ++
      (List.replicate C.τ c'').flatten ++ (V₂ ++ E₃₂ ++ H₂₂ ++ R₂) ∈ C.Can := by
    rw [hv'₂, hkwe] at hcan₂
    simpa [List.append_assoc] using hcan₂
  have hMM : kbw ++ H₁₁ ++ D₃₁ ++ U₁ = kbw ++ H₁₂ ++ D₃₂ ++ U₂ :=
    mid_determined hC hbw' hc'' g₁ g₂ (by rw [k₁, k₂, hHD])
  obtain ⟨ov₁, hov₁, hpos₁⟩ := ho₁
  obtain ⟨ov₂, hov₂, hpos₂⟩ := ho₂
  have hyS₁' : y₁ ++ S₁ = (H₁₁ ++ D₃₁ ++ U₁) ++
      ((List.replicate C.τ c'').flatten ++ (V₁ ++ E₃₁ ++ H₂₁ ++ R₁)) := by
    rw [hyS₁, hv'₁]
    simp [List.append_assoc]
  have hyS₂' : y₂ ++ S₂ = (H₁₂ ++ D₃₂ ++ U₂) ++
      ((List.replicate C.τ c'').flatten ++ (V₂ ++ E₃₂ ++ H₂₂ ++ R₂)) := by
    rw [hyS₂, hv'₂]
    simp [List.append_assoc]
  have hlen₁ : y₁.length ≤ (H₁₁ ++ D₃₁ ++ U₁).length := by
    rw [hL_1, hPx₁] at hpos₁
    simp only [List.length_append] at hpos₁ ⊢
    omega
  have hlen₂ : y₂.length ≤ (H₁₂ ++ D₃₂ ++ U₂).length := by
    rw [hL_2, hPx₂] at hpos₂
    simp only [List.length_append] at hpos₂ ⊢
    omega
  obtain ⟨N₁, hN₁, hS₁e⟩ := suffix_split hyS₁' hlen₁
  obtain ⟨N₂, hN₂, hS₂e⟩ := suffix_split hyS₂' hlen₂
  have hM₂' : C.MaxOcc P₂ (x₂ ++ kw ++ y₂)
      ((N₂ ++ (List.replicate C.τ c'').flatten) ++ (V₁ ++ E₃₁ ++ H₂₁ ++ R₁)) := by
    have h0 : C.MaxOcc P₂ (x₂ ++ kw ++ y₂)
        ((N₂ ++ (List.replicate C.τ c'').flatten) ++ (V₂ ++ E₃₂ ++ H₂₂ ++ R₂)) := by
      rw [hS₂e] at hM₂
      simpa [List.append_assoc] using hM₂
    exact h0.change_right (by simp [pow_ne_nil hC hc''])
  have hy : y₁ ++ N₁ = y₂ ++ N₂ := by
    rw [← hN₁, ← hN₂]
    have h0 := hMM
    simp only [List.append_assoc] at h0
    have h1 := List.append_cancel_left h0
    simpa [List.append_assoc] using h1
  refine hC.maxOcc_right_unique hM₁ hM₂' ?_ hbw hkw hkwl
  rw [hS₁e, ← List.append_assoc, hy]
  simp [List.append_assoc]

end Rem460

section Rem460State

variable [DecidableEq ι] {C : RankCtx α}

omit [DecidableEq ι] in
theorem prev_unique {t A B A' B' : List (ι × List α × List α)} {e f e' f' : ι × List α × List α}
    (hnd : (t.map (fun e => e.1)).Nodup) (h : t = A ++ e :: f :: B)
    (h' : t = A' ++ e' :: f' :: B') (hf : f.1 = f'.1) : e = e' := by
  have g1 : t[A.length + 1]? = some f := by rw [h]; simp
  have g2 : t[A'.length + 1]? = some f' := by rw [h']; simp
  have g3 : (t.map (fun e => e.1))[A.length + 1]? = (t.map (fun e => e.1))[A'.length + 1]? := by
    simp only [List.getElem?_map, g1, g2, Option.map_some, hf]
  have hlt : A.length + 1 < (t.map (fun e => e.1)).length := by rw [List.length_map, h]; simp
  have hi := (hnd.getElem?_inj hlt).mp g3
  have g4 : t[A.length]? = some e := by rw [h]; simp
  have g5 : t[A'.length]? = some e' := by rw [h']; simp
  have hAA : A.length = A'.length := by omega
  rw [hAA, g5] at g4
  exact (Option.some.inj g4).symm

omit [DecidableEq ι] in
theorem next_unique {t A B A' B' : List (ι × List α × List α)} {e f e' f' : ι × List α × List α}
    (hnd : (t.map (fun e => e.1)).Nodup) (h : t = A ++ e :: f :: B)
    (h' : t = A' ++ e' :: f' :: B') (he : e.1 = e'.1) : f = f' := by
  have g1 : t[A.length]? = some e := by rw [h]; simp
  have g2 : t[A'.length]? = some e' := by rw [h']; simp
  have g3 : (t.map (fun e => e.1))[A.length]? = (t.map (fun e => e.1))[A'.length]? := by
    simp only [List.getElem?_map, g1, g2, Option.map_some, he]
  have hlt : A.length < (t.map (fun e => e.1)).length := by rw [List.length_map, h]; simp
  have hi := (hnd.getElem?_inj hlt).mp g3
  have g4 : t[A.length + 1]? = some f := by rw [h]; simp
  have g5 : t[A'.length + 1]? = some f' := by rw [h']; simp
  rw [hi, g5] at g4
  exact (Option.some.inj g4).symm

theorem stable_step (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {i : ι} (hi : i ∈ l) :
    Stable C (l.erase i) (s.step C i) ∧ (s.step C i).word ∈ C.Can ∧
      (s.step C i).labels = l.erase i := by
  have hsol : SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  exact ⟨cor_4_58 hC hSτ hs hA hl hi, word_step_mem hC hsol hA hi,
    by rw [TState.labels_step, hl]⟩

theorem pair_step (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {i : ι} (hi : i ∈ l)
    {e₁ : ι × List α × List α} {m : ι} {km Gm : List α} {X Y : List (ι × List α × List α)}
    (hie : i ≠ e₁.1) (him : i ≠ m) (ht : s.tail = X ++ e₁ :: (m, km, Gm) :: Y) :
    ∃ X' Gm' Y', (s.step C i).tail = X' ++ e₁ :: (m, km, Gm') :: Y' := by
  obtain ⟨t₁, t₂, U, k, G, ht', hs't, -, hU1, -, -⟩ := step_hyps hC hSτ hs hA hl hi
  rcases adj_append (ht.symm.trans ht') with ⟨dd, hU⟩ | ⟨dd, hV⟩ | ⟨-, hV⟩
  · rcases List.eq_nil_or_concat dd with rfl | ⟨dd', z, rfl⟩
    · obtain ⟨Hp, hUe⟩ := hU1 (X ++ [e₁]) m km Gm (by rw [hU]; simp)
      exact ⟨X, Hp, t₂, by rw [hs't, hUe]; simp⟩
    · obtain ⟨zl, zk, zG⟩ := z
      obtain ⟨Hp, hUe⟩ := hU1 (X ++ e₁ :: (m, km, Gm) :: dd') zl zk zG (by rw [hU]; simp)
      exact ⟨X, Gm, dd' ++ (zl, zk, Hp) :: t₂, by rw [hs't, hUe]; simp⟩
  · rcases dd with _ | ⟨d0, dd'⟩
    · simp only [List.nil_append, List.cons.injEq] at hV
      exact absurd (congrArg Prod.fst hV.1) hie
    · simp only [List.cons_append, List.cons.injEq] at hV
      exact ⟨U ++ dd', Gm, Y, by rw [hs't, hV.2]; simp⟩
  · simp only [List.cons.injEq] at hV
    exact absurd (congrArg Prod.fst hV.1) him

theorem head_step (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {i : ι} (hi : i ∈ l)
    {m : ι} {km Gm : List α} {Y : List (ι × List α × List α)}
    (him : i ≠ m) (ht : s.tail = (m, km, Gm) :: Y) :
    ∃ Gm' Y', (s.step C i).tail = (m, km, Gm') :: Y' := by
  obtain ⟨t₁, t₂, U, k, G, ht', hs't, -, hU1, -, -⟩ := step_hyps hC hSτ hs hA hl hi
  rw [ht] at ht'
  rcases t₁ with _ | ⟨e, t₁'⟩
  · simp only [List.nil_append, List.cons.injEq] at ht'
    exact absurd (congrArg Prod.fst ht'.1).symm him
  · simp only [List.cons_append, List.cons.injEq] at ht'
    obtain ⟨he, hY⟩ := ht'
    subst he
    rcases List.eq_nil_or_concat t₁' with rfl | ⟨t₀, z, rfl⟩
    · obtain ⟨Hp, hUe⟩ := hU1 [] m km Gm (by simp)
      exact ⟨Hp, t₂, by rw [hs't, hUe]; simp⟩
    · obtain ⟨zl, zk, zG⟩ := z
      obtain ⟨Hp, hUe⟩ := hU1 ((m, km, Gm) :: t₀) zl zk zG (by simp)
      exact ⟨Gm, t₀ ++ (zl, zk, Hp) :: t₂, by rw [hs't, hUe]; simp⟩

theorem last_step (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {i : ι} (hi : i ∈ l)
    {e : ι × List α × List α} {X : List (ι × List α × List α)}
    (hie : i ≠ e.1) (ht : s.tail = X ++ [e]) :
    ∃ X', (s.step C i).tail = X' ++ [e] := by
  obtain ⟨t₁, t₂, U, k, G, ht', hs't, -, -, -, -⟩ := step_hyps hC hSτ hs hA hl hi
  rw [ht] at ht'
  rcases List.eq_nil_or_concat t₂ with rfl | ⟨t₂', z, rfl⟩
  · have h0 : X ++ [e] = t₁ ++ [(i, k, G)] := by simpa using ht'
    have := (last_eq h0).2
    exact absurd (congrArg Prod.fst this).symm hie
  · have h0 : X ++ [e] = (t₁ ++ (i, k, G) :: t₂') ++ [z] := by simpa using ht'
    have := (last_eq h0).2
    subst this
    exact ⟨U ++ t₂', by rw [hs't]; simp⟩

theorem x_step (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {i m : ι} (hi : i ∈ l)
    (him : i ≠ m)
    (hprev : ∀ A k G B, s.tail = A ++ (i, k, G) :: B → ∀ km Gm B', B ≠ (m, km, Gm) :: B')
    {P x k y S b P' x' k' y' S' b' : List α} (h₁ : s.Occ C m P x k y S b)
    (h₂ : (s.step C i).Occ C m P' x' k' y' S' b') : x' = x ∧ k' = k := by
  obtain ⟨t₁, t₂, U, ki, Gi, ht', -, -, -, hRel, -⟩ := step_hyps hC hSτ hs hA hl hi
  obtain ⟨e1, -, -, hx, -⟩ := hRel m P x k y S b P' x' k' y' S' b' (Ne.symm him) h₁ h₂
  refine ⟨hx ?_, e1⟩
  intro q kq Gq t₃ ht₂ hmq
  subst hmq
  exact hprev t₁ ki Gi t₂ ht' kq Gq t₃ ht₂

theorem y_step (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {i m : ι} (hi : i ∈ l)
    (him : i ≠ m)
    (hnext : ∀ A k G B, s.tail = A ++ (i, k, G) :: B → ∀ km Gm A', A ≠ A' ++ [(m, km, Gm)])
    {P x k y S b P' x' k' y' S' b' : List α} (h₁ : s.Occ C m P x k y S b)
    (h₂ : (s.step C i).Occ C m P' x' k' y' S' b') : y' = y ∧ k' = k := by
  obtain ⟨t₁, t₂, U, ki, Gi, ht', -, -, -, hRel, -⟩ := step_hyps hC hSτ hs hA hl hi
  obtain ⟨e1, -, hy, -, -⟩ := hRel m P x k y S b P' x' k' y' S' b' (Ne.symm him) h₁ h₂
  refine ⟨hy ?_, e1⟩
  intro t₀ p kp Gp ht₁ hmp
  subst hmp
  exact hnext t₁ ki Gi t₂ ht' kp Gp t₀ ht₁

omit [DecidableEq ι] in
theorem head_not_later {t A B Y : List (ι × List α × List α)} {e f g : ι × List α × List α}
    (hnd : (t.map (fun e => e.1)).Nodup) (h : t = e :: Y) (h' : t = A ++ f :: g :: B)
    (he : e.1 = g.1) : False := by
  have g1 : (t.map (fun e => e.1))[0]? = some e.1 := by rw [h]; simp
  have g2 : (t.map (fun e => e.1))[A.length + 1]? = some g.1 := by
    rw [h']; simp
  have hlt : 0 < (t.map (fun e => e.1)).length := by rw [List.length_map, h]; simp
  have hi := (hnd.getElem?_inj (j := A.length + 1) hlt).mp (by rw [g1, g2, he])
  omega

omit [DecidableEq ι] in
theorem last_not_earlier {t A B X : List (ι × List α × List α)} {e f g : ι × List α × List α}
    (hnd : (t.map (fun e => e.1)).Nodup) (h : t = X ++ [e]) (h' : t = A ++ f :: g :: B)
    (he : e.1 = f.1) : False := by
  have hl1 := congrArg List.length h
  have hl2 := congrArg List.length h'
  simp only [List.length_append, List.length_cons, List.length_nil] at hl1 hl2
  have g1 : (t.map (fun e => e.1))[X.length]? = some e.1 := by rw [h]; simp
  have g2 : (t.map (fun e => e.1))[A.length]? = some f.1 := by rw [h']; simp
  have hlt : X.length < (t.map (fun e => e.1)).length := by rw [List.length_map]; omega
  have hi := (hnd.getElem?_inj (j := A.length) hlt).mp (by rw [g1, g2, he])
  omega

theorem nodup_tail {l : List ι} {s : TState ι α} (hs : Stable C l s) (hl : s.labels = l) :
    (s.tail.map (fun e => e.1)).Nodup := by
  have h := hs.1.1
  rw [← hl] at h
  exact h

theorem stable_run (hC : C.Axioms) (hSτ : C.S ≤ C.τ) :
    ∀ (σ l : List ι) (s : TState ι α), Stable C l s → s.word ∈ C.Can → s.labels = l →
      σ.Nodup → (∀ i ∈ σ, i ∈ l) →
      ∃ l', Stable C l' (s.run C σ) ∧ (s.run C σ).word ∈ C.Can ∧ (s.run C σ).labels = l' ∧
        ∀ j ∈ l, j ∉ σ → j ∈ l' := by
  intro σ
  induction σ with
  | nil => intro l s hs hA hl _ _; exact ⟨l, hs, hA, hl, fun j hj _ => hj⟩
  | cons i σ ih =>
    intro l s hs hA hl hσ hsub
    have hil : i ∈ l := hsub i (by simp)
    have hσ' := List.nodup_cons.mp hσ
    obtain ⟨hs₁, hA₁, hl₁⟩ := stable_step hC hSτ hs hA hl hil
    have hsub₁ : ∀ j ∈ σ, j ∈ l.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hσ'.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub j (List.mem_cons_of_mem _ hj))
    obtain ⟨l', h1, h2, h3, h4⟩ := ih (l.erase i) (s.step C i) hs₁ hA₁ hl₁ hσ'.2 hsub₁
    rw [run_cons]
    refine ⟨l', h1, h2, h3, fun j hj hjσ => h4 j ?_ (fun h => hjσ (List.mem_cons_of_mem _ h))⟩
    exact (List.mem_erase_of_ne (fun h => hjσ (by simp [h]))).mpr hj

theorem pair_run (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {e₁ : ι × List α × List α} {m : ι}
    {km : List α} :
    ∀ (σ l : List ι) (s : TState ι α), Stable C l s → s.word ∈ C.Can → s.labels = l →
      σ.Nodup → (∀ i ∈ σ, i ∈ l) → e₁.1 ∉ σ → m ∉ σ →
      ∀ X Gm Y, s.tail = X ++ e₁ :: (m, km, Gm) :: Y →
      ∃ X' Gm' Y', (s.run C σ).tail = X' ++ e₁ :: (m, km, Gm') :: Y' := by
  intro σ
  induction σ with
  | nil => intro l s _ _ _ _ _ _ _ X Gm Y ht; exact ⟨X, Gm, Y, ht⟩
  | cons i σ ih =>
    intro l s hs hA hl hσ hsub he hm X Gm Y ht
    have hil : i ∈ l := hsub i (by simp)
    have hσ' := List.nodup_cons.mp hσ
    obtain ⟨hs₁, hA₁, hl₁⟩ := stable_step hC hSτ hs hA hl hil
    have hie : i ≠ e₁.1 := fun h => he (by simp [h])
    have him : i ≠ m := fun h => hm (by simp [h])
    obtain ⟨X', Gm', Y', ht'⟩ := pair_step hC hSτ hs hA hl hil hie him ht
    have hsub₁ : ∀ j ∈ σ, j ∈ l.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hσ'.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub j (List.mem_cons_of_mem _ hj))
    rw [run_cons]
    exact ih (l.erase i) (s.step C i) hs₁ hA₁ hl₁ hσ'.2 hsub₁
      (fun h => he (List.mem_cons_of_mem _ h)) (fun h => hm (List.mem_cons_of_mem _ h)) X' Gm' Y'
      ht'

theorem x_frozen_pair (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {p w : ι} {kp Gp kw : List α} :
    ∀ (σ l : List ι) (s : TState ι α), Stable C l s → s.word ∈ C.Can → s.labels = l →
      σ.Nodup → (∀ i ∈ σ, i ∈ l) → p ∉ σ → w ∉ σ →
      ∀ X Gw Y, s.tail = X ++ (p, kp, Gp) :: (w, kw, Gw) :: Y →
      ∀ P x k y S b P' x' k' y' S' b', s.Occ C w P x k y S b →
        (s.run C σ).Occ C w P' x' k' y' S' b' → x' = x ∧ k' = k := by
  intro σ
  induction σ with
  | nil =>
    intro l s _ _ _ _ _ _ _ X Gw Y _ P x k y S b P' x' k' y' S' b' h₁ h₂
    obtain ⟨-, u2, u3, -, -, -⟩ := TState.occ_unique hC h₁ h₂
    exact ⟨u2.symm, u3.symm⟩
  | cons i σ ih =>
    intro l s hs hA hl hσ hsub hp hw X Gw Y ht P x k y S b P' x' k' y' S' b' h₁ h₂
    have hil : i ∈ l := hsub i (by simp)
    have hσ' := List.nodup_cons.mp hσ
    obtain ⟨hs₁, hA₁, hl₁⟩ := stable_step hC hSτ hs hA hl hil
    have hip : i ≠ p := fun h => hp (by simp [h])
    have hiw : i ≠ w := fun h => hw (by simp [h])
    obtain ⟨X', Gw', Y', ht'⟩ := pair_step (e₁ := (p, kp, Gp)) hC hSτ hs hA hl hil hip hiw ht
    have hsub₁ : ∀ j ∈ σ, j ∈ l.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hσ'.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub j (List.mem_cons_of_mem _ hj))
    have hsol₁ : SolA C (l.erase i) [] (s.step C i).head (s.step C i).tail :=
      hs₁.1.2 [] List.nodup_nil (by intro j hj; cases hj)
    obtain ⟨Pm, xm, km, ym, Sm, bm, hm⟩ := occ_exists_at hsol₁
      (by show w ∈ (s.step C i).tail.map (fun e => e.1); rw [ht']; simp)
    have hnd := nodup_tail hs hl
    have hprev : ∀ A k G B, s.tail = A ++ (i, k, G) :: B → ∀ km Gm B', B ≠ (w, km, Gm) :: B' := by
      intro A k G B hAB km Gm B' hB
      rw [hB] at hAB
      have := prev_unique hnd ht hAB rfl
      exact hip (congrArg Prod.fst this).symm
    obtain ⟨r1, r2⟩ := x_step hC hSτ hs hA hl hil hiw hprev h₁ hm
    rw [run_cons] at h₂
    obtain ⟨q1, q2⟩ := ih (l.erase i) (s.step C i) hs₁ hA₁ hl₁ hσ'.2 hsub₁
      (fun h => hp (List.mem_cons_of_mem _ h)) (fun h => hw (List.mem_cons_of_mem _ h)) X' Gw' Y'
      ht' _ _ _ _ _ _ _ _ _ _ _ _ hm h₂
    exact ⟨q1.trans r1, q2.trans r2⟩

theorem x_frozen_head (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {w : ι} {kw : List α} :
    ∀ (σ l : List ι) (s : TState ι α), Stable C l s → s.word ∈ C.Can → s.labels = l →
      σ.Nodup → (∀ i ∈ σ, i ∈ l) → w ∉ σ →
      ∀ Gw Y, s.tail = (w, kw, Gw) :: Y →
      ∀ P x k y S b P' x' k' y' S' b', s.Occ C w P x k y S b →
        (s.run C σ).Occ C w P' x' k' y' S' b' → x' = x ∧ k' = k := by
  intro σ
  induction σ with
  | nil =>
    intro l s _ _ _ _ _ _ Gw Y _ P x k y S b P' x' k' y' S' b' h₁ h₂
    obtain ⟨-, u2, u3, -, -, -⟩ := TState.occ_unique hC h₁ h₂
    exact ⟨u2.symm, u3.symm⟩
  | cons i σ ih =>
    intro l s hs hA hl hσ hsub hw Gw Y ht P x k y S b P' x' k' y' S' b' h₁ h₂
    have hil : i ∈ l := hsub i (by simp)
    have hσ' := List.nodup_cons.mp hσ
    obtain ⟨hs₁, hA₁, hl₁⟩ := stable_step hC hSτ hs hA hl hil
    have hiw : i ≠ w := fun h => hw (by simp [h])
    obtain ⟨Gw', Y', ht'⟩ := head_step hC hSτ hs hA hl hil hiw ht
    have hsub₁ : ∀ j ∈ σ, j ∈ l.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hσ'.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub j (List.mem_cons_of_mem _ hj))
    have hsol₁ : SolA C (l.erase i) [] (s.step C i).head (s.step C i).tail :=
      hs₁.1.2 [] List.nodup_nil (by intro j hj; cases hj)
    obtain ⟨Pm, xm, km, ym, Sm, bm, hm⟩ := occ_exists_at hsol₁
      (by show w ∈ (s.step C i).tail.map (fun e => e.1); rw [ht']; simp)
    have hnd := nodup_tail hs hl
    have hprev : ∀ A k G B, s.tail = A ++ (i, k, G) :: B → ∀ km Gm B', B ≠ (w, km, Gm) :: B' := by
      intro A k G B hAB km Gm B' hB
      rw [hB] at hAB
      exact head_not_later hnd ht hAB rfl
    obtain ⟨r1, r2⟩ := x_step hC hSτ hs hA hl hil hiw hprev h₁ hm
    rw [run_cons] at h₂
    obtain ⟨q1, q2⟩ := ih (l.erase i) (s.step C i) hs₁ hA₁ hl₁ hσ'.2 hsub₁
      (fun h => hw (List.mem_cons_of_mem _ h)) Gw' Y' ht' _ _ _ _ _ _ _ _ _ _ _ _ hm h₂
    exact ⟨q1.trans r1, q2.trans r2⟩

theorem y_frozen_pair (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {w q : ι} {kw Gw kq : List α} :
    ∀ (σ l : List ι) (s : TState ι α), Stable C l s → s.word ∈ C.Can → s.labels = l →
      σ.Nodup → (∀ i ∈ σ, i ∈ l) → w ∉ σ → q ∉ σ →
      ∀ X Gq Y, s.tail = X ++ (w, kw, Gw) :: (q, kq, Gq) :: Y →
      ∀ P x k y S b P' x' k' y' S' b', s.Occ C w P x k y S b →
        (s.run C σ).Occ C w P' x' k' y' S' b' → y' = y ∧ k' = k := by
  intro σ
  induction σ with
  | nil =>
    intro l s _ _ _ _ _ _ _ X Gq Y _ P x k y S b P' x' k' y' S' b' h₁ h₂
    obtain ⟨-, -, u3, u4, -, -⟩ := TState.occ_unique hC h₁ h₂
    exact ⟨u4.symm, u3.symm⟩
  | cons i σ ih =>
    intro l s hs hA hl hσ hsub hw hq X Gq Y ht P x k y S b P' x' k' y' S' b' h₁ h₂
    have hil : i ∈ l := hsub i (by simp)
    have hσ' := List.nodup_cons.mp hσ
    obtain ⟨hs₁, hA₁, hl₁⟩ := stable_step hC hSτ hs hA hl hil
    have hiq : i ≠ q := fun h => hq (by simp [h])
    have hiw : i ≠ w := fun h => hw (by simp [h])
    obtain ⟨X', Gq', Y', ht'⟩ := pair_step (e₁ := (w, kw, Gw)) hC hSτ hs hA hl hil hiw hiq ht
    have hsub₁ : ∀ j ∈ σ, j ∈ l.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hσ'.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub j (List.mem_cons_of_mem _ hj))
    have hsol₁ : SolA C (l.erase i) [] (s.step C i).head (s.step C i).tail :=
      hs₁.1.2 [] List.nodup_nil (by intro j hj; cases hj)
    obtain ⟨Pm, xm, km, ym, Sm, bm, hm⟩ := occ_exists_at hsol₁
      (by show w ∈ (s.step C i).tail.map (fun e => e.1); rw [ht']; simp)
    have hnd := nodup_tail hs hl
    have hnext : ∀ A k G B, s.tail = A ++ (i, k, G) :: B → ∀ km Gm A', A ≠ A' ++ [(w, km, Gm)] := by
      intro A k G B hAB km Gm A' hA'
      rw [hA'] at hAB
      have hAB' : s.tail = A' ++ (w, km, Gm) :: (i, k, G) :: B := by rw [hAB]; simp
      have := next_unique hnd ht hAB' rfl
      exact hiq (congrArg Prod.fst this).symm
    obtain ⟨r1, r2⟩ := y_step hC hSτ hs hA hl hil hiw hnext h₁ hm
    rw [run_cons] at h₂
    obtain ⟨q1, q2⟩ := ih (l.erase i) (s.step C i) hs₁ hA₁ hl₁ hσ'.2 hsub₁
      (fun h => hw (List.mem_cons_of_mem _ h)) (fun h => hq (List.mem_cons_of_mem _ h)) X' Gq' Y'
      ht' _ _ _ _ _ _ _ _ _ _ _ _ hm h₂
    exact ⟨q1.trans r1, q2.trans r2⟩

theorem y_frozen_last (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {w : ι} {kw Gw : List α} :
    ∀ (σ l : List ι) (s : TState ι α), Stable C l s → s.word ∈ C.Can → s.labels = l →
      σ.Nodup → (∀ i ∈ σ, i ∈ l) → w ∉ σ →
      ∀ X, s.tail = X ++ [(w, kw, Gw)] →
      ∀ P x k y S b P' x' k' y' S' b', s.Occ C w P x k y S b →
        (s.run C σ).Occ C w P' x' k' y' S' b' → y' = y ∧ k' = k := by
  intro σ
  induction σ with
  | nil =>
    intro l s _ _ _ _ _ _ X _ P x k y S b P' x' k' y' S' b' h₁ h₂
    obtain ⟨-, -, u3, u4, -, -⟩ := TState.occ_unique hC h₁ h₂
    exact ⟨u4.symm, u3.symm⟩
  | cons i σ ih =>
    intro l s hs hA hl hσ hsub hw X ht P x k y S b P' x' k' y' S' b' h₁ h₂
    have hil : i ∈ l := hsub i (by simp)
    have hσ' := List.nodup_cons.mp hσ
    obtain ⟨hs₁, hA₁, hl₁⟩ := stable_step hC hSτ hs hA hl hil
    have hiw : i ≠ w := fun h => hw (by simp [h])
    obtain ⟨X', ht'⟩ := last_step (e := (w, kw, Gw)) hC hSτ hs hA hl hil hiw ht
    have hsub₁ : ∀ j ∈ σ, j ∈ l.erase i := by
      intro j hj
      have hji : j ≠ i := fun e => hσ'.1 (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hsub j (List.mem_cons_of_mem _ hj))
    have hsol₁ : SolA C (l.erase i) [] (s.step C i).head (s.step C i).tail :=
      hs₁.1.2 [] List.nodup_nil (by intro j hj; cases hj)
    obtain ⟨Pm, xm, km, ym, Sm, bm, hm⟩ := occ_exists_at hsol₁
      (by show w ∈ (s.step C i).tail.map (fun e => e.1); rw [ht']; simp)
    have hnd := nodup_tail hs hl
    have hnext : ∀ A k G B, s.tail = A ++ (i, k, G) :: B → ∀ km Gm A', A ≠ A' ++ [(w, km, Gm)] := by
      intro A k G B hAB km Gm A' hA'
      rw [hA'] at hAB
      have hAB' : s.tail = A' ++ (w, km, Gm) :: (i, k, G) :: B := by rw [hAB]; simp
      exact last_not_earlier hnd ht hAB' rfl
    obtain ⟨r1, r2⟩ := y_step hC hSτ hs hA hl hil hiw hnext h₁ hm
    rw [run_cons] at h₂
    obtain ⟨q1, q2⟩ := ih (l.erase i) (s.step C i) hs₁ hA₁ hl₁ hσ'.2 hsub₁
      (fun h => hw (List.mem_cons_of_mem _ h)) X' ht' _ _ _ _ _ _ _ _ _ _ _ _ hm h₂
    exact ⟨q1.trans r1, q2.trans r2⟩

theorem left_data (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {t : TState ι α}
    (hs : Stable C l t) (hA : t.word ∈ C.Can) (hl : t.labels = l)
    {p w : ι} {kp Gp kw Gw : List α} {X Y : List (ι × List α × List α)}
    (ht : t.tail = X ++ (p, kp, Gp) :: (w, kw, Gw) :: Y) :
    ∃ d : TurnData C (preAt [] t.head X) (gapAt t.head X) kp Gp (flat ((w, kw, Gw) :: Y)),
      (2 * C.S + 2 * C.τ + 1) * d.c.length ≤ d.v.length ∧
      preAt [] t.head X ++ d.H ++ flat ((w, kw, Gw) :: Y) ∈ C.Can ∧
      ∀ P' x' k' y' S' b', (t.step C p).Occ C w P' x' k' y' S' b' →
        k' = kw ∧ C.MaxOcc P' (x' ++ kw ++ y') S' ∧ P' ++ x' = preAt [] t.head X ++ d.H ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧
          (d.L' ++ d.D₃ ++ d.v').length ≤ P'.length + ov := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have hnd := nodup_tail hs hl
  have hsol : SolA C l [] t.head t.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have hall : ∀ e ∈ t.tail, e.1 ∈ l := fun e he => by
    rw [← hl]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hpl : p ∈ l := hall (p, kp, Gp) (by rw [ht]; simp)
  have hndX : ((X ++ (p, kp, Gp) :: ((w, kw, Gw) :: Y)).map (fun e => e.1)).Nodup := by
    rw [← ht]; exact hnd
  have hnp : ∀ e ∈ X, e.1 ≠ p := not_mem_left hndX
  have hndX' : (((X ++ [(p, kp, Gp)]) ++ (w, kw, Gw) :: Y).map (fun e => e.1)).Nodup := by
    have e : (X ++ [(p, kp, Gp)]) ++ (w, kw, Gw) :: Y = X ++ (p, kp, Gp) :: (w, kw, Gw) :: Y := by
      simp
    rw [e]; exact hndX
  have hnw : ∀ e ∈ X ++ [(p, kp, Gp)], e.1 ≠ w := not_mem_left hndX'
  have hsA := solA_split X _ [] t.head (by rw [← ht]; exact hsol)
  simp only [SolA] at hsA
  obtain ⟨d⟩ := (hsA.2.1 hpl).data
  have hoi : t.Occ C p d.P₁ d.x kp d.y d.S₁ d.c := by
    show OccAux C p _ _ _ _ _ _ [] t.head t.tail
    rw [ht]
    exact occ_mk hnp (by rw [← preAt_gapAt]; exact d.hP) d.hS d.hM d.hc
      (IsCompl.fracPower d.hv) d.hk
  have hbud := (hs.2 p hpl _ _ _ _ _ _ hoi).2
  obtain ⟨-, hv', h1, h2⟩ := d.remainder hC hSτ hbud
  have hvl := d.hv.length
  have hvb : (2 * C.S + 2 * C.τ + 1) * d.c.length ≤ d.v.length := by
    have e1 : (4 * C.τ + 1 + closeCount C l t p * (2 * C.τ + 1)) * d.c.length =
        (4 * C.τ + 1) * d.c.length + closeCount C l t p * (2 * C.τ + 1) * d.c.length := by ring
    have e2 : (2 * C.S + 2 * C.τ + 1) * d.c.length ≤ (4 * C.τ + 1) * d.c.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcan : preAt [] t.head X ++ d.H ++ flat ((w, kw, Gw) :: Y) ∈ C.Can := by
    have e := hC.turnAt_eq ⟨d.hP, d.hS, d.hM, d.hc, d.hv⟩ d.hc
      (fracPower_core (IsCompl.fracPower d.hv)) d.hk
    rw [d.turn hC] at e
    rw [e]
    exact hC.can_mem _
  have hA' : t.head ++ flat (X ++ (p, kp, Gp) :: (w, kw, Gw) :: Y) ∈ C.Can := by
    have e : t.word = t.head ++ flat t.tail := rfl
    rw [e, ht] at hA
    exact hA
  obtain ⟨Po, xo, ko, yo, So, bo, hold⟩ := occ_exists_at hsol
    (by show w ∈ t.tail.map (fun e => e.1); rw [ht]; simp)
  have hold' : OccAux C w Po xo ko yo So bo [] t.head (X ++ (p, kp, Gp) :: (w, kw, Gw) :: Y) := by
    have h0 : OccAux C w Po xo ko yo So bo [] t.head t.tail := hold
    rw [ht] at h0; exact h0
  have hko : ko = kw := by
    have ht' : t.tail = (X ++ [(p, kp, Gp)]) ++ (w, kw, Gw) :: Y := by rw [ht]; simp
    exact occ_core_at hnd ht' hold
  subst hko
  have fin : ∀ (h' : List α) (U : List (ι × List α × List α)),
      t.step C p = ⟨h', U ++ (w, ko, Gw) :: Y⟩ → (∀ e ∈ U, e.1 ≠ w) →
      [] ++ h' ++ flat U = preAt [] t.head X ++ d.H →
      (∃ P'' x'' b'', OccAux C w P'' x'' ko yo So b'' [] h' (U ++ (w, ko, Gw) :: Y) ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧ (d.L' ++ d.D₃ ++ d.v').length ≤ P''.length + ov) →
      ∀ P' x' k' y' S' b', (t.step C p).Occ C w P' x' k' y' S' b' →
        k' = ko ∧ C.MaxOcc P' (x' ++ ko ++ y') S' ∧ P' ++ x' = preAt [] t.head X ++ d.H ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧ (d.L' ++ d.D₃ ++ d.v').length ≤ P'.length + ov := by
    intro h' U hst hU' hU ⟨P'', x'', b'', hnew, ov, hov, hb⟩ P' x' k' y' S' b' h₂
    have hnew' : (t.step C p).Occ C w P'' x'' ko yo So b'' := by
      show OccAux C w _ _ _ _ _ _ [] (t.step C p).head (t.step C p).tail
      rw [hst]; exact hnew
    obtain ⟨u1, u2, u3, u4, u5, -⟩ := TState.occ_unique hC hnew' h₂
    subst u1 u2 u3 u4 u5
    obtain ⟨a1, -, -, a4, -⟩ := occAux_at hU' hnew
    exact ⟨rfl, a4, a1.symm.trans hU, ov, hov, hb⟩
  refine ⟨d, hvb, hcan, ?_⟩
  rcases List.eq_nil_or_concat X with rfl | ⟨t₀, ⟨o, ko', Go⟩, hX⟩
  · have hst : t.step C p = ⟨d.H, [] ++ (w, ko, Gw) :: Y⟩ := step_first hC ht d
    apply fin d.H [] hst (by simp) (by simp [preAt, flat])
    exact (occ_q (U := []) (h' := d.H) hC hSle hA' d hv' h1 h2 hnw (by simp)
      (by simp [preAt, flat]) hold').elim fun P'' h => h.elim fun x'' h => h.elim fun b'' h =>
        ⟨P'', x'', b'', h.1, h.2.2.2.2⟩
  · rw [List.concat_eq_append] at hX
    subst hX
    have hop : o ≠ p := hnp (o, ko', Go) (by simp)
    have ht2 : t.tail = t₀ ++ (o, ko', Go) :: (p, kp, Gp) :: ((w, ko, Gw) :: Y) := by
      rw [ht]; simp
    have hnot : ∀ e ∈ t₀, e.1 ≠ p := fun e he => hnp e (by simp [he])
    have hst := step_after hC hop ht2 hnot d
    have hst' : t.step C p = ⟨t.head, (t₀ ++ [(o, ko', d.H)]) ++ (w, ko, Gw) :: Y⟩ := by
      rw [hst]; simp
    have e1 : preAt [] t.head (t₀ ++ [(o, ko', Go)]) = [] ++ t.head ++ flat t₀ ++ ko' := by
      rw [preAt_concat, preAt_gapAt]
    have hU : [] ++ t.head ++ flat (t₀ ++ [(o, ko', d.H)]) =
        preAt [] t.head (t₀ ++ [(o, ko', Go)]) ++ d.H :=
      calc [] ++ t.head ++ flat (t₀ ++ [(o, ko', d.H)])
          = ([] ++ t.head ++ flat t₀ ++ ko') ++ d.H := by
            rw [flat_append]; simp [flat, List.append_assoc]
        _ = preAt [] t.head (t₀ ++ [(o, ko', Go)]) ++ d.H := congrArg (· ++ d.H) e1.symm
    have hU' : ∀ e ∈ t₀ ++ [(o, ko', d.H)], e.1 ≠ w := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hnw e (by simp [he])
      · simp only [List.mem_singleton] at he
        subst he
        exact hnw (o, ko', Go) (by simp)
    apply fin t.head _ hst' hU' hU
    exact (occ_q (U := t₀ ++ [(o, ko', d.H)]) (h' := t.head) hC hSle hA' d hv' h1 h2 hnw hU'
      hU hold').elim fun P'' h => h.elim fun x'' h => h.elim fun b'' h =>
        ⟨P'', x'', b'', h.1, h.2.2.2.2⟩

theorem right_data (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {t : TState ι α}
    (hs : Stable C l t) (hA : t.word ∈ C.Can) (hl : t.labels = l)
    {w q : ι} {kw Gw kq Gq : List α} {X Y : List (ι × List α × List α)}
    (ht : t.tail = X ++ (w, kw, Gw) :: (q, kq, Gq) :: Y) :
    ∃ d : TurnData C (preAt [] t.head (X ++ [(w, kw, Gw)])) (gapAt t.head (X ++ [(w, kw, Gw)]))
        kq Gq (flat Y),
      (2 * C.S + 2 * C.τ + 1) * d.c.length ≤ d.v.length ∧
      preAt [] t.head (X ++ [(w, kw, Gw)]) ++ d.H ++ flat Y ∈ C.Can ∧
      ∀ P' x' k' y' S' b', (t.step C q).Occ C w P' x' k' y' S' b' →
        k' = kw ∧ C.MaxOcc P' (x' ++ kw ++ y') S' ∧
        P' ++ x' = preAt [] t.head X ++ gapAt t.head X ∧ y' ++ S' = d.H ++ flat Y ∧
        ∃ ov, ov < (C.τ + 1) * d.c.length ∧
          (P' ++ x' ++ kw ++ y').length ≤ (d.L' ++ d.D₃).length + ov := by
  have hSle : C.S ≤ C.τ + 1 := by omega
  have hnd := nodup_tail hs hl
  have hsol : SolA C l [] t.head t.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have hall : ∀ e ∈ t.tail, e.1 ∈ l := fun e he => by
    rw [← hl]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hql : q ∈ l := hall (q, kq, Gq) (by rw [ht]; simp)
  have ht2 : t.tail = (X ++ [(w, kw, Gw)]) ++ (q, kq, Gq) :: Y := by rw [ht]; simp
  have hnq : ∀ e ∈ X ++ [(w, kw, Gw)], e.1 ≠ q :=
    not_mem_left (by rw [← ht2]; exact hnd)
  have hnw : ∀ e ∈ X, e.1 ≠ w :=
    not_mem_left (t₁ := X) (e := (w, kw, Gw)) (t₂ := (q, kq, Gq) :: Y) (by rw [← ht]; exact hnd)
  have hwq : w ≠ q := hnq (w, kw, Gw) (by simp)
  have hsA := solA_split (X ++ [(w, kw, Gw)]) _ [] t.head (by rw [← ht2]; exact hsol)
  simp only [SolA] at hsA
  obtain ⟨d⟩ := (hsA.2.1 hql).data
  have hoi : t.Occ C q d.P₁ d.x kq d.y d.S₁ d.c := by
    show OccAux C q _ _ _ _ _ _ [] t.head t.tail
    rw [ht2]
    exact occ_mk hnq (by rw [← preAt_gapAt]; exact d.hP) d.hS d.hM d.hc
      (IsCompl.fracPower d.hv) d.hk
  have hbud := (hs.2 q hql _ _ _ _ _ _ hoi).2
  obtain ⟨-, hv', h1, h2⟩ := d.remainder hC hSτ hbud
  have hvl := d.hv.length
  have hvb : (2 * C.S + 2 * C.τ + 1) * d.c.length ≤ d.v.length := by
    have e1 : (4 * C.τ + 1 + closeCount C l t q * (2 * C.τ + 1)) * d.c.length =
        (4 * C.τ + 1) * d.c.length + closeCount C l t q * (2 * C.τ + 1) * d.c.length := by ring
    have e2 : (2 * C.S + 2 * C.τ + 1) * d.c.length ≤ (4 * C.τ + 1) * d.c.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcan : preAt [] t.head (X ++ [(w, kw, Gw)]) ++ d.H ++ flat Y ∈ C.Can := by
    have e := hC.turnAt_eq ⟨d.hP, d.hS, d.hM, d.hc, d.hv⟩ d.hc
      (fracPower_core (IsCompl.fracPower d.hv)) d.hk
    rw [d.turn hC] at e
    rw [e]
    exact hC.can_mem _
  have hA' : t.head ++ flat (X ++ (w, kw, Gw) :: (q, kq, Gq) :: Y) ∈ C.Can := by
    have e : t.word = t.head ++ flat t.tail := rfl
    rw [e, ht] at hA
    exact hA
  obtain ⟨Po, xo, ko, yo, So, bo, hold⟩ := occ_exists_at hsol
    (by show w ∈ t.tail.map (fun e => e.1); rw [ht]; simp)
  have hko : ko = kw := occ_core_at hnd ht hold
  subst hko
  have hold' : OccAux C w Po xo ko yo So bo [] t.head (X ++ (w, ko, Gw) :: (q, kq, Gq) :: Y) := by
    have h0 : OccAux C w Po xo ko yo So bo [] t.head t.tail := hold
    rw [ht] at h0; exact h0
  have hnot : ∀ e ∈ X, e.1 ≠ q := fun e he => hnq e (by simp [he])
  have hst := step_after hC hwq ht hnot d
  obtain ⟨y'', S'', b'', hnew, -, -, -, ov, hov, hb⟩ := occ_p hC hSle hA' d hv' h1 h2 hnw hold'
  refine ⟨d, hvb, hcan, ?_⟩
  intro P' x' k' y' S' b' h₂
  have hnew' : (t.step C q).Occ C w Po xo ko y'' S'' b'' := by
    show OccAux C w _ _ _ _ _ _ [] (t.step C q).head (t.step C q).tail
    rw [hst]; exact hnew
  obtain ⟨u1, u2, u3, u4, u5, -⟩ := TState.occ_unique hC hnew' h₂
  subst u1 u2 u3 u4 u5
  obtain ⟨a1, -, a3, a4, -⟩ := occAux_at hnw hnew
  refine ⟨rfl, a4, ?_, a3.symm, ov, hov, hb⟩
  rw [preAt_gapAt]
  exact a1.symm

theorem left_compare (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l₁ l₂ : List ι} {t₁ t₂ : TState ι α}
    (hs₁ : Stable C l₁ t₁) (hA₁ : t₁.word ∈ C.Can) (hl₁ : t₁.labels = l₁)
    (hs₂ : Stable C l₂ t₂) (hA₂ : t₂.word ∈ C.Can) (hl₂ : t₂.labels = l₂)
    {p w : ι} {kp Gp kw Gw₁ Gw₂ : List α} {X₁ Y₁ X₂ Y₂ : List (ι × List α × List α)}
    (ht₁ : t₁.tail = X₁ ++ (p, kp, Gp) :: (w, kw, Gw₁) :: Y₁)
    (ht₂ : t₂.tail = X₂ ++ (p, kp, Gp) :: (w, kw, Gw₂) :: Y₂)
    {P₁ x₁ k₁ y₁ S₁ b₁ P₂ x₂ k₂ y₂ S₂ b₂ : List α}
    (h₁ : (t₁.step C p).Occ C w P₁ x₁ k₁ y₁ S₁ b₁)
    (h₂ : (t₂.step C p).Occ C w P₂ x₂ k₂ y₂ S₂ b₂) : x₁ = x₂ ∧ k₁ = k₂ := by
  obtain ⟨d₁, hv₁, hcan₁, hocc₁⟩ := left_data hC hSτ hs₁ hA₁ hl₁ ht₁
  obtain ⟨d₂, hv₂, hcan₂, hocc₂⟩ := left_data hC hSτ hs₂ hA₂ hl₂ ht₂
  obtain ⟨e1, hM₁, hPx₁, ho₁⟩ := hocc₁ _ _ _ _ _ _ h₁
  obtain ⟨e2, hM₂, hPx₂, ho₂⟩ := hocc₂ _ _ _ _ _ _ h₂
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ h₁
  rw [e1] at hfb hkb
  have hkw : FracPower b₁ kw := fracPower_core hfb
  have hkne : kw ≠ [] := hC.core_ne_nil hb hkb
  have hy : d₁.y = d₂.y := by
    have k2 : d₂.y ++ d₂.S₁ = d₂.y ++ ((d₂.E₂ ++ d₂.H₂) ++ flat ((w, kw, Gw₂) :: Y₂)) :=
      d₂.hS.symm.trans ((congrArg (· ++ flat ((w, kw, Gw₂) :: Y₂)) d₂.hG).trans
        (List.append_assoc _ _ _))
    have hSe₂ := List.append_cancel_left k2
    have hM := d₂.hM
    rw [hSe₂] at hM
    have h0 : C.MaxOcc d₂.P₁ (d₂.x ++ kp ++ d₂.y)
        ((d₂.E₂ ++ d₂.H₂ ++ kw) ++ (Gw₂ ++ flat Y₂)) := by
      simpa [flat, List.append_assoc] using hM
    have h1 := h0.change_right (Q := Gw₁ ++ flat Y₁) (by simp [hkne])
    have hS : d₁.y ++ d₁.S₁ = d₂.y ++ ((d₂.E₂ ++ d₂.H₂ ++ kw) ++ (Gw₁ ++ flat Y₁)) :=
      calc d₁.y ++ d₁.S₁ = Gp ++ (kw ++ (Gw₁ ++ flat Y₁)) := by
            rw [← d₁.hS]; simp [flat, List.append_assoc]
        _ = (d₂.y ++ (d₂.E₂ ++ d₂.H₂)) ++ (kw ++ (Gw₁ ++ flat Y₁)) :=
            congrArg (· ++ (kw ++ (Gw₁ ++ flat Y₁))) d₂.hG
        _ = d₂.y ++ ((d₂.E₂ ++ d₂.H₂ ++ kw) ++ (Gw₁ ++ flat Y₁)) := by
            simp [List.append_assoc]
    exact hC.maxOcc_right_unique d₁.hM h1 hS d₁.hc (fracPower_core (IsCompl.fracPower d₁.hv))
      d₁.hk
  refine ⟨left_end_local hC d₁ d₂ (R₁ := Gw₁ ++ flat Y₁) (R₂ := Gw₂ ++ flat Y₂)
    (by simp [flat, List.append_assoc]) (by simp [flat, List.append_assoc]) hy hv₁ hv₂ hcan₁
    hcan₂ hb hkw hkb hM₁ hM₂ hPx₁ hPx₂ ho₁ ho₂, e1.trans e2.symm⟩

theorem right_compare (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l₁ l₂ : List ι} {t₁ t₂ : TState ι α}
    (hs₁ : Stable C l₁ t₁) (hA₁ : t₁.word ∈ C.Can) (hl₁ : t₁.labels = l₁)
    (hs₂ : Stable C l₂ t₂) (hA₂ : t₂.word ∈ C.Can) (hl₂ : t₂.labels = l₂)
    {w q : ι} {kw Gw kq Gq₁ Gq₂ : List α} {X₁ Y₁ X₂ Y₂ : List (ι × List α × List α)}
    (ht₁ : t₁.tail = X₁ ++ (w, kw, Gw) :: (q, kq, Gq₁) :: Y₁)
    (ht₂ : t₂.tail = X₂ ++ (w, kw, Gw) :: (q, kq, Gq₂) :: Y₂)
    {P₁ x₁ k₁ y₁ S₁ b₁ P₂ x₂ k₂ y₂ S₂ b₂ : List α}
    (h₁ : (t₁.step C q).Occ C w P₁ x₁ k₁ y₁ S₁ b₁)
    (h₂ : (t₂.step C q).Occ C w P₂ x₂ k₂ y₂ S₂ b₂) : y₁ = y₂ ∧ k₁ = k₂ := by
  obtain ⟨d₁, hv₁, hcan₁, hocc₁⟩ := right_data hC hSτ hs₁ hA₁ hl₁ ht₁
  obtain ⟨d₂, hv₂, hcan₂, hocc₂⟩ := right_data hC hSτ hs₂ hA₂ hl₂ ht₂
  obtain ⟨e1, hM₁, hPx₁, hyS₁, ho₁⟩ := hocc₁ _ _ _ _ _ _ h₁
  obtain ⟨e2, hM₂, hPx₂, hyS₂, ho₂⟩ := hocc₂ _ _ _ _ _ _ h₂
  obtain ⟨-, hb, hfb, hkb⟩ := occAux_data _ _ _ h₁
  rw [e1] at hfb hkb
  have hkw : FracPower b₁ kw := fracPower_core hfb
  have hkne : kw ≠ [] := hC.core_ne_nil hb hkb
  have hpre : ∀ (X : List (ι × List α × List α)) (h : List α),
      preAt [] h (X ++ [(w, kw, Gw)]) = (preAt [] h X ++ gapAt h X) ++ kw :=
    fun X h => preAt_concat _ _ _ _ _ _
  have hgap : ∀ (X : List (ι × List α × List α)) (h : List α),
      gapAt h (X ++ [(w, kw, Gw)]) = Gw := fun X h => gapAt_concat _ _ _ _ _
  have hx : d₁.x = d₂.x := by
    have k2 : d₂.P₁ ++ d₂.x = (preAt [] t₂.head (X₂ ++ [(w, kw, Gw)]) ++ (d₂.H₁ ++ d₂.D₁)) ++ d₂.x :=
      d₂.hP.symm.trans ((congrArg (preAt [] t₂.head (X₂ ++ [(w, kw, Gw)]) ++ ·) d₂.hg).trans
        (by simp [List.append_assoc]))
    have hPe₂ := List.append_cancel_right k2
    have hPe₂' : d₂.P₁ = (preAt [] t₂.head X₂ ++ gapAt t₂.head X₂) ++ (kw ++ (d₂.H₁ ++ d₂.D₁)) :=
      hPe₂.trans ((congrArg (· ++ (d₂.H₁ ++ d₂.D₁)) (hpre X₂ t₂.head)).trans
        (by simp [List.append_assoc]))
    have h0 := d₂.hM
    rw [hPe₂'] at h0
    have h1 := h0.change_left (Q := preAt [] t₁.head X₁ ++ gapAt t₁.head X₁) (by simp [hkne])
    have hG₂ : Gw = (d₂.H₁ ++ d₂.D₁) ++ d₂.x := (hgap X₂ t₂.head).symm.trans d₂.hg
    have hP : d₁.P₁ ++ d₁.x = ((preAt [] t₁.head X₁ ++ gapAt t₁.head X₁) ++
        (kw ++ (d₂.H₁ ++ d₂.D₁))) ++ d₂.x :=
      calc d₁.P₁ ++ d₁.x = preAt [] t₁.head (X₁ ++ [(w, kw, Gw)]) ++
            gapAt t₁.head (X₁ ++ [(w, kw, Gw)]) := d₁.hP.symm
        _ = ((preAt [] t₁.head X₁ ++ gapAt t₁.head X₁) ++ kw) ++ Gw := by rw [hpre, hgap]
        _ = ((preAt [] t₁.head X₁ ++ gapAt t₁.head X₁) ++ kw) ++
            ((d₂.H₁ ++ d₂.D₁) ++ d₂.x) := by rw [← hG₂]
        _ = ((preAt [] t₁.head X₁ ++ gapAt t₁.head X₁) ++
            (kw ++ (d₂.H₁ ++ d₂.D₁))) ++ d₂.x := by simp [List.append_assoc]
    exact hC.maxOcc_left_unique d₁.hM h1 hP d₁.hc (fracPower_core (IsCompl.fracPower d₁.hv))
      d₁.hk
  refine ⟨right_end_local hC d₁ d₂ (PW₁ := preAt [] t₁.head X₁ ++ gapAt t₁.head X₁)
    (PW₂ := preAt [] t₂.head X₂ ++ gapAt t₂.head X₂) (Gw := Gw) (hpre _ _) (hpre _ _)
    (hgap _ _) (hgap _ _) hx hv₁ hv₂ hcan₁ hcan₂ hb hkw hkb hM₁ hM₂ hPx₁ hPx₂ hyS₁ hyS₂ ho₁ ho₂,
    e1.trans e2.symm⟩

theorem c1_sub {l σ : List ι} {s : TState ι α} (h : C1 C l s) (hσ : σ.Nodup)
    (hsub : ∀ i ∈ σ, i ∈ l) : C1 C σ s :=
  ⟨hσ, fun σ' hσ' hsub' => solA_mono hsub _ _ _ (h.2 σ' hσ' (fun i hi => hsub i (hsub' i hi)))⟩

theorem run_last (hC : C.Axioms) {l σ : List ι} {s : TState ι α} (h : C1 C l s)
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {p : ι} (hp : p ∈ σ) :
    s.run C σ = (s.run C (σ.erase p)).step C p := by
  rw [← run_concat]
  exact prop_4_54 hC ((List.perm_cons_erase hp).trans (List.perm_append_singleton p _).symm) s
    (c1_sub h hσ hsub)

theorem remark_4_60_left (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {w : ι} (hwl : w ∈ l)
    {σ₁ σ₂ : List ι} (hσ₁ : σ₁.Nodup) (hσ₂ : σ₂.Nodup) (hsub₁ : ∀ i ∈ σ₁, i ∈ l)
    (hsub₂ : ∀ i ∈ σ₂, i ∈ l) (hw₁ : w ∉ σ₁) (hw₂ : w ∉ σ₂)
    (hnb : ∀ A p B, l = A ++ p :: w :: B → (p ∈ σ₁ ↔ p ∈ σ₂))
    {P₁ x₁ k₁ y₁ S₁ b₁ P₂ x₂ k₂ y₂ S₂ b₂ : List α}
    (h₁ : (s.run C σ₁).Occ C w P₁ x₁ k₁ y₁ S₁ b₁)
    (h₂ : (s.run C σ₂).Occ C w P₂ x₂ k₂ y₂ S₂ b₂) : x₁ = x₂ ∧ k₁ = k₂ := by
  have hsol : SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have hwlab : w ∈ s.tail.map (fun e => e.1) := by
    show w ∈ s.labels; rw [hl]; exact hwl
  obtain ⟨T₁, kw, Gw, T₂, ht⟩ := mem_split_label hwlab
  obtain ⟨P, x, k, y, S, b, h₀⟩ := occ_exists_at hsol (by rw [hl]; exact hwl)
  rcases List.eq_nil_or_concat T₁ with hT | ⟨T₀, ⟨p, kp, Gp⟩, hT⟩
  · subst hT
    have ht' : s.tail = (w, kw, Gw) :: T₂ := by rw [ht]; rfl
    obtain ⟨a1, a2⟩ := x_frozen_head hC hSτ σ₁ l s hs hA hl hσ₁ hsub₁ hw₁ Gw T₂ ht'
      _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁
    obtain ⟨c1, c2⟩ := x_frozen_head hC hSτ σ₂ l s hs hA hl hσ₂ hsub₂ hw₂ Gw T₂ ht'
      _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₂
    exact ⟨a1.trans c1.symm, a2.trans c2.symm⟩
  · rw [List.concat_eq_append] at hT
    subst hT
    have ht' : s.tail = T₀ ++ (p, kp, Gp) :: (w, kw, Gw) :: T₂ := by rw [ht]; simp
    have hlab : l = T₀.map (fun e => e.1) ++ p :: w :: T₂.map (fun e => e.1) := by
      rw [← hl]; show s.tail.map (fun e => e.1) = _; rw [ht']; simp
    have hiff := hnb _ p _ hlab
    by_cases hp₁ : p ∈ σ₁
    · have hp₂ := hiff.mp hp₁
      rw [run_last hC hs.1 hσ₁ hsub₁ hp₁] at h₁
      rw [run_last hC hs.1 hσ₂ hsub₂ hp₂] at h₂
      have hsubE₁ : ∀ i ∈ σ₁.erase p, i ∈ l := fun i hi => hsub₁ i (List.mem_of_mem_erase hi)
      have hsubE₂ : ∀ i ∈ σ₂.erase p, i ∈ l := fun i hi => hsub₂ i (List.mem_of_mem_erase hi)
      obtain ⟨l₁', hs₁, hA₁, hl₁, -⟩ :=
        stable_run hC hSτ (σ₁.erase p) l s hs hA hl (hσ₁.erase p) hsubE₁
      obtain ⟨l₂', hs₂, hA₂, hl₂, -⟩ :=
        stable_run hC hSτ (σ₂.erase p) l s hs hA hl (hσ₂.erase p) hsubE₂
      obtain ⟨X₁, Gw₁, Y₁, ht₁⟩ := pair_run (e₁ := (p, kp, Gp)) hC hSτ (σ₁.erase p) l s hs hA hl
        (hσ₁.erase p) hsubE₁ hσ₁.not_mem_erase (fun h => hw₁ (List.mem_of_mem_erase h))
        T₀ Gw T₂ ht'
      obtain ⟨X₂, Gw₂, Y₂, ht₂⟩ := pair_run (e₁ := (p, kp, Gp)) hC hSτ (σ₂.erase p) l s hs hA hl
        (hσ₂.erase p) hsubE₂ hσ₂.not_mem_erase (fun h => hw₂ (List.mem_of_mem_erase h))
        T₀ Gw T₂ ht'
      exact left_compare hC hSτ hs₁ hA₁ hl₁ hs₂ hA₂ hl₂ ht₁ ht₂ h₁ h₂
    · have hp₂ : p ∉ σ₂ := fun h => hp₁ (hiff.mpr h)
      obtain ⟨a1, a2⟩ := x_frozen_pair hC hSτ σ₁ l s hs hA hl hσ₁ hsub₁ hp₁ hw₁ T₀ Gw T₂ ht'
        _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁
      obtain ⟨c1, c2⟩ := x_frozen_pair hC hSτ σ₂ l s hs hA hl hσ₂ hsub₂ hp₂ hw₂ T₀ Gw T₂ ht'
        _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₂
      exact ⟨a1.trans c1.symm, a2.trans c2.symm⟩

theorem remark_4_60_right (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {w : ι} (hwl : w ∈ l)
    {σ₁ σ₂ : List ι} (hσ₁ : σ₁.Nodup) (hσ₂ : σ₂.Nodup) (hsub₁ : ∀ i ∈ σ₁, i ∈ l)
    (hsub₂ : ∀ i ∈ σ₂, i ∈ l) (hw₁ : w ∉ σ₁) (hw₂ : w ∉ σ₂)
    (hnb : ∀ A q B, l = A ++ w :: q :: B → (q ∈ σ₁ ↔ q ∈ σ₂))
    {P₁ x₁ k₁ y₁ S₁ b₁ P₂ x₂ k₂ y₂ S₂ b₂ : List α}
    (h₁ : (s.run C σ₁).Occ C w P₁ x₁ k₁ y₁ S₁ b₁)
    (h₂ : (s.run C σ₂).Occ C w P₂ x₂ k₂ y₂ S₂ b₂) : y₁ = y₂ ∧ k₁ = k₂ := by
  have hsol : SolA C l [] s.head s.tail := hs.1.2 [] List.nodup_nil (by intro j hj; cases hj)
  have hwlab : w ∈ s.tail.map (fun e => e.1) := by
    show w ∈ s.labels; rw [hl]; exact hwl
  obtain ⟨T₁, kw, Gw, T₂, ht⟩ := mem_split_label hwlab
  obtain ⟨P, x, k, y, S, b, h₀⟩ := occ_exists_at hsol (by rw [hl]; exact hwl)
  rcases T₂ with _ | ⟨⟨q, kq, Gq⟩, T₂⟩
  · have ht' : s.tail = T₁ ++ [(w, kw, Gw)] := ht
    obtain ⟨a1, a2⟩ := y_frozen_last hC hSτ σ₁ l s hs hA hl hσ₁ hsub₁ hw₁ T₁ ht'
      _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁
    obtain ⟨c1, c2⟩ := y_frozen_last hC hSτ σ₂ l s hs hA hl hσ₂ hsub₂ hw₂ T₁ ht'
      _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₂
    exact ⟨a1.trans c1.symm, a2.trans c2.symm⟩
  · have hlab : l = T₁.map (fun e => e.1) ++ w :: q :: T₂.map (fun e => e.1) := by
      rw [← hl]; show s.tail.map (fun e => e.1) = _; rw [ht]; simp
    have hiff := hnb _ q _ hlab
    by_cases hq₁ : q ∈ σ₁
    · have hq₂ := hiff.mp hq₁
      rw [run_last hC hs.1 hσ₁ hsub₁ hq₁] at h₁
      rw [run_last hC hs.1 hσ₂ hsub₂ hq₂] at h₂
      have hsubE₁ : ∀ i ∈ σ₁.erase q, i ∈ l := fun i hi => hsub₁ i (List.mem_of_mem_erase hi)
      have hsubE₂ : ∀ i ∈ σ₂.erase q, i ∈ l := fun i hi => hsub₂ i (List.mem_of_mem_erase hi)
      obtain ⟨l₁', hs₁, hA₁, hl₁, -⟩ :=
        stable_run hC hSτ (σ₁.erase q) l s hs hA hl (hσ₁.erase q) hsubE₁
      obtain ⟨l₂', hs₂, hA₂, hl₂, -⟩ :=
        stable_run hC hSτ (σ₂.erase q) l s hs hA hl (hσ₂.erase q) hsubE₂
      obtain ⟨X₁, Gq₁, Y₁, ht₁⟩ := pair_run (e₁ := (w, kw, Gw)) hC hSτ (σ₁.erase q) l s hs hA hl
        (hσ₁.erase q) hsubE₁ (fun h => hw₁ (List.mem_of_mem_erase h)) hσ₁.not_mem_erase
        T₁ Gq T₂ ht
      obtain ⟨X₂, Gq₂, Y₂, ht₂⟩ := pair_run (e₁ := (w, kw, Gw)) hC hSτ (σ₂.erase q) l s hs hA hl
        (hσ₂.erase q) hsubE₂ (fun h => hw₂ (List.mem_of_mem_erase h)) hσ₂.not_mem_erase
        T₁ Gq T₂ ht
      exact right_compare hC hSτ hs₁ hA₁ hl₁ hs₂ hA₂ hl₂ ht₁ ht₂ h₁ h₂
    · have hq₂ : q ∉ σ₂ := fun h => hq₁ (hiff.mpr h)
      obtain ⟨a1, a2⟩ := y_frozen_pair hC hSτ σ₁ l s hs hA hl hσ₁ hsub₁ hw₁ hq₁ T₁ Gq T₂ ht
        _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₁
      obtain ⟨c1, c2⟩ := y_frozen_pair hC hSτ σ₂ l s hs hA hl hσ₂ hsub₂ hw₂ hq₂ T₁ Gq T₂ ht
        _ _ _ _ _ _ _ _ _ _ _ _ h₀ h₂
      exact ⟨a1.trans c1.symm, a2.trans c2.symm⟩

theorem remark_4_60_full (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {w : ι} (hwl : w ∈ l)
    {σ₁ σ₂ : List ι} (hσ₁ : σ₁.Nodup) (hσ₂ : σ₂.Nodup) (hsub₁ : ∀ i ∈ σ₁, i ∈ l)
    (hsub₂ : ∀ i ∈ σ₂, i ∈ l) (hw₁ : w ∉ σ₁) (hw₂ : w ∉ σ₂)
    (hp : ∀ A p B, l = A ++ p :: w :: B → (p ∈ σ₁ ↔ p ∈ σ₂))
    (hq : ∀ A q B, l = A ++ w :: q :: B → (q ∈ σ₁ ↔ q ∈ σ₂))
    {P₁ x₁ k₁ y₁ S₁ b₁ P₂ x₂ k₂ y₂ S₂ b₂ : List α}
    (h₁ : (s.run C σ₁).Occ C w P₁ x₁ k₁ y₁ S₁ b₁)
    (h₂ : (s.run C σ₂).Occ C w P₂ x₂ k₂ y₂ S₂ b₂) :
    x₁ ++ k₁ ++ y₁ = x₂ ++ k₂ ++ y₂ ∧ x₁ = x₂ ∧ k₁ = k₂ ∧ y₁ = y₂ := by
  obtain ⟨a1, a2⟩ := remark_4_60_left hC hSτ hs hA hl hwl hσ₁ hσ₂ hsub₁ hsub₂ hw₁ hw₂ hp h₁ h₂
  obtain ⟨c1, -⟩ := remark_4_60_right hC hSτ hs hA hl hwl hσ₁ hσ₂ hsub₁ hsub₂ hw₁ hw₂ hq h₁ h₂
  exact ⟨by rw [a1, a2, c1], a1, a2, c1⟩

end Rem460State

section LXd

variable [DecidableEq ι] {C : RankCtx α}

def HatIn (C : RankCtx α) (s : TState ι α) (σ : List ι) (j : ι) (P' w S' : List α) : Prop :=
  ∃ P x k y S b, (s.run C (σ.erase j)).Occ C j P x k y S b ∧ C.HatOcc P (x ++ k ++ y) S P' w S'

theorem step_word_occ (hC : C.Axioms) {l : List ι} {t : TState ι α}
    (hsol : SolA C l [] t.head t.tail) (hA : t.word ∈ C.Can) {j : ι} (hj : j ∈ l)
    {P x k y S b a v : List α} (h : t.Occ C j P x k y S b) (ha : a ∈ C.Root)
    (hv : C.IsCompl a (x ++ k ++ y) v) : (t.step C j).word = C.can (P ++ v ++ S) := by
  have hcan : [] ++ t.head ++ flat t.tail ∈ C.Can := by simpa [TState.word] using hA
  obtain ⟨hsh, -⟩ := shape_mem_of_solA hC hj t.tail [] t.head hsol hcan
  rw [TState.step_word C j t hsh, turnWord_of_occ _ _ _ h]
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  exact hC.turnAt_of_maxOcc hb (fracPower_core hfb) hkb hM ha hv

theorem before_last (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι} (hj : j ∈ σ) :
    ∃ l', Stable C l' (s.run C (σ.erase j)) ∧ (s.run C (σ.erase j)).word ∈ C.Can ∧
      (s.run C (σ.erase j)).labels = l' ∧ j ∈ l' := by
  obtain ⟨l', h1, h2, h3, h4⟩ := stable_run hC hSτ (σ.erase j) l s hs hA hl (hσ.erase j)
    (fun i hi => hsub i (List.mem_of_mem_erase hi))
  exact ⟨l', h1, h2, h3, h4 j (hsub j hj) hσ.not_mem_erase⟩

theorem hat_word (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι} (hj : j ∈ σ) {P' w S' : List α}
    (h : HatIn C s σ j P' w S') : (s.run C σ).word = P' ++ w ++ S' := by
  obtain ⟨l', hs', hA', -, hjl'⟩ := before_last hC hSτ hs hA hl hσ hsub hj
  obtain ⟨P, x, k, y, S, b, hocc, hhat⟩ := h
  obtain ⟨a, v, ha, hv, hcan⟩ := hhat.word
  have hsol : SolA C l' [] (s.run C (σ.erase j)).head (s.run C (σ.erase j)).tail :=
    hs'.1.2 [] List.nodup_nil (by intro i hi; cases hi)
  rw [run_last hC hs.1 hσ hsub hj, step_word_occ hC hsol hA' hjl' hocc ha hv, hcan]

theorem hat_exists (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι} (hj : j ∈ σ) :
    ∃ P' w S', HatIn C s σ j P' w S' := by
  obtain ⟨l', hs', hA', hl', hjl'⟩ := before_last hC hSτ hs hA hl hσ hsub hj
  have hsol : SolA C l' [] (s.run C (σ.erase j)).head (s.run C (σ.erase j)).tail :=
    hs'.1.2 [] List.nodup_nil (by intro i hi; cases hi)
  obtain ⟨P, x, k, y, S, b, hocc⟩ := occ_exists_at hsol (by rw [hl']; exact hjl')
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ hocc
  obtain ⟨h1, h2⟩ := hs'.2 j hjl' _ _ _ _ _ _ hocc
  have hw := TState.occ_word hocc
  rw [hw] at hA'
  have h2' : (x ++ k ++ y).length + 2 * (C.τ * b.length) ≤ C.n * b.length := by
    have e : (4 * C.τ + 1 + closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1)) * b.length =
        2 * (C.τ * b.length) + ((2 * C.τ + 1) * b.length +
          closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1) * b.length) := by ring
    omega
  obtain ⟨P', w, S', hh⟩ := hC.hatOcc_exists hA' hM hb hfb h1 h2'
  exact ⟨P', w, S', P, x, k, y, S, b, hocc, hh⟩

theorem hat_inverse (hC : C.Axioms) (hSτ : C.S ≤ C.τ) {l : List ι} {s : TState ι α}
    (hs : Stable C l s) (hA : s.word ∈ C.Can) (hl : s.labels = l) {σ : List ι}
    (hσ : σ.Nodup) (hsub : ∀ i ∈ σ, i ∈ l) {j : ι} (hj : j ∈ σ) {P' w S' : List α}
    (h : HatIn C s σ j P' w S') {c' ŵ : List α} (hc' : c' ∈ C.Root) (hŵ : C.IsCompl c' w ŵ) :
    C.can (P' ++ ŵ ++ S') = (s.run C (σ.erase j)).word := by
  obtain ⟨l', hs', hA', -, hjl'⟩ := before_last hC hSτ hs hA hl hσ hsub hj
  obtain ⟨P, x, k, y, S, b, hocc, hhat⟩ := h
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, w₁, ha, hv, T, hL, hR, hw, hM⟩ := hhat
  obtain ⟨hMo, hb, hfb, hkb⟩ := occAux_data _ _ _ hocc
  obtain ⟨-, h2⟩ := hs'.2 j hjl' _ _ _ _ _ _ hocc
  have hword := TState.occ_word hocc
  have hA'' : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by rw [← hword]; exact hA'
  have hal : a.length = b.length := hC.root_length_eq hb ha (fracPower_core hfb)
    (fracPower_core (IsCompl.fracPower hv)) hkb
  have hcost := hC.cost_remainder ha hv T
  have hlen := hv.length
  rw [hal] at hcost hlen
  have hv' : (C.τ + 1) * a.length ≤ v'.length := by
    rw [hal]
    have e : (4 * C.τ + 1 + closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1)) * b.length =
        (4 * C.τ + 1) * b.length +
          closeCount C l' (s.run C (σ.erase j)) j * (2 * C.τ + 1) * b.length := by ring
    have e2 : (4 * C.τ + 1) * b.length = (C.τ + 1) * b.length + 3 * (C.τ * b.length) := by ring
    have e3 := Nat.mul_le_mul_right b.length hSτ
    omega
  have hfr : C.IsFrac (x₁ ++ v') := isFrac_infix hM.1 ⟨[], w₁, by rw [hw]; simp⟩
  rw [hw] at hŵ
  rw [hC.inverse_turn_maxOcc ha hA'' hv T hv' hL hR hfr hc' hŵ, hword]

end LXd

end Stb

end BurnsideOdd
