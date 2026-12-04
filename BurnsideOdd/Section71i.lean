import BurnsideOdd.Section71h

namespace BurnsideOdd

namespace S71c

open S71 S71b

section HatNb

variable {α : Type*} {C : RankCtx α}

theorem h71_take_app (l₁ l₂ : List α) (i : ℕ) : (l₁ ++ l₂).take (l₁.length + i) = l₁ ++ l₂.take i := by
  induction l₁ with
  | nil => simp
  | cons x t ih =>
    rw [List.cons_append, List.length_cons, show t.length + 1 + i = (t.length + i) + 1 by omega,
      List.take_succ_cons, ih, List.cons_append]

theorem h71_take_app' (l₁ l₂ : List α) {n : ℕ} (i : ℕ) (hn : l₁.length = n) :
    (l₁ ++ l₂).take (n + i) = l₁ ++ l₂.take i := by
  rw [← hn]; exact h71_take_app l₁ l₂ i

theorem h71_left_win (hC : C.Axioms)
    {pre₁ g₁ pre₂ g₂ kp Gp kw R₁ R₂ rest₁ rest₂ : List α}
    (d₁ : Stb.TurnData C pre₁ g₁ kp Gp rest₁) (d₂ : Stb.TurnData C pre₂ g₂ kp Gp rest₂)
    (hr₁ : rest₁ = kw ++ R₁) (hr₂ : rest₂ = kw ++ R₂)
    (hy : d₁.y = d₂.y)
    (hv₁ : (3 * C.S + 2 * C.τ + 3) * d₁.c.length ≤ d₁.v.length)
    (hv₂ : (3 * C.S + 2 * C.τ + 3) * d₂.c.length ≤ d₂.v.length)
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
    x₁ = x₂ ∧ ∃ (Y₁ Y₂ d N : List α), d ∈ C.Root ∧ C.Sep N ∧
      P₁ = Y₁ ++ (List.replicate C.τ d).flatten ++ (d ++ [] ++ N) ∧
      P₂ = Y₂ ++ (List.replicate C.τ d).flatten ++ (d ++ [] ++ N) := by
  obtain ⟨Q₁, xp₁, yp₁, Sd₁, c₁, v₁, L₁, D₁₁, D₂₁, D₃₁, v'₁, E₁₁, E₂₁, E₃₁, R'₁, H₁₁, H₂₁,
    hP_1, hS_1, hM_1, hc_1, hv_1, hk_1, T_1, hL_1, hR_1⟩ := d₁
  obtain ⟨Q₂, xp₂, yp₂, Sd₂, c₂, v₂, L₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, H₁₂, H₂₂,
    hP_2, hS_2, hM_2, hc_2, hv_2, hk_2, T_2, hL_2, hR_2⟩ := d₂
  simp only [Stb.TurnData.H] at hcan₁ hcan₂ hPx₁ hPx₂
  dsimp only at hy hv₁ hv₂ ho₁ ho₂
  subst hy
  rw [hr₁] at hS_1 hR_1 hcan₁
  rw [hr₂] at hS_2 hR_2 hcan₂
  have hcl : c₂.length = c₁.length := hC.root_length_eq hc_1 hc_2
    (RankCtx.fracPower_core hv_1.fracPower) (RankCtx.fracPower_core hv_2.fracPower) hk_1
  have hcpos := (hC.root_primitive c₁ hc_1).length_pos
  have hτ := hC.tau_pos hc_1
  have hwv₁ := hv_1.append_winv
  have hwv₂ := hv_2.append_winv
  have hfv₁ : FracPower (winv C.inv c₁) v₁ := ⟨C.n, List.IsPrefix.isInfix ⟨_, hwv₁⟩⟩
  obtain ⟨w₁, hw₁, hv₁e⟩ := hv_1
  obtain ⟨w₂, hw₂, hv₂e⟩ := hv_2
  set L₀ := (2 * C.S + 2 * C.τ + 2) * c₁.length with hL₀
  have hl₁ : w₁.length = v₁.length := by rw [hv₁e, winv_length]
  have hl₂ : w₂.length = v₂.length := by rw [hv₂e, winv_length]
  have e2 : (3 * C.S + 2 * C.τ + 3) * c₁.length = L₀ + C.S * c₁.length + c₁.length := by
    rw [hL₀]; ring
  rw [hcl] at hv₂
  have hk₁ : c₁.length ≤ kp.length := by
    have : c₁.length ≤ (C.τ + 1) * c₁.length := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have htake : w₁.take L₀ = w₂.take L₀ :=
    Stb.common_cont (X₁ := xp₁) (X₂ := xp₂) (K := kp ++ yp₁) hcpos hcl.symm
      (by simp only [List.length_append]; omega)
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
  obtain ⟨c'', hc'', hc''l, T₁, hTe⟩ := Stb.blocking hC hcinv hfT
    (by rw [hTl, hcinvl, hL₀]; exact Nat.mul_le_mul_right _ (by omega))
  rw [hcinvl] at hc''l
  have hT₁l : T₁.length = (2 * C.S + C.τ + 2) * c₁.length := by
    have h0 := congrArg List.length hTe
    rw [List.length_append, length_flatten_replicate, hc''l, hTl, hL₀] at h0
    have e3 : (2 * C.S + 2 * C.τ + 2) * c₁.length =
        C.τ * c₁.length + (2 * C.S + C.τ + 2) * c₁.length := by ring
    omega
  have hD₂₁ : D₂₁.length < C.S * c₁.length :=
    Stb.side_short hC hc_1 T_1.side_D₂ ⟨_, hwv₁⟩
      ⟨[], v'₁ ++ E₁₁, by rw [T_1.hv]; simp [List.append_assoc]⟩
  have hE₁₁ : E₁₁.length < C.S * c₁.length :=
    Stb.side_short hC hc_1 T_1.side_E₁ ⟨_, hwv₁⟩ ⟨D₂₁ ++ v'₁, [], by rw [T_1.hv]; simp⟩
  have hD₂₂ : D₂₂.length < C.S * c₁.length := by
    have h0 := Stb.side_short hC hc_2 T_2.side_D₂ ⟨_, hwv₂⟩
      ⟨[], v'₂ ++ E₁₂, by rw [T_2.hv]; simp [List.append_assoc]⟩
    rwa [hcl] at h0
  have hE₁₂ : E₁₂.length < C.S * c₁.length := by
    have h0 := Stb.side_short hC hc_2 T_2.side_E₁ ⟨_, hwv₂⟩ ⟨D₂₂ ++ v'₂, [], by rw [T_2.hv]; simp⟩
    rwa [hcl] at h0
  have hlv₁ : (winv C.inv (w₁.drop L₀)).length + L₀ = v₁.length := by
    have h0 := congrArg List.length hvT₁
    rw [List.length_append, hTl] at h0
    omega
  have hlv₂ : (winv C.inv (w₂.drop L₀)).length + L₀ = v₂.length := by
    have h0 := congrArg List.length hvT₂
    rw [List.length_append, hTl] at h0
    omega
  have eT : (2 * C.S + C.τ + 2) * c₁.length = C.S * c₁.length +
      (C.S + C.τ + 2) * c₁.length := by ring
  obtain ⟨V₁, U₁, -, hTU₁, hv'₁⟩ := Stb.split_mid (A := winv C.inv (w₁.drop L₀))
    (M := (List.replicate C.τ c'').flatten) (B := T₁) (D := D₂₁) (X := v'₁) (E := E₁₁)
    (by rw [List.append_assoc, ← hTe, ← hvT₁, T_1.hv]) (by omega) (by omega)
  obtain ⟨V₂, U₂, -, hTU₂, hv'₂⟩ := Stb.split_mid (A := winv C.inv (w₂.drop L₀))
    (M := (List.replicate C.τ c'').flatten) (B := T₁) (D := D₂₂) (X := v'₂) (E := E₁₂)
    (by rw [List.append_assoc, ← hTe, ← hvT₂, T_2.hv]) (by omega) (by omega)
  have hU₁l : (C.S + C.τ + 2) * c₁.length < U₁.length := by
    have h0 := congrArg List.length hTU₁
    rw [List.length_append] at h0
    omega
  have hU₂l : (C.S + C.τ + 2) * c₁.length < U₂.length := by
    have h0 := congrArg List.length hTU₂
    rw [List.length_append] at h0
    omega
  obtain ⟨bw', hbw', -, kbw, hkwe⟩ := Stb.blocking hC hbw hkw (by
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
    Stb.mid_determined hC hc'' hbw' g₁ g₂ (by rw [k₁, k₂, hEH])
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
  have e5 : (C.S + C.τ + 2) * c₁.length = C.S * c₁.length + (C.τ + 1) * c₁.length +
      c₁.length := by ring
  have hlen₁ : (pre₁ ++ H₁₁ ++ D₃₁ ++ V₁ ++ (List.replicate C.τ c'').flatten).length +
      (C.S * c₁.length + c₁.length) ≤ P₁.length := by
    rw [hL_1, hv'₁] at hpos₁
    simp only [List.length_append] at hpos₁ ⊢
    omega
  have hlen₂ : (pre₂ ++ H₁₂ ++ D₃₂ ++ V₂ ++ (List.replicate C.τ c'').flatten).length +
      (C.S * c₁.length + c₁.length) ≤ P₂.length := by
    rw [hL_2, hv'₂] at hpos₂
    simp only [List.length_append] at hpos₂ ⊢
    omega
  obtain ⟨M₀₁, hP₁e, hM₁e⟩ := Stb.prefix_split hPx₁' (by omega)
  obtain ⟨M₀₂, hP₂e, hM₂e⟩ := Stb.prefix_split hPx₂' (by omega)
  have hM₂' : C.MaxOcc ((pre₁ ++ H₁₁ ++ D₃₁ ++ V₁) ++ ((List.replicate C.τ c'').flatten ++ M₀₂))
      (x₂ ++ kw ++ y₂) S₂ := by
    have h0 : C.MaxOcc ((pre₂ ++ H₁₂ ++ D₃₂ ++ V₂) ++ ((List.replicate C.τ c'').flatten ++ M₀₂))
        (x₂ ++ kw ++ y₂) S₂ := by
      rw [hP₂e] at hM₂
      simpa [List.append_assoc] using hM₂
    exact h0.change_left (by simp [Stb.pow_ne_nil hC hc''])
  have hx : M₀₁ ++ x₁ = M₀₂ ++ x₂ := hM₁e.symm.trans (hMM.trans hM₂e)
  have exx : x₁ = x₂ := by
    refine hC.maxOcc_left_unique hM₁ hM₂' ?_ hbw hkw hkwl
    rw [hP₁e, List.append_assoc _ M₀₁ x₁, hx]
    simp [List.append_assoc]
  refine ⟨exx, ?_⟩
  have hMM' : M₀₁ = M₀₂ := by rw [exx] at hx; exact List.append_cancel_right hx
  have hM₀l : C.S * c₁.length + c₁.length ≤ M₀₁.length := by
    have h0 := congrArg List.length hP₁e
    simp only [List.length_append] at h0 hlen₁
    omega
  have hUM : M₀₁.take (c₁.length + C.S * c₁.length) =
      U₁.take (c₁.length + C.S * c₁.length) := by
    have h0 : (M₀₁ ++ x₁).take (c₁.length + C.S * c₁.length) =
        (U₁ ++ (E₃₁ ++ H₂₁)).take (c₁.length + C.S * c₁.length) := by
      rw [← hM₁e]; simp [List.append_assoc]
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at h0
    exact h0
  have hMsplit : M₀₁ = U₁.take c₁.length ++ M₀₁.drop c₁.length := by
    have h1 : M₀₁.take c₁.length = U₁.take c₁.length := by
      have h2 := congrArg (List.take c₁.length) hUM
      rwa [List.take_take, List.take_take, show min c₁.length (c₁.length + C.S * c₁.length) =
        c₁.length by omega] at h2
    rw [← h1, List.take_append_drop]
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, M₀₁ = U₁.take c₁.length ++ N₀ := ⟨_, hMsplit⟩
  have hUt : (U₁.take c₁.length).length = c₁.length := by rw [List.length_take]; omega
  have hNsep : N₀.take (C.S * c₁.length) = (U₁.drop c₁.length).take (C.S * c₁.length) := by
    rw [hN₀, h71_take_app' _ _ _ hUt, List.take_add] at hUM
    exact List.append_cancel_left hUM
  have hfU : FracPower (winv C.inv c₁) ((List.replicate C.τ c'').flatten ++ U₁) :=
    S71.fracPower_infix hfv₁ ⟨D₂₁ ++ V₁, E₁₁, by rw [T_1.hv, hv'₁]; simp [List.append_assoc]⟩
  obtain ⟨d, hd, hdl, hdw⟩ := h71_block_head hC hcinv hfU (by
    simp only [List.length_append]; rw [hcτl, hcinvl]
    have e6 : (C.τ + 1) * c₁.length = C.τ * c₁.length + c₁.length := by ring
    omega)
  rw [hcinvl, show (C.τ + 1) * c₁.length = C.τ * c₁.length + c₁.length by ring,
    h71_take_app' _ _ _ hcτl] at hdw
  refine ⟨pre₁ ++ H₁₁ ++ D₃₁ ++ V₁, pre₂ ++ H₁₂ ++ D₃₂ ++ V₂, d, N₀, hd, ?_, ?_, ?_⟩
  ·
    refine h71_sep_piece hcinv hfU (w := N₀.take (C.S * c₁.length)) ?_
      (List.take_prefix _ _).isInfix ?_
    · rw [hNsep]
      exact (((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix).trans
        ⟨(List.replicate C.τ c'').flatten, [], by simp⟩
    · rw [hNsep, List.length_take, List.length_drop, hcinvl]; omega
  · rw [hP₁e, hN₀]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate C.τ c'').flatten, hdw]
    simp [List.append_assoc]
  · rw [hP₂e, ← hMM', hN₀]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.replicate C.τ c'').flatten, hdw]
    simp [List.append_assoc]

theorem h71_right_dec {θ : ℕ} {A : List α} (hC : C.Axioms) (H : C.WordHyp θ A)
    {Pre X Post : List α} {N : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) {a q : ℕ} {ua uq : List α}
    (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq)
    (_o2' : OccAt C θ A (a + X.length) ua) (o3' : OccAt C θ A (q + X.length) uq) (haq : a < q)
    (hlo : Pre.length ≤ a) (hhi : q + X.length + uq.length ≤ Pre.length + N * X.length) :
    ∃ NR e, e ∈ C.Root ∧ C.Sep NR ∧
      A.drop (a + ua.length) = (NR ++ [] ++ e) ++ (List.replicate C.τ e).flatten ++
        A.drop (q + uq.length) ∧
      A.drop (a + X.length + ua.length) = (NR ++ [] ++ e) ++ (List.replicate C.τ e).flatten ++
        A.drop (q + X.length + uq.length) := by
  have hθ := H.θ_low
  obtain ⟨-, -, ba, hba, hfa, -, -⟩ := h71_occ_norm H o2
  obtain ⟨-, -, bq, hbq, hfq, hθq, -⟩ := h71_occ_norm H o3
  have hBq := (hC.root_primitive bq hbq).length_pos
  have ov2 := o2.overlap hC o3 haq hba hfa hbq hfq
  have m2 : (C.τ + 1) * min ba.length bq.length ≤ (C.τ + 1) * bq.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
  have tq : (2 * C.S + 3 * C.τ + 3) * bq.length ≤ uq.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθq
  have e2 : (2 * C.S + 3 * C.τ + 3) * bq.length = 2 * (C.S * bq.length) + 3 * (C.τ * bq.length)
      + 3 * bq.length := by ring
  have hτBq : (C.τ + 1) * bq.length = C.τ * bq.length + bq.length := by ring
  rw [e2] at tq
  have hAl := o3'.end_le
  obtain ⟨L₂, hL₂⟩ : ∃ L₂, L₂ = (C.τ + 1) * bq.length := ⟨_, rfl⟩
  rw [← hL₂] at hτBq m2
  obtain ⟨e, he, -, hew⟩ := h71_block_tail hC hbq hfq (by omega)
  rw [← hL₂] at hew
  have hwR : ∀ c, OccAt C θ A c uq →
      win A (c + (uq.length - L₂)) L₂ = e ++ (List.replicate C.τ e).flatten := by
    intro c oc
    have h := h71_win_win A (s := c) (i := uq.length - L₂) (l := L₂) (L := uq.length) (by omega)
    rw [oc.win] at h
    rw [← h, ← hew]
    unfold win
    exact List.take_of_length_le (by rw [List.length_drop]; omega)
  have hNR' : win A (a + X.length + ua.length)
      (q + X.length + (uq.length - L₂) - (a + X.length + ua.length)) =
      win A (a + ua.length) (q + (uq.length - L₂) - (a + ua.length)) := by
    rw [show a + X.length + ua.length = (a + ua.length) + X.length by omega,
      show q + X.length + (uq.length - L₂) - (a + ua.length + X.length) =
        q + (uq.length - L₂) - (a + ua.length) by omega]
    exact (h71_per_win hA (by omega) (by omega)).symm
  have hsepR : C.Sep (win A (a + ua.length) (q + (uq.length - L₂) - (a + ua.length))) := by
    refine h71_sep_piece hbq hfq
      (w := win A (q + (uq.length - L₂ - C.S * bq.length)) (C.S * bq.length)) ?_ ?_ ?_
    · rw [← h71_win_win A (s := q) (i := uq.length - L₂ - C.S * bq.length)
        (l := C.S * bq.length) (L := uq.length) (by omega), o3.win]
      exact h71_win_infix _ _ _
    · exact win_sub A (by omega) (by omega) (by omega)
    · rw [win_length (by omega)]
  have hDa : ∀ c c', OccAt C θ A c' uq → c' + (uq.length - L₂) = c + (c' + (uq.length - L₂) - c) →
      c' + uq.length ≤ A.length →
      A.drop c = (win A c (c' + (uq.length - L₂) - c) ++ [] ++ e) ++ (List.replicate C.τ e).flatten
        ++ A.drop (c' + uq.length) := by
    intro c c' oc hcc hcA
    have d1 := h71_drop_split A c (c' + (uq.length - L₂) - c)
    have d2 := h71_drop_split A (c' + (uq.length - L₂)) L₂
    rw [hwR c' oc, show c' + (uq.length - L₂) + L₂ = c' + uq.length by omega] at d2
    rw [← hcc, ← d2] at d1
    rw [← d1]
    simp [List.append_assoc]
  refine ⟨_, e, he, hsepR, hDa (a + ua.length) q o3 (by omega) (by omega), ?_⟩
  have h := hDa (a + X.length + ua.length) (q + X.length) o3' (by omega) (by omega)
  rw [hNR'] at h
  exact h

theorem h71_side_pa_shift {θ : ℕ} {A : List α} (hC : C.Axioms) (H : C.WordHyp θ A)
    (hSτ : C.S ≤ C.τ) {Pre X Post : List α} {N : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) {p a q : ℕ} {up ua uq : List α}
    (h1 : succOf p (TState.ofWord C θ A).labels = some a)
    (h2 : succOf a (TState.ofWord C θ A).labels = some q)
    (h3 : succOf (p + X.length) (TState.ofWord C θ A).labels = some (a + X.length))
    (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq)
    (o1' : OccAt C θ A (p + X.length) up) (o2' : OccAt C θ A (a + X.length) ua)
    (o3' : OccAt C θ A (q + X.length) uq)
    (hlo : Pre.length ≤ p) (hhi : q + X.length + uq.length ≤ Pre.length + N * X.length)
    {z z' : List α} {B B' : ℕ} (hz : (TState.ofWord C θ A).Side C [p, a] a z B)
    (hz' : (TState.ofWord C θ A).Side C [p + X.length, a + X.length] (a + X.length) z' B') :
    z = z' := by
  have hs := TState.ofWord_invG hC H
  obtain ⟨-, -, b, hb, hfb, hθb, hμb⟩ := h71_occ_norm H o2
  have hθ := H.θ_low
  have hBb := (hC.root_primitive b hb).length_pos
  have hlt := h71_lt_of_succ hC H h1
  have laq := h71_lt_of_succ hC H h2
  have hend := o1.lt_end hC (by have := θ_ge H; omega) o2 hlt
  have hend2 := o2.lt_end hC (by have := θ_ge H; omega) o3 laq
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e2 : (2 * C.S + 3 * C.τ + 3) * b.length = 2 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 3 * b.length := by ring
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + C.τ * b.length +
      b.length := by ring
  have e4 : (4 * C.S + 3 * C.τ + 4) * b.length = 4 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 4 * b.length := by ring
  rw [e4] at hμb
  obtain ⟨d₁, hv₁, hcan₁, hx₁, hy₁, hP₁, hS₁, hd₁⟩ :=
    h71_left_one hC H hSτ o1 o2 hlt hb hfb hθb rfl
  have hG : win A (p + up.length) (a + (ua.length - (C.τ + 1) * b.length) - (p + up.length)) =
      win A (p + X.length + up.length)
        (a + X.length + (ua.length - (C.τ + 1) * b.length) - (p + X.length + up.length)) := by
    rw [show p + X.length + up.length = (p + up.length) + X.length by omega,
      show a + X.length + (ua.length - (C.τ + 1) * b.length) - (p + up.length + X.length) =
        a + (ua.length - (C.τ + 1) * b.length) - (p + up.length) by omega]
    exact h71_per_win hA (by omega) (by omega)
  obtain ⟨d₂, hv₂, hcan₂, hx₂, hy₂, hP₂, hS₂, hd₂⟩ :=
    h71_left_one hC H hSτ o1' o2' (by omega) hb hfb hθb hG
  have hap : a ≠ p := by omega
  have hap' : a + X.length ≠ p + X.length := by omega
  have er : [p, a].erase a = [p] := by
    have : (p == a) = false := by simp; omega
    simp [this]
  have er' : [p + X.length, a + X.length].erase (a + X.length) = [p + X.length] := by
    have : (p + X.length == a + X.length) = false := by simp; omega
    simp [this]
  rw [TState.side_of_mem (by simp), er] at hz
  rw [TState.side_of_mem (by simp), er'] at hz'
  obtain ⟨P₁, xa, ka, ya, Sa, ba', Pz, Sz, ho₁, hh₁, -⟩ := hz
  obtain ⟨P₂, xb, kb, yb, Sb, bb', Pz', Sz', ho₂, hh₂, -⟩ := hz'
  have hrun : ∀ c, (TState.ofWord C θ A).run C [c] = (TState.ofWord C θ A).step C c :=
    fun c => rfl
  rw [hrun] at ho₁ ho₂
  obtain ⟨x₁, hM₁, hPx₁, hov₁, hxk₁, hSa⟩ :=
    h71_occ_p_form hC H h1 o1 o2 hb hfb hθb d₁ hx₁ hy₁ hP₁ hS₁ hd₁ ho₁
  obtain ⟨x₂, hM₂, hPx₂, hov₂, hxk₂, hSb⟩ :=
    h71_occ_p_form hC H h3 o1' o2' hb hfb hθb d₂ hx₂ hy₂ hP₂ hS₂ hd₂ ho₂
  have hfkw : FracPower b (ua.drop (ua.length - (C.τ + 1) * b.length)) := S71.fracPower_infix hfb (List.drop_suffix _ _).isInfix
  have hkwl : (C.τ + 1) * b.length ≤ (ua.drop (ua.length - (C.τ + 1) * b.length)).length := by rw [List.length_drop]; omega
  obtain ⟨exx, Y₁, Y₂, dd, Nn, hdd, hsepN, hPe₁, hPe₂⟩ :=
    h71_left_win hC d₁ d₂ (R₁ := A.drop (a + ua.length)) (R₂ := A.drop (a + X.length + ua.length))
      rfl rfl (by rw [hy₁, hy₂]) hv₁ hv₂ hcan₁ hcan₂ hb hfkw hkwl hM₁ hM₂ hPx₁ hPx₂ hov₁ hov₂
  subst exx
  obtain ⟨NR, e, he, hsepR, hR1, hR2⟩ :=
    h71_right_dec hC H hA o2 o3 o2' o3' laq (by omega) hhi
  obtain ⟨P', x', hM', hPx', hxl', -⟩ := hd₁
  have exx' := hC.maxOcc_left_unique hM₁ hM' (hPx₁.trans hPx'.symm) hb hfkw hkwl
  rw [List.append_nil] at hM₁ hM₂
  obtain ⟨b'', hb'', hfb''⟩ := hM₁.1
  have hbl : b''.length = b.length :=
    hC.root_length_eq hb hb'' hfkw (S71.fracPower_infix hfb'' ⟨x₁, [], by simp⟩) hkwl
  have hul : (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))).length = x₁.length + (C.τ + 1) * b.length := by
    rw [List.length_append, List.length_drop]; omega
  have hu1 : (C.τ + 1) * b''.length ≤ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))).length := by rw [hbl, hul]; omega
  have hu2 : (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))).length + (2 * C.S + C.τ + 1) * b''.length ≤ C.n * b''.length := by
    rw [hbl, hul, e3]; rw [exx'] at ⊢; omega
  have hu3 : (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))).length +
      2 * (C.τ * b''.length) ≤ C.n * b''.length := by
    rw [hbl, hul, exx']; omega
  have hW₁ : P₁ ++ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) ++ A.drop (a + ua.length) ∈ C.Can := by
    rw [← hxk₁, ← hSa, ← TState.occ_word ho₁]
    exact (TState.invG_step hC H.S_pos H.S_le H.τ_le p _ hs).1
  have hW₂ : P₂ ++ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) ++ A.drop (a + X.length + ua.length) ∈ C.Can := by
    rw [← hxk₂, ← hSb, ← TState.occ_word ho₂]
    exact (TState.invG_step hC H.S_pos H.S_le H.τ_le (p + X.length) _ hs).1
  have hWm : P₂ ++ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) ++ A.drop (a + ua.length) ∈ C.Can := by
    have g1 : Y₂ ++ (List.replicate C.τ dd).flatten ++
        ((dd ++ [] ++ Nn) ++ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) ++ A.drop (a + X.length + ua.length)) ∈ C.Can := by
      rw [hPe₂] at hW₂; simpa [List.append_assoc] using hW₂
    have g2 : Y₁ ++ (List.replicate C.τ dd).flatten ++
        ((dd ++ [] ++ Nn) ++ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) ++ A.drop (a + ua.length)) ∈ C.Can := by
      rw [hPe₁] at hW₁; simpa [List.append_assoc] using hW₁
    have g3 := hC.ih_11 dd hdd _ _ _ _ C.τ le_rfl g1 g2
    rw [hPe₂]; simpa [List.append_assoc] using g3
  have heq : e ≠ [] := fun h => by
    have := (hC.root_primitive e he).length_pos; rw [h] at this; simp at this
  have hMm : C.MaxOcc P₂ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) (A.drop (a + ua.length)) := by
    rw [hR2] at hM₂
    rw [hR1]
    have h0 : C.MaxOcc P₂ (x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) ((NR ++ [] ++ e) ++
        ((List.replicate C.τ e).flatten ++ A.drop (q + X.length + uq.length))) := by
      simpa [List.append_assoc] using hM₂
    have h1' := h0.change_right (Q := (List.replicate C.τ e).flatten ++ A.drop (q + uq.length))
      (by simp [heq])
    simpa [List.append_assoc] using h1'
  obtain ⟨Pm, wm, Sm, hm⟩ := hC.hatOcc_exists hWm hMm hb'' hfb'' hu1 hu3
  rw [hxk₁, hSa] at hh₁
  rw [hxk₂, hSb] at hh₂
  have hl := hC.hat_local_left H.S_le hdd hsepN (Z₁ := Y₁) (Z₂ := Y₂) (M₀ := [])
    (u := x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length))) (R := A.drop (a + ua.length)) (b := b'')
    (by rw [← hPe₁]; exact hW₁) (by rw [← hPe₁]; exact hM₁) hb'' hfb'' hu1 hu2
    (by rw [← hPe₁]; exact hh₁) (by rw [← hPe₂]; exact hm)
  have hr := hC.hat_local_right H.S_le he hsepR (L := P₂) (M₀ := []) (u := x₁ ++ (ua.drop (ua.length - (C.τ + 1) * b.length)))
    (Z₁ := A.drop (q + uq.length)) (Z₂ := A.drop (q + X.length + uq.length)) (b := b'')
    (by rw [← hR1]; exact hWm) (by rw [← hR1]; exact hMm) hb'' hfb'' hu1 hu2
    (by rw [← hR1]; exact hm) (by rw [← hR2]; exact hh₂)
  rw [hr, hl]

theorem h71_suffix_eq {l₁ l₂ l₃ l₄ : List α} (h : l₁ ++ l₂ = l₃ ++ l₄) {m : ℕ}
    (h2 : m ≤ l₂.length) (h4 : m ≤ l₄.length) :
    l₂.drop (l₂.length - m) = l₄.drop (l₄.length - m) := by
  have e : ∀ (a c : List α), m ≤ c.length →
      (a ++ c).drop ((a ++ c).length - m) = c.drop (c.length - m) := by
    intro a c hc
    rw [List.length_append, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1
    omega
  rw [← e l₁ l₂ h2, ← e l₃ l₄ h4, h]

theorem h71_right_win (hC : C.Axioms)
    {PW₁ PW₂ kw Gw kq G₁ G₂ R₁ R₂ pre₁ pre₂ g₁ g₂ : List α}
    (d₁ : Stb.TurnData C pre₁ g₁ kq G₁ R₁) (d₂ : Stb.TurnData C pre₂ g₂ kq G₂ R₂)
    (hp₁ : pre₁ = PW₁ ++ kw) (hp₂ : pre₂ = PW₂ ++ kw) (hg₁ : g₁ = Gw) (hg₂ : g₂ = Gw)
    (hx : d₁.x = d₂.x)
    (hv₁ : (3 * C.S + 2 * C.τ + 3) * d₁.c.length ≤ d₁.v.length)
    (hv₂ : (3 * C.S + 2 * C.τ + 3) * d₂.c.length ≤ d₂.v.length)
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
    y₁ = y₂ ∧ ∃ (N d Z₁ Z₂ : List α), d ∈ C.Root ∧ C.Sep N ∧
      S₁ = (N ++ [] ++ d) ++ (List.replicate C.τ d).flatten ++ Z₁ ∧
      S₂ = (N ++ [] ++ d) ++ (List.replicate C.τ d).flatten ++ Z₂ := by
  obtain ⟨Q₁, xq₁, yq₁, Sd₁, c₁, v₁, L₁, D₁₁, D₂₁, D₃₁, v'₁, E₁₁, E₂₁, E₃₁, R'₁, H₁₁, H₂₁,
    hP_1, hS_1, hM_1, hc_1, hv_1, hk_1, T_1, hL_1, hR_1⟩ := d₁
  obtain ⟨Q₂, xq₂, yq₂, Sd₂, c₂, v₂, L₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, H₁₂, H₂₂,
    hP_2, hS_2, hM_2, hc_2, hv_2, hk_2, T_2, hL_2, hR_2⟩ := d₂
  simp only [Stb.TurnData.H] at hcan₁ hcan₂ hyS₁ hyS₂
  dsimp only at hx hv₁ hv₂ ho₁ ho₂
  subst hx
  rw [hp₁, hg₁] at hP_1
  rw [hp₁] at hL_1 hcan₁
  rw [hp₂, hg₂] at hP_2
  rw [hp₂] at hL_2 hcan₂
  have hcpos := (hC.root_primitive c₁ hc_1).length_pos
  have hτ := hC.tau_pos hc_1
  have hwv₁ := hv_1.append_winv
  have hwv₂ := hv_2.append_winv
  obtain ⟨w₁, hw₁, hv₁e⟩ := hv_1
  obtain ⟨w₂, hw₂, hv₂e⟩ := hv_2
  have hcc : c₂ = c₁ := by
    have h0 := hC.rotate_eq_of_common (X := []) (Y := []) (u'' := xq₁ ++ kq) hc_1 hc_2
      ⟨yq₁ ++ w₁, by rw [← hw₁]; simp [List.append_assoc]⟩
      ⟨yq₂ ++ w₂, by rw [← hw₂]; simp [List.append_assoc]⟩
      (by simp only [List.length_append]; omega)
    simpa using h0
  subst hcc
  set L₀ := (2 * C.S + 2 * C.τ + 2) * c₂.length with hL₀
  have hl₁ : w₁.length = v₁.length := by rw [hv₁e, winv_length]
  have hl₂ : w₂.length = v₂.length := by rw [hv₂e, winv_length]
  have e2 : (3 * C.S + 2 * C.τ + 3) * c₂.length = L₀ + C.S * c₂.length + c₂.length := by
    rw [hL₀]; ring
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
  set m₁ := (2 * C.S + C.τ + 2) * c₂.length with hm₁
  have hfT2 : FracPower (winv C.inv c₂) (T.drop m₁) :=
    ⟨C.n, ⟨T.take m₁, winv C.inv (w₁.take (w₁.length - L₀)) ++ winv C.inv (xq₁ ++ kq ++ yq₁),
      by rw [← hwv₁, hvT₁, ← List.append_assoc, List.take_append_drop]⟩⟩
  have hT2l : (T.drop m₁).length = C.τ * c₂.length := by
    rw [List.length_drop, hTl, hL₀, hm₁]
    have e3 : (2 * C.S + 2 * C.τ + 2) * c₂.length =
        C.τ * c₂.length + (2 * C.S + C.τ + 2) * c₂.length := by ring
    omega
  obtain ⟨c'', hc'', hc''l, kb, hkb⟩ := Stb.blocking hC hcinv hfT2 (by rw [hT2l, hcinvl])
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
    have : (2 * C.S + C.τ + 2) * c₂.length ≤ (2 * C.S + 2 * C.τ + 2) * c₂.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hD₂₁ : D₂₁.length < C.S * c₂.length :=
    Stb.side_short hC hc_1 T_1.side_D₂ ⟨_, hwv₁⟩
      ⟨[], v'₁ ++ E₁₁, by rw [T_1.hv]; simp [List.append_assoc]⟩
  have hE₁₁ : E₁₁.length < C.S * c₂.length :=
    Stb.side_short hC hc_1 T_1.side_E₁ ⟨_, hwv₁⟩ ⟨D₂₁ ++ v'₁, [], by rw [T_1.hv]; simp⟩
  have hD₂₂ : D₂₂.length < C.S * c₂.length :=
    Stb.side_short hC hc_2 T_2.side_D₂ ⟨_, hwv₂⟩
      ⟨[], v'₂ ++ E₁₂, by rw [T_2.hv]; simp [List.append_assoc]⟩
  have hE₁₂ : E₁₂.length < C.S * c₂.length :=
    Stb.side_short hC hc_2 T_2.side_E₁ ⟨_, hwv₂⟩ ⟨D₂₂ ++ v'₂, [], by rw [T_2.hv]; simp⟩
  have hlv₁ : L₀ + (winv C.inv (w₁.take (w₁.length - L₀))).length = v₁.length := by
    have h0 := congrArg List.length hvT₁
    rw [List.length_append, hTl] at h0
    omega
  have hlv₂ : L₀ + (winv C.inv (w₂.take (w₂.length - L₀))).length = v₂.length := by
    have h0 := congrArg List.length hvT₂
    rw [List.length_append, hTl] at h0
    omega
  have eT : (2 * C.S + C.τ + 2) * c₂.length = C.S * c₂.length +
      (C.S + C.τ + 2) * c₂.length := by ring
  obtain ⟨U₁, V₁, hTU₁, -, hv'₁⟩ := Stb.split_mid (A := T.take m₁)
    (M := (List.replicate C.τ c'').flatten) (B := winv C.inv (w₁.take (w₁.length - L₀)))
    (D := D₂₁) (X := v'₁) (E := E₁₁)
    (by rw [← hTe, ← hvT₁, T_1.hv]) (by omega) (by omega)
  obtain ⟨U₂, V₂, hTU₂, -, hv'₂⟩ := Stb.split_mid (A := T.take m₁)
    (M := (List.replicate C.τ c'').flatten) (B := winv C.inv (w₂.take (w₂.length - L₀)))
    (D := D₂₂) (X := v'₂) (E := E₁₂)
    (by rw [← hTe, ← hvT₂, T_2.hv]) (by omega) (by omega)
  have hU₁l : (C.S + C.τ + 2) * c₂.length < U₁.length := by
    have h0 := congrArg List.length hTU₁
    rw [List.length_append, hT₁l] at h0
    omega
  have hU₂l : (C.S + C.τ + 2) * c₂.length < U₂.length := by
    have h0 := congrArg List.length hTU₂
    rw [List.length_append, hT₁l] at h0
    omega
  obtain ⟨bw', hbw', -, kbw, hkwe⟩ := Stb.blocking hC hbw hkw (by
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
    Stb.mid_determined hC hbw' hc'' g₁ g₂ (by rw [k₁, k₂, hHD])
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
  have e5 : (C.S + C.τ + 2) * c₂.length = C.S * c₂.length + (C.τ + 1) * c₂.length +
      c₂.length := by ring
  have hlen₁ : y₁.length + (C.S * c₂.length + c₂.length) ≤ (H₁₁ ++ D₃₁ ++ U₁).length := by
    rw [hL_1, hPx₁] at hpos₁
    simp only [List.length_append] at hpos₁ ⊢
    omega
  have hlen₂ : y₂.length + (C.S * c₂.length + c₂.length) ≤ (H₁₂ ++ D₃₂ ++ U₂).length := by
    rw [hL_2, hPx₂] at hpos₂
    simp only [List.length_append] at hpos₂ ⊢
    omega
  obtain ⟨N₁, hN₁, hS₁e⟩ := Stb.suffix_split hyS₁' (by omega)
  obtain ⟨N₂, hN₂, hS₂e⟩ := Stb.suffix_split hyS₂' (by omega)
  have hM₂' : C.MaxOcc P₂ (x₂ ++ kw ++ y₂)
      ((N₂ ++ (List.replicate C.τ c'').flatten) ++ (V₁ ++ E₃₁ ++ H₂₁ ++ R₁)) := by
    have h0 : C.MaxOcc P₂ (x₂ ++ kw ++ y₂)
        ((N₂ ++ (List.replicate C.τ c'').flatten) ++ (V₂ ++ E₃₂ ++ H₂₂ ++ R₂)) := by
      rw [hS₂e] at hM₂
      simpa [List.append_assoc] using hM₂
    exact h0.change_right (by simp [Stb.pow_ne_nil hC hc''])
  have hy : y₁ ++ N₁ = y₂ ++ N₂ := by
    rw [← hN₁, ← hN₂]
    have h0 := hMM
    simp only [List.append_assoc] at h0
    have h1 := List.append_cancel_left h0
    simpa [List.append_assoc] using h1
  have eyy : y₁ = y₂ := by
    refine hC.maxOcc_right_unique hM₁ hM₂' ?_ hbw hkw hkwl
    rw [hS₁e, ← List.append_assoc, hy]
    simp [List.append_assoc]
  refine ⟨eyy, ?_⟩
  have hNN : N₁ = N₂ := by rw [eyy] at hy; exact List.append_cancel_left hy
  have hN₁l : C.S * c₂.length + c₂.length ≤ N₁.length := by
    have h0 := congrArg List.length hN₁
    simp only [List.length_append] at h0 hlen₁
    omega
  have hsuf : ∀ m, m ≤ N₁.length → m ≤ U₁.length →
      N₁.drop (N₁.length - m) = U₁.drop (U₁.length - m) := by
    intro m h1 h2
    have h0 : (H₁₁ ++ D₃₁) ++ U₁ = y₁ ++ N₁ := by rw [hN₁]
    exact (h71_suffix_eq h0 h2 h1).symm
  have hfv₁ : FracPower (winv C.inv c₂) v₁ := ⟨C.n, List.IsPrefix.isInfix ⟨_, hwv₁⟩⟩
  have hfU : FracPower (winv C.inv c₂) (U₁ ++ (List.replicate C.τ c'').flatten) :=
    S71.fracPower_infix hfv₁ ⟨D₂₁, V₁ ++ E₁₁, by rw [T_1.hv, hv'₁]; simp [List.append_assoc]⟩
  have hcτl : (List.replicate C.τ c'').flatten.length = C.τ * c₂.length := by
    rw [length_flatten_replicate, hc''l]
  obtain ⟨d, hd, hdl, hdw⟩ := h71_block_tail hC hcinv hfU (by
    rw [List.length_append, hcτl, hcinvl]
    have e6 : (C.τ + 1) * c₂.length = C.τ * c₂.length + c₂.length := by ring
    omega)
  rw [hcinvl, List.length_append, hcτl,
    show U₁.length + C.τ * c₂.length - (C.τ + 1) * c₂.length = U₁.length - c₂.length by
      have e6 : (C.τ + 1) * c₂.length = C.τ * c₂.length + c₂.length := by ring
      omega,
    List.drop_append_of_le_length (by omega)] at hdw
  rw [hcinvl] at hdl
  obtain ⟨hd0, hdτ⟩ := List.append_inj hdw (by rw [List.length_drop, hdl]; omega)
  have hlast : N₁.drop (N₁.length - c₂.length) = d := by
    rw [hsuf _ (by omega) (by omega), hd0]
  have hNsplit : N₁ = N₁.take (N₁.length - c₂.length) ++ d := by
    rw [← hlast, List.take_append_drop]
  refine ⟨N₁.take (N₁.length - c₂.length), d, V₁ ++ E₃₁ ++ H₂₁ ++ R₁,
    V₂ ++ E₃₂ ++ H₂₂ ++ R₂, hd, ?_, ?_, ?_⟩
  ·
    refine h71_sep_piece hcinv hfU
      (w := win N₁ (N₁.length - (C.S * c₂.length + c₂.length)) (C.S * c₂.length)) ?_ ?_ ?_
    · have hw : win N₁ (N₁.length - (C.S * c₂.length + c₂.length)) (C.S * c₂.length) =
          (U₁.drop (U₁.length - (C.S * c₂.length + c₂.length))).take (C.S * c₂.length) := by
        unfold win; rw [hsuf _ hN₁l (by omega)]
      rw [hw]
      exact ((((List.take_prefix _ _).isInfix).trans (List.drop_suffix _ _).isInfix).trans
        ⟨[], (List.replicate C.τ c'').flatten, by simp⟩)
    · have : N₁.take (N₁.length - c₂.length) = win N₁ 0 (N₁.length - c₂.length) := by
        simp [win]
      rw [this]
      exact win_sub N₁ (Nat.zero_le _) (by omega) (by omega)
    · rw [win_length (by omega), hcinvl]
  · rw [hS₁e, ← hdτ]
    conv_lhs => rw [hNsplit]
    simp [List.append_assoc]
  · rw [hS₂e, ← hNN, ← hdτ]
    conv_lhs => rw [hNsplit]
    simp [List.append_assoc]

theorem h71_left_dec {θ : ℕ} {A : List α} (hC : C.Axioms) (H : C.WordHyp θ A)
    {Pre X Post : List α} {N : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) {p a : ℕ} {up ua : List α}
    (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua)
    (o1' : OccAt C θ A (p + X.length) up) (hpa : p < a)
    (hlo : Pre.length ≤ p) (hhi : a + X.length ≤ Pre.length + N * X.length)
    (hAl : a + X.length ≤ A.length) :
    ∃ Nl d, d ∈ C.Root ∧ C.Sep Nl ∧
      A.take a = A.take p ++ (List.replicate C.τ d).flatten ++ (d ++ [] ++ Nl) ∧
      A.take (a + X.length) = A.take (p + X.length) ++ (List.replicate C.τ d).flatten ++
        (d ++ [] ++ Nl) := by
  have hθ := H.θ_low
  obtain ⟨-, -, bp, hbp, hfp, hθp, -⟩ := h71_occ_norm H o1
  obtain ⟨-, -, ba, hba, hfa, -, -⟩ := h71_occ_norm H o2
  have hBp := (hC.root_primitive bp hbp).length_pos
  have ov1 := o1.overlap hC o2 hpa hbp hfp hba hfa
  have m1 : (C.τ + 1) * min bp.length ba.length ≤ (C.τ + 1) * bp.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  have tp : (2 * C.S + 3 * C.τ + 3) * bp.length ≤ up.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθp
  have e2 : (2 * C.S + 3 * C.τ + 3) * bp.length = 2 * (C.S * bp.length) + 3 * (C.τ * bp.length)
      + 3 * bp.length := by ring
  have hτB : (C.τ + 1) * bp.length = C.τ * bp.length + bp.length := by ring
  rw [e2] at tp
  obtain ⟨L₁, hL₁⟩ : ∃ L₁, L₁ = (C.τ + 1) * bp.length := ⟨_, rfl⟩
  obtain ⟨d, hd, -, hdw⟩ := h71_block_head hC hbp hfp (by omega)
  rw [← hL₁] at hdw hτB m1
  have hwL : ∀ c, OccAt C θ A c up → win A c L₁ = (List.replicate C.τ d).flatten ++ d := by
    intro c oc
    have h := h71_win_win A (s := c) (i := 0) (l := L₁) (L := up.length) (by omega)
    rw [oc.win, Nat.add_zero] at h
    rw [← h, ← hdw]
    simp only [win, List.drop_zero]
  have hN₀' : win A (p + X.length + L₁) (a + X.length - (p + X.length + L₁)) =
      win A (p + L₁) (a - (p + L₁)) := by
    rw [show p + X.length + L₁ = (p + L₁) + X.length by omega,
      show a + X.length - (p + L₁ + X.length) = a - (p + L₁) by omega]
    exact (h71_per_win hA (by omega) (by omega)).symm
  have hsepN : C.Sep (win A (p + L₁) (a - (p + L₁))) := by
    refine h71_sep_piece hbp hfp (w := win A (p + L₁) (C.S * bp.length)) ?_ ?_ ?_
    · rw [← h71_win_win A (s := p) (i := L₁) (l := C.S * bp.length) (L := up.length) (by omega),
        o1.win]
      exact h71_win_infix _ _ _
    · exact win_sub A le_rfl (by omega) (by omega)
    · rw [win_length (by omega)]
  have hTa : ∀ c c', OccAt C θ A c up → c' = c + L₁ + (c' - (c + L₁)) →
      A.take c' = A.take c ++ (List.replicate C.τ d).flatten ++
        (d ++ [] ++ win A (c + L₁) (c' - (c + L₁))) := by
    intro c c' oc hc'
    have t1 := take_win A c L₁
    have t2 := take_win A (c + L₁) (c' - (c + L₁))
    rw [← hc'] at t2
    rw [hwL c oc] at t1
    rw [← t2, ← t1]
    simp [List.append_assoc]
  refine ⟨_, d, hd, hsepN, hTa p a o1 (by omega), ?_⟩
  have h := hTa (p + X.length) (a + X.length) o1' (by omega)
  rw [hN₀'] at h
  exact h

theorem h71_side_aq_shift {θ : ℕ} {A : List α} (hC : C.Axioms) (H : C.WordHyp θ A)
    (hSτ : C.S ≤ C.τ) {Pre X Post : List α} {N : ℕ}
    (hA : A = Pre ++ (List.replicate N X).flatten ++ Post) {p a q : ℕ} {up ua uq : List α}
    (h1 : succOf p (TState.ofWord C θ A).labels = some a)
    (h2 : succOf a (TState.ofWord C θ A).labels = some q)
    (h4 : succOf (a + X.length) (TState.ofWord C θ A).labels = some (q + X.length))
    (o1 : OccAt C θ A p up) (o2 : OccAt C θ A a ua) (o3 : OccAt C θ A q uq)
    (o1' : OccAt C θ A (p + X.length) up) (o2' : OccAt C θ A (a + X.length) ua)
    (o3' : OccAt C θ A (q + X.length) uq)
    (hlo : Pre.length ≤ p) (hhi : q + X.length + uq.length ≤ Pre.length + N * X.length)
    {z z' : List α} {B B' : ℕ} (hz : (TState.ofWord C θ A).Side C [a, q] a z B)
    (hz' : (TState.ofWord C θ A).Side C [a + X.length, q + X.length] (a + X.length) z' B') :
    z = z' := by
  have hs := TState.ofWord_invG hC H
  obtain ⟨-, -, b, hb, hfb, hθb, hμb⟩ := h71_occ_norm H o2
  have hθ := H.θ_low
  have hBb := (hC.root_primitive b hb).length_pos
  have hlt := h71_lt_of_succ hC H h1
  have laq := h71_lt_of_succ hC H h2
  have hend2 := o2.lt_end hC (by have := θ_ge H; omega) o3 laq
  have tb : (2 * C.S + 3 * C.τ + 3) * b.length ≤ ua.length :=
    le_trans (Nat.mul_le_mul_right _ hθ) hθb
  have e2 : (2 * C.S + 3 * C.τ + 3) * b.length = 2 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 3 * b.length := by ring
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length = 2 * (C.S * b.length) + C.τ * b.length +
      b.length := by ring
  have e4 : (4 * C.S + 3 * C.τ + 4) * b.length = 4 * (C.S * b.length) + 3 * (C.τ * b.length)
      + 4 * b.length := by ring
  rw [e4] at hμb
  obtain ⟨-, -, bq, hbq, hfq, -, -⟩ := h71_occ_norm H o3
  have ov2 := o2.overlap hC o3 laq hb hfb hbq hfq
  have m2 : (C.τ + 1) * min b.length bq.length ≤ (C.τ + 1) * b.length :=
    Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  obtain ⟨d₁, hv₁, hcan₁, hx₁, hy₁, hP₁, hS₁, hd₁⟩ := h71_right_one hC H hSτ o2 o3 laq hb hfb hθb
  obtain ⟨d₂, hv₂, hcan₂, hx₂, hy₂, hP₂, hS₂, hd₂⟩ :=
    h71_right_one hC H hSτ o2' o3' (by omega) hb hfb hθb
  have hG : win A (a + X.length + (C.τ + 1) * b.length)
      (q + X.length - (a + X.length + (C.τ + 1) * b.length)) =
      win A (a + (C.τ + 1) * b.length) (q - (a + (C.τ + 1) * b.length)) := by
    rw [show a + X.length + (C.τ + 1) * b.length = (a + (C.τ + 1) * b.length) + X.length by omega,
      show q + X.length - (a + (C.τ + 1) * b.length + X.length) =
        q - (a + (C.τ + 1) * b.length) by omega]
    exact (h71_per_win hA (by omega) (by omega)).symm
  have hqa : a ≠ q := by omega
  have er : [a, q].erase a = [q] := by simp
  have er' : [a + X.length, q + X.length].erase (a + X.length) = [q + X.length] := by simp
  rw [TState.side_of_mem (by simp), er] at hz
  rw [TState.side_of_mem (by simp), er'] at hz'
  obtain ⟨P₁, xa, ka, ya, Sa, ba', Pz, Sz, ho₁, hh₁, -⟩ := hz
  obtain ⟨P₂, xb, kb, yb, Sb, bb', Pz', Sz', ho₂, hh₂, -⟩ := hz'
  have hrun : ∀ c, (TState.ofWord C θ A).run C [c] = (TState.ofWord C θ A).step C c :=
    fun c => rfl
  rw [hrun] at ho₁ ho₂
  obtain ⟨y₁, hPa, hM₁, hyS₁, hov₁, hxk₁⟩ :=
    h71_occ_q_form hC H h2 o2 o3 hb hfb hθb d₁ hx₁ hy₁ hP₁ hS₁ hd₁ ho₁
  obtain ⟨y₂, hPb, hM₂, hyS₂, hov₂, hxk₂⟩ :=
    h71_occ_q_form hC H h4 o2' o3' hb hfb hθb d₂ hx₂ hy₂ hP₂ hS₂ hd₂ ho₂
  have hfkw : FracPower b (ua.take ((C.τ + 1) * b.length)) :=
    S71.fracPower_infix hfb (List.take_prefix _ _).isInfix
  have hkwl : (C.τ + 1) * b.length ≤ (ua.take ((C.τ + 1) * b.length)).length := by
    rw [List.length_take]; omega
  obtain ⟨eyy, Nn, dd, Z₁, Z₂, hdd, hsepN, hS₁e, hS₂e⟩ :=
    h71_right_win hC d₁ d₂ (PW₁ := A.take a) (PW₂ := A.take (a + X.length))
      (Gw := win A (a + (C.τ + 1) * b.length) (q - (a + (C.τ + 1) * b.length))) rfl rfl rfl hG
      (by rw [hx₁, hx₂]) hv₁ hv₂ hcan₁ hcan₂ hb hfkw hkwl hM₁ hM₂ (by simp) (by simp) hyS₁ hyS₂
      (by simpa [List.append_assoc] using hov₁) (by simpa [List.append_assoc] using hov₂)
  subst eyy
  obtain ⟨Nl, dl, hdl, hsepL, hL1, hL2⟩ :=
    h71_left_dec hC H hA o1 o2 o1' hlt (by omega) (by omega) (by have := o3'.end_le; omega)
  obtain ⟨y', S', hM', hyS', hyl', -⟩ := hd₁
  have eyy' := hC.maxOcc_right_unique hM₁ hM' (hyS₁.trans hyS'.symm) hb hfkw hkwl
  rw [List.nil_append] at hM₁ hM₂
  obtain ⟨b'', hb'', hfb''⟩ := hM₁.1
  have hbl : b''.length = b.length :=
    hC.root_length_eq hb hb'' hfkw (S71.fracPower_infix hfb'' ⟨[], y₁, by simp⟩) hkwl
  have hul : (ua.take ((C.τ + 1) * b.length) ++ y₁).length = (C.τ + 1) * b.length + y₁.length := by
    rw [List.length_append, List.length_take]; omega
  have hu1 : (C.τ + 1) * b''.length ≤ (ua.take ((C.τ + 1) * b.length) ++ y₁).length := by
    rw [hbl, hul]; omega
  have hu2 : (ua.take ((C.τ + 1) * b.length) ++ y₁).length + (2 * C.S + C.τ + 1) * b''.length ≤
      C.n * b''.length := by
    rw [hbl, hul, e3, eyy']; omega
  have hu3 : (ua.take ((C.τ + 1) * b.length) ++ y₁).length + 2 * (C.τ * b''.length) ≤
      C.n * b''.length := by
    rw [hbl, hul, eyy']; omega
  have hW₁ : A.take a ++ (ua.take ((C.τ + 1) * b.length) ++ y₁) ++ Sa ∈ C.Can := by
    rw [← hxk₁, ← hPa, ← TState.occ_word ho₁]
    exact (TState.invG_step hC H.S_pos H.S_le H.τ_le q _ hs).1
  have hW₂ : A.take (a + X.length) ++ (ua.take ((C.τ + 1) * b.length) ++ y₁) ++ Sb ∈ C.Can := by
    rw [← hxk₂, ← hPb, ← TState.occ_word ho₂]
    exact (TState.invG_step hC H.S_pos H.S_le H.τ_le (q + X.length) _ hs).1
  have hWm : A.take (a + X.length) ++ (ua.take ((C.τ + 1) * b.length) ++ y₁) ++ Sa ∈ C.Can := by
    have g1 : A.take (p + X.length) ++ (List.replicate C.τ dl).flatten ++
        ((dl ++ [] ++ Nl) ++ (ua.take ((C.τ + 1) * b.length) ++ y₁) ++ Sb) ∈ C.Can := by
      rw [hL2] at hW₂; simpa [List.append_assoc] using hW₂
    have g2 : A.take p ++ (List.replicate C.τ dl).flatten ++
        ((dl ++ [] ++ Nl) ++ (ua.take ((C.τ + 1) * b.length) ++ y₁) ++ Sa) ∈ C.Can := by
      rw [hL1] at hW₁; simpa [List.append_assoc] using hW₁
    have g3 := hC.ih_11 dl hdl _ _ _ _ C.τ le_rfl g1 g2
    rw [hL2]; simpa [List.append_assoc] using g3
  have hdd' : dd ≠ [] := fun h => by
    have := (hC.root_primitive dd hdd).length_pos; rw [h] at this; simp at this
  have hMm : C.MaxOcc (A.take (a + X.length)) (ua.take ((C.τ + 1) * b.length) ++ y₁) Sa := by
    rw [hS₂e] at hM₂
    rw [hS₁e]
    have h0 : C.MaxOcc (A.take (a + X.length)) (ua.take ((C.τ + 1) * b.length) ++ y₁)
        ((Nn ++ [] ++ dd) ++ ((List.replicate C.τ dd).flatten ++ Z₂)) := by
      simpa [List.append_assoc] using hM₂
    have h1' := h0.change_right (Q := (List.replicate C.τ dd).flatten ++ Z₁) (by simp [hdd'])
    simpa [List.append_assoc] using h1'
  obtain ⟨Pm, wm, Sm, hm⟩ := hC.hatOcc_exists hWm hMm hb'' hfb'' hu1 hu3
  rw [hxk₁, hPa] at hh₁
  rw [hxk₂, hPb] at hh₂
  have hl := hC.hat_local_left H.S_le hdl hsepL (Z₁ := A.take p) (Z₂ := A.take (p + X.length))
    (M₀ := []) (u := ua.take ((C.τ + 1) * b.length) ++ y₁) (R := Sa) (b := b'')
    (by rw [← hL1]; exact hW₁) (by rw [← hL1]; exact hM₁) hb'' hfb'' hu1 hu2
    (by rw [← hL1]; exact hh₁) (by rw [← hL2]; exact hm)
  have hr := hC.hat_local_right H.S_le hdd hsepN (L := A.take (a + X.length)) (M₀ := [])
    (u := ua.take ((C.τ + 1) * b.length) ++ y₁) (Z₁ := Z₁) (Z₂ := Z₂) (b := b'')
    (by rw [← hS₁e]; exact hWm) (by rw [← hS₁e]; exact hMm) hb'' hfb'' hu1 hu2
    (by rw [← hS₁e]; exact hm) (by rw [← hS₂e]; exact hh₂)
  rw [hr, hl]

theorem hatNbShift_holds {θ : ℕ} {A Pre X : List α} {N : ℕ} (hC : C.Axioms)
    (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) : HatNbShift C θ A Pre X N := by
  intro hAex p a q up ua uq h1 h2 h3 h4 o1 o2 o3 o4 o5 o6 hlo hhi
  obtain ⟨Post, hA⟩ := hAex
  refine ⟨fun z z' B B' hz hz' => ?_, fun z z' B B' hz hz' => ?_⟩
  · rw [h71_side_pa_shift hC H hSτ hA h1 h2 h3 o1 o2 o3 o4 o5 o6 (by omega) (by omega) hz hz']
  · rw [h71_side_aq_shift hC H hSτ hA h1 h2 h4 o1 o2 o3 o4 o5 o6 (by omega) (by omega) hz hz']

theorem sideShift2_holds {θ : ℕ} {A Pre X : List α} {N : ℕ} (hC : C.Axioms)
    (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) : SideShift2 C θ A Pre X N :=
  sideShift2_of_hatNb hC H hSτ (hatNbShift_holds hC H hSτ)

theorem sideShift_holds {θ : ℕ} {A Pre X : List α} {N : ℕ} (hC : C.Axioms)
    (H : C.WordHyp θ A) (hSτ : C.S ≤ C.τ) : SideShift C θ A Pre X N :=
  (sideShift2_holds hC H hSτ).toSideShift

end HatNb

end S71c

end BurnsideOdd
