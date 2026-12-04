import BurnsideOdd.GenStep

namespace BurnsideOdd

variable {α ι : Type*}

theorem RankCtx.CoreG.root {C : RankCtx α} {P k S x y : List α} {c : ℕ}
    (h : C.CoreG P k S x y c) :
    ∃ a, a ∈ C.Root ∧ FracPower a k ∧ (C.τ + 1) * a.length ≤ k.length := by
  obtain ⟨P₁, S₁, a, v, -, -, -, ha, hv, hk, -⟩ := h
  exact ⟨a, ha, RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv), hk⟩

theorem RankCtx.CoreG.witness {C : RankCtx α} {P k S x y : List α} {c : ℕ}
    (h : C.CoreG P k S x y c) :
    ∃ P₁ x₁ y₁ S₁ a v, C.TurnWitness P k S P₁ x₁ y₁ S₁ a v := by
  obtain ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, -, -⟩ := h
  exact ⟨P₁, x, y, S₁, a, v, hP, hS, hM, ha, hv⟩

theorem invG_step_can [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    (ℓ : ι) (t : List (ι × List α × List α)) (pre g yp pp kp xp : List α) (cl : Bool) (c : ℕ)
    (hcan : pre ++ g ++ flat t ∈ C.Can) (h : InvG C pre g yp cl t)
    (hprev : Prev C pre g yp cl t pp kp xp c) :
    pre ++ (stepAux C ℓ pre g t).1 ++ flat (stepAux C ℓ pre g t).2 ∈ C.Can ∧
      ∃ yp' cl', InvG C pre (stepAux C ℓ pre g t).1 yp' cl' (stepAux C ℓ pre g t).2 := by
  obtain ⟨hshape, hmem, yp', cl', hInv', -, -⟩ :=
    invG_step hC hS1 hSle hτS ℓ t pre g yp pp kp xp cl c hcan h hprev
  refine ⟨?_, yp', cl', hInv'⟩
  rw [stepAux_word C ℓ t pre g hshape]
  exact hmem

theorem leftHyp_of_invG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (hτS : C.τ ≤ 2 * C.S + 2)
    (y : ι) {a : List α} (ha : a ∈ C.Root) (Z₁ Z₂ : List α) :
    ∀ (t : List (ι × List α × List α)) (N g yp₁ yp₂ : List α) (cl₁ cl₂ : Bool),
      (Z₁ ++ (List.replicate C.τ a).flatten ++ N) ++ g ++ flat t ∈ C.Can →
      (Z₂ ++ (List.replicate C.τ a).flatten ++ N) ++ g ++ flat t ∈ C.Can →
      InvG C (Z₁ ++ (List.replicate C.τ a).flatten ++ N) g yp₁ cl₁ t →
      InvG C (Z₂ ++ (List.replicate C.τ a).flatten ++ N) g yp₂ cl₂ t →
      LeftHyp C y (Z₁ ++ (List.replicate C.τ a).flatten ++ N)
        (Z₂ ++ (List.replicate C.τ a).flatten ++ N) g t := by
  have hal := (hC.root_primitive a ha).length_pos
  have hpw : (List.replicate C.τ a).flatten ≠ [] := by
    intro h0
    have h1 := congrArg List.length h0
    rw [length_flatten_replicate, List.length_nil] at h1
    have h2 : 0 < C.τ * a.length := Nat.mul_pos (hC.tau_pos ha) hal
    omega
  intro t
  induction t with
  | nil =>
    intro N g _ _ _ _ _ _ _ _
    simp only [LeftHyp]
  | cons p t ih =>
    obtain ⟨ℓ', u, G⟩ := p
    intro N g yp₁ yp₂ cl₁ cl₂ hc₁ hc₂ h₁ h₂
    simp only [InvG] at h₁ h₂
    obtain ⟨x₁, y₁, cr₁, hcore₁, hN₂₁, -, hN₁₁, -, hi₁⟩ := h₁
    obtain ⟨x₂, y₂, cr₂, hcore₂, hN₂₂, -, hN₁₂, -, hi₂⟩ := h₂
    by_cases hℓ : ℓ' = y
    · simp only [LeftHyp, hℓ, ↓reduceIte]
      have hA₁ : ((Z₁ ++ (List.replicate C.τ a).flatten ++ N) ++ g) ++ u ++ (G ++ flat t) ∈
          C.Can := by
        rw [flat_cons_assoc _ g u G ℓ' t]
        exact hc₁
      have hA₂ : ((Z₂ ++ (List.replicate C.τ a).flatten ++ N) ++ g) ++ u ++ (G ++ flat t) ∈
          C.Can := by
        rw [flat_cons_assoc _ g u G ℓ' t]
        exact hc₂
      obtain ⟨H₁, hH₁⟩ := hC.shapeG_head hτS hA₁ hcore₁ hN₂₁ hN₁₁
      obtain ⟨H₂, hH₂⟩ := hC.shapeG_head hτS hA₂ hcore₂ hN₂₂ hN₁₂
      have g1 : gapOf C (Z₁ ++ (List.replicate C.τ a).flatten ++ N) g u G t = H₁ := by
        unfold gapOf
        rw [hH₁, drop_take_mid]
      have g2 : gapOf C (Z₂ ++ (List.replicate C.τ a).flatten ++ N) g u G t = H₂ := by
        unfold gapOf
        rw [hH₂, drop_take_mid]
      rw [g1, g2]
      obtain ⟨N₂, hg, hsN₂⟩ := hN₂₁ (by simp [hpw])
      obtain ⟨P₁, S₁, b, vb, hP, hS, hMo, hb, hvb, hk, -⟩ := hcore₁
      have hP₁ : P₁ = (Z₁ ++ (List.replicate C.τ a).flatten) ++ (N ++ N₂) := by
        have h3 : ((Z₁ ++ (List.replicate C.τ a).flatten) ++ (N ++ N₂)) ++ x₁ = P₁ ++ x₁ := by
          rw [← hP, hg]
          simp [List.append_assoc]
        exact (List.append_cancel_right h3).symm
      rw [hP₁] at hMo
      exact hC.gap_local_left ha hb (RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hvb)) hk
        (by rw [hg]; simp [List.append_assoc] : N ++ g = (N ++ N₂) ++ x₁)
        (by simp [hC.sep_ne_nil hS1 hsN₂]) hS hMo hb hvb hH₁ hH₂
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
      refine ih (N ++ g ++ u) G y₁ y₂ cr₁ cr₂ ?_ ?_ hi₁ hi₂
      · rw [← e₁, flat_cons_assoc' _ g u G ℓ' t]
        exact hc₁
      · rw [← e₂, flat_cons_assoc' _ g u G ℓ' t]
        exact hc₂

theorem stepComm_head_of_invG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {x y : ι} (hxy : x ≠ y) {pre g k G yp pp kp xp : List α} {cl : Bool}
    {c : ℕ} {t' : List (ι × List α × List α)}
    (hcan : pre ++ g ++ flat ((x, k, G) :: t') ∈ C.Can)
    (h : InvG C pre g yp cl ((x, k, G) :: t'))
    (hprev : Prev C pre g yp cl ((x, k, G) :: t') pp kp xp c) :
    StepComm C x y pre g ((x, k, G) :: t') := by
  cases t' with
  | nil => exact stepComm_absent C hxy (by intro p hp; cases hp)
  | cons p t'' =>
    obtain ⟨m, km, Gm⟩ := p
    have hfull := h
    simp only [InvG] at h
    obtain ⟨x₁, y₁, cr, hcore, hN₂, -, hN₁, -, xm, ym, crm, hcorem, hN₂m, -, hN₁m, -, him⟩ := h
    have hA : (pre ++ g) ++ k ++ (G ++ flat ((m, km, Gm) :: t'')) ∈ C.Can := by
      rw [flat_cons_assoc pre g k G x _]
      exact hcan
    obtain ⟨H₁, hH₁⟩ := hC.shapeG_head hτS hA hcore hN₂ hN₁
    have hgap₁ : gapOf C pre g k G ((m, km, Gm) :: t'') = H₁ := by
      unfold gapOf
      rw [hH₁, drop_take_mid]
    have sx : stepAux C x pre g ((x, k, G) :: (m, km, Gm) :: t'') =
        (H₁, (m, km, Gm) :: t'') := by
      rw [stepAux_head, hgap₁]
    have hstepx := invG_step_can hC hS1 hSle hτS x _ pre g yp pp kp xp cl c hcan hfull hprev
    rw [sx] at hstepx
    obtain ⟨hcanx, ypx, clx, hix⟩ := hstepx
    have hcanx' : pre ++ H₁ ++ flat ((m, km, Gm) :: t'') ∈ C.Can := hcanx
    have hix' : InvG C pre H₁ ypx clx ((m, km, Gm) :: t'') := hix
    simp only [InvG] at hix'
    obtain ⟨xm', ym', crm', hcorem', -, -, -, -, him'⟩ := hix'
    obtain ⟨N₁, hG, hsN₁⟩ := hN₁ (by simp)
    have hcore0 := hcore
    obtain ⟨P₁, S₁, a₁, v₁, hP, hS, hMo, ha₁, hv₁, hl₁, -⟩ := hcore
    have hf₁ : FracPower a₁ k := RankCtx.fracPower_core (RankCtx.IsCompl.fracPower hv₁)
    by_cases hmy : m = y
    ·
      subst hmy
      have hA₂ : ((pre ++ g ++ k) ++ G) ++ km ++ (Gm ++ flat t'') ∈ C.Can := by
        have e : ((pre ++ g ++ k) ++ G) ++ km ++ (Gm ++ flat t'') =
            pre ++ g ++ flat ((x, k, G) :: (m, km, Gm) :: t'') := by
          simp [flat, List.append_assoc]
        rw [e]
        exact hcan
      obtain ⟨H₂, hH₂⟩ := hC.shapeG_head hτS hA₂ hcorem hN₂m hN₁m
      have hgap₂ : gapOf C (pre ++ g ++ k) G km Gm t'' = H₂ := by
        unfold gapOf
        rw [hH₂, drop_take_mid]
      have sy : stepAux C m pre g ((x, k, G) :: (m, km, Gm) :: t'') =
          (g, (x, k, H₂) :: t'') := by
        rw [stepAux_tail C hxy, stepAux_head, hgap₂]
      have hstepy := invG_step_can hC hS1 hSle hτS m _ pre g yp pp kp xp cl c hcan hfull hprev
      rw [sy] at hstepy
      obtain ⟨-, ypy, cly, hiy⟩ := hstepy
      have hiy' : InvG C pre g ypy cly ((x, k, H₂) :: t'') := hiy
      simp only [InvG] at hiy'
      obtain ⟨xk', yk', crk', hcorek', -⟩ := hiy'
      obtain ⟨a₂, ha₂, hf₂, hl₂⟩ := hcorem.root
      have eS : G ++ flat ((m, km, Gm) :: t'') = G ++ km ++ (Gm ++ flat t'') := by
        simp [flat, List.append_assoc]
      exact stepComm_adjacent_of_turns hC hxy hH₁ hH₂ ha₁ hf₁ hl₁ ha₂ hf₂ hl₂
        ⟨P₁, x₁, y₁, S₁, a₁, v₁, hP, by rw [← eS]; exact hS, hMo, ha₁, hv₁⟩
        hcorem.witness (hC.coreG_turnable hcorem') (hC.coreG_turnable hcorek')
    · by_cases ht'' : t'' = []
      ·
        subst ht''
        refine stepComm_absent C hxy ?_
        intro p hp
        rw [List.mem_singleton.mp hp]
        exact hmy
      ·
        obtain ⟨am, ham, kb, hkmb⟩ := hC.coreG_blocking hcorem
        have hkm : km = [] ++ (List.replicate C.τ am).flatten ++ kb := by simpa using hkmb
        have hM : C.MaxOcc P₁ (x₁ ++ k ++ y₁)
            (N₁ ++ ((List.replicate C.τ am).flatten ++ (kb ++ (Gm ++ flat t'')))) := by
          have hS₁ : S₁ = N₁ ++ ((List.replicate C.τ am).flatten ++ (kb ++ (Gm ++ flat t''))) := by
            have h3 : y₁ ++ (N₁ ++ ((List.replicate C.τ am).flatten ++
                (kb ++ (Gm ++ flat t'')))) = y₁ ++ S₁ := by
              rw [← hS, hG, hkmb]
              simp [flat, List.append_assoc]
            exact (List.append_cancel_left h3).symm
          rw [← hS₁]
          exact hMo
        obtain ⟨r, hr⟩ : ∃ r, stepAux C y (pre ++ g ++ k ++ G ++ km) Gm t'' = r := ⟨_, rfl⟩
        have sy : stepAux C y pre g ((x, k, G) :: (m, km, Gm) :: t'') =
            (g, (x, k, G) :: (m, km, r.1) :: r.2) := by
          rw [stepAux_tail C hxy, stepAux_tail C hmy, hr]
        have hstepy := invG_step_can hC hS1 hSle hτS y _ pre g yp pp kp xp cl c hcan hfull hprev
        rw [sy] at hstepy
        obtain ⟨hcany, ypy, cly, hiy⟩ := hstepy
        have hcany' : pre ++ g ++ flat ((x, k, G) :: (m, km, r.1) :: r.2) ∈ C.Can := hcany
        have hiy' : InvG C pre g ypy cly ((x, k, G) :: (m, km, r.1) :: r.2) := hiy
        simp only [InvG] at hiy'
        obtain ⟨xk', yk', crk', hcorek', hN₂k', -, hN₁k', -, -⟩ := hiy'
        have hAy : (pre ++ g) ++ k ++ (G ++ flat ((m, km, r.1) :: r.2)) ∈ C.Can := by
          rw [flat_cons_assoc pre g k G x _]
          exact hcany'
        obtain ⟨H₂, hH₂⟩ := hC.shapeG_head hτS hAy hcorek' hN₂k' hN₁k'
        have eZ₁ : pre ++ H₁ ++ km =
            (pre ++ H₁) ++ (List.replicate C.τ am).flatten ++ kb := by
          rw [hkmb]
          simp [List.append_assoc]
        have eZ₂ : pre ++ g ++ k ++ G ++ km =
            (pre ++ g ++ k ++ G) ++ (List.replicate C.τ am).flatten ++ kb := by
          rw [hkmb]
          simp [List.append_assoc]
        have hc₁' : ((pre ++ H₁) ++ (List.replicate C.τ am).flatten ++ kb) ++ Gm ++ flat t'' ∈
            C.Can := by
          rw [← eZ₁, flat_cons_assoc' pre H₁ km Gm m t'']
          exact hcanx'
        have hc₂' : ((pre ++ g ++ k ++ G) ++ (List.replicate C.τ am).flatten ++ kb) ++ Gm ++
            flat t'' ∈ C.Can := by
          rw [← eZ₂]
          have e : (pre ++ g ++ k ++ G ++ km) ++ Gm ++ flat t'' =
              pre ++ g ++ flat ((x, k, G) :: (m, km, Gm) :: t'') := by
            simp [flat, List.append_assoc]
          rw [e]
          exact hcan
        rw [eZ₁] at him'
        have him₂ := him
        rw [eZ₂] at him₂
        have hleft0 := leftHyp_of_invG hC hS1 hτS y ham (pre ++ H₁) (pre ++ g ++ k ++ G) t'' kb Gm
          ym' ym crm' crm hc₁' hc₂' him' him₂
        have hleft : LeftHyp C y (pre ++ H₁ ++ km) (pre ++ g ++ k ++ G ++ km) Gm t'' := by
          rw [eZ₁, eZ₂]
          exact hleft0
        subst hr
        exact stepComm_between_of_local hC hxy hmy ham hkm ha₁ hf₁ hl₁ hP
          (by rw [List.append_nil]; exact hG) (hC.sep_ne_nil hS1 hsN₁) hM ha₁ hv₁ hH₁ hH₂ hleft

theorem firstHyp_of_invG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {x y : ι} (hxy : x ≠ y) :
    ∀ (t : List (ι × List α × List α)) (pre g yp pp kp xp : List α) (cl : Bool) (c : ℕ),
      pre ++ g ++ flat t ∈ C.Can → InvG C pre g yp cl t → Prev C pre g yp cl t pp kp xp c →
      FirstHyp C x y pre g t := by
  intro t
  induction t with
  | nil =>
    intro pre g yp pp kp xp cl c _ _ _
    simp only [FirstHyp]
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre g yp pp kp xp cl c hcan h hprev
    by_cases hx : ℓ' = x
    · subst hx
      simp only [FirstHyp, true_or, ↓reduceIte]
      exact stepComm_head_of_invG hC hS1 hSle hτS hxy hcan h hprev
    · by_cases hy : ℓ' = y
      · subst hy
        simp only [FirstHyp, or_true, ↓reduceIte]
        exact (stepComm_head_of_invG hC hS1 hSle hτS (Ne.symm hxy) hcan h hprev).symm
      · have hcond : ¬ (ℓ' = x ∨ ℓ' = y) := by
          intro h'
          rcases h' with h' | h'
          · exact hx h'
          · exact hy h'
        simp only [FirstHyp, hcond, ↓reduceIte]
        simp only [InvG] at h
        obtain ⟨x₁, y₁, cr, hcore, -, -, hN₁, -, hi⟩ := h
        have hcan' : (pre ++ g ++ k) ++ G ++ flat t ∈ C.Can := by
          rw [flat_cons_assoc' pre g k G ℓ' t]
          exact hcan
        exact ih (pre ++ g ++ k) G y₁ (pre ++ g) k x₁ cr cl.toNat hcan' hi
          (fun _ => ⟨rfl, hcore, hN₁⟩)

theorem heredComm_of_invG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {l : List ι} (hl : l.Nodup) (s : TState ι α) (hs : s.InvG C) : HeredComm C l s := by
  refine ⟨hl, ?_⟩
  intro σ _ _ x _ y _ hxy _ _
  obtain ⟨hw, yp, cl, hi⟩ := TState.invG_run hC hS1 hSle hτS σ s hs
  have hcan : [] ++ (s.run C σ).head ++ flat (s.run C σ).tail ∈ C.Can := by
    simpa [TState.word] using hw
  exact firstHyp_of_invG hC hS1 hSle hτS hxy _ [] _ yp [] [] [] cl 0 hcan hi (fun h => absurd rfl h)

theorem TState.run_perm_of_invG [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {l₁ l₂ : List ι} (h : l₁.Perm l₂) (hnd : l₁.Nodup) (s : TState ι α)
    (hs : s.InvG C) : s.run C l₁ = s.run C l₂ :=
  TState.run_perm C h s (heredComm_of_invG hC hS1 hSle hτS hnd s hs)

end BurnsideOdd
