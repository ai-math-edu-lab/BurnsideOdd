import BurnsideOdd.GenProp454

namespace BurnsideOdd

variable {α ι : Type*}

def predOf [DecidableEq ι] (m : ι) : Option ι → List ι → Option ι
  | _, [] => none
  | prev, a :: l => if a = m then prev else predOf m (some a) l

def succOf [DecidableEq ι] (m : ι) : List ι → Option ι
  | [] => none
  | a :: l => if a = m then l.head? else succOf m l

theorem predOf_prev [DecidableEq ι] (m : ι) (p p' : Option ι) (l : List ι) :
    predOf m p l = predOf m p' l ∨ l.head? = some m := by
  cases l with
  | nil => exact Or.inl rfl
  | cons a l =>
    by_cases h : a = m
    · right
      simp [h]
    · left
      simp only [predOf, h, ↓reduceIte]

theorem predOf_of_head [DecidableEq ι] {m : ι} {l : List ι} (h : l.head? = some m)
    (p : Option ι) : predOf m p l = p := by
  cases l with
  | nil => simp at h
  | cons a l =>
    have ha : a = m := by simpa using h
    simp only [predOf, ha, ↓reduceIte]

theorem predOf_cons_of [DecidableEq ι] {m a ℓ : ι} (ha : a ≠ m) {l : List ι} (p : Option ι)
    (h : predOf m none l = some ℓ) : predOf m p (a :: l) = some ℓ := by
  have e : predOf m p (a :: l) = predOf m (some a) l := by
    simp only [predOf, ha, ↓reduceIte]
  rw [e]
  rcases predOf_prev m (some a) none l with h1 | h1
  · rw [h1]
    exact h
  · rw [predOf_of_head h1] at h
    exact absurd h (by simp)

theorem predOf_erase [DecidableEq ι] {m ℓ : ι} (hne : ℓ ≠ m) :
    ∀ (l : List ι) (p : Option ι), predOf m p l ≠ some ℓ →
      predOf m p (l.erase ℓ) = predOf m p l := by
  intro l
  induction l with
  | nil =>
    intro p _
    rfl
  | cons a l ih =>
    intro p h
    by_cases ha : a = ℓ
    · subst ha
      have e1 : (a :: l).erase a = l := by simp
      have e : predOf m p (a :: l) = predOf m (some a) l := by
        simp only [predOf, hne, ↓reduceIte]
      rw [e] at h
      rw [e1, e]
      rcases predOf_prev m p (some a) l with h1 | h1
      · exact h1
      · exfalso
        apply h
        rw [predOf_of_head h1]
    · have e2 : (a :: l).erase ℓ = a :: l.erase ℓ := by simp [ha]
      rw [e2]
      by_cases hm : a = m
      · simp only [predOf, hm, ↓reduceIte]
      · simp only [predOf, hm, ↓reduceIte] at h ⊢
        exact ih (some a) h

theorem succOf_erase [DecidableEq ι] {m ℓ : ι} (hne : ℓ ≠ m) :
    ∀ l : List ι, succOf m l ≠ some ℓ → succOf m (l.erase ℓ) = succOf m l := by
  intro l
  induction l with
  | nil =>
    intro _
    rfl
  | cons a l ih =>
    intro h
    by_cases ha : a = ℓ
    · subst ha
      have e1 : (a :: l).erase a = l := by simp
      rw [e1]
      simp only [succOf, hne, ↓reduceIte]
    · have e2 : (a :: l).erase ℓ = a :: l.erase ℓ := by simp [ha]
      rw [e2]
      by_cases hm : a = m
      · simp only [succOf, hm, ↓reduceIte] at h ⊢
        cases l with
        | nil => rfl
        | cons c l =>
          have hc : c ≠ ℓ := by
            intro hc
            apply h
            simp [hc]
          have e3 : (c :: l).erase ℓ = c :: l.erase ℓ := by simp [hc]
          rw [e3]
          rfl
      · simp only [succOf, hm, ↓reduceIte] at h ⊢
        exact ih h

abbrev Near (C : RankCtx α) (b : List α) (p q : ℕ) : Prop :=
  p < q + (C.S * b.length + (C.τ + 1) * b.length) ∧
    q < p + (C.S * b.length + (C.τ + 1) * b.length)

theorem RankCtx.Axioms.near_refl {C : RankCtx α} (hC : C.Axioms) {b : List α}
    (hb : b ∈ C.Root) (p : ℕ) : Near C b p p := by
  have hpos : 0 < (C.τ + 1) * b.length :=
    Nat.mul_pos (by omega) (hC.root_primitive b hb).length_pos
  exact ⟨by omega, by omega⟩

def OccAux [DecidableEq ι] (C : RankCtx α) (m : ι) (P x k y S b : List α) :
    List α → List α → List (ι × List α × List α) → Prop
  | _, _, [] => False
  | pre, g, (ℓ, k', G) :: t =>
    if ℓ = m then
      pre ++ g = P ++ x ∧ k' = k ∧ G ++ flat t = y ++ S ∧ C.MaxOcc P (x ++ k ++ y) S ∧
        b ∈ C.Root ∧ FracPower b (x ++ k ++ y) ∧ (C.τ + 1) * b.length ≤ k.length
    else OccAux C m P x k y S b (pre ++ g ++ k') G t

theorem occAux_head [DecidableEq ι] (C : RankCtx α) (m : ι) (P x k y S b pre g k' G : List α)
    (t : List (ι × List α × List α)) :
    OccAux C m P x k y S b pre g ((m, k', G) :: t) ↔
      (pre ++ g = P ++ x ∧ k' = k ∧ G ++ flat t = y ++ S ∧ C.MaxOcc P (x ++ k ++ y) S ∧
        b ∈ C.Root ∧ FracPower b (x ++ k ++ y) ∧ (C.τ + 1) * b.length ≤ k.length) := by
  simp only [OccAux, ↓reduceIte]

theorem occAux_tail [DecidableEq ι] (C : RankCtx α) {m ℓ : ι} (h : ℓ ≠ m)
    (P x k y S b pre g k' G : List α) (t : List (ι × List α × List α)) :
    OccAux C m P x k y S b pre g ((ℓ, k', G) :: t) ↔
      OccAux C m P x k y S b (pre ++ g ++ k') G t := by
  simp only [OccAux, h, ↓reduceIte]

theorem occAux_root [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t → b ∈ C.Root := by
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
      exact h.2.2.2.2.1
    · rw [occAux_tail C hℓ] at h
      exact ih _ _ h

theorem occAux_word [DecidableEq ι] {C : RankCtx α} {m : ι} {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t → pre ++ g ++ flat t = P ++ (x ++ k ++ y) ++ S := by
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
      have e : pre ++ g ++ flat ((ℓ, k', G) :: t) = (pre ++ g) ++ k' ++ (G ++ flat t) := by
        simp [flat, List.append_assoc]
      rw [e, hP, hk, hS]
      simp [List.append_assoc]
    · rw [occAux_tail C hℓ] at h
      have h2 := ih _ _ h
      rw [← h2]
      simp [flat, List.append_assoc]

theorem RankCtx.Axioms.coreG_occ_eq {C : RankCtx α} (hC : C.Axioms)
    {Pw k Sw xc yc P x y S b : List α} {c : ℕ}
    (h : C.CoreG Pw k Sw xc yc c) (hP : Pw = P ++ x) (hS : Sw = y ++ S)
    (hM : C.MaxOcc P (x ++ k ++ y) S) (hb : b ∈ C.Root) (hf : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) : x = xc ∧ y = yc := by
  obtain ⟨P₁, S₁, a, v, hP₁, hS₁, hM₁, -⟩ := h
  exact hC.maxOcc_unique hM hM₁ (by rw [← hP, hP₁]) (by rw [← hS, hS₁]) hb
    (RankCtx.fracPower_core hf) hk

theorem occAux_exists [DecidableEq ι] {C : RankCtx α} (m : ι) :
    ∀ (t : List (ι × List α × List α)) (pre g yp : List α) (cl : Bool),
      InvG C pre g yp cl t → m ∈ t.map (fun p => p.1) →
      ∃ P x k y S b, OccAux C m P x k y S b pre g t := by
  intro t
  induction t with
  | nil =>
    intro pre g yp cl _ hm
    simp at hm
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre g yp cl hinv hm
    simp only [InvG] at hinv
    obtain ⟨xc, yc, cr, hcore, -, -, -, -, hi⟩ := hinv
    by_cases hℓ : ℓ = m
    · subst hℓ
      obtain ⟨P₁, S₁, a, v, hP, hS, hM, ha, hv, hk, -⟩ := hcore
      exact ⟨P₁, xc, k', yc, S₁, a, (occAux_head C ℓ _ _ _ _ _ _ _ _ _ _ _).mpr
        ⟨hP, rfl, hS, hM, ha, RankCtx.IsCompl.fracPower hv, hk⟩⟩
    · have hm' : m ∈ t.map (fun p => p.1) := by
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with h | h
        · exact absurd h.symm hℓ
        · exact h
      obtain ⟨P, x, k, y, S, b, h⟩ := ih (pre ++ g ++ k') G yc cr hi hm'
      exact ⟨P, x, k, y, S, b, (occAux_tail C hℓ _ _ _ _ _ _ _ _ _ _ _).mpr h⟩

theorem RankCtx.Axioms.occAux_unique [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {m : ι}
    {P x k y S b P' x' k' y' S' b' : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      OccAux C m P x k y S b pre g t → OccAux C m P' x' k' y' S' b' pre g t →
      P = P' ∧ x = x' ∧ k = k' ∧ y = y' ∧ S = S' ∧ b'.length = b.length := by
  intro t
  induction t with
  | nil =>
    intro pre g h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k₀, G⟩ := p
    intro pre g h h'
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at h h'
      obtain ⟨hP, hk, hS, hM, hb, hf, hkb⟩ := h
      obtain ⟨hP', hk', hS', hM', hb', hf', -⟩ := h'
      subst hk
      subst hk'
      obtain ⟨hx, hy⟩ := hC.maxOcc_unique hM hM' (hP.symm.trans hP') (hS.symm.trans hS') hb
        (RankCtx.fracPower_core hf) hkb
      subst hx
      subst hy
      exact ⟨List.append_cancel_right (hP.symm.trans hP'), rfl, rfl, rfl,
        List.append_cancel_left (hS.symm.trans hS'),
        hC.root_length_eq hb hb' (RankCtx.fracPower_core hf) (RankCtx.fracPower_core hf') hkb⟩
    · rw [occAux_tail C hℓ] at h h'
      exact ih _ _ h h'

theorem occAux_change_pre [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S)
    (m : ι) {P x k y S b : List α} :
    ∀ (t : List (ι × List α × List α)) (pre pre' g yp : List α) (cl : Bool),
      pre ≠ [] → pre' ≠ [] → InvG C pre g yp cl t → OccAux C m P x k y S b pre g t →
      ∃ P', OccAux C m P' x k y S b pre' g t := by
  intro t
  induction t with
  | nil =>
    intro pre pre' g yp cl _ _ _ h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k', G⟩ := p
    intro pre pre' g yp cl hpre hpre' hinv hocc
    simp only [InvG] at hinv
    obtain ⟨xc, yc, cr, hcore, hN₂, -, -, -, hi⟩ := hinv
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at hocc
      obtain ⟨hP, hk', hS, hM, hb, hf, hk⟩ := hocc
      subst hk'
      obtain ⟨hx, -⟩ := hC.coreG_occ_eq hcore hP hS hM hb hf hk
      obtain ⟨N₂, hg, hsep⟩ := hN₂ hpre
      have hPe : P = pre ++ N₂ := by
        have h3 : (pre ++ N₂) ++ x = P ++ x := by
          rw [← hP, hg, hx]
          simp [List.append_assoc]
        exact (List.append_cancel_right h3).symm
      rw [hPe] at hM
      refine ⟨pre' ++ N₂, ?_⟩
      rw [occAux_head]
      refine ⟨?_, rfl, hS, hM.change_left (hC.sep_ne_nil hS1 hsep), hb, hf, hk⟩
      rw [hg, hx]
      simp [List.append_assoc]
    · rw [occAux_tail C hℓ] at hocc
      obtain ⟨P', h'⟩ := ih (pre ++ g ++ k') (pre' ++ g ++ k') G yc cr (by simp [hpre])
        (by simp [hpre']) hi hocc
      exact ⟨P', by rw [occAux_tail C hℓ]; exact h'⟩

open RankCtx in
theorem occ_step_head {C : RankCtx α} (hC : C.Axioms) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {pre g yp k G pp kp H : List α} {cl : Bool} (ℓ : ι) {t : List (ι × List α × List α)}
    (hcan : pre ++ g ++ flat ((ℓ, k, G) :: t) ∈ C.Can)
    (hinv : InvG C pre g yp cl ((ℓ, k, G) :: t))
    (hpp : pre ≠ [] → pre = pp ++ kp)
    (hH : C.turnAt (pre ++ g) k (G ++ flat t) = pre ++ H ++ flat t) :
    (pre ≠ [] → ∀ P₁ xq yq S₁ b, pp = P₁ ++ xq → g ++ flat ((ℓ, k, G) :: t) = yq ++ S₁ →
        C.MaxOcc P₁ (xq ++ kp ++ yq) S₁ → b ∈ C.Root → FracPower b (xq ++ kp ++ yq) →
        (C.τ + 1) * b.length ≤ kp.length →
        ∃ y' S', H ++ flat t = y' ++ S' ∧ C.MaxOcc P₁ (xq ++ kp ++ y') S' ∧
          Near C b yq.length y'.length) ∧
    (∀ ℓ₁ k₁ G₁ t₁, t = (ℓ₁, k₁, G₁) :: t₁ → ∀ P₀ x₀ y₀ S₀ b,
        (pre ++ g ++ k) ++ G = P₀ ++ x₀ → G₁ ++ flat t₁ = y₀ ++ S₀ →
        C.MaxOcc P₀ (x₀ ++ k₁ ++ y₀) S₀ → b ∈ C.Root → FracPower b (x₀ ++ k₁ ++ y₀) →
        (C.τ + 1) * b.length ≤ k₁.length →
        ∃ P' x', pre ++ H = P' ++ x' ∧ C.MaxOcc P' (x' ++ k₁ ++ y₀) S₀ ∧
          Near C b x₀.length x'.length) := by
  simp only [InvG] at hinv
  obtain ⟨x, y, cr, hcore, hN₂, -, hN₁, -, -⟩ := hinv
  have hA : (pre ++ g) ++ k ++ (G ++ flat t) ∈ C.Can := by
    rw [flat_cons_assoc pre g k G ℓ t]
    exact hcan
  obtain ⟨P₁t, S₁t, a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', hP, hS, hA', hmax, ha, hv, h1,
    h2, T, hres, -, -, -, hv'⟩ := hC.turnG hτS hA hcore
  constructor
  · intro hpre P₁ xq yq S₁ b hppx hgS hMq hb hfb hkb
    obtain ⟨N₂, hg, hsep⟩ := hN₂ hpre
    have hppk := hpp hpre
    have hP₁ : P₁t = (P₁ ++ xq ++ kp) ++ N₂ := by
      have h3 : ((P₁ ++ xq ++ kp) ++ N₂) ++ x = P₁t ++ x := by
        rw [← hP, hg, hppk, hppx]
        simp [List.append_assoc]
      exact (List.append_cancel_right h3).symm
    have hyS : yq ++ S₁ = N₂ ++ ((x ++ k ++ y) ++ S₁t) := by
      have e2 : flat ((ℓ, k, G) :: t) = k ++ (G ++ flat t) := by
        simp [flat, List.append_assoc]
      rw [← hgS, hg, e2, hS]
      simp [List.append_assoc]
    obtain ⟨Ml, -, -, hL', y', S', hB, hMn, hup, hlow, -⟩ :=
      hC.update_left ha hA' hmax hv h1 h2 T hv' hP₁ hsep hMq hyS hb hfb hkb hSle
    refine ⟨y', S', ?_, hMn, ⟨hlow, hup⟩⟩
    have h4 : pre ++ (H ++ flat t) = pre ++ (Ml ++ (D₃ ++ v' ++ E₃ ++ R')) := by
      have e3 : pre ++ (H ++ flat t) = C.turnAt (pre ++ g) k (G ++ flat t) := by
        rw [hH]
        simp [List.append_assoc]
      rw [e3, hres, hL', hppk, hppx]
      simp [List.append_assoc]
    rw [List.append_cancel_left h4, hB]
  · intro ℓ₁ k₁ G₁ t₁ ht P₀ x₀ y₀ S₀ b hPx hGS hMq hb hfb hkb
    obtain ⟨N₁, hG, hsep⟩ := hN₁ (by rw [ht]; simp)
    have e5 : flat ((ℓ₁, k₁, G₁) :: t₁) = k₁ ++ (y₀ ++ S₀) := by
      simp only [flat]
      rw [List.append_assoc, hGS]
    have hS₁ : S₁t = N₁ ++ (k₁ ++ y₀ ++ S₀) := by
      have h3 : y ++ (N₁ ++ (k₁ ++ y₀ ++ S₀)) = y ++ S₁t := by
        rw [← hS, hG, ht, e5]
        simp [List.append_assoc]
      exact (List.append_cancel_left h3).symm
    have hPx' : P₀ ++ x₀ = (P₁t ++ (x ++ k ++ y)) ++ N₁ := by
      rw [← hPx, hG, hP]
      simp [List.append_assoc]
    obtain ⟨Mr, -, -, hR', P', x', hB, hMn, hup, hlow, -⟩ :=
      hC.update_right ha hA' hmax hv h1 h2 T hv' hS₁ hsep hMq hPx' hb hfb hkb hSle
    refine ⟨P', x', ?_, hMn, ⟨hlow, hup⟩⟩
    have h4 : (pre ++ H) ++ flat t = ((L' ++ D₃ ++ v' ++ E₃) ++ Mr) ++ flat t := by
      rw [← hH, hres, hR', ht, e5]
      simp [List.append_assoc]
    rw [List.append_cancel_right h4, hB]

theorem occ_step [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {ℓ m : ι}
    (hne : m ≠ ℓ) :
    ∀ (t : List (ι × List α × List α)) (pre g yp pp kp xp : List α) (cl : Bool) (c : ℕ),
      pre ++ g ++ flat t ∈ C.Can → InvG C pre g yp cl t → Prev C pre g yp cl t pp kp xp c →
      (∀ P x k y S b, OccAux C m P x k y S b pre g t →
        ∃ P' x' y' S' b', OccAux C m P' x' k y' S' b' pre (stepAux C ℓ pre g t).1
            (stepAux C ℓ pre g t).2 ∧
          b'.length = b.length ∧ Near C b x.length x'.length ∧ Near C b y.length y'.length ∧
          (predOf m none (t.map (fun p => p.1)) ≠ some ℓ → x'.length = x.length) ∧
          (succOf m (t.map (fun p => p.1)) ≠ some ℓ → y'.length = y.length)) ∧
      (pre ≠ [] → ∀ P₁ xq yq S₁ b, pp = P₁ ++ xq → g ++ flat t = yq ++ S₁ →
        C.MaxOcc P₁ (xq ++ kp ++ yq) S₁ → b ∈ C.Root → FracPower b (xq ++ kp ++ yq) →
        (C.τ + 1) * b.length ≤ kp.length →
        ∃ y' S', (stepAux C ℓ pre g t).1 ++ flat (stepAux C ℓ pre g t).2 = y' ++ S' ∧
          C.MaxOcc P₁ (xq ++ kp ++ y') S' ∧ Near C b yq.length y'.length ∧
          ((t.map (fun p => p.1)).head? ≠ some ℓ → y'.length = yq.length)) := by
  intro t
  induction t with
  | nil =>
    intro pre g yp pp kp xp cl c _ _ _
    refine ⟨fun P x k y S b h => by simp only [OccAux] at h, ?_⟩
    intro _ P₁ xq yq S₁ b _ hgS hMq hb _ _
    exact ⟨yq, S₁, hgS, hMq, hC.near_refl hb _, fun _ => rfl⟩
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre g yp pp kp xp cl c hcan hinv hprev
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      obtain ⟨H, hH, -, -, -, -⟩ := invG_step_head hC hSle hτS ℓ' hcan hinv
        (fun hp => ⟨(hprev hp).1, (hprev hp).2.1⟩)
      have hgap : gapOf C pre g k G t = H := by
        unfold gapOf
        rw [hH, drop_take_mid]
      rw [stepAux_head, hgap]
      dsimp only
      obtain ⟨hleft, hright⟩ := occ_step_head hC hSle hτS ℓ' hcan hinv (fun hp => (hprev hp).1) hH
      have hinv' := hinv
      simp only [InvG] at hinv'
      obtain ⟨xc, yc, cr, hcore, -, -, -, -, hi⟩ := hinv'
      have hkne := hC.coreG_ne_nil hcore
      constructor
      · intro P x km y S b hocc
        rw [occAux_tail C (Ne.symm hne)] at hocc
        have hb := occAux_root _ _ _ hocc
        cases t with
        | nil => simp only [OccAux] at hocc
        | cons p₁ t₁ =>
          obtain ⟨ℓ₁, k₁, G₁⟩ := p₁
          by_cases h₁ : ℓ₁ = m
          · subst h₁
            rw [occAux_head] at hocc
            obtain ⟨hPx, hk₁, hGS, hMq, -, hfb, hkb⟩ := hocc
            subst hk₁
            obtain ⟨P', x', hpH, hMn, hnear⟩ :=
              hright ℓ₁ k₁ G₁ t₁ rfl P x y S b hPx hGS hMq hb hfb hkb
            obtain ⟨b', hb', hfb'⟩ := hMn.1
            have hbl : b'.length = b.length :=
              hC.root_length_eq hb hb' (RankCtx.fracPower_core hfb)
                (RankCtx.fracPower_core hfb') hkb
            refine ⟨P', x', y, S, b', ?_, hbl, hnear, hC.near_refl hb _, ?_, fun _ => rfl⟩
            · rw [occAux_head]
              exact ⟨hpH, rfl, hGS, hMn, hb', hfb', by rw [hbl]; exact hkb⟩
            · intro hpred
              exfalso
              apply hpred
              simp [predOf, Ne.symm hne]
          · rw [occAux_tail C h₁] at hocc
            simp only [InvG] at hi
            obtain ⟨x₁, y₁, cr₁, hcore₁, -, -, -, -, hi₁⟩ := hi
            obtain ⟨P', h'⟩ := occAux_change_pre hC hS1 m t₁ _ (pre ++ H ++ k₁) G₁ y₁ cr₁
              (by simp [hkne]) (by simp [hC.coreG_ne_nil hcore₁]) hi₁ hocc
            refine ⟨P', x, y, S, b, ?_, rfl, hC.near_refl hb _, hC.near_refl hb _,
              fun _ => rfl, fun _ => rfl⟩
            rw [occAux_tail C h₁]
            exact h'
      · intro hpre P₁ xq yq S₁ b hppx hgS hMq hb hfb hkb
        obtain ⟨y', S', hHS, hMn, hnear⟩ := hleft hpre P₁ xq yq S₁ b hppx hgS hMq hb hfb hkb
        refine ⟨y', S', hHS, hMn, hnear, ?_⟩
        intro hhead
        exfalso
        apply hhead
        simp
    · simp only [InvG] at hinv
      obtain ⟨xc, yc, cr, hcore, hN₂, hM, hN₁, hcr, hi⟩ := hinv
      have hkne := hC.coreG_ne_nil hcore
      have hne' : pre ++ g ++ k ≠ [] := by simp [hkne]
      have hcan' : (pre ++ g ++ k) ++ G ++ flat t ∈ C.Can := by
        rw [flat_cons_assoc' pre g k G ℓ' t]
        exact hcan
      obtain ⟨ih1, ih2⟩ := ih (pre ++ g ++ k) G yc (pre ++ g) k xc cr cl.toNat hcan' hi
        (fun _ => ⟨rfl, hcore, hN₁⟩)
      rw [stepAux_tail C hℓ]
      dsimp only
      constructor
      · intro P x km y S b hocc
        by_cases hm : ℓ' = m
        · subst hm
          rw [occAux_head] at hocc
          obtain ⟨hPx, hk', hGS, hMq, hb, hfb, hkb⟩ := hocc
          subst hk'
          obtain ⟨y', S', hGS', hMn, hnear, heq⟩ := ih2 hne' P x y S b hPx hGS hMq hb hfb hkb
          obtain ⟨b', hb', hfb'⟩ := hMn.1
          have hbl : b'.length = b.length :=
            hC.root_length_eq hb hb' (RankCtx.fracPower_core hfb)
              (RankCtx.fracPower_core hfb') hkb
          refine ⟨P, x, y', S', b', ?_, hbl, hC.near_refl hb _, hnear, fun _ => rfl, ?_⟩
          · rw [occAux_head]
            exact ⟨hPx, rfl, hGS', hMn, hb', hfb', by rw [hbl]; exact hkb⟩
          · intro hsucc
            apply heq
            simpa [succOf] using hsucc
        · rw [occAux_tail C hm] at hocc
          obtain ⟨P', x', y', S', b', hocc', hbl, hnx, hny, hpx, hsy⟩ := ih1 P x km y S b hocc
          refine ⟨P', x', y', S', b', ?_, hbl, hnx, hny, ?_, ?_⟩
          · rw [occAux_tail C hm]
            exact hocc'
          · intro hpred
            exact hpx (fun h0 => hpred (predOf_cons_of hm none h0))
          · intro hsucc
            apply hsy
            intro h0
            apply hsucc
            simp only [List.map_cons, succOf, hm, ↓reduceIte]
            exact h0
      · intro hpre P₁ xq yq S₁ b hppx hgS hMq hb hfb hkb
        obtain ⟨hppk, hcp, hN₁h⟩ := hprev hpre
        obtain ⟨Nh, hg, hsNh⟩ := hN₁h (by simp)
        obtain ⟨-, hyq⟩ := hC.coreG_occ_eq hcp hppx hgS hMq hb hfb hkb
        have hS₁ : S₁ = Nh ++ flat ((ℓ', k, G) :: t) := by
          have h3 : yq ++ S₁ = yq ++ (Nh ++ flat ((ℓ', k, G) :: t)) := by
            rw [← hgS, hg, hyq]
            simp [List.append_assoc]
          exact List.append_cancel_left h3
        rw [hS₁] at hMq
        refine ⟨yq, Nh ++ flat ((ℓ', k, (stepAux C ℓ (pre ++ g ++ k) G t).1) ::
          (stepAux C ℓ (pre ++ g ++ k) G t).2), ?_, hMq.change_right (hC.sep_ne_nil hS1 hsNh),
          hC.near_refl hb _, fun _ => rfl⟩
        rw [hg, hyq]
        simp [List.append_assoc]

def TState.Occ [DecidableEq ι] (C : RankCtx α) (s : TState ι α) (m : ι)
    (P x k y S b : List α) : Prop :=
  OccAux C m P x k y S b [] s.head s.tail

theorem TState.occ_word [DecidableEq ι] {C : RankCtx α} {s : TState ι α} {m : ι}
    {P x k y S b : List α} (h : s.Occ C m P x k y S b) :
    s.word = P ++ (x ++ k ++ y) ++ S := by
  have h2 := occAux_word s.tail [] s.head h
  simpa [TState.word] using h2

theorem TState.occ_exists [DecidableEq ι] {C : RankCtx α} {s : TState ι α} (hs : s.InvG C)
    {m : ι} (hm : m ∈ s.labels) : ∃ P x k y S b, s.Occ C m P x k y S b := by
  obtain ⟨-, yp, cl, hi⟩ := hs
  exact occAux_exists m s.tail [] s.head yp cl hi hm

theorem TState.occ_unique [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) {s : TState ι α}
    {m : ι} {P x k y S b P' x' k' y' S' b' : List α} (h : s.Occ C m P x k y S b)
    (h' : s.Occ C m P' x' k' y' S' b') :
    P = P' ∧ x = x' ∧ k = k' ∧ y = y' ∧ S = S' ∧ b'.length = b.length :=
  hC.occAux_unique s.tail [] s.head h h'

theorem stepAux_labels [DecidableEq ι] (C : RankCtx α) (ℓ : ι) :
    ∀ (t : List (ι × List α × List α)) (pre g : List α),
      (stepAux C ℓ pre g t).2.map (fun p => p.1) = (t.map (fun p => p.1)).erase ℓ := by
  intro t
  induction t with
  | nil =>
    intro pre g
    simp [stepAux]
  | cons p t ih =>
    obtain ⟨ℓ', k, G⟩ := p
    intro pre g
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      rw [stepAux_head]
      simp
    · rw [stepAux_tail C hℓ]
      simp [hℓ, ih]

theorem TState.labels_step [DecidableEq ι] (C : RankCtx α) (ℓ : ι) (s : TState ι α) :
    (s.step C ℓ).labels = s.labels.erase ℓ :=
  stepAux_labels C ℓ s.tail [] s.head

theorem TState.occ_step [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {ℓ m : ι} (hne : m ≠ ℓ) (s : TState ι α) (hs : s.InvG C) {P x k y S b : List α}
    (h : s.Occ C m P x k y S b) :
    ∃ P' x' y' S' b', (s.step C ℓ).Occ C m P' x' k y' S' b' ∧ b'.length = b.length ∧
      Near C b x.length x'.length ∧ Near C b y.length y'.length ∧
      (predOf m none s.labels ≠ some ℓ → x'.length = x.length) ∧
      (succOf m s.labels ≠ some ℓ → y'.length = y.length) := by
  obtain ⟨hw, yp, cl, hi⟩ := hs
  have hcan : [] ++ s.head ++ flat s.tail ∈ C.Can := by simpa [TState.word] using hw
  exact (BurnsideOdd.occ_step hC hS1 hSle hτS hne s.tail [] s.head yp [] [] [] cl 0 hcan hi
    (fun h => absurd rfl h)).1 P x k y S b h

theorem TState.run_append_singleton [DecidableEq ι] (C : RankCtx α) (σ : List ι) (p : ι)
    (s : TState ι α) : s.run C (σ ++ [p]) = (s.run C σ).step C p := by
  simp [TState.run, List.foldl_append]

theorem TState.occ_run_x [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {m : ι} :
    ∀ (σ : List ι) (s : TState ι α), s.InvG C → m ∉ σ →
      (∀ ℓ ∈ σ, predOf m none s.labels ≠ some ℓ) →
      ∀ {P x k y S b : List α}, s.Occ C m P x k y S b →
      ∃ P' x' y' S' b', (s.run C σ).Occ C m P' x' k y' S' b' ∧ b'.length = b.length ∧
        x'.length = x.length := by
  intro σ
  induction σ with
  | nil =>
    intro s _ _ _ P x k y S b h
    exact ⟨P, x, y, S, b, h, rfl, rfl⟩
  | cons ℓ σ ih =>
    intro s hs hm hp P x k y S b h
    have hmℓ : m ≠ ℓ := fun e => hm (by simp [e])
    obtain ⟨P₁, x₁, y₁, S₁, b₁, h₁, hb₁, -, -, hx₁, -⟩ := TState.occ_step hC hS1 hSle hτS hmℓ s hs h
    have hpe : predOf m none (s.step C ℓ).labels = predOf m none s.labels := by
      rw [TState.labels_step]
      exact predOf_erase (Ne.symm hmℓ) _ _ (hp ℓ (by simp))
    obtain ⟨P', x', y', S', b', h', hb', hx'⟩ := ih (s.step C ℓ)
      (TState.invG_step hC hS1 hSle hτS ℓ s hs) (fun e => hm (by simp [e]))
      (fun ℓ₂ h₂ => by rw [hpe]; exact hp ℓ₂ (by simp [h₂])) h₁
    exact ⟨P', x', y', S', b', h', by rw [hb', hb₁], by rw [hx', hx₁ (hp ℓ (by simp))]⟩

theorem TState.occ_run_y [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {m : ι} :
    ∀ (σ : List ι) (s : TState ι α), s.InvG C → m ∉ σ →
      (∀ ℓ ∈ σ, succOf m s.labels ≠ some ℓ) →
      ∀ {P x k y S b : List α}, s.Occ C m P x k y S b →
      ∃ P' x' y' S' b', (s.run C σ).Occ C m P' x' k y' S' b' ∧ b'.length = b.length ∧
        y'.length = y.length := by
  intro σ
  induction σ with
  | nil =>
    intro s _ _ _ P x k y S b h
    exact ⟨P, x, y, S, b, h, rfl, rfl⟩
  | cons ℓ σ ih =>
    intro s hs hm hp P x k y S b h
    have hmℓ : m ≠ ℓ := fun e => hm (by simp [e])
    obtain ⟨P₁, x₁, y₁, S₁, b₁, h₁, hb₁, -, -, -, hy₁⟩ := TState.occ_step hC hS1 hSle hτS hmℓ s hs h
    have hpe : succOf m (s.step C ℓ).labels = succOf m s.labels := by
      rw [TState.labels_step]
      exact succOf_erase (Ne.symm hmℓ) _ (hp ℓ (by simp))
    obtain ⟨P', x', y', S', b', h', hb', hy'⟩ := ih (s.step C ℓ)
      (TState.invG_step hC hS1 hSle hτS ℓ s hs) (fun e => hm (by simp [e]))
      (fun ℓ₂ h₂ => by rw [hpe]; exact hp ℓ₂ (by simp [h₂])) h₁
    exact ⟨P', x', y', S', b', h', by rw [hb', hb₁], by rw [hy', hy₁ (hp ℓ (by simp))]⟩

theorem TState.occ_run_left [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {m : ι} {σ : List ι} (hnd : σ.Nodup) (hm : m ∉ σ) (s : TState ι α) (hs : s.InvG C)
    {P x k y S b : List α} (h : s.Occ C m P x k y S b) :
    ∃ P' x' y' S' b', (s.run C σ).Occ C m P' x' k y' S' b' ∧ b'.length = b.length ∧
      Near C b x.length x'.length ∧
      ((∀ ℓ ∈ σ, predOf m none s.labels ≠ some ℓ) → x'.length = x.length) := by
  have hb := occAux_root _ _ _ h
  by_cases hp : ∃ p ∈ σ, predOf m none s.labels = some p
  · obtain ⟨p, hpσ, hpp⟩ := hp
    have hperm : σ.Perm (σ.erase p ++ [p]) :=
      (List.perm_cons_erase hpσ).trans (List.perm_append_singleton p (σ.erase p)).symm
    rw [TState.run_perm_of_invG hC hS1 hSle hτS hperm hnd s hs, TState.run_append_singleton]
    obtain ⟨P₀, x₀, y₀, S₀, b₀, h₀, hb₀, hx₀⟩ := TState.occ_run_x hC hS1 hSle hτS (σ.erase p) s hs
      (fun e => hm (List.mem_of_mem_erase e))
      (fun ℓ hℓ => by
        rw [hpp]
        intro e
        have e' : p = ℓ := Option.some.inj e
        rw [← e'] at hℓ
        exact (List.Nodup.mem_erase_iff hnd).mp hℓ |>.1 rfl) h
    have hmp : m ≠ p := fun e => hm (by rw [e]; exact hpσ)
    obtain ⟨P', x', y', S', b', h', hb', ⟨hn1, hn2⟩, -, -, -⟩ :=
      TState.occ_step hC hS1 hSle hτS hmp (s.run C (σ.erase p)) (TState.invG_run hC hS1 hSle hτS _ s hs) h₀
    rw [hb₀, hx₀] at hn1 hn2
    refine ⟨P', x', y', S', b', h', by rw [hb', hb₀], ⟨hn1, hn2⟩, ?_⟩
    intro hall
    exact absurd hpp (hall p hpσ)
  · have hall : ∀ ℓ ∈ σ, predOf m none s.labels ≠ some ℓ := fun ℓ hℓ e => hp ⟨ℓ, hℓ, e⟩
    obtain ⟨P', x', y', S', b', h', hb', hx'⟩ := TState.occ_run_x hC hS1 hSle hτS σ s hs hm hall h
    refine ⟨P', x', y', S', b', h', hb', ?_, fun _ => hx'⟩
    rw [hx']
    exact hC.near_refl hb _

theorem TState.occ_run_right [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {m : ι} {σ : List ι} (hnd : σ.Nodup) (hm : m ∉ σ) (s : TState ι α) (hs : s.InvG C)
    {P x k y S b : List α} (h : s.Occ C m P x k y S b) :
    ∃ P' x' y' S' b', (s.run C σ).Occ C m P' x' k y' S' b' ∧ b'.length = b.length ∧
      Near C b y.length y'.length ∧
      ((∀ ℓ ∈ σ, succOf m s.labels ≠ some ℓ) → y'.length = y.length) := by
  have hb := occAux_root _ _ _ h
  by_cases hp : ∃ p ∈ σ, succOf m s.labels = some p
  · obtain ⟨p, hpσ, hpp⟩ := hp
    have hperm : σ.Perm (σ.erase p ++ [p]) :=
      (List.perm_cons_erase hpσ).trans (List.perm_append_singleton p (σ.erase p)).symm
    rw [TState.run_perm_of_invG hC hS1 hSle hτS hperm hnd s hs, TState.run_append_singleton]
    obtain ⟨P₀, x₀, y₀, S₀, b₀, h₀, hb₀, hy₀⟩ := TState.occ_run_y hC hS1 hSle hτS (σ.erase p) s hs
      (fun e => hm (List.mem_of_mem_erase e))
      (fun ℓ hℓ => by
        rw [hpp]
        intro e
        have e' : p = ℓ := Option.some.inj e
        rw [← e'] at hℓ
        exact (List.Nodup.mem_erase_iff hnd).mp hℓ |>.1 rfl) h
    have hmp : m ≠ p := fun e => hm (by rw [e]; exact hpσ)
    obtain ⟨P', x', y', S', b', h', hb', -, ⟨hn1, hn2⟩, -, -⟩ :=
      TState.occ_step hC hS1 hSle hτS hmp (s.run C (σ.erase p)) (TState.invG_run hC hS1 hSle hτS _ s hs) h₀
    rw [hb₀, hy₀] at hn1 hn2
    refine ⟨P', x', y', S', b', h', by rw [hb', hb₀], ⟨hn1, hn2⟩, ?_⟩
    intro hall
    exact absurd hpp (hall p hpσ)
  · have hall : ∀ ℓ ∈ σ, succOf m s.labels ≠ some ℓ := fun ℓ hℓ e => hp ⟨ℓ, hℓ, e⟩
    obtain ⟨P', x', y', S', b', h', hb', hy'⟩ := TState.occ_run_y hC hS1 hSle hτS σ s hs hm hall h
    refine ⟨P', x', y', S', b', h', hb', ?_, fun _ => hy'⟩
    rw [hy']
    exact hC.near_refl hb _

theorem TState.occ_run [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms) (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2)
    {m : ι} {σ : List ι} (hnd : σ.Nodup) (hm : m ∉ σ) (s : TState ι α) (hs : s.InvG C)
    {P x k y S b : List α} (h : s.Occ C m P x k y S b) :
    ∃ P' x' y' S' b', (s.run C σ).Occ C m P' x' k y' S' b' ∧ b'.length = b.length ∧
      Near C b x.length x'.length ∧ Near C b y.length y'.length ∧
      ((∀ ℓ ∈ σ, predOf m none s.labels ≠ some ℓ) → x'.length = x.length) ∧
      ((∀ ℓ ∈ σ, succOf m s.labels ≠ some ℓ) → y'.length = y.length) := by
  obtain ⟨P₁, x₁, y₁, S₁, b₁, h₁, hb₁, hnx, hex⟩ := TState.occ_run_left hC hS1 hSle hτS hnd hm s hs h
  obtain ⟨P₂, x₂, y₂, S₂, b₂, h₂, -, hny, hey⟩ := TState.occ_run_right hC hS1 hSle hτS hnd hm s hs h
  obtain ⟨-, -, -, hy, -, -⟩ := TState.occ_unique hC h₁ h₂
  subst hy
  exact ⟨P₁, x₁, y₁, S₁, b₁, h₁, hb₁, hnx, hny, hex, hey⟩

end BurnsideOdd
