import BurnsideOdd.Frozen

namespace BurnsideOdd

variable {α ι : Type*}

def Before [DecidableEq ι] (i j : ι) : List ι → Prop
  | [] => False
  | c :: l => if c = i then j ∈ l else Before i j l

theorem before_mem [DecidableEq ι] {i j : ι} :
    ∀ l : List ι, Before i j l → i ∈ l ∧ j ∈ l := by
  intro l
  induction l with
  | nil =>
    intro h
    simp only [Before] at h
  | cons c l ih =>
    intro h
    by_cases hc : c = i
    · simp only [Before, hc, ↓reduceIte] at h
      exact ⟨by simp [hc], List.mem_cons_of_mem _ h⟩
    · simp only [Before, hc, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

theorem before_ne [DecidableEq ι] {i j : ι} :
    ∀ l : List ι, l.Nodup → Before i j l → i ≠ j := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [Before] at h
  | cons c l ih =>
    intro hnd h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hci : c = i
    · simp only [Before, hci, ↓reduceIte] at h
      intro e
      apply hc
      rw [hci, e]
      exact h
    · simp only [Before, hci, ↓reduceIte] at h
      exact ih hl h

theorem before_asymm [DecidableEq ι] {i j : ι} :
    ∀ l : List ι, l.Nodup → Before i j l → Before j i l → False := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [Before] at h
  | cons c l ih =>
    intro hnd h h'
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    have hij := before_ne _ hnd h
    by_cases hci : c = i
    · have hcj : c ≠ j := fun e => hij (hci.symm.trans e)
      simp only [Before, hcj, ↓reduceIte] at h'
      exact hc (by rw [hci]; exact (before_mem _ h').2)
    · simp only [Before, hci, ↓reduceIte] at h
      by_cases hcj : c = j
      · exact hc (by rw [hcj]; exact (before_mem _ h).2)
      · simp only [Before, hcj, ↓reduceIte] at h'
        exact ih hl h h'

theorem before_of_succOf [DecidableEq ι] {i j : ι} :
    ∀ l : List ι, succOf i l = some j → Before i j l := by
  intro l
  induction l with
  | nil =>
    intro h
    simp [succOf] at h
  | cons c l ih =>
    intro h
    by_cases hc : c = i
    · simp only [succOf, hc, ↓reduceIte] at h
      simp only [Before, hc, ↓reduceIte]
      cases l with
      | nil => simp at h
      | cons d l =>
        have hd : d = j := by simpa using h
        simp [hd]
    · simp only [succOf, hc, ↓reduceIte] at h
      simp only [Before, hc, ↓reduceIte]
      exact ih h

theorem before_succOf [DecidableEq ι] {j p i : ι} :
    ∀ l : List ι, l.Nodup → Before j p l → succOf p l = some i → Before j i l := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp only [Before] at h
  | cons c l ih =>
    intro hnd h hs
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    have hjp := before_ne _ hnd h
    by_cases hcj : c = j
    · have hcp : c ≠ p := fun e => hjp (hcj.symm.trans e)
      simp only [succOf, hcp, ↓reduceIte] at hs
      simp only [Before, hcj, ↓reduceIte]
      exact succOf_mem _ hs
    · simp only [Before, hcj, ↓reduceIte] at h ⊢
      have hcp : c ≠ p := fun e => hc (by rw [e]; exact (before_mem _ h).2)
      simp only [succOf, hcp, ↓reduceIte] at hs
      exact ih hl h hs

theorem before_of_succOf_of_before [DecidableEq ι] {i q j : ι} :
    ∀ l : List ι, l.Nodup → succOf i l = some q → Before q j l → Before i j l := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp [succOf] at h
  | cons c l ih =>
    intro hnd hs h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    have hq : q ∈ l := by
      by_cases hci : c = i
      · simp only [succOf, hci, ↓reduceIte] at hs
        cases l with
        | nil => simp at hs
        | cons e l =>
          have he : e = q := by simpa using hs
          simp [he]
      · simp only [succOf, hci, ↓reduceIte] at hs
        exact succOf_mem _ hs
    have hcq : c ≠ q := fun e => hc (by rw [e]; exact hq)
    simp only [Before, hcq, ↓reduceIte] at h
    by_cases hci : c = i
    · simp only [Before, hci, ↓reduceIte]
      exact (before_mem _ h).2
    · simp only [succOf, hci, ↓reduceIte] at hs
      simp only [Before, hci, ↓reduceIte]
      exact ih hl hs h

theorem before_of_succOf_before [DecidableEq ι] {j i p : ι} :
    ∀ l : List ι, l.Nodup → succOf j l = some i → Before j p l → p = i ∨ Before i p l := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp [succOf] at h
  | cons c l ih =>
    intro hnd hs h
    obtain ⟨hc, hl⟩ := List.nodup_cons.mp hnd
    by_cases hcj : c = j
    · simp only [succOf, hcj, ↓reduceIte] at hs
      simp only [Before, hcj, ↓reduceIte] at h
      cases l with
      | nil => simp at hs
      | cons e l =>
        have he : e = i := by simpa using hs
        have hci : c ≠ i := fun e' => hc (by rw [e', ← he]; simp)
        rcases List.mem_cons.mp h with hp | hp
        · exact Or.inl (hp.trans he)
        · right
          simp only [Before, hci, he, ↓reduceIte]
          exact hp
    · simp only [succOf, hcj, ↓reduceIte] at hs
      simp only [Before, hcj, ↓reduceIte] at h
      have hci : c ≠ i := fun e => hc (by rw [e]; exact succOf_mem _ hs)
      rcases ih hl hs h with h1 | h1
      · exact Or.inl h1
      · right
        simp only [Before, hci, ↓reduceIte]
        exact h1

theorem occAux_indep [DecidableEq ι] {C : RankCtx α} {m : ι}
    {P x k y S b P' x' k' y' S' b' : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g pre' g' : List α),
      OccAux C m P x k y S b pre g t → OccAux C m P' x' k' y' S' b' pre' g' t →
      k' = k ∧ y' ++ S' = y ++ S := by
  intro t
  induction t with
  | nil =>
    intro pre g pre' g' h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k₀, G⟩ := p
    intro pre g pre' g' h h'
    by_cases hℓ : ℓ = m
    · subst hℓ
      rw [occAux_head] at h h'
      obtain ⟨-, hk, hS, -⟩ := h
      obtain ⟨-, hk', hS', -⟩ := h'
      exact ⟨hk'.symm.trans hk, hS'.symm.trans hS⟩
    · rw [occAux_tail C hℓ] at h h'
      exact ih _ _ _ _ h h'

theorem occAux_step_after [DecidableEq ι] {C : RankCtx α} {j m : ι}
    {P x k y S b Q x' k' y' S' b' : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), (t.map (fun p => p.1)).Nodup →
      Before j m (t.map (fun p => p.1)) →
      OccAux C m P x k y S b pre g t →
      OccAux C m Q x' k' y' S' b' pre (stepAux C j pre g t).1 (stepAux C j pre g t).2 →
      k' = k ∧ y' ++ S' = y ++ S := by
  intro t
  induction t with
  | nil =>
    intro pre g _ _ h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k₀, G⟩ := p
    intro pre g hnd hbef hocc hocc'
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hℓt, hndt⟩ := hnd
    by_cases hℓ : ℓ = j
    · subst hℓ
      simp only [List.map_cons, Before, ↓reduceIte] at hbef
      have hne : ℓ ≠ m := fun e => hℓt (by rw [e]; exact hbef)
      rw [occAux_tail C hne] at hocc
      rw [stepAux_head] at hocc'
      dsimp only at hocc'
      exact occAux_indep t _ _ _ _ hocc hocc'
    · simp only [List.map_cons, Before, hℓ, ↓reduceIte] at hbef
      have hm : m ∈ t.map (fun p => p.1) := (before_mem _ hbef).2
      have hℓm : ℓ ≠ m := fun e => hℓt (by rw [e]; exact hm)
      rw [occAux_tail C hℓm] at hocc
      rw [stepAux_tail C hℓ] at hocc'
      dsimp only at hocc'
      rw [occAux_tail C hℓm] at hocc'
      exact ih _ _ hndt hbef hocc hocc'

theorem occAux_step_before [DecidableEq ι] {C : RankCtx α} {m j : ι}
    {P x k y S b Q x' k' y' S' b' : List α} :
    ∀ (t : List (ι × List α × List α)) (pre g : List α), (t.map (fun p => p.1)).Nodup →
      Before m j (t.map (fun p => p.1)) →
      OccAux C m P x k y S b pre g t →
      OccAux C m Q x' k' y' S' b' pre (stepAux C j pre g t).1 (stepAux C j pre g t).2 →
      k' = k ∧ Q ++ x' = P ++ x := by
  intro t
  induction t with
  | nil =>
    intro pre g _ _ h
    simp only [OccAux] at h
  | cons p t ih =>
    obtain ⟨ℓ, k₀, G⟩ := p
    intro pre g hnd hbef hocc hocc'
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hℓt, hndt⟩ := hnd
    by_cases hℓ : ℓ = m
    · subst hℓ
      simp only [List.map_cons, Before, ↓reduceIte] at hbef
      have hne : ℓ ≠ j := fun e => hℓt (by rw [e]; exact hbef)
      rw [occAux_head] at hocc
      rw [stepAux_tail C hne] at hocc'
      dsimp only at hocc'
      rw [occAux_head] at hocc'
      obtain ⟨hP, hk, -⟩ := hocc
      obtain ⟨hP', hk', -⟩ := hocc'
      exact ⟨hk'.symm.trans hk, hP'.symm.trans hP⟩
    · simp only [List.map_cons, Before, hℓ, ↓reduceIte] at hbef
      have hj : j ∈ t.map (fun p => p.1) := (before_mem _ hbef).2
      have hℓj : ℓ ≠ j := fun e => hℓt (by rw [e]; exact hj)
      rw [occAux_tail C hℓ] at hocc
      rw [stepAux_tail C hℓj] at hocc'
      dsimp only at hocc'
      rw [occAux_tail C hℓ] at hocc'
      exact ih _ _ hndt hbef hocc hocc'

namespace RankCtx

variable {C : RankCtx α}

theorem Axioms.frac_block (hC : C.Axioms) {b k₁ w k₃ : List α} (hb : b ∈ C.Root)
    (hf : FracPower b (k₁ ++ w ++ k₃)) (hw : w.length = (C.τ + 1) * b.length) :
    ∃ d ∈ C.Root, d.length = b.length ∧ w = (List.replicate (C.τ + 1) d).flatten := by
  have hbl := (hC.root_primitive b hb).length_pos
  obtain ⟨r, hr⟩ := hf.letters
  have hl' : (b.rotate (r + k₁.length)).length = b.length := List.length_rotate _ _
  have hpre : w <+: (List.replicate w.length (b.rotate (r + k₁.length))).flatten := by
    refine prefix_pow_of_letters (by rw [hl']; exact hbl) (fun i hi => ?_)
    have h1' : k₁.length + i < (k₁ ++ w).length := by rw [List.length_append]; omega
    have h2' : k₁.length ≤ k₁.length + i := by omega
    have h3 := hr (k₁.length + i) (by simp only [List.length_append]; omega)
    rw [List.getElem?_append_left h1', List.getElem?_append_right h2',
      Nat.add_sub_cancel_left] at h3
    rw [h3, pw_rotate hbl, Nat.add_assoc]
  have hτw : C.τ + 1 ≤ w.length := by
    rw [hw]
    exact Nat.le_mul_of_pos_right _ hbl
  have hp1 : (List.replicate (C.τ + 1) (b.rotate (r + k₁.length))).flatten <+:
      (List.replicate w.length (b.rotate (r + k₁.length))).flatten := by
    obtain ⟨e, he⟩ : ∃ e, w.length = (C.τ + 1) + e := ⟨w.length - (C.τ + 1), by omega⟩
    rw [he, flatten_replicate_add (C.τ + 1) e]
    exact List.prefix_append _ _
  have hlen : w.length =
      (List.replicate (C.τ + 1) (b.rotate (r + k₁.length))).flatten.length := by
    rw [length_flatten_replicate, hl', hw]
  exact ⟨b.rotate (r + k₁.length), hC.root_rotate b hb _, hl',
    (List.prefix_of_prefix_length_le hpre hp1 (Nat.le_of_eq hlen)).eq_of_length hlen⟩

theorem Axioms.hat_local_left (hC : C.Axioms) (hSle : C.S ≤ C.τ + 1) {d Z₁ Z₂ M₀ N u R b : List α}
    (hd : d ∈ C.Root) (hsep : C.Sep N)
    (hA : (Z₁ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N)) ++ u ++ R ∈ C.Can)
    (hmax : C.MaxOcc (Z₁ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N)) u R)
    (hb : b ∈ C.Root) (hfb : FracPower b u) (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (H₁ : C.HatOcc (Z₁ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N)) u R P₁ w₁ S₁)
    (H₂ : C.HatOcc (Z₂ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N)) u R P₂ w₂ S₂) :
    w₂ = w₁ := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    H₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := H₂
  have hbl := (hC.root_primitive b hb).length_pos
  have hτ1 := hC.tau_pos hb
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length =
      2 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1
  have haql : aq.length = b.length := hC.root_length_eq hb haq hfb (IsCompl.fracPower hvq) h1
  have halpos : 0 < a.length := by
    rw [hal]
    exact hbl
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [haql, hal])
      (by rw [hal]; omega)
  rw [haq_eq] at hvq
  have hvv : vq = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hvq
    have e : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e]
  rw [hvv] at Tq
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hcostq := hC.cost_remainder ha hv Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hv Tq
  have hvl := T.length_v
  have hvlq := Tq.length_v
  rw [hal] at hlen hcost hcostq hcsD hcsE hcsDq hcsEq
  have hv'len : (C.τ + 1) * a.length ≤ v'.length := by
    rw [hal]
    omega
  obtain ⟨w₀, hw₀, hrp⟩ := hv.rotate_pow halpos
  obtain ⟨c, hcdef⟩ : ∃ c, c = winv C.inv (a.rotate u.length) := ⟨_, rfl⟩
  rw [← hcdef] at hrp
  have hc : c ∈ C.Root := by
    rw [hcdef]
    exact hC.root_inv _ (hC.root_rotate a ha _)
  have hcl : c.length = b.length := by
    rw [hcdef, winv_length, List.length_rotate, hal]
  have hcpos : 0 < c.length := by
    rw [hcl]
    exact hbl
  have iE₁ : E₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrp]
    exact ⟨winv C.inv u ++ D₂ ++ v', [], by simp [T.hv, List.append_assoc]⟩
  have hE₁ : E₁.length < C.S * c.length :=
    hC.runs T.side_E₁ hc ⟨C.n, iE₁⟩ ⟨[], [], by simp⟩
  obtain ⟨ρ, δ, hkhs, hδ⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv u ++ D₂) ++ v' ++ E₁ = (List.replicate C.n c).flatten by
      rw [← hrp, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hE₁) (by rw [hcl]; omega)
  have iK₁ : K₁ <:+: (List.replicate C.n c).flatten := by
    rw [← hrp]
    exact ⟨winv C.inv u ++ G₂ ++ vq', [], by simp [Tq.hv, List.append_assoc]⟩
  have hK₁ : K₁.length < C.S * c.length :=
    hC.runs Tq.side_E₁ hc ⟨C.n, iK₁⟩ ⟨[], [], by simp⟩
  obtain ⟨ρq, δq, hvqs, hδq⟩ := pow_split_right (m₁ := C.S) (m₂ := C.τ + 1) hcpos
    (show (winv C.inv u ++ G₂) ++ vq' ++ K₁ = (List.replicate C.n c).flatten by
      rw [← hrp, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hK₁) (by rw [hcl]; omega)
  have eL : ∀ Z : List α, Z ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N) =
      (Z ++ (List.replicate C.τ d).flatten ++ (d ++ M₀)) ++ N := by
    intro Z
    simp [List.append_assoc]
  obtain ⟨ws, bw, hbw, hws, hwN, hwl⟩ := hsep
  have T' := T
  rw [eL] at T'
  obtain ⟨N₁, -, -, hL'⟩ := hC.isolated_left T' hbw hws hwN hwl
  have Tq' := Tq
  rw [eL] at Tq'
  obtain ⟨N₂, -, -, hLq'⟩ := hC.isolated_left Tq' hbw hws hwN hwl
  have hres₁ : C.can ((Z₁ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N)) ++ v ++ R) =
      Z₁ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N₁ ++ D₃ ++ v' ++ E₃ ++ R') := by
    rw [T.hres, hL']
    simp [List.append_assoc]
  have hres₂ : C.can ((Z₂ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N)) ++ v ++ R) =
      Z₂ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N₂ ++ G₃ ++ vq' ++ K₃ ++ Rq') := by
    rw [Tq.hres, hLq']
    simp [List.append_assoc]
  have hW := hC.turn_local_left hd hres₁ hres₂
  have hPx : P₁ ++ x₁ =
      Z₁ ++ (((List.replicate C.τ d).flatten ++ d) ++ (M₀ ++ N₁ ++ D₃)) := by
    rw [← hLh, hL']
    simp [List.append_assoc]
  have hfr : C.IsFrac (x₁ ++ v') := isFrac_infix hMw.1 ⟨[], y₁, by rw [hweq]; simp⟩
  have hx₁ : x₁.length < C.S * a.length :=
    hC.no_swallow ha hA hmax hv (by rw [hal]; omega) (by rw [hal]; omega) T hv'len
      ⟨P₁, hLh.symm⟩ hfr
  have hclaim : ∀ e, x₁ = e ++ (((List.replicate C.τ d).flatten ++ d) ++ (M₀ ++ N₁ ++ D₃)) →
      False := by
    intro e he
    obtain ⟨bh, hbh, nb, hnb⟩ := hfr
    have iv' : v' <:+: x₁ ++ v' := ⟨x₁, [], by simp⟩
    have hfbv' : FracPower bh v' := ⟨nb, iv'.trans hnb⟩
    have hfcv' : FracPower c v' := by
      refine ⟨C.n, ?_⟩
      rw [← hrp]
      exact ⟨winv C.inv u ++ D₂, E₁, by simp [T.hv, List.append_assoc]⟩
    have hbhc : bh.length = c.length :=
      hC.root_length_eq hc hbh hfcv' hfbv' (by rw [hcl, ← hal]; exact hv'len)
    have idd : (List.replicate C.τ d).flatten ++ d <:+: x₁ ++ v' :=
      ⟨e, M₀ ++ N₁ ++ D₃ ++ v', by rw [he]; simp [List.append_assoc]⟩
    have hfd : FracPower d ((List.replicate C.τ d).flatten ++ d) :=
      ⟨C.τ + 1, by rw [flatten_replicate_succ']⟩
    have hfbd : FracPower bh ((List.replicate C.τ d).flatten ++ d) := ⟨nb, idd.trans hnb⟩
    have hddl : ((List.replicate C.τ d).flatten ++ d).length = (C.τ + 1) * d.length := by
      rw [List.length_append, length_flatten_replicate]
      ring
    have hbhd : bh.length = d.length := hC.root_length_eq hd hbh hfd hfbd (by rw [hddl])
    have hxl : (C.τ + 1) * d.length ≤ x₁.length := by
      rw [he, ← hddl]
      simp only [List.length_append]
      omega
    rw [hal] at hx₁
    rw [← hbhd, hbhc, hcl] at hxl
    have hSb := Nat.mul_le_mul_right b.length hSle
    omega
  obtain ⟨Bf, hBf, hP₁⟩ : ∃ Bf, Bf ≠ [] ∧ P₁ = Z₁ ++ Bf := by
    rcases List.append_eq_append_iff.mp hPx with ⟨a', -, hx⟩ | ⟨c', hP, hQ⟩
    · exact (hclaim a' hx).elim
    · by_cases hc' : c' = []
      · rw [hc', List.nil_append] at hQ
        exact (hclaim [] (by rw [List.nil_append]; exact hQ.symm)).elim
      · exact ⟨c', hc', hP⟩
  rw [hweq, hP₁] at hMw
  have hMA : C.MaxOcc (Z₂ ++ Bf) (x₁ ++ v' ++ y₁) S₁ := hMw.change_left hBf
  have h6 : L' ++ D₃ ++ v' ++ E₃ ++ R' = (Z₁ ++ Bf) ++ x₁ ++ v' ++ (y₁ ++ S₁) := by
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hLh, hRh, hP₁]
  have h7 : Z₁ ++ ((List.replicate C.τ d).flatten ++
      (d ++ M₀ ++ N₁ ++ D₃ ++ v' ++ E₃ ++ R')) = Z₁ ++ (Bf ++ x₁ ++ v' ++ (y₁ ++ S₁)) := by
    have h := (hres₁.symm.trans T.hres).trans h6
    simpa [List.append_assoc] using h
  have h8 := List.append_cancel_left h7
  have hcomm : (Z₂ ++ Bf) ++ (x₁ ++ v' ++ y₁) ++ S₁ =
      C.can ((Z₂ ++ (List.replicate C.τ d).flatten ++ (d ++ M₀ ++ N)) ++ v ++ R) := by
    rw [hres₂, ← hW]
    have hBase : Z₂ ++ ((List.replicate C.τ d).flatten ++
        (d ++ M₀ ++ N₁ ++ D₃ ++ v' ++ E₃ ++ R')) = Z₂ ++ (Bf ++ x₁ ++ v' ++ (y₁ ++ S₁)) := by
      rw [h8]
    simpa [List.append_assoc] using hBase.symm
  have hMB : C.MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident_right hc T Tq hRh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

theorem Axioms.hat_local_right (hC : C.Axioms) (hSle : C.S ≤ C.τ + 1) {d Z₁ Z₂ M₀ N u L b : List α}
    (hd : d ∈ C.Root) (hsep : C.Sep N)
    (hA : L ++ u ++ ((N ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₁) ∈ C.Can)
    (hmax : C.MaxOcc L u ((N ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₁))
    (hb : b ∈ C.Root) (hfb : FracPower b u) (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (H₁ : C.HatOcc L u ((N ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₁) P₁ w₁ S₁)
    (H₂ : C.HatOcc L u ((N ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₂) P₂ w₂ S₂) :
    w₂ = w₁ := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    H₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := H₂
  have hbl := (hC.root_primitive b hb).length_pos
  have hτ1 := hC.tau_pos hb
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length =
      2 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1
  have haql : aq.length = b.length := hC.root_length_eq hb haq hfb (IsCompl.fracPower hvq) h1
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [haql, hal])
      (by rw [hal]; omega)
  rw [haq_eq] at hvq
  have hvv : vq = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hvq
    have e : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e]
  rw [hvv] at Tq
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hcostq := hC.cost_remainder ha hv Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hv Tq
  have hvl := T.length_v
  have hvlq := Tq.length_v
  rw [hal] at hlen hcost hcostq hcsD hcsE hcsDq hcsEq
  have hv'len : (C.τ + 1) * a.length ≤ v'.length := by
    rw [hal]
    omega
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv C.inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [T.hv]⟩
  have hD₂ : D₂.length < C.S * (winv C.inv a).length :=
    hC.runs T.side_D₂ hc₀ ⟨C.n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δ, ρ, hkhs, hδ⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, T.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal]; omega)
  have iG₂ : G₂ <:+: v := ⟨[], vq' ++ K₁, by simp [Tq.hv]⟩
  have hG₂ : G₂.length < C.S * (winv C.inv a).length :=
    hC.runs Tq.side_D₂ hc₀ ⟨C.n, iG₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δq, ρq, hvqs, hδq⟩ := pow_split (m₁ := C.S) (m₂ := C.τ + 1) hc₀pos
    (show G₂ ++ vq' ++ (K₁ ++ winv C.inv u) = (List.replicate C.n (winv C.inv a)).flatten by
      rw [← hv.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hG₂) (by rw [hc₀l, hal]; omega)
  have eR : ∀ Z : List α, (N ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z =
      N ++ (M₀ ++ d ++ (List.replicate C.τ d).flatten ++ Z) := by
    intro Z
    simp [List.append_assoc]
  obtain ⟨ws, bw, hbw, hws, hwN, hwl⟩ := hsep
  have T' := T
  rw [eR] at T'
  obtain ⟨N₁, -, -, hR'⟩ := hC.isolated_right T' hbw hws hwN hwl
  have Tq' := Tq
  rw [eR] at Tq'
  obtain ⟨N₂, -, -, hRq'⟩ := hC.isolated_right Tq' hbw hws hwN hwl
  have hres₁ : C.can (L ++ v ++ ((N ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₁)) =
      (L' ++ D₃ ++ v' ++ E₃ ++ N₁ ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₁ := by
    rw [T.hres, hR']
    simp [List.append_assoc]
  have hres₂ : C.can (L ++ v ++ ((N ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₂)) =
      (Lq ++ G₃ ++ vq' ++ K₃ ++ N₂ ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₂ := by
    rw [Tq.hres, hRq']
    simp [List.append_assoc]
  have hW := hC.turn_local_right hd hres₁ hres₂
  have hyS : y₁ ++ S₁ =
      ((E₃ ++ N₁ ++ M₀) ++ (d ++ (List.replicate C.τ d).flatten)) ++ Z₁ := by
    rw [← hRh, hR']
    simp [List.append_assoc]
  have hfr : C.IsFrac (v' ++ y₁) := isFrac_infix hMw.1 ⟨x₁, [], by rw [hweq]; simp⟩
  have hy₁ : y₁.length < C.S * a.length :=
    hC.no_swallow_right ha hA hmax hv (by rw [hal]; omega) (by rw [hal]; omega) T hv'len
      ⟨S₁, hRh.symm⟩ hfr
  have hclaim : ∀ e, y₁ = ((E₃ ++ N₁ ++ M₀) ++ (d ++ (List.replicate C.τ d).flatten)) ++ e →
      False := by
    intro e he
    obtain ⟨bh, hbh, nb, hnb⟩ := hfr
    have iv' : v' <:+: v' ++ y₁ := ⟨[], y₁, by simp⟩
    have hfbv' : FracPower bh v' := ⟨nb, iv'.trans hnb⟩
    have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
    have hfcv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
    have hbhc : bh.length = (winv C.inv a).length :=
      hC.root_length_eq hc₀ hbh hfcv' hfbv' (by rw [hc₀l]; exact hv'len)
    have idd : d ++ (List.replicate C.τ d).flatten <:+: v' ++ y₁ :=
      ⟨v' ++ (E₃ ++ N₁ ++ M₀), e, by rw [he]; simp [List.append_assoc]⟩
    have hfd : FracPower d (d ++ (List.replicate C.τ d).flatten) :=
      ⟨C.τ + 1, by rw [List.replicate_succ, List.flatten_cons]⟩
    have hfbd : FracPower bh (d ++ (List.replicate C.τ d).flatten) := ⟨nb, idd.trans hnb⟩
    have hddl : (d ++ (List.replicate C.τ d).flatten).length = (C.τ + 1) * d.length := by
      rw [List.length_append, length_flatten_replicate]
      ring
    have hbhd : bh.length = d.length := hC.root_length_eq hd hbh hfd hfbd (by rw [hddl])
    have hyl : (C.τ + 1) * d.length ≤ y₁.length := by
      rw [he, ← hddl]
      simp only [List.length_append]
      omega
    rw [hal] at hy₁
    rw [← hbhd, hbhc, hc₀l, hal] at hyl
    have hSb := Nat.mul_le_mul_right b.length hSle
    omega
  obtain ⟨Bf, hBf, hS₁⟩ : ∃ Bf, Bf ≠ [] ∧ S₁ = Bf ++ Z₁ := by
    rcases List.append_eq_append_iff.mp hyS with ⟨a', hQ, hS⟩ | ⟨c', hy, -⟩
    · by_cases ha' : a' = []
      · rw [ha', List.append_nil] at hQ
        exact (hclaim [] (by rw [List.append_nil]; exact hQ.symm)).elim
      · exact ⟨a', ha', hS⟩
    · exact (hclaim c' hy).elim
  rw [hweq, hS₁] at hMw
  have hMA : C.MaxOcc P₁ (x₁ ++ v' ++ y₁) (Bf ++ Z₂) := hMw.change_right hBf
  have h6 : L' ++ D₃ ++ v' ++ E₃ ++ R' = P₁ ++ x₁ ++ v' ++ (y₁ ++ (Bf ++ Z₁)) := by
    have e : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e, hLh, hRh, hS₁]
  have h7 : ((L' ++ D₃ ++ v' ++ E₃ ++ N₁ ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten) ++ Z₁ =
      (P₁ ++ x₁ ++ v' ++ y₁ ++ Bf) ++ Z₁ := by
    have h := (hres₁.symm.trans T.hres).trans h6
    simpa [List.append_assoc] using h
  have h8 := List.append_cancel_right h7
  have hcomm : P₁ ++ (x₁ ++ v' ++ y₁) ++ (Bf ++ Z₂) =
      C.can (L ++ v ++ ((N ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten ++ Z₂)) := by
    rw [hres₂, ← hW]
    have hBase : ((L' ++ D₃ ++ v' ++ E₃ ++ N₁ ++ M₀ ++ d) ++ (List.replicate C.τ d).flatten) ++
        Z₂ = (P₁ ++ x₁ ++ v' ++ y₁ ++ Bf) ++ Z₂ := by
      rw [h8]
    simpa [List.append_assoc] using hBase.symm
  have hMB : C.MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident hc₀ T Tq hLh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

end RankCtx

theorem TState.compl_step_far_left [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i j p : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hpi : succOf p s.labels = some i) (hjp : Before j p s.labels)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hp : p ∈ s.labels := succOf_mem_self _ hpi
  have hpi' : p ≠ i := succOf_ne s.labels hnd hpi
  have hjp' : j ≠ p := before_ne _ hnd hjp
  have hji : Before j i s.labels := before_succOf _ hnd hjp hpi
  have hji' : j ≠ i := before_ne _ hnd hji
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs hp
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, -, hsN₂, -, -, hPe, hyS⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hpi h₂ h
  have hs₂ := TState.invG_step hC hS1 hSle hτS j s hs
  have hnd₂ : (s.step C j).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase j
  have hp₂ : p ∈ (s.step C j).labels := TState.mem_labels_step C hp (Ne.symm hjp')
  obtain ⟨Pj, xj, kj, yj, Sj, bj, hoj⟩ := TState.occ_exists hs₂ hp₂
  obtain ⟨hkj, hySj⟩ := occAux_step_after s.tail [] s.head hnd hjp h₂ hoj
  rw [hkj] at hoj
  obtain ⟨-, hySq⟩ := occAux_step_after s.tail [] s.head hnd hji h hq
  have hpi₂ : succOf p (s.step C j).labels = some i := by
    rw [TState.labels_step,
      succOf_erase hjp' _ (by rw [hpi]; exact fun e => hji' (Option.some.inj e).symm), hpi]
  obtain ⟨-, yp₂, cl₂, hi₂⟩ := hs₂
  obtain ⟨N₁q, N₂q, -, -, -, -, hPeq, hySq2⟩ :=
    occAux_adj hC (s.step C j).tail [] (s.step C j).head yp₂ cl₂ hi₂ hnd₂ hpi₂ hoj hq
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, hxr, hyr⟩ :=
    TState.occ_step hC hS1 hSle hτS (Ne.symm hji') s hs h
  obtain ⟨-, hxq, -, hyq, -, -⟩ := TState.occ_unique hC hq hor
  have hxl : xq.length = x.length := by
    rw [hxq]
    refine hxr (fun hpred => ?_)
    rcases before_of_succOf_before _ hnd (succOf_of_predOf hnd hpred) hjp with e | e
    · exact hpi' e
    · exact before_asymm _ hnd e (before_of_succOf _ hpi)
  have hyl : yq.length = y.length := by
    rw [hyq]
    refine hyr (fun hsucc => ?_)
    exact before_asymm _ hnd (before_of_succOf _ hsucc) hji
  obtain ⟨hyq', hSq'⟩ := List.append_inj hySq hyl
  have h3 : N₂q ++ xq = N₂ ++ x := by
    have h4 : (N₂q ++ xq) ++ (k ++ (y ++ S)) = (N₂ ++ x) ++ (k ++ (y ++ S)) := by
      have h5 := hySq2.symm.trans (hySj.trans hyS)
      rw [hyq', hSq'] at h5
      simpa [List.append_assoc] using h5
    exact List.append_cancel_right h4
  obtain ⟨hN, hxx⟩ := List.append_inj' h3 hxl
  obtain ⟨wb, kb, hk₂, hwb⟩ : ∃ wb kb, k₂ = wb ++ kb ∧ wb.length = (C.τ + 1) * b₂.length :=
    ⟨k₂.take ((C.τ + 1) * b₂.length), k₂.drop ((C.τ + 1) * b₂.length),
      (List.take_append_drop _ _).symm, by rw [List.length_take]; omega⟩
  have hfk₂ : FracPower b₂ ([] ++ wb ++ kb) := by
    rw [List.nil_append, ← hk₂]
    exact RankCtx.fracPower_core hfb₂
  obtain ⟨d, hd, -, hwd⟩ := hC.frac_block hb₂ hfk₂ hwb
  rw [flatten_replicate_succ'] at hwd
  have hPform : P = (P₂ ++ x₂) ++ (List.replicate C.τ d).flatten ++ (d ++ kb ++ N₂) := by
    rw [hPe, hk₂, hwd]
    simp [List.append_assoc]
  have hPqform : Pq = (Pj ++ xj) ++ (List.replicate C.τ d).flatten ++ (d ++ kb ++ N₂) := by
    rw [hPeq, hN, hk₂, hwd]
    simp [List.append_assoc]
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h]
    exact hs.1
  rw [hxx, hyq', hSq', hPqform] at hhatq
  rw [hPform] at hhat hA hM
  exact hC.hat_local_left hSle hd hsN₂ hA hM hb hfb (by simp only [List.length_append]; omega) hμ
    hhat hhatq

theorem TState.compl_step_far_right [DecidableEq ι] {C : RankCtx α} (hC : C.Axioms)
    (hS1 : 1 ≤ C.S) (hSle : C.S ≤ C.τ + 1)
    (hτS : C.τ ≤ 2 * C.S + 2) {i j q : ι} (s : TState ι α) (hs : s.InvG C) (hnd : s.labels.Nodup)
    (hiq : succOf i s.labels = some q) (hqj : Before q j s.labels)
    {P x k y S b : List α} (h : s.Occ C i P x k y S b)
    (hμ : (x ++ k ++ y).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {P' w S' : List α} (hhat : C.HatOcc P (x ++ k ++ y) S P' w S')
    {Pq xq yq Sq bq : List α} (hq : (s.step C j).Occ C i Pq xq k yq Sq bq)
    {Pq' wq Sq' : List α} (hhatq : C.HatOcc Pq (xq ++ k ++ yq) Sq Pq' wq Sq') :
    wq = w := by
  have hqm : q ∈ s.labels := succOf_mem _ hiq
  have hqj' : q ≠ j := before_ne _ hnd hqj
  have hij : Before i j s.labels := before_of_succOf_of_before _ hnd hiq hqj
  have hij' : i ≠ j := before_ne _ hnd hij
  obtain ⟨hM, hb, hfb, hkb⟩ := occAux_data _ _ _ h
  obtain ⟨P₂, x₂, k₂, y₂, S₂, b₂, h₂⟩ := TState.occ_exists hs hqm
  obtain ⟨hM₂, hb₂, hfb₂, hkb₂⟩ := occAux_data _ _ _ h₂
  have hs' := hs
  obtain ⟨-, yp, cl, hi⟩ := hs'
  obtain ⟨N₁, N₂, hsN₁, -, hS, hPx₂, -, -⟩ :=
    occAux_adj hC s.tail [] s.head yp cl hi hnd hiq h h₂
  have hs₂ := TState.invG_step hC hS1 hSle hτS j s hs
  have hnd₂ : (s.step C j).labels.Nodup := by
    rw [TState.labels_step]
    exact hnd.erase j
  have hq₂ : q ∈ (s.step C j).labels := TState.mem_labels_step C hqm hqj'
  obtain ⟨Pj, xj, kj, yj, Sj, bj, hoj⟩ := TState.occ_exists hs₂ hq₂
  obtain ⟨hkj, hPxj⟩ := occAux_step_before s.tail [] s.head hnd hqj h₂ hoj
  rw [hkj] at hoj
  obtain ⟨-, hPxq⟩ := occAux_step_before s.tail [] s.head hnd hij h hq
  have hiq₂ : succOf i (s.step C j).labels = some q := by
    rw [TState.labels_step,
      succOf_erase (Ne.symm hij') _ (by rw [hiq]; exact fun e => hqj' (Option.some.inj e)), hiq]
  obtain ⟨-, yp₂, cl₂, hi₂⟩ := hs₂
  obtain ⟨N₁q, N₂q, -, -, hSq, hPxjq, -, -⟩ :=
    occAux_adj hC (s.step C j).tail [] (s.step C j).head yp₂ cl₂ hi₂ hnd₂ hiq₂ hq hoj
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, hxr, hyr⟩ := TState.occ_step hC hS1 hSle hτS hij' s hs h
  obtain ⟨-, hxq, -, hyq, -, -⟩ := TState.occ_unique hC hq hor
  have hxl : xq.length = x.length := by
    rw [hxq]
    refine hxr (fun hpred => ?_)
    exact before_asymm _ hnd (before_of_succOf _ (succOf_of_predOf hnd hpred)) hij
  have hyl : yq.length = y.length := by
    rw [hyq]
    refine hyr (fun hsucc => ?_)
    rw [hiq] at hsucc
    exact hqj' (Option.some.inj hsucc)
  obtain ⟨hPq', hxq'⟩ := List.append_inj' hPxq hxl
  have h3 : yq ++ N₁q = y ++ N₁ := by
    have h4 : (P ++ (x ++ k)) ++ (yq ++ N₁q) = (P ++ (x ++ k)) ++ (y ++ N₁) := by
      have h5 := hPxjq.symm.trans (hPxj.trans hPx₂)
      rw [hPq', hxq'] at h5
      simpa [List.append_assoc] using h5
    exact List.append_cancel_left h4
  obtain ⟨hyy, hN⟩ := List.append_inj h3 hyl
  obtain ⟨ka, wb, hk₂, hwb⟩ : ∃ ka wb, k₂ = ka ++ wb ∧ wb.length = (C.τ + 1) * b₂.length :=
    ⟨k₂.take (k₂.length - (C.τ + 1) * b₂.length), k₂.drop (k₂.length - (C.τ + 1) * b₂.length),
      (List.take_append_drop _ _).symm, by rw [List.length_drop]; omega⟩
  have hfk₂ : FracPower b₂ (ka ++ wb ++ []) := by
    rw [List.append_nil, ← hk₂]
    exact RankCtx.fracPower_core hfb₂
  obtain ⟨d, hd, -, hwd⟩ := hC.frac_block hb₂ hfk₂ hwb
  rw [List.replicate_succ, List.flatten_cons] at hwd
  have hSform : S = (N₁ ++ ka ++ d) ++ (List.replicate C.τ d).flatten ++ (y₂ ++ S₂) := by
    rw [hS, hk₂, hwd]
    simp [List.append_assoc]
  have hSqform : Sq = (N₁ ++ ka ++ d) ++ (List.replicate C.τ d).flatten ++ (yj ++ Sj) := by
    rw [hSq, hN, hk₂, hwd]
    simp [List.append_assoc]
  have hA : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word h]
    exact hs.1
  rw [hPq', hxq', hyy, hSqform] at hhatq
  rw [hSform] at hhat hA hM
  exact hC.hat_local_right hSle hd hsN₁ hA hM hb hfb (by simp only [List.length_append]; omega) hμ
    hhat hhatq

end BurnsideOdd
