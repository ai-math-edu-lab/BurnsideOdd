import BurnsideOdd.LemH12XG

namespace BurnsideOdd.CountGuard

open RankCtx L510 Thin

variable {α ι : Type*} {C : RankCtx α}

private theorem two_remainders (hC : C.Axioms) {P v w S₁ S₂ e A V₂ W₂ : List α} (he : e ∈ C.Root)
    (hvA : v = A ++ (List.replicate C.τ e).flatten ++ V₂)
    (hwA : w = A ++ (List.replicate C.τ e).flatten ++ W₂)
    {L₁ D₁₁ D₂₁ D₃₁ v₁ E₁₁ E₂₁ E₃₁ R₁ : List α}
    (T₁ : C.Type2 P S₁ v L₁ D₁₁ D₂₁ D₃₁ v₁ E₁₁ E₂₁ E₃₁ R₁)
    {L₂ D₁₂ D₂₂ D₃₂ v₂ E₁₂ E₂₂ E₃₂ R₂ : List α}
    (T₂ : C.Type2 P S₂ w L₂ D₁₂ D₂₂ D₃₂ v₂ E₁₂ E₂₂ E₃₂ R₂)
    (hD₁ : D₂₁.length ≤ A.length) (hD₂ : D₂₂.length ≤ A.length)
    (hE₁ : E₁₁.length ≤ V₂.length) (hE₂ : E₁₂.length ≤ W₂.length) :
    ∃ A₁ A₂ V₁ V₁', A = D₂₁ ++ A₁ ∧ A = D₂₂ ++ A₂ ∧
      v₁ = A₁ ++ (List.replicate C.τ e).flatten ++ V₁ ∧
      v₂ = A₂ ++ (List.replicate C.τ e).flatten ++ V₁' ∧
      L₁ ++ D₃₁ ++ A₁ = L₂ ++ D₃₂ ++ A₂ := by

  have split : ∀ {L D₁ D₂ D₃ v' E₁ E₂ E₃ R'' : List α} {S' v V₂ : List α}, v = A ++ (List.replicate C.τ e).flatten ++ V₂ →
      C.Type2 P S' v L D₁ D₂ D₃ v' E₁ E₂ E₃ R'' → D₂.length ≤ A.length →
      E₁.length ≤ V₂.length →
      ∃ A' V', A = D₂ ++ A' ∧ v' = A' ++ (List.replicate C.τ e).flatten ++ V' ∧
        C.can (P ++ v ++ S') = (L ++ D₃ ++ A') ++ (List.replicate C.τ e).flatten ++ (V' ++ E₃ ++ R'') ∧
        C.cls (L ++ D₃ ++ A') = C.cls P * C.cls A := by
    intro L D₁ D₂ D₃ v' E₁ E₂ E₃ R'' S' v V₂ hvA T hD hE
    have hpD : D₂ <+: A := List.prefix_of_prefix_length_le
      ⟨v' ++ E₁, by rw [← List.append_assoc, ← T.hv]⟩
      ⟨(List.replicate C.τ e).flatten ++ V₂, by rw [← List.append_assoc, ← hvA]⟩ hD
    obtain ⟨A', hA'⟩ := hpD
    have hsE : E₁ <:+ V₂ := List.suffix_of_suffix_length_le
      ⟨D₂ ++ v', by rw [← T.hv]⟩
      ⟨A ++ (List.replicate C.τ e).flatten, by rw [← hvA]⟩ hE
    obtain ⟨V', hV'⟩ := hsE
    have hv' : v' = A' ++ (List.replicate C.τ e).flatten ++ V' := by
      have h := T.hv.symm.trans hvA
      rw [← hA', ← hV'] at h
      have h2 : D₂ ++ (v' ++ E₁) = D₂ ++ ((A' ++ (List.replicate C.τ e).flatten ++ V') ++ E₁) := by
        simpa [List.append_assoc] using h
      exact List.append_cancel_right (List.append_cancel_left h2)
    refine ⟨A', V', hA'.symm, hv', ?_, ?_⟩
    · rw [T.hres, hv']
      simp [List.append_assoc]
    · have ht := hC.tri_cls _ _ _ T.triD
      rw [hC.cls_append, hC.cls_append, ← ht, T.hL, ← hA', hC.cls_append, hC.cls_append]
      simp only [mul_assoc]
  obtain ⟨A₁, V₁, hA₁, hv₁, hr₁, hc₁⟩ := split hvA T₁ hD₁ hE₁
  obtain ⟨A₂, V₁', hA₂, hv₂, hr₂, hc₂⟩ := split hwA T₂ hD₂ hE₂
  have m₁ : (L₁ ++ D₃₁ ++ A₁) ++ (List.replicate C.τ e).flatten ++ (V₁ ++ E₃₁ ++ R₁) ∈ C.Can := by
    rw [← hr₁]
    exact hC.can_mem _
  have m₂ : (L₂ ++ D₃₂ ++ A₂) ++ (List.replicate C.τ e).flatten ++ (V₁' ++ E₃₂ ++ R₂) ∈ C.Can := by
    rw [← hr₂]
    exact hC.can_mem _
  exact ⟨A₁, A₂, V₁, V₁', hA₁, hA₂, hv₁, hv₂,
    hC.left_determined he m₁ m₂ (hc₁.trans hc₂.symm)⟩

private theorem first_phase {a u v : List α} (hv : C.IsCompl a u v)
    (hn : 0 < C.n) (hu : a.length ≤ u.length) : u.take a.length = a := by
  obtain ⟨w,hw,_⟩ := hv
  rw [← List.take_append_of_le_length (l₂ := w) hu, hw, show C.n = (C.n-1)+1 by omega,
    List.replicate_succ, List.flatten_cons, List.take_left]

variable [DecidableEq ι]

theorem psim_clipped_turn (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ι α}
    (hs : s.InvG C) (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup)
    {D : ι → Prop} {Z : List α} (h : PSim C s t D Z) {a₀ : ι} (ha₀t : a₀ ∈ t.labels)
    {P x k y S c x' k' y' S₂ c' : List α} (ho : s.Occ C a₀ P x k y S c)
    (ho' : t.Occ C a₀ P x' k' y' S₂ c') (heql : c'.length = c.length)
    (phase : (x ++ k ++ y).take c.length = (x' ++ k' ++ y').take c'.length)
    (hμ₂ : (x' ++ k' ++ y').length + (3*C.S+2*C.τ+1)*c'.length ≤ C.n*c'.length)
    (hμ : (x ++ k ++ y).length + (3 * C.S + 2 * C.τ + 1) * c.length ≤ C.n * c.length) :
    ∃ W₀ F e Z₁ Z₂, e ∈ C.Root ∧ FracPower e F ∧ C.S * e.length ≤ F.length ∧
      (s.step C a₀).word = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z₁ ∧
      (t.step C a₀).word = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z₂ ∧
      PSim C (s.step C a₀) (t.step C a₀) (fun b => D b ∧ Before b a₀ s.labels)
        (W₀ ++ F ++ (List.replicate C.τ e).flatten) ∧
      ∀ b, D b → Before b a₀ s.labels → ∀ P₁ x₁ k₁ y₁ S₁ c₁,
        (s.step C a₀).Occ C b P₁ x₁ k₁ y₁ S₁ c₁ → (P₁ ++ (x₁ ++ k₁ ++ y₁)).length ≤ W₀.length := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ha, hv, h1, h2, T, -⟩ :=
    TState.turn_data K.ax K.τS hs ho
  obtain ⟨a₂, v₂, L'₂, D₁₂, D₂₂, D₃₂, v'₂, E₁₂, E₂₂, E₃₂, R'₂, ha₂, hv₂, -, -, T₂, -⟩ :=
    TState.turn_data K.ax K.τS ht ho'
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hlen : (C.τ + 1) * c.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hal : a.length = c.length :=
    K.ax.root_length_eq hcr ha hfc (RankCtx.IsCompl.fracPower hv) hlen
  obtain ⟨_,hcr',hfc',hkc'⟩ := occAux_data _ _ _ ho'
  have hlen' : (C.τ+1)*c'.length ≤ (x' ++ k' ++ y').length := by simp only [List.length_append]; omega
  have hal' := K.ax.root_length_eq hcr' ha₂ hfc' (RankCtx.IsCompl.fracPower hv₂) hlen'
  have hcl := (K.ax.root_primitive c hcr).length_pos
  have hpos : 0 < C.n := by
    by_contra! h0
    have := hv.length
    rw [show C.n = 0 by omega, Nat.zero_mul] at this
    have hbig : 0 < (C.τ+1)*c.length := Nat.mul_pos (by omega) hcl
    omega
  have eq : a = a₂ := by
    rw [← first_phase hv hpos (by rw [hal]; exact (Nat.le_mul_of_pos_left _ (show 0 < C.τ+1 by omega)).trans hlen),
      ← first_phase hv₂ hpos (by rw [hal']; exact (Nat.le_mul_of_pos_left _ (show 0 < C.τ+1 by omega)).trans hlen'),
      hal, hal']
    exact phase
  subst a₂

  have hc₀ := K.ax.root_inv a ha
  have hc₀l : (winv C.inv a).length = a.length := winv_length _ _
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hvlen := hv.length
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, lBase, lMid⟩ := lin_S C.S C.τ a.length
  have e31 : (3 * C.S + 2 * C.τ + 1) * a.length =
      3 * (C.S * a.length) + 2 * (C.τ * a.length) + a.length := by ring
  have e221 : (2 * C.S + 2 * C.τ + 1) * a.length =
      2 * (C.S * a.length) + 2 * (C.τ * a.length) + a.length := by ring
  have hτa : C.τ * a.length ≤ C.τ * a.length := le_rfl
  rw [← hal] at hμ
  have hvl' : (2 * C.S + 2 * C.τ + 1) * (winv C.inv a).length ≤ v.length := by
    rw [hc₀l]
    omega
  have hmn : 2 * C.S + 2 * C.τ + 1 ≤ C.n := by
    by_contra hcon
    have : C.n * a.length < (2 * C.S + 2 * C.τ + 1) * a.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hsplit := prefix_pow_split hvb hmn hvl'
  set V₂ := v.drop ((2 * C.S + 2 * C.τ + 1) * (winv C.inv a).length) with hV₂
  have hV₂l : C.S * a.length ≤ V₂.length := by
    rw [hV₂, List.length_drop, hc₀l]
    omega
  have hvb₂ : v₂ <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv₂.append_winv⟩
  have hvlen₂ := hv₂.length
  rw [heql, ← hal] at hμ₂
  have hvl₂ : (2*C.S+2*C.τ+1)*(winv C.inv a).length ≤ v₂.length := by rw [hc₀l]; omega
  have hsplit₂ := prefix_pow_split hvb₂ hmn hvl₂
  let W₂ := v₂.drop ((2*C.S+2*C.τ+1)*(winv C.inv a).length)
  have hW₂l : C.S*a.length ≤ W₂.length := by dsimp [W₂]; rw [List.length_drop,hc₀l]; omega
  have hpw : (List.replicate (2 * C.S + 2 * C.τ + 1) (winv C.inv a)).flatten =
      ((List.replicate (C.S + C.τ + 1) (winv C.inv a)).flatten ++
        (List.replicate C.S (winv C.inv a)).flatten) ++
        (List.replicate C.τ (winv C.inv a)).flatten := by
    rw [← flatten_replicate_add, ← flatten_replicate_add]
    congr 2
    omega
  set A := (List.replicate (C.S + C.τ + 1) (winv C.inv a)).flatten ++
    (List.replicate C.S (winv C.inv a)).flatten with hA
  have hvA : v = A ++ (List.replicate C.τ (winv C.inv a)).flatten ++ V₂ := by
    rw [hsplit, hpw]
  have hvA₂ : v₂ = A ++ (List.replicate C.τ (winv C.inv a)).flatten ++ W₂ := by
    rw [hsplit₂, hpw]
  have hAl : A.length = (2 * C.S + C.τ + 1) * a.length := by
    rw [hA, List.length_append, length_flatten_replicate, length_flatten_replicate, hc₀l]
    ring
  obtain ⟨hcsD, hcsE, -⟩ := K.ax.cost_sides ha hv T
  obtain ⟨hcsD₂, hcsE₂, -⟩ := K.ax.cost_sides ha hv₂ T₂
  obtain ⟨A₁, A₂, V₁, V₁', hA₁, hA₂, hv₁, hv'₂, hW⟩ := two_remainders K.ax hc₀ hvA hvA₂ T T₂
    (by omega) (by omega) (by omega) (by omega)

  have getG : ∀ {D A' : List α}, A = D ++ A' → D.length < C.S * a.length →
      ∃ G, A' = G ++ (List.replicate C.S (winv C.inv a)).flatten ∧
        (List.replicate (C.S + C.τ + 1) (winv C.inv a)).flatten = D ++ G := by
    intro D A' hDA hDl
    rw [hA] at hDA
    rcases List.append_eq_append_iff.mp hDA with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
    · exfalso
      have := congrArg List.length h1
      rw [List.length_append, length_flatten_replicate, hc₀l] at this
      have : (C.S + C.τ + 1) * a.length = C.S * a.length + C.τ * a.length + a.length := by ring
      omega
    · exact ⟨c', h2, h1⟩
  obtain ⟨G, hA₁G, hGD⟩ := getG hA₁ hcsD
  obtain ⟨G₂, hA₂G, hGD₂⟩ := getG hA₂ hcsD₂
  have hGl : G.length + D₂.length = (C.S + C.τ + 1) * a.length := by
    have := congrArg List.length hGD
    rw [List.length_append, length_flatten_replicate, hc₀l] at this
    omega
  set W₀ := L' ++ D₃ ++ G with hW₀
  have hW₀₂ : L'₂ ++ D₃₂ ++ G₂ = W₀ := by
    rw [hA₁G, hA₂G] at hW
    have h3 : (L'₂ ++ D₃₂ ++ G₂) ++ (List.replicate C.S (winv C.inv a)).flatten =
        W₀ ++ (List.replicate C.S (winv C.inv a)).flatten := by
      rw [hW₀]
      simpa [List.append_assoc] using hW.symm
    exact List.append_cancel_right h3

  have hsw : (s.step C a₀).word = W₀ ++ (List.replicate C.S (winv C.inv a)).flatten ++
      (List.replicate C.τ (winv C.inv a)).flatten ++ (V₁ ++ E₃ ++ R') := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS s hs ho ha hv, T.hres, hv₁, hA₁G, hW₀]
    simp [List.append_assoc]
  have htw : (t.step C a₀).word = W₀ ++ (List.replicate C.S (winv C.inv a)).flatten ++
      (List.replicate C.τ (winv C.inv a)).flatten ++ (V₁' ++ E₃₂ ++ R'₂) := by
    rw [TState.step_word_of_occ K.ax K.S1 K.Sle K.τS t ht ho' ha hv₂, T₂.hres, hv'₂, hA₂G,
      ← hW₀₂]
    simp [List.append_assoc]
  set Z' := W₀ ++ (List.replicate C.S (winv C.inv a)).flatten ++
    (List.replicate C.τ (winv C.inv a)).flatten with hZ'
  have hZ's : Z' <+: (s.step C a₀).word := ⟨_, hsw.symm⟩
  have hZ't : Z' <+: (t.step C a₀).word := ⟨_, htw.symm⟩
  have hZ'l : W₀.length < Z'.length := by
    simp only [hZ', List.length_append, length_flatten_replicate, hc₀l]
    have hτ1 := K.ax.tau_pos ha
    have : 0 < C.τ * a.length := Nat.mul_pos (by omega) (by omega)
    omega
  have hA0 : P ++ (x ++ k ++ y) ++ S ∈ C.Can := by
    rw [← TState.occ_word ho]
    exact hs.1

  have hbound : ∀ b, D b → Before b a₀ s.labels → ∀ P₁ x₁ k₁ y₁ S₁ c₁,
      (s.step C a₀).Occ C b P₁ x₁ k₁ y₁ S₁ c₁ → (P₁ ++ (x₁ ++ k₁ ++ y₁)).length ≤ W₀.length := by
    intro b hb hba P₁ x₁ k₁ y₁ S₁ c₁ h₁
    obtain ⟨Pb, xb, kb, yb, Sb, cb, hob⟩ := TState.occ_exists hs (h.mem b hb).1
    obtain ⟨y₃, S₃, c₃, h₃, -⟩ := TC.occ_step_keep_left K hs hnd hba hob
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax h₁ h₃
    subst e1 e2 e3 e4 e5
    obtain ⟨Q₂, hL'⟩ := core_in_L' K hs hnd hba ho hob T
    obtain ⟨hM₁, hc₁, hfc₁, hkc₁⟩ := occAux_data _ _ _ h₁
    obtain ⟨-, hcb, hfcb, hkcb⟩ := occAux_data _ _ _ hob
    by_contra hgt
    have hw := (TState.occ_word h₁).symm.trans hsw
    simp only [hZ'] at hw
    have hW₀e : W₀ = (P₁ ++ x₁) ++ (k₁ ++ Q₂ ++ D₃ ++ G) := by
      rw [hW₀, hL']
      simp [List.append_assoc]
    rw [hW₀e] at hw
    have hw2 : (P₁ ++ x₁) ++ ((k₁ ++ y₁) ++ S₁) = (P₁ ++ x₁) ++ ((k₁ ++ Q₂ ++ D₃ ++ G) ++
        ((List.replicate C.S (winv C.inv a)).flatten ++
          (List.replicate C.τ (winv C.inv a)).flatten ++ (V₁ ++ E₃ ++ R'))) := by
      simpa [List.append_assoc] using hw
    have hw3 := List.append_cancel_left hw2
    have hpre : k₁ ++ Q₂ ++ D₃ ++ G <+: k₁ ++ y₁ := by
      refine List.prefix_of_prefix_length_le ⟨_, hw3.symm⟩ ⟨S₁, rfl⟩ ?_
      have := congrArg List.length hW₀e
      simp only [List.length_append] at this hgt ⊢
      omega
    have hfr : C.IsFrac (k₁ ++ Q₂ ++ D₃ ++ G) := by
      refine ⟨c₁, hc₁, ?_⟩
      obtain ⟨nn, hnn⟩ := hfc₁
      exact ⟨nn, (hpre.isInfix.trans ⟨x₁, [], by simp [List.append_assoc]⟩).trans hnn⟩
    have hGv : G <+: v' := ⟨(List.replicate C.S (winv C.inv a)).flatten ++
        (List.replicate C.τ (winv C.inv a)).flatten ++ V₁, by
      rw [hv₁, hA₁G]
      simp [List.append_assoc]⟩
    have hcbl := (K.ax.root_primitive cb hcb).length_pos
    have hkS : C.S * cb.length ≤ k₁.length := by
      have : C.S * cb.length ≤ (C.τ + 1) * cb.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have eS1 : (C.S + C.τ + 1) * a.length = C.S * a.length + C.τ * a.length + a.length := by ring
    have eT1 : (C.τ + 1) * a.length = C.τ * a.length + a.length := by ring
    exact no_reach K.ax ha hA0 hM hv h1 h2 T hGv (by omega) (Q := P₁ ++ x₁) (by rw [hL'])
      hcb (RankCtx.fracPower_core hfcb) hkS hfr
  refine ⟨W₀, (List.replicate C.S (winv C.inv a)).flatten, winv C.inv a, V₁ ++ E₃ ++ R',
    V₁' ++ E₃₂ ++ R'₂, hc₀, ⟨C.S, List.infix_refl _⟩,
    by rw [length_flatten_replicate], hsw, htw, ⟨hZ's, hZ't, fun b hb => ?_, ?_⟩, hbound⟩
  · have hba : b ≠ a₀ := before_ne _ hnd hb.2
    exact ⟨TState.mem_labels_step C (h.mem b hb.1).1 hba,
      TState.mem_labels_step C (h.mem b hb.1).2 hba⟩
  · rintro b ⟨hb, hba⟩ P₁ x₁ k₁ y₁ S₁ c₁ h₁
    have hend := hbound b hb hba P₁ x₁ k₁ y₁ S₁ c₁ h₁
    have hlt0 : (P₁ ++ (x₁ ++ k₁ ++ y₁)).length < Z'.length := lt_of_le_of_lt hend hZ'l
    obtain ⟨hbs, hbt⟩ := h.mem b hb
    obtain ⟨Pb, xb, kb, yb, Sb, cb, hob⟩ := TState.occ_exists hs hbs
    obtain ⟨-, xb', kb', yb', Sb', cb', hob', hub⟩ := h.occ b hb Pb xb kb yb Sb cb hob
    obtain ⟨y₃, S₃, c₃, h₃, -⟩ := TC.occ_step_keep_left K hs hnd hba hob
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := TState.occ_unique K.ax h₁ h₃
    subst e1 e2 e3 e4 e5
    have hne : b ≠ a₀ := before_ne _ hnd hba
    have e' := TC.before_transfer K hs hnd ht hndt hba hbt ha₀t hne hob ho hob' ho'
    obtain ⟨y₄, S₄, c₄, h₄, -⟩ := TC.occ_step_keep_left K ht hndt e' hob'
    have w3 := TState.occ_word h₁
    obtain ⟨S₆, h₆, hM₆⟩ := maxOcc_prefix_transfer hZ's hZ't w3 (occAux_data _ _ _ h₁).1
      (by simpa only [List.length_append] using hlt0)
    obtain ⟨-, ew, -⟩ := RankCtx.maxOcc_eq_of_start h₆ (TState.occ_word h₄) hM₆
      (occAux_data _ _ _ h₄).1 rfl
    exact ⟨hlt0, xb', kb', y₄, S₄, c₄, h₄, ew⟩

end BurnsideOdd.CountGuard

namespace BurnsideOdd.CountGuard

open RankCtx L510 Thin Ind S71 S71b S71c S71d GapMid

variable {α ι : Type*} {C : RankCtx α}

private theorem head_step_side [DecidableEq ι] {s : TState ι α} {q i : ι}
    {ρ : List ι} {z : List α} {B : ℕ} (h : q ≠ i) :
    s.Side C (q::ρ) i z B ↔ (s.step C q).Side C ρ i z B := by
  have e : ¬(q == i) = true := by simpa using h
  simp [TState.Side, h.symm, List.erase_cons_tail e,TState.run]

theorem clipped_exterior_sides (K : TC.Std C) (hSτ : C.S ≤ C.τ) {s t : TState ℕ α}
    (hs : s.InvG C) (hnd : s.labels.Nodup) (ht : t.InvG C) (hndt : t.labels.Nodup)
    {D : ℕ → Prop} {Z : List α} (h : PSim C s t D Z) {q : ℕ} (hqt : q ∈ t.labels)
    {P x k y S c x' k' y' S₂ c' : List α} (ho : s.Occ C q P x k y S c)
    (ho' : t.Occ C q P x' k' y' S₂ c') (heql : c'.length = c.length)
    (phase : (x ++ k ++ y).take c.length = (x' ++ k' ++ y').take c'.length)
    (hμ₂ : (x' ++ k' ++ y').length + (3*C.S+2*C.τ+1)*c'.length ≤ C.n*c'.length)
    (hμ : (x ++ k ++ y).length + (3*C.S+2*C.τ+1)*c.length ≤ C.n*c.length)
    (Bs : (s.step C q).Bounded C) (Bt : (t.step C q).Bounded C)
    {W : List ℕ} {ℓ : ℕ} (lw : ℓ ∈ W)
    (domain : ∀ j ∈ W, D j ∧ Before j q s.labels)
    (last : ∀ j ∈ W, j ≠ ℓ → Before j ℓ s.labels)
    {ρ : List ℕ} (nd : ρ.Nodup) (cfg : ∀ j ∈ ρ, j ∈ W)
    {i : ℕ} (iw : i ∈ W) {z : List α} {B : ℕ} :
    s.Side C (q::ρ) i z B → t.Side C (q::ρ) i z B := by
  obtain ⟨W₀,F,e,Z₁,Z₂,he,hF,size,eqs,eqt,sim,before⟩ :=
    psim_clipped_turn K hSτ hs hnd ht hndt h hqt ho ho' heql phase hμ₂ hμ
  have hsb := TState.invG_step K.ax K.S1 K.Sle K.τS q s hs
  have htb := TState.invG_step K.ax K.S1 K.Sle K.τS q t ht
  have neq (j) (jw : j ∈ W) : q ≠ j := (before_ne _ hnd (domain j jw).2).symm
  obtain ⟨P₀,x₀,k₀,y₀,S₀,b₀,occ⟩ := TState.occ_exists hsb (sim.mem ℓ (domain ℓ lw)).1
  obtain ⟨_,x₀',k₀',y₀',S₀',b₀',occ',eq⟩ := sim.occ ℓ (domain ℓ lw) _ _ _ _ _ _ occ
  have room := before ℓ (domain ℓ lw).1 (domain ℓ lw).2 _ _ _ _ _ _ occ
  have pref : P₀ ++ (x₀ ++ k₀ ++ y₀) <+: W₀ :=
    List.prefix_of_prefix_length_le ⟨S₀,(TState.occ_word occ).symm⟩
      ⟨F ++ (List.replicate C.τ e).flatten ++ Z₁, by rw [eqs]; simp [List.append_assoc]⟩ room
  obtain ⟨rest,er⟩ := pref
  have tails {u S Z : List α} (hu : u = x₀ ++ k₀ ++ y₀)
      (ee : P₀ ++ u ++ S = W₀ ++ F ++ (List.replicate C.τ e).flatten ++ Z) :
      S = (rest ++ F) ++ (List.replicate C.τ e).flatten ++ Z := by
    rw [hu,← er] at ee
    apply List.append_cancel_left (as := P₀ ++ (x₀ ++ k₀ ++ y₀))
    simpa only [List.append_assoc] using ee
  have sep : C.Sep (rest ++ F) := ⟨F,e,he,hF,⟨rest,[],by simp⟩,size⟩
  have bef (j) (jw : j ∈ W) (ne : j ≠ ℓ) : Before j ℓ (s.step C q).labels := by
    rw [TState.labels_step]
    exact (TC.before_erase (neq j jw) (neq ℓ lw) _).mpr (last j jw ne)
  intro side
  apply (head_step_side (neq i iw)).mpr
  apply Thin.side_dir K hSτ hsb (TC.labels_nodup_step C hnd q) htb (TC.labels_nodup_step C hndt q)
    Bs Bt sim domain lw bef occ occ' (M₀ := []) (Z₁ := Z₁) (Z₂ := Z₂) he sep ?_ ?_ nd cfg iw ((head_step_side (neq i iw)).mp side)
  · simpa using tails rfl ((TState.occ_word occ).symm.trans eqs)
  · simpa using tails eq.symm ((TState.occ_word occ').symm.trans eqt)

section Depth

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

theorem bounded_after_tester (hn : 377 ≤ n) {A : Wd m} (H : (C).WordHyp 53 A)
    (scan : A ∈ S47.SCan C ((n:ℚ)-116)) (q : ℕ) :
    ((TState.ofWord C 53 A).step C q).Bounded C := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  let s := TState.ofWord C 53 A
  have hs := TState.ofWord_invG hC H
  have nd := TState.ofWord_nodup hC H
  intro i hi P x k₁ y S b occ
  rw [TState.labels_step] at hi
  have ne : i ≠ q := by
    intro e
    subst i
    exact (not_mem_erase_self nd q) hi
  obtain ⟨P₀,x₀,k₀,y₀,S₀,b₀,o₀⟩ := TState.occ_exists hs (List.mem_of_mem_erase hi)
  have oc' : (s.run C [q]).Occ C i P x k₁ y S b := occ
  obtain ⟨bl,up,_,_⟩ := TState.occ_run_len hC H.S_pos H.S_le H.τ_le hs nd
    (List.nodup_singleton q) (by simpa using ne : i ∉ [q]) o₀ oc'
  obtain ⟨_,hr,hf,_⟩ := occAux_data _ _ _ o₀
  have word0 := TState.occ_word o₀
  rw [TState.ofWord_word] at word0
  have bd := scan.2 b₀ hr _ ⟨P₀,S₀,word0.symm⟩ hf
  have nat : (x₀++k₀++y₀).length+116*b₀.length ≤ n*b₀.length := by
    exact_mod_cast (show ((x₀++k₀++y₀).length : ℚ)+116*b₀.length ≤ (n:ℚ)*b₀.length by nlinarith [bd])
  rw [bl]
  change (x ++ k₁ ++ y).length + 73*b₀.length ≤ n*b₀.length
  change (x ++ k₁ ++ y).length < _ + 2*(10*b₀.length + 11*b₀.length) at up
  omega

end Depth

end BurnsideOdd.CountGuard

namespace BurnsideOdd.CountGuard

open RankCtx L510 Thin Ind S71 S71b S71c S71d GapMid LemFR

theorem candidate_before_guard {α : Type*} {C : RankCtx α} {θ : ℕ} {X R R' : List α}
    (hC : C.Axioms) (H : C.WordHyp θ (X ++ R)) (H' : C.WordHyp θ (X ++ R'))
    {lam m : ℕ → ℕ} {kind : Bool} {seq σ : List ℕ}
    (hc : (TState.ofWord C θ (X ++ R)).Cand C lam m kind seq σ)
    {ut q : ℕ} (hlast : seq.getLast? = some ut) (ltq : ut < q)
    (qlab : q ∈ (TState.ofWord C θ (X ++ R)).labels)
    (labels : ∀ j, j ≤ q → (j ∈ (TState.ofWord C θ (X ++ R)).labels ↔ j ∈ (TState.ofWord C θ (X ++ R')).labels))
    (agree : ∀ ρ : List ℕ, ρ.Nodup → (∀ j ∈ ρ, j ∈ (TState.ofWord C θ (X ++ R)).labels ∧ j ≤ q) →
      ∀ i, i ∈ (TState.ofWord C θ (X ++ R)).labels → i < q → ∀ z B,
      (TState.ofWord C θ (X ++ R)).Side C ρ i z B → (TState.ofWord C θ (X ++ R')).Side C ρ i z B) :
    (TState.ofWord C θ (X ++ R')).Cand C lam m kind seq σ := by
  set s := TState.ofWord C θ (X ++ R) with hsdef
  set t := TState.ofWord C θ (X ++ R') with htdef
  have K : TC.Std C := ⟨hC, H.S_pos, H.S_le, H.τ_le⟩
  have hs := TState.ofWord_invG hC H
  have ht := TState.ofWord_invG hC H'
  have hnd := TState.ofWord_nodup hC H
  have hndt := TState.ofWord_nodup hC H'
  have hBs := TState.ofWord_bounded hC H
  have hBt := TState.ofWord_bounded hC H'
  have hsort := TState.ofWord_sorted hC H
  have hsortt := TState.ofWord_sorted hC H'
  have hP := psim_ofWord hC H H' (R := R) (R' := R')
  have hcm := hc.common
  have hseqs : seq.Pairwise (· < ·) := hsort.sublist hcm.consecutive.sublist
  have hmemle : ∀ a ∈ seq, a ≤ ut := fun a ha => le_of_getLast hseqs hlast ha
  have hseql : ∀ a ∈ seq, a ∈ s.labels := fun a ha => hcm.consecutive.subset ha
  obtain ⟨y,hy,yq⟩ := succ_le_of_lt hsort (hseql ut (List.mem_of_getLast? hlast)) qlab ltq
  have hyt : succOf ut t.labels = some y := succOf_transfer hsort hsortt labels hy yq
  have hconsec : seq <:+: t.labels := infix_transfer hsort hsortt labels hcm.consecutive
    (fun a ha => (hmemle a ha).trans ltq.le)
  have tr : ∀ (ρ : List ℕ) (i : ℕ) (z : List α) (B : ℕ), ρ.Nodup → (∀ a ∈ ρ, a ∈ seq) →
      i ∈ seq → s.Side C ρ i z B → t.Side C ρ i z B := fun ρ i z B nd sub hi =>
        agree ρ nd (fun j hj => ⟨hseql j (sub j hj),(hmemle j (sub j hj)).trans ltq.le⟩)
          i (hseql i hi) (lt_of_le_of_lt (hmemle i hi) ltq) z B
  have hσs : ∀ a ∈ σ, a ∈ seq := hcm.sub
  have htog : ∀ a, a ∈ seq → ∀ c ∈ toggle a σ, c ∈ seq := by
    intro a ha c hc
    rcases mem_of_mem_toggle hc with e | e
    · exact e ▸ ha
    · exact hσs c e
  obtain ⟨z5,B5,hz,h55⟩ := hc.c5 ut y hlast (rightOf_of_succOf _ hy)
  have uy := ofWord_succOf_lt _ hsort hy
  have nd5 : (y::σ).Nodup := List.nodup_cons.mpr ⟨fun h => (Nat.not_le.mpr uy) (hmemle y (hσs y h)), hcm.nodup⟩
  have hz5 := agree _ nd5 (fun j hj => by
    rcases List.mem_cons.mp hj with rfl | hm
    · exact ⟨succOf_mem _ hy,yq⟩
    · exact ⟨hseql j (hσs j hm),(hmemle j (hσs j hm)).trans ltq.le⟩)
    ut (hseql ut (List.mem_of_getLast? hlast)) ltq z5 B5 hz
  refine ⟨⟨hconsec, hcm.two, hcm.sub, hcm.nodup, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  ·
    intro a₀ a₁ h0 h1
    have ha₀ : a₀ ∈ seq := List.mem_of_getElem? h0
    have ha₁ : a₁ ∈ seq := List.mem_of_getElem? h1
    obtain ⟨ρ, hρ, hρa, hcase⟩ := hcm.c1 a₀ a₁ h0 h1
    have hρs' : ∀ a ∈ ρ, a ∈ seq := fun a ha => by
      rcases hρa a ha with e | e
      · exact e ▸ ha₀
      · exact e ▸ ha₁
    have htg : ∀ b, b ∈ seq → ∀ c ∈ toggle b ρ, c ∈ seq := by
      intro b hb c hc
      rcases mem_of_mem_toggle hc with e | e
      · exact e ▸ hb
      · exact hρs' c e
    refine ⟨ρ, hρ, hρa, ?_⟩
    rcases hcase with ⟨z, z', B, B', hz, hz', hne⟩ | ⟨z, z', B, B', hz, hz', hne⟩
    · exact Or.inl ⟨z, z', B, B', tr ρ a₁ z B hρ hρs' ha₁ hz,
        tr _ a₁ z' B' (toggle_nodup hρ) (htg a₀ ha₀) ha₁ hz', hne⟩
    · exact Or.inr ⟨z, z', B, B', tr ρ a₀ z B hρ hρs' ha₀ hz,
        tr _ a₀ z' B' (toggle_nodup hρ) (htg a₁ ha₁) ha₀ hz', hne⟩
  ·
    intro a₀ a₁ h0 h1
    have ha₀ : a₀ ∈ seq := List.mem_of_getElem? h0
    have ha₁ : a₁ ∈ seq := List.mem_of_getElem? h1
    obtain ⟨z, z', B, B', hz, hz', h3, h3'⟩ := hcm.c3 a₀ a₁ h0 h1
    exact ⟨z, z', B, B', tr σ a₁ z B hcm.nodup hσs ha₁ hz,
      tr _ a₁ z' B' (toggle_nodup hcm.nodup) (htog a₀ ha₀) ha₁ hz', h3, h3'⟩
  ·
    intro p a a' hp ha ha'
    have haS : a ∈ seq := List.mem_of_getElem? ha
    have ha'S : a' ∈ seq := List.mem_of_getElem? ha'
    obtain ⟨z, B, hz, h4⟩ := hcm.c4 p a a' hp ha ha'
    exact ⟨z, B, tr _ a' z B (toggle_nodup hcm.nodup) (htog a haS) ha'S hz, h4⟩
  ·
    intro p a hp hp' ha
    have haS : a ∈ seq := List.mem_of_getElem? ha
    obtain ⟨z, B, hz, h2⟩ := hc.c2 p a hp hp' ha
    exact ⟨z, B, tr σ a z B hcm.nodup hσs haS hz, h2⟩
  ·
    intro a ha
    have haS : a ∈ seq := List.mem_of_getLast? ha
    obtain ⟨z, B, hz, h2⟩ := hc.last a ha
    exact ⟨z, B, tr σ a z B hcm.nodup hσs haS hz, h2⟩
  ·
    intro a ℓ ha hr
    have hau : a = ut := Option.some.inj (ha.symm.trans hlast)
    subst hau
    have haS : a ∈ seq := List.mem_of_getLast? ha
    obtain ⟨hlt, hℓt⟩ := rightOf_lt hsortt hr
    by_cases hℓy : ℓ = y
    · subst hℓy
      exact ⟨z5, B5, hz5, h55⟩
    ·
      obtain ⟨z, B, hz, h2⟩ := hc.last a ha
      have hz' := tr σ a z B hcm.nodup hσs haS hz
      have hℓσ : ℓ ∉ σ := fun hm => by have := hmemle ℓ (hσs ℓ hm); omega
      have hσℓ : (ℓ :: σ).Nodup := List.nodup_cons.mpr ⟨hℓσ, hcm.nodup⟩
      have hal : a ∈ t.labels := hconsec.subset haS
      obtain ⟨z₁, B₁, hz₁⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt hal hσℓ
      have h2s := hcm.two
      obtain ⟨p, hp⟩ : ∃ p, seq[seq.length - 2]? = some p :=
        ⟨seq[seq.length - 2]'(by omega), List.getElem?_eq_getElem _⟩
      have hla : seq[seq.length - 2 + 1]? = some a := by
        rw [show seq.length - 2 + 1 = seq.length - 1 by omega, ← List.getLast?_eq_getElem?]
        exact ha
      have hpa : succOf p t.labels = some a := succOf_of_infix hconsec hndt hp hla
      have hpa_lt : p < a := ofWord_succOf_lt _ hsortt hpa
      have hσl : ∀ c ∈ ℓ :: σ, c ∈ t.labels := by
        intro c hc
        rcases List.mem_cons.mp hc with e | e
        · rw [e]; exact hℓt
        · exact hconsec.subset (hσs c e)
      obtain ⟨hB, hlen⟩ := TState.side_congr' K.ax K.S1 K.Sle K.τS ht hndt hBt hpa hσℓ hcm.nodup
        hσl (fun c hc => hconsec.subset (hσs c hc))
        (by simp only [List.mem_cons]; constructor
            · rintro (e | e)
              · omega
              · exact e
            · exact Or.inr)
        (by simp only [List.mem_cons]; constructor
            · rintro (e | e)
              · omega
              · exact e
            · exact Or.inr)
        (by
          constructor
          · rintro ⟨m', hm', hsm⟩
            rw [hyt] at hsm
            have e := Option.some.inj hsm
            subst e
            rcases List.mem_cons.mp hm' with e | e
            · exact absurd e.symm hℓy
            · exact ⟨_, e, hyt⟩
          · rintro ⟨m', hm', hsm⟩
            exact ⟨m', List.mem_cons_of_mem _ hm', hsm⟩)
        hz₁ hz'
      refine ⟨z₁, B₁, hz₁, ?_⟩
      rw [hB, show 2 * z₁.length = 2 * z.length by rw [hlen]]
      exact h2

end BurnsideOdd.CountGuard

namespace BurnsideOdd.CountGuard

open RankCtx Ind L510 S71 S71b S71c S71d GapMid Thin

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

private theorem shared_segment {α : Type*} {L R R' : List α} {i j : ℕ} (h : j ≤ L.length) :
    seg (L++R) i j = seg (L++R') i j := by
  simp only [seg, List.take_append_of_le_length h]

private theorem occ_segment {A u : Wd m} {i : ℕ} (o : OccAt C 53 A i u) :
    seg A i (i+u.length) = u := by
  obtain ⟨P,S,oc,rfl⟩ := o
  exact GapMid.seg_eq oc.1

private theorem extend_segment (ax : (C).Axioms) {A a : Wd m} {i j : ℕ}
    (ha : a ∈ (C).Root) (ij : i ≤ j) (ja : j ≤ A.length)
    (hf : FracPower a (seg A i j)) (big : i+53*a.length ≤ j) :
    ∃ p w, p ≤ i ∧ j ≤ p+w.length ∧ OccAt C 53 A p w ∧ FracPower a w := by
  obtain ⟨p,e,pi,je,pe,ea,hm⟩ := maxOcc_ext C A ij ja ⟨a,ha,hf⟩
  obtain ⟨b,hb,fb⟩ := hm.1
  have hlen := GapMid.length_seg A ij ja
  have sub := S71.fracPower_infix fb (seg_sub A pi je)
  obtain ⟨j₀,hj₀⟩ := root_ident ax ha hb hf sub (by change (10+2)*a.length ≤ _; omega)
  have full := frac_rotate j₀ (hj₀ ▸ fb)
  have len := GapMid.length_seg A pe ea
  refine ⟨p,_,pi,by omega,⟨A.take p,A.drop e,⟨GapMid.split3 A pe ea,hm,a,ha,full,by omega⟩,
    by rw [List.length_take]; omega⟩,full⟩

theorem common_guard (ax : (C).Axioms) {L R R' a u : Wd m} {q : ℕ}
    (o : OccAt C 53 (L++R) q u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (big : 53*a.length ≤ u.length) (room : q+53*a.length ≤ L.length) :
    ∃ u', OccAt C 53 (L++R') q u' ∧ FracPower a u' ∧ 53*a.length ≤ u'.length := by
  let e := q+53*a.length
  have er : e ≤ (L++R').length := by simp only [List.length_append]; omega
  have sub := S71.fracPower_infix hf (show seg (L++R) q e <:+: u by
    rw [← occ_segment T o]; exact seg_sub _ le_rfl (by dsimp [e]; omega))
  rw [shared_segment (R' := R') room] at sub
  obtain ⟨p,w,pq,edge,ow,fw⟩ := extend_segment T ax ha (show q ≤ e by dsimp [e]; omega)
    er sub (by dsimp [e]; omega)
  have ep : p = q := by
    by_contra ne
    have sub2 := S71.fracPower_infix fw (show seg (L++R') p e <:+: w by
      rw [← occ_segment T ow]; exact seg_sub _ le_rfl edge)
    rw [shared_segment (R' := R) room] at sub2
    obtain ⟨t,z,tp,ez,oz,fz⟩ := extend_segment T ax ha (show p ≤ e by dsimp [e]; omega)
      (show e ≤ (L++R).length by simp only [List.length_append]; omega) sub2 (by dsimp [e]; omega)
    have ov := oz.overlap ax o (by omega) ha fz ha hf
    simp only [Nat.min_self] at ov
    change t+z.length < q+11*a.length at ov
    dsimp [e] at ez
    omega
  subst p
  exact ⟨w,ow,fw,by dsimp [e] at edge; omega⟩

private theorem end_before_twelve (ax : (C).Axioms) {A a u v : Wd m} {i q : ℕ}
    (o : OccAt C 53 A q u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (l : OccAt C 53 A i v) (lt : i < q) : i+v.length < q+11*a.length := by
  obtain ⟨b,hb,fb,_⟩ := l.root
  have ov := l.overlap ax o lt hb fb ha hf
  change i+v.length < q+11*(min b.length a.length) at ov
  have := Nat.min_le_right b.length a.length
  omega

private theorem retained_block (ax : (C).Axioms) {L R a u : Wd m} {q e : ℕ}
    (o : OccAt C 53 (L++R) q u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (big : 53*a.length ≤ u.length) (room : q+53*a.length ≤ L.length)
    (edge : e ≤ q+11*a.length) :
    ∃ F Z, (C).Sep F ∧ L.drop e = F ++ GapMid.pw a 10 ++ Z := by
  let i := q+11*a.length
  let j := q+53*a.length
  have f := S71.fracPower_infix hf (show seg (L++R) i j <:+: u by
    rw [← occ_segment T o]; exact seg_sub _ (by dsimp [i]; omega) (by dsimp [j]; omega))
  have eq : seg (L++R) i j = seg L i j := by
    rw [seg,seg,List.take_append_of_le_length (show j ≤ L.length from room)]
  rw [eq] at f
  obtain ⟨U,V,hUV⟩ := pow_infix_of_frac (K := 20) (ax.root_primitive a ha).length_pos f
    (by rw [GapMid.length_seg L (by dsimp [i,j]; omega) room]; dsimp [i,j]; omega)
  have lj := GapMid.split3 L (show i ≤ j by dsimp [i,j]; omega) room
  rw [← hUV,show 20=10+10 by decide,pw_add] at lj
  have eit : e ≤ (L.take i).length := by rw [List.length_take]; dsimp [i,j] at *; omega
  have leq : L = L.take i ++ (U ++ GapMid.pw a 10 ++ GapMid.pw a 10 ++ V ++ L.drop j) := by
    simpa only [List.append_assoc] using lj
  let F := (L.take i).drop e ++ U ++ GapMid.pw a 10
  refine ⟨F,V ++ L.drop j,⟨GapMid.pw a 10,a,ha,⟨10,List.infix_refl _⟩,
    ⟨(L.take i).drop e ++ U,[],by simp [F]⟩,by rw [length_pw]; rfl⟩,?_⟩
  conv_lhs => rw [leq,List.drop_append_of_le_length eit]
  simp [F,List.append_assoc]

private theorem guard_inX (ax : (C).Axioms) {L R a u : Wd m} {q : ℕ}
    (H : (C).WordHyp 53 (L++R)) (o : OccAt C 53 (L++R) q u)
    (ha : a ∈ (C).Root) (hf : FracPower a u) (room : q+53*a.length ≤ L.length) :
    ∀ j ∈ (TState.ofWord C 53 (L++R)).labels, j < q → InX C 53 (L++R) L j := by
  intro j hj lt
  obtain ⟨v,ov⟩ := OccAt.of_label ax H hj
  have small := end_before_twelve T ax o ha hf ov lt
  exact Blk.inX_of_occAt ax H ov (by omega)

private theorem phase_seg {A P u S : Wd m} {b : ℕ} (h : A=P++u++S) (hb : b ≤ u.length) :
    seg A P.length (P.length+b) = u.take b := by
  have e : A = P ++ u.take b ++ (u.drop b ++ S) := by
    rw [h]; simp only [List.append_assoc]; rw [← List.append_assoc (u.take b),List.take_append_drop]
  have z := GapMid.seg_eq e
  rwa [List.length_take,Nat.min_eq_left hb] at z

private theorem guard_tracks (ax : (C).Axioms) {L R R' u u' a : Wd m} {q : ℕ}
    (H : (C).WordHyp 53 (L++R)) (H' : (C).WordHyp 53 (L++R'))
    (o : OccAt C 53 (L++R) q u) (o' : OccAt C 53 (L++R') q u')
    (ha : a ∈ (C).Root) (hf : FracPower a u) (hf' : FracPower a u')
    (big : 53*a.length ≤ u.length) (big' : 53*a.length ≤ u'.length) (room : q+53*a.length ≤ L.length) :
    ∃ P x k₁ y S c x' k' y' S' c',
      (TState.ofWord C 53 (L++R)).Occ C q P x k₁ y S c ∧
      (TState.ofWord C 53 (L++R')).Occ C q P x' k' y' S' c' ∧
      c'.length = c.length ∧ (x++k₁++y).take c.length = (x'++k'++y').take c'.length := by
  obtain ⟨P,S,hl,hp⟩ := o
  obtain ⟨P',S',hl',hp'⟩ := o'
  have eh {V Q w Z : Wd m} (e : L++V = Q++w++Z) (start : Q.length=q) : Q=L.take q := by
    have h := congrArg (List.take q) e
    rw [List.take_append_of_le_length (by omega : q ≤ L.length),List.append_assoc,List.take_left' start] at h
    exact h.symm
  have eP := (eh hl.1 hp).trans (eh hl'.1 hp').symm
  subst P'
  obtain ⟨_,x,k₁,y,c,words,occ⟩ := TState.ofWord_occ_of_long ax H hl
  obtain ⟨_,x',k',y',c',words',occ'⟩ := TState.ofWord_occ_of_long ax H' hl'
  rw [hp] at occ occ'
  obtain ⟨_,hc,fc,_⟩ := occAux_data _ _ _ occ
  obtain ⟨_,hc',fc',_⟩ := occAux_data _ _ _ occ'
  rw [← words] at fc
  rw [← words'] at fc'
  have cl := ax.root_length_eq ha hc hf fc (by change 11*a.length ≤ _; omega)
  have cl' := ax.root_length_eq ha hc' hf' fc' (by change 11*a.length ≤ _; omega)
  refine ⟨P,x,k₁,y,S,c,x',k',y',S',c',occ,occ',cl'.trans cl.symm,?_⟩
  rw [← words,← words',cl,cl',← phase_seg hl.1 (show a.length ≤ u.length by omega),
    ← phase_seg hl'.1 (show a.length ≤ u'.length by omega)]
  exact shared_segment (by omega)

private theorem guard_side_dir (hn : 377 ≤ n) {L R R' a u u' : Wd m} {q : ℕ}
    (H : (C).WordHyp 53 (L++R)) (H' : (C).WordHyp 53 (L++R'))
    (s₁ : L++R ∈ S47.SCan C ((n:ℚ)-116)) (s₂ : L++R' ∈ S47.SCan C ((n:ℚ)-116))
    (o : OccAt C 53 (L++R) q u) (o' : OccAt C 53 (L++R') q u')
    (ha : a ∈ (C).Root) (hf : FracPower a u) (hf' : FracPower a u')
    (big : 53*a.length ≤ u.length) (big' : 53*a.length ≤ u'.length) (room : q+53*a.length ≤ L.length)
    (γ : List ℕ) (nd : γ.Nodup) (sub : ∀ c ∈ γ, c ∈ (TState.ofWord C 53 (L++R)).labels ∧ c ≤ q)
    (i : ℕ) (il : i ∈ (TState.ofWord C 53 (L++R)).labels) (iq : i < q) (z : Wd m) (B : ℕ) :
    (TState.ofWord C 53 (L++R)).Side C γ i z B → (TState.ofWord C 53 (L++R')).Side C γ i z B := by
  classical
  let s := TState.ofWord C 53 (L++R)
  let t := TState.ofWord C 53 (L++R')
  obtain ⟨ax,_,hSτ⟩ := RankR.hyps T (by omega) (by decide) (by omega)
  let K : TC.Std C := ⟨ax,H.S_pos,H.S_le,H.τ_le⟩
  have hs := TState.ofWord_invG ax H
  have ht := TState.ofWord_invG ax H'
  have snd := TState.ofWord_nodup ax H
  have tnd := TState.ofWord_nodup ax H'
  have sort := TState.ofWord_sorted ax H
  have sim := psim_ofWord ax H H'
  let W := s.labels.filter (· < q)
  have wd (j) (jw : j ∈ W) : j ∈ s.labels ∧ j < q := by simpa [W] using jw
  have iw : i ∈ W := by simp [W,il,iq,s]
  let ℓ := Nat.findGreatest (· ∈ W) q
  have last : ℓ ∈ W := Nat.findGreatest_spec iq.le iw
  have dom (j) (jw : j ∈ W) := guard_inX T ax H o ha hf room j (wd j jw).1 (wd j jw).2
  have bef (j) (jw : j ∈ W) (ne : j ≠ ℓ) : Before j ℓ s.labels :=
    (before_iff_lt _ sort (wd j jw).1 (wd ℓ last).1).mpr (lt_of_le_of_ne
      (Nat.le_findGreatest (wd j jw).2.le jw) ne)
  have ql := o.mem_labels ax H
  have ql' := o'.mem_labels ax H'
  have bq (j) (jw : j ∈ W) : Before j q s.labels :=
    (before_iff_lt _ sort (wd j jw).1 ql).mpr (wd j jw).2
  have inW (j) (jl : j ∈ s.labels) (le : j ≤ q) (ne : j ≠ q) : j ∈ W := by simp [W,jl,lt_of_le_of_ne le ne]
  intro side
  by_cases on : q ∈ γ
  · obtain ⟨P,x,k₁,y,S,c,x',k',y',S',c',oc,oc',eq,phase⟩ :=
      guard_tracks T ax H H' o o' ha hf hf' big big' room
    have short {A : Wd m} (scan : A ∈ S47.SCan C ((n:ℚ)-116))
        {Q x₀ k₀ y₀ Z b : Wd m} (occ : (TState.ofWord C 53 A).Occ C q Q x₀ k₀ y₀ Z b) :
        (x₀++k₀++y₀).length+(3*(C).S+2*(C).τ+1)*b.length ≤ (C).n*b.length := by
      obtain ⟨_,hr,fr,_⟩ := occAux_data _ _ _ occ
      have word := TState.occ_word occ
      rw [TState.ofWord_word] at word
      have bd := scan.2 b hr _ ⟨Q,Z,word.symm⟩ fr
      change _ + 51*b.length ≤ n*b.length
      exact_mod_cast (show ((x₀++k₀++y₀).length:ℚ)+51*b.length ≤ (n:ℚ)*b.length by nlinarith [bd])
    have perm := List.perm_cons_erase on
    apply (TState.side_perm ax H'.S_pos H'.S_le H'.τ_le ht perm nd).mpr
    refine clipped_exterior_sides K hSτ hs snd ht tnd sim ql' oc oc' eq phase (short s₂ oc') (short s₁ oc)
      (bounded_after_tester T hn H s₁ q) (bounded_after_tester T hn H' s₂ q) last
      (fun j jw => ⟨dom j jw,bq j jw⟩) bef (nd.erase q) ?_ iw
      ((TState.side_perm ax H.S_pos H.S_le H.τ_le hs perm nd).mp side)
    intro j hj
    have sj := sub j (List.mem_of_mem_erase hj)
    exact inW j sj.1 sj.2 (fun e => (not_mem_erase_self nd q) (e ▸ hj))
  · obtain ⟨P,x,k₁,y,S,c,oc⟩ := TState.occ_exists hs (wd ℓ last).1
    obtain ⟨_,x',k',y',S',c',oc',eq⟩ := sim.occ ℓ (dom ℓ last) _ _ _ _ _ _ oc
    obtain ⟨start,hl⟩ := TState.ofWord_occ ax H oc
    obtain ⟨_,hl'⟩ := TState.ofWord_occ ax H' oc'
    have earlier : OccAt C 53 (L++R) ℓ (x++k₁++y) := ⟨P,S,hl,start⟩
    have e := end_before_twelve T ax o ha hf earlier (wd ℓ last).2
    let e₀ := (P++(x++k₁++y)).length
    have ej : e₀ ≤ q+11*a.length := by dsimp [e₀]; rw [List.length_append,start]; omega
    obtain ⟨F,Z,sep,eb⟩ := retained_block T ax o ha hf big room ej
    have tail {R₁ w Z₁ : Wd m} (word : L++R₁=P++w++Z₁) (ee : w=x++k₁++y) :
        Z₁ = (F++[]) ++ (List.replicate (C).τ a).flatten ++ (Z++R₁) := by
      rw [Blk.drop_of_word word,ee,List.drop_append_of_le_length (show e₀ ≤ L.length by omega),eb]
      simp only [List.append_nil,RankR.ctxR_τ,GapMid.pw,List.append_assoc]
    exact Thin.side_dir K hSτ hs snd ht tnd (TState.ofWord_bounded ax H) (TState.ofWord_bounded ax H')
      sim dom last bef oc oc' ha sep (tail hl.1 rfl) (tail hl'.1 eq.symm) nd
      (fun j hj => inW j (sub j hj).1 (sub j hj).2 (fun ee => on (ee ▸ hj))) iw side

open RunCls LemFR

theorem old_winner_reaches (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (odd : n%2=1) (hn : 377 ≤ n) {L R R' a u : Wd m} {x h q : ℕ}
    (scan : L++R ∈ S47.SCan C ((n:ℚ)-116))
    (old : L++R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can)
    (turn : x ∈ turnedX T (L++R)) (inter : h ∈ (TState.ofWord C 53 (L++R)).labels)
    (xh : x<h) (hq : h<q) (o : OccAt C 53 (L++R) q u)
    (ha : a ∈ (C).Root) (hf : FracPower a u)
    (big : 53*a.length ≤ u.length) (room : q+53*a.length ≤ L.length) :
    ∃ kind seq σ, (TState.ofWord C 53 (L++R)).Cand C (RankR.thr n 10) RankR.mSeq kind seq σ ∧
      seq[0]? = some x ∧ q ∈ seq := by
  classical
  let _ := RankR.fbOrd m
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have H := wordHyp_Z T (by decide) (show ((n:ℚ)-116)+((7*10+4:ℕ):ℚ) ≤ n by push_cast; linarith) scan
  obtain ⟨H',fixed⟩ := FloorWide.W.N37.W.N37.S.GapMid.canon_data T dec hT odd (by decide) hn old
  have sOld := N37.S.P719.Can_sub_lam_H T (RankR.tieCR T) dec
    (N37.hyp_tieCRB T (by omega) (by omega) odd hT) old
  have floorQ : (377:ℚ) ≤ n := by exact_mod_cast hn
  have scan' : L++R' ∈ S47.SCan C ((n:ℚ)-116) := scan_mono (by push_cast; linarith) sOld
  obtain ⟨u',o',hf',big'⟩ := common_guard T ax o ha hf big room
  have gi := guard_inX T ax H o ha hf room
  have gi' := guard_inX T ax H' o' ha hf' room
  have labels j (le : j ≤ q) : j ∈ (TState.ofWord C 53 (L++R)).labels ↔ j ∈ (TState.ofWord C 53 (L++R')).labels := by
    rcases le.lt_or_eq with lt | rfl
    · exact ⟨fun j₁ => (Blk.inX_transfer ax H H' (gi j j₁ lt)).1,
        fun j₂ => (Blk.inX_transfer ax H' H (gi' j j₂ lt)).1⟩
    · exact ⟨fun _ => o'.mem_labels ax H',fun _ => o.mem_labels ax H⟩
  have agree := guard_side_dir T hn H H' scan scan' o o' ha hf hf' big big' room
  have agree' := guard_side_dir T hn H' H scan' scan o' o ha hf' hf big' big room
  have xl := turned_mem_labels T turn
  have sort := TState.ofWord_sorted ax H
  obtain ⟨y,sy,yh⟩ := succ_le_of_lt sort xl inter xh
  have yq : y < q := by omega
  obtain ⟨w₀,op⟩ := OccAt.of_label ax H xl
  have endp := end_before_twelve T ax o ha hf op (by omega : x < q)
  obtain ⟨P,S,lo,px⟩ := op
  obtain ⟨S',lo'⟩ := L519.longOcc_common_prefix (R' := R') lo (by omega)
  by_contra no
  have tr : ∀ kind seq σ, (TState.ofWord C 53 (L++R)).Cand C (RankR.thr n 10) RankR.mSeq kind seq σ →
      seq[0]? = some x → (TState.ofWord C 53 (L++R')).Cand C (RankR.thr n 10) RankR.mSeq kind seq σ := by
    intro kind seq σ cand head
    have size := cand.common.two
    have last : seq.getLast? = some (pt seq (seq.length-1)) := by
      rw [List.getLast?_eq_getElem?]; exact get_pt (by omega)
    apply candidate_before_guard ax H H' cand last (q := q) _ (o.mem_labels ax H) labels agree
    by_contra! final
    obtain ⟨i,ib,ie⟩ := exists_pt_of_between cand.common.consecutive sort (by omega)
      (o.mem_labels ax H) (by rw [pt_of_get head]; omega) final
    exact no ⟨kind,seq,σ,cand,head,ie ▸ S71c.pt_mem ib⟩
  have yi := LemFR.endIn_of_inX ax H (gi y (succOf_mem _ sy) yq)
  obtain ⟨W,T₁,T₂,loc⟩ := Seam5.prefix_loc_agree ax H H' sy yi (by
    intro γ nd sub i il le z b
    have sub' c (hc : c ∈ γ) := (sub c hc).2.trans yq.le
    have ii := lt_of_le_of_lt le yq
    exact ⟨agree γ nd (fun c hc => ⟨(sub c hc).1,sub' c hc⟩) i il ii z b,
      agree' γ nd (fun c hc => ⟨(labels c (sub' c hc)).mp (sub c hc).1,sub' c hc⟩) i
        ((labels i ii.le).mp il) ii z b⟩)
  obtain ⟨floor,_,_⟩ := RankR.thr_ok (show 4 ≤ 10 by decide) (show 32*10+14 ≤ n by omega)
  have tie : RankR.tieCR T (L++R') x = RankR.tieCR T (L++R) x :=
    Seam5.tieC_of_loc ax H H' loc floor tr lo lo' px
  have equiv := Seam5.canCfgW_of_loc ax H H' loc tr tie
  rw [fixed] at equiv
  exact List.not_mem_nil (equiv.mp turn)

end BurnsideOdd.CountGuard

namespace BurnsideOdd.CountGuard

open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls CertM

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

local notation "C" => RankR.ctxR T

local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

theorem visible_zone (dec : Wd m → Wd m → Dec10 m) (hT : T.toTower.RelSpecUpTo k)
    (odd : n%2=1) (hn : 377 ≤ n) {L R R' a u z : Wd m}
    (scan : L++R ∈ S47.SCan C ((n:ℚ)-116)) (old : L++R' ∈ (RankR.rankData T (RankR.tieCR T) dec).Can)
    {st p y q q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} {E : ℕ ≃ ℕ} {Lv : ℕ → Prop}
    (ad : CertP.AltDecFull T (L++R) q₀ Bk)
    (corr : Corr0 C 53 (L++R) (turnedX T (L++R)) (outW (L++R)) E Lv)
    (pref : ∀ j, Lv j → j<q₀ → E j=j)
    (win : ∀ x ∈ turnedX T (L++R), Lv x)
    (start : 0 < (turnedX T (L++R)).length →
      E ((turnedX T (L++R)).getD 0 0) ≤ CertP.remPos (L++R) q₀ Bk 0)
    (transport : TransportG T (L++R) E Lv)
    (oldcut : ∀ Y : Wd m, Y <+: L → Y <+: (outW (L++R)) → Y.length ≤ st)
    (first : OccAt C 53 (outW (L++R)) p z) (pst : st<p)
    (yl : Lv y) (ql : Lv q) (py : p<E y) (yq : E y<E q)
    (o : OccAt C 53 (L++R) q u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (big : 53*a.length ≤ u.length) (room : q+53*a.length ≤ L.length) :
    ZoneSide T (outW (L++R)) st (E q) := by
  classical
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have H := wordHyp_Z T (by decide) (show ((n:ℚ)-116)+((7*10+4:ℕ):ℚ) ≤ n by push_cast; linarith) scan
  have hr : CertM.RunWordHyp C 53 (RankR.thr n 10) RankR.mSeq (RankR.tieCR T (L++R)) (L++R) :=
    TurnProp.runWordHypR_of_scan T (by decide) (by omega) (RankR.tieCR T) scan
  let X := L++R
  have pos := (ax.root_primitive a ha).length_pos
  have preC : X.take q₀ <+: outW X := by
    rcases Nat.eq_zero_or_pos (turnedX T X).length with zero | ht
    · rw [ad.1,zero]; simp [X,CanAlt.altWord]
    · obtain ⟨Rest,e,_⟩ := canRw_GD T ax H scan ad ht
      exact ⟨(Bk 0).D++Rest,by rw [e]; simp only [X,List.append_assoc]⟩
  have depth : q₀ ≤ q := by
    by_contra! small
    have eq := pref q ql small
    have oldP : X.take (q+1) <+: L := by
      dsimp only [X]; rw [List.take_append_of_le_length (by omega)]; exact List.take_prefix _ _
    have newP : X.take (q+1) <+: outW X := by
      apply List.IsPrefix.trans _ preC
      rw [show X.take (q+1)=(X.take q₀).take (q+1) by rw [List.take_take,Nat.min_eq_left (by omega)]]
      exact List.take_prefix _ _
    have cap := oldcut _ oldP newP
    simp only [X,List.length_take,List.length_append] at cap
    omega
  have ht : 0 < (turnedX T X).length := by
    by_contra! z
    have eq := ad.2.2.2.1 (Nat.eq_zero_of_le_zero z)
    simp only [List.length_append] at eq
    omega
  let x := (turnedX T X).getD 0 0
  have xt : x ∈ turnedX T X := CertP.getD_mem ht
  have xl := win x xt
  obtain ⟨Rest,wg,free⟩ := canRw_GD T ax H scan ad ht
  have xlen : (X.take q₀).length=q₀ := by simp only [X,List.length_take,List.length_append]; omega
  have oldP : X.take q₀ <+: L := by
    dsimp only [X]; rw [List.take_append_of_le_length (by omega)]; exact List.take_prefix _ _
  have gs := oldcut _ oldP preC
  have rm := start ht
  have q₀X : q₀ ≤ X.length := by dsimp [X]; simp only [List.length_append]; omega
  have eqRm : CertP.remPos X q₀ Bk 0 = q₀+(Bk 0).D.length := by
    unfold CertP.remPos; rw [GapMid.altLen_zero _ _ _ q₀X]
  change E x ≤ CertP.remPos X q₀ Bk 0 at rm
  rw [eqRm,← xlen] at rm
  obtain ⟨z₀,o₀⟩ := OccAt.of_label ax hr.canR (corr.mem x xl).2
  have before := first_le_shift T ax wg free (gs.trans pst.le) rm first o₀
  have ord (i j) (il : Lv i) (jl : Lv j) (hh : E i < E j) : i<j := by
    by_contra! le
    rcases le.lt_or_eq with lt | rfl
    · exact (Nat.not_lt_of_ge hh.le) (corr.mono j i jl il lt)
    · omega
  have xy := ord x y xl yl (before.trans_lt py)
  have yq' := ord y q yl ql yq
  obtain ⟨kind,seq,σ,hc,head,mem⟩ := old_winner_reaches T dec hT odd hn scan old xt
    (corr.mem y yl).1 xy yq' o ha hf big room
  have sort := TState.ofWord_sorted ax H
  have ss := sort.sublist hc.common.consecutive.sublist
  have two := hc.common.two
  have fin := le_pt_last ss mem
  obtain ⟨j,jb,ej⟩ := exists_pt_of_between hc.common.consecutive sort (by omega) (corr.mem y yl).1
    (by rw [pt_of_get head]; omega) (by omega)
  have zero := pt_of_get head
  have jpos : 0<j := by
    by_contra! e
    have e' : j=0 := by omega
    rw [e',zero] at ej
    omega
  have jlast : j<seq.length-1 := by
    by_contra! e
    have e' : j=seq.length-1 := by omega
    rw [e'] at ej
    omega
  obtain ⟨kind',seq',σ',HW,hc',map⟩ := transport ht kind seq σ hc head (Or.inl (by omega))
  have sort' := (TState.ofWord_sorted ax HW).sublist hc'.common.consecutive.sublist
  have result (fh : pt seq' 0=E x) (em : E q ∈ seq') : ZoneSide T (outW X) st (E q) :=
    ⟨X.take q₀,(Bk 0).D,Rest,kind',seq',σ',wg,free,gs,HW,hc',fh ▸ rm,le_pt_last sort' em⟩
  rcases map with ⟨pre,_⟩ | ⟨pre,_,three,no⟩
  · exact result (CertM.pt_zero_of_prefix head pre) (pre.subset (List.mem_map_of_mem mem))
  · have hd : seq.dropLast[0]?=some x := by
      rw [List.getElem?_dropLast]; simp [show 0<seq.length-1 by omega,head]
    have last : seq.getLast? = some (pt seq (seq.length-1)) := by
      rw [List.getLast?_eq_getElem?]; exact get_pt (by omega)
    have sub : q ∈ seq.dropLast := by
      have de := List.dropLast_append_getLast? (pt seq (seq.length-1)) last
      rw [← de,List.mem_append,List.mem_singleton] at mem
      exact mem.resolve_right (fun eq => no (eq ▸ ql))
    exact result (CertM.pt_zero_of_prefix hd pre) (pre.subset (List.mem_map_of_mem sub))

end BurnsideOdd.CountGuard
