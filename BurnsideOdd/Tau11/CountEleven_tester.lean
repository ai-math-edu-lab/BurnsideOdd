import BurnsideOdd.LemH12XG
import BurnsideOdd.Thin

namespace BurnsideOdd.CountEleven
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

end BurnsideOdd.CountEleven

namespace BurnsideOdd.CountEleven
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
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T

theorem bounded_after_tester (hn : 413 ≤ n) {A : Wd m} (H : (C).WordHyp 58 A)
    (scan : A ∈ S47.SCan C ((n:ℚ)-127)) (q : ℕ) :
    ((TState.ofWord C 58 A).step C q).Bounded C := by
  have hC := (RankR.hyps T (by omega) (by decide) (by omega)).1
  let s := TState.ofWord C 58 A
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
  have nat : (x₀++k₀++y₀).length+127*b₀.length ≤ n*b₀.length := by
    exact_mod_cast (show ((x₀++k₀++y₀).length : ℚ)+127*b₀.length ≤ (n:ℚ)*b₀.length by nlinarith [bd])
  rw [bl]
  change (x ++ k₁ ++ y).length + 80*b₀.length ≤ n*b₀.length
  change (x ++ k₁ ++ y).length < _ + 2*(11*b₀.length + 12*b₀.length) at up
  omega

end Depth
end BurnsideOdd.CountEleven

namespace BurnsideOdd.CountEleven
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

end BurnsideOdd.CountEleven
