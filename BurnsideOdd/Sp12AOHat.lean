import BurnsideOdd.Sp12PLocal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AO

open RankCtx Blk

variable {α : Type*} {C : RankCtx α}

theorem split_left {A B C' D : List α} (h : A ++ B = C' ++ D) (hl : A.length ≤ C'.length) :
    ∃ m, C' = A ++ m ∧ B = m ++ D := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · exact ⟨a', h1, h2⟩
  · have := congrArg List.length h1
    simp only [List.length_append] at this
    have hc : c' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc
    simp only [List.append_nil, List.nil_append] at h1 h2
    exact ⟨[], by rw [h1, List.append_nil], by rw [h2, List.nil_append]⟩

theorem split_right {A B C' D : List α} (h : A ++ B = C' ++ D) (hl : B.length ≤ D.length) :
    ∃ m, A = C' ++ m ∧ D = m ++ B := by
  rcases List.append_eq_append_iff.mp h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · have := congrArg List.length h2
    simp only [List.length_append] at this
    have ha : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha
    simp only [List.append_nil, List.nil_append] at h1 h2
    exact ⟨[], by rw [h1, List.append_nil], by rw [h2, List.nil_append]⟩
  · exact ⟨c', h1, h2⟩

theorem pow_prefix_of_frac {r z : List α} (hr : 0 < r.length) (hz : FracPower r z) {m : ℕ}
    (hl : m * r.length ≤ z.length) : ∃ j, (List.replicate m (r.rotate j)).flatten <+: z := by
  obtain ⟨j, hj⟩ := hz.letters
  have hl' : (List.replicate m (r.rotate j)).flatten.length = m * r.length := by
    rw [length_flatten_replicate, List.length_rotate]
  refine ⟨j, prefix_of_getElem? (by rw [hl']; exact hl) ?_⟩
  intro i hi
  have hiz : i < z.length := by omega
  rw [List.getElem?_eq_getElem hi, hj i hiz, ← pw_rotate hr]
  exact (getElem?_flatten_replicate _ i (List.getElem?_eq_getElem hi)).symm

theorem letters_of_pow {a x K w : List α} {N : ℕ} (hw : x ++ K ++ w = (List.replicate N a).flatten)
    (i : ℕ) (hi : i < (K ++ w).length) : (K ++ w)[i]? = pw a (x.length + i) := by
  have hlt : x.length + i < (List.replicate N a).flatten.length := by
    rw [← hw]; simp only [List.length_append] at hi ⊢; omega
  have e : (x ++ K ++ w)[x.length + i]? = (K ++ w)[i]? := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [← e, hw, List.getElem?_eq_getElem hlt]
  exact (getElem?_flatten_replicate _ _ (List.getElem?_eq_getElem hlt)).symm

theorem compl_comparable (hC : C.Axioms) {a a' x x' K v v' : List α} (ha : a ∈ C.Root)
    (hl : a'.length = a.length) (hK : a.length ≤ K.length)
    (hv : C.IsCompl a (x ++ K) v) (hv' : C.IsCompl a' (x' ++ K) v') : v <:+ v' ∨ v' <:+ v := by
  obtain ⟨w, hw, rfl⟩ := hv
  obtain ⟨w', hw', rfl⟩ := hv'
  have hp := (hC.root_primitive a ha).length_pos
  let f : ℕ → Option α := fun i => pw a (x.length + i)
  let g : ℕ → Option α := fun i => pw a' (x'.length + i)
  have pf : ∀ i, f (i + a.length) = f i := by
    intro i; simp only [f]; rw [← Nat.add_assoc, pw_add_length]
  have pg : ∀ i, g (i + a.length) = g i := by
    intro i; simp only [g]; rw [← Nat.add_assoc, ← hl, pw_add_length]
  have small : ∀ i, i < a.length → f i = g i := by
    intro i hi
    have hiK : i < K.length := by omega
    have h1 := letters_of_pow hw i (by simp only [List.length_append]; omega)
    have h2 := letters_of_pow hw' i (by simp only [List.length_append]; omega)
    rw [List.getElem?_append_left hiK] at h1 h2
    exact h1.symm.trans h2
  have all : ∀ i, f i = g i := by
    intro i
    rw [periodic_mod pf i, periodic_mod pg i]
    exact small _ (Nat.mod_lt _ hp)
  have agree : ∀ i, i < (K ++ w).length → i < (K ++ w').length → (K ++ w)[i]? = (K ++ w')[i]? := by
    intro i h1 h2
    rw [letters_of_pow hw i h1, letters_of_pow hw' i h2]
    exact all i
  rcases le_total w.length w'.length with le | le
  · have hp' : K ++ w <+: K ++ w' :=
      prefix_of_getElem? (by simp only [List.length_append]; omega)
        (fun i hi => agree i hi (by simp only [List.length_append] at hi ⊢; omega))
    obtain ⟨t, ht⟩ := (List.prefix_append_right_inj K).mp hp'
    left
    exact ⟨winv C.inv t, by rw [← ht, winv_append]⟩
  · have hp' : K ++ w' <+: K ++ w :=
      prefix_of_getElem? (by simp only [List.length_append]; omega)
        (fun i hi => (agree i (by simp only [List.length_append] at hi ⊢; omega) hi).symm)
    obtain ⟨t, ht⟩ := (List.prefix_append_right_inj K).mp hp'
    right
    exact ⟨winv C.inv t, by rw [← ht, winv_append]⟩

theorem hat_mixed (hC : C.Axioms) (hSτ : C.S = C.τ) {e W₁ W₂ Q u L b : List α}
    (he : e ∈ C.Root)
    (hA : L ++ u ++ (Q ++ (List.replicate C.τ e).flatten ++ W₁) ∈ C.Can)
    (hA₂ : L ++ u ++ (Q ++ (List.replicate C.τ e).flatten ++ W₂) ∈ C.Can)
    (hmax : C.MaxOcc L u (Q ++ (List.replicate C.τ e).flatten ++ W₁))
    (hb : b ∈ C.Root) (hfb : FracPower b u) (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {x K x₀ a₀ vv L₀ L'₀ D₁₀ D₂₀ D₃₀ v'₀ E₁₀ E₂₀ E₃₀ R₀ W₀ : List α}
    (hu : u = x ++ K) (hK : (C.τ + 1) * b.length ≤ K.length)
    (ha₀ : a₀ ∈ C.Root) (hvv : C.IsCompl a₀ (x₀ ++ K) vv)
    (h2₀ : (x₀ ++ K).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (T₀ : C.Type2 L₀ (Q ++ (List.replicate C.τ e).flatten ++ W₀) vv L'₀ D₁₀ D₂₀ D₃₀ v'₀ E₁₀ E₂₀
      E₃₀ R₀)
    (hE₂ : E₂₀.length ≤ Q.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : List α}
    (H₁ : C.HatOcc L u (Q ++ (List.replicate C.τ e).flatten ++ W₁) P₁ w₁ S₁)
    (H₂ : C.HatOcc L u (Q ++ (List.replicate C.τ e).flatten ++ W₂) P₂ w₂ S₂) :
    w₂ = w₁ := by
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, T, hLh, hRh, hweq, hMw⟩ :=
    H₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := H₂
  have hSle : C.S ≤ C.τ := hSτ.le
  have hbl := (hC.root_primitive b hb).length_pos
  have hτ1 := hC.tau_pos hb
  have e1 : (C.τ + 1) * b.length = C.τ * b.length + b.length := by ring
  have e3 : (2 * C.S + C.τ + 1) * b.length =
      2 * (C.S * b.length) + C.τ * b.length + b.length := by ring
  have e5 : (C.S + (C.τ + 1)) * b.length = C.S * b.length + (C.τ + 1) * b.length := by ring
  have hTm : b.length ≤ C.τ * b.length := Nat.le_mul_of_pos_left _ hτ1
  have hSb : C.S * b.length = C.τ * b.length := by rw [hSτ]
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv) h1
  have haql : aq.length = b.length := hC.root_length_eq hb haq hfb (IsCompl.fracPower hvq) h1
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [haql, hal])
      (by rw [hal]; omega)
  rw [haq_eq] at hvq
  have hvvq : vq = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hvq
    have e : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e]
  rw [hvvq] at Tq
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hcostq := hC.cost_remainder ha hv Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hv Tq
  have hvl := T.length_v
  have hvlq := Tq.length_v
  rw [hal] at hlen hcost hcostq hcsD hcsE hcsDq hcsEq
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
  have hfK : FracPower b K := by
    obtain ⟨N, hN⟩ := hfb
    rw [hu] at hN
    exact ⟨N, (List.suffix_append x K).isInfix.trans hN⟩
  have hfK₀ : FracPower a₀ K := by
    obtain ⟨N, hN⟩ := IsCompl.fracPower hvv
    exact ⟨N, (List.suffix_append x₀ K).isInfix.trans hN⟩
  have ha₀l : a₀.length = b.length := hC.root_length_eq hb ha₀ hfK hfK₀ hK
  have hlen₀ := hvv.length
  rw [ha₀l] at hlen₀
  obtain ⟨hcsD₀, hcsE₀, hcsL₀⟩ := hC.cost_sides ha₀ hvv T₀
  rw [ha₀l] at hcsD₀ hcsE₀
  have hv2 : C.IsCompl a (x ++ K) v := by rw [← hu]; exact hv
  have cmp := compl_comparable hC ha (by rw [ha₀l, hal]) (by rw [hal]; omega) hv2 hvv
  have hulen : u.length = x.length + K.length := by rw [hu, List.length_append]
  have hvL : 2 * (C.τ * b.length) + (C.τ + 1) * b.length ≤ v.length := by omega
  have hvvL : 2 * (C.τ * b.length) + (C.τ + 1) * b.length ≤ vv.length := by
    simp only [List.length_append] at hlen₀ h2₀; omega
  let Vt := v.drop (v.length - 2 * (C.τ * b.length))
  let Vpre := v.take (v.length - 2 * (C.τ * b.length))
  have hvsplit : v = Vpre ++ Vt := (List.take_append_drop _ _).symm
  have hVtl : Vt.length = 2 * (C.τ * b.length) := by simp only [Vt, List.length_drop]; omega
  have hVpl : Vpre.length = v.length - 2 * (C.τ * b.length) := by
    simp only [Vpre, List.length_take]; omega
  have Vt_v : Vt <:+ v := List.drop_suffix _ _
  have Vt_vv : Vt <:+ vv := by
    rcases cmp with h | h
    · exact Vt_v.trans h
    · obtain ⟨z, hz⟩ := h
      obtain ⟨z', hz'⟩ := Vt_v
      have e : z' ++ Vt = z ++ vv := hz'.trans hz.symm
      obtain ⟨m', -, hm⟩ := split_right e (by omega)
      exact ⟨m', hm.symm⟩
  obtain ⟨VVpre, hvvsplit⟩ := Vt_vv
  have hfv : FracPower (winv C.inv a) v := ⟨C.n, hvb.isInfix⟩
  have hfVt : FracPower (winv C.inv a) Vt := by
    obtain ⟨N, hN⟩ := hfv
    exact ⟨N, Vt_v.isInfix.trans hN⟩
  obtain ⟨j, hblk⟩ := pow_prefix_of_frac hc₀pos hfVt (m := C.τ)
    (by rw [hc₀l, hal, hVtl]; omega)
  let c := (winv C.inv a).rotate j
  have hc : c ∈ C.Root := hC.root_rotate _ hc₀ j
  have hcl : c.length = b.length := by simp only [c, List.length_rotate, hc₀l, hal]
  obtain ⟨Rest, hRest⟩ := hblk
  have hBl : (List.replicate C.τ c).flatten.length = C.τ * b.length := by
    rw [length_flatten_replicate, hcl]
  have hRl : Rest.length = C.τ * b.length := by
    have := congrArg List.length hRest
    rw [List.length_append, hBl, hVtl] at this; omega
  have hvv2 : vv = VVpre ++ (List.replicate C.τ c).flatten ++ Rest := by
    rw [← hvvsplit, ← hRest, List.append_assoc]
  have hvv3 : D₂₀ ++ v'₀ ++ E₁₀ = VVpre ++ (List.replicate C.τ c).flatten ++ Rest := by
    rw [← T₀.hv, hvv2]
  obtain ⟨After, hA0, hRA⟩ := split_right hvv3 (by omega)
  have hVVl : VVpre.length = vv.length - 2 * (C.τ * b.length) := by
    have := congrArg List.length hvvsplit
    rw [List.length_append, hVtl] at this; omega
  obtain ⟨before₀, hVV, hv'₀⟩ := split_left (show D₂₀ ++ v'₀ = VVpre ++ ((List.replicate C.τ c).flatten ++ After) by
    rw [hA0, List.append_assoc]) (by rw [hVVl]; omega)
  have hv3 : D₂ ++ (v' ++ E₁) = Vpre ++ ((List.replicate C.τ c).flatten ++ (After ++ E₁₀)) := by
    have l : D₂ ++ (v' ++ E₁) = v := by rw [T.hv, List.append_assoc]
    have r : Vpre ++ ((List.replicate C.τ c).flatten ++ (After ++ E₁₀)) = v := by
      rw [← hRA, hRest]; exact hvsplit.symm
    rw [l, r]
  have hAE : After.length + E₁₀.length = C.τ * b.length := by
    rw [← hRl, hRA, List.length_append]
  obtain ⟨before, hVp, hrest⟩ := split_left hv3 (by rw [hVpl]; omega)
  obtain ⟨sfx, hv'eq, hsfx⟩ := split_right
    (show v' ++ E₁ = (before ++ (List.replicate C.τ c).flatten) ++ (After ++ E₁₀) by
      rw [hrest, List.append_assoc]) (by simp only [List.length_append]; omega)
  have block : v' = before ++ GapMid.pw c C.τ ++ sfx := hv'eq
  have aligned : v = D₂ ++ (before ++ GapMid.pw c C.τ ++ After) ++ E₁₀ := by
    rw [hvsplit, hVp, ← hRest, hRA]
    show D₂ ++ before ++ ((List.replicate C.τ c).flatten ++ (After ++ E₁₀)) =
      D₂ ++ (before ++ (List.replicate C.τ c).flatten ++ After) ++ E₁₀
    simp only [List.append_assoc]
  obtain ⟨K', hQ, hR₀⟩ := split_left (show E₂₀ ++ R₀ = Q ++ ((List.replicate C.τ e).flatten ++ W₀) by
    rw [← T₀.hR, List.append_assoc]) hE₂
  have retained : Q ++ (List.replicate C.τ e).flatten ++ W₁ =
      E₂₀ ++ (K' ++ GapMid.pw e C.τ ++ W₁) := by
    rw [hQ]; show _ = E₂₀ ++ (K' ++ (List.replicate C.τ e).flatten ++ W₁)
    simp only [List.append_assoc]
  have refCan : (L'₀ ++ D₃₀ ++ before₀) ++ GapMid.pw c C.τ ++
      (After ++ E₃₀ ++ K' ++ GapMid.pw e C.τ ++ W₀) ∈ C.Can := by
    have h := hC.can_mem (L₀ ++ vv ++ (Q ++ (List.replicate C.τ e).flatten ++ W₀))
    rw [T₀.hres, hv'₀, hR₀] at h
    show (L'₀ ++ D₃₀ ++ before₀) ++ (List.replicate C.τ c).flatten ++
      (After ++ E₃₀ ++ K' ++ (List.replicate C.τ e).flatten ++ W₀) ∈ C.Can
    simpa only [List.append_assoc] using h
  have inputCan : (L ++ u ++ Q) ++ GapMid.pw e C.τ ++ W₁ ∈ C.Can := by
    show (L ++ u ++ Q) ++ (List.replicate C.τ e).flatten ++ W₁ ∈ C.Can
    simpa only [List.append_assoc] using hA
  have Tm := Sp12P.mixed_type2 hC he hc T block aligned retained T₀.triE refCan inputCan
  let vm := before ++ GapMid.pw c C.τ ++ After
  let Pfx := L' ++ D₃ ++ vm ++ E₃₀ ++ K'
  have hres₁ : C.can (L ++ v ++ (Q ++ (List.replicate C.τ e).flatten ++ W₁)) =
      Pfx ++ (List.replicate C.τ e).flatten ++ W₁ := by
    rw [Tm.hres]; show _ = L' ++ D₃ ++ vm ++ E₃₀ ++ K' ++ (List.replicate C.τ e).flatten ++ W₁
    simp only [vm, GapMid.pw, List.append_assoc]
  have hres₂ : C.can (L ++ v ++ (Q ++ (List.replicate C.τ e).flatten ++ W₂)) =
      Pfx ++ (List.replicate C.τ e).flatten ++ W₂ := by
    have m₁ : Pfx ++ (List.replicate C.τ e).flatten ++ W₁ ∈ C.Can := by
      rw [← hres₁]; exact hC.can_mem _
    have m₂ : (L ++ u ++ Q) ++ (List.replicate C.τ e).flatten ++ W₂ ∈ C.Can := by
      simpa only [List.append_assoc] using hA₂
    have m₃ := hC.ih_11 e he _ _ _ _ C.τ le_rfl m₁ m₂
    have c₁ := congrArg C.cls hres₁
    rw [hC.can_cls] at c₁
    simp only [hC.cls_append, mul_assoc] at c₁
    have hP : C.cls Pfx = C.cls L * (C.cls v * C.cls Q) := by
      apply mul_right_cancel (b := C.cls (List.replicate C.τ e).flatten * C.cls W₁)
      rw [← c₁]; simp only [mul_assoc]
    rw [← hC.can_of_mem _ m₃]
    apply hC.can_eq_of_cls
    simp only [hC.cls_append, hP, mul_assoc]
  have hvm : (C.τ + 1) * a.length ≤ vm.length := by
    have := congrArg List.length aligned
    simp only [List.length_append] at this
    simp only [vm, List.length_append]
    rw [hal]; omega
  have hword : P₁ ++ (x₁ ++ v' ++ y₁) ++ S₁ = Pfx ++ (List.replicate C.τ e).flatten ++ W₁ := by
    rw [← hres₁, T.hres]
    have e' : L' ++ D₃ ++ v' ++ E₃ ++ R' = (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
      simp [List.append_assoc]
    rw [e', hLh, hRh]; simp [List.append_assoc]
  have hword2 : (P₁ ++ x₁) ++ ((v' ++ y₁) ++ S₁) =
      (P₁ ++ x₁) ++ (vm ++ ((E₃₀ ++ K' ++ (List.replicate C.τ e).flatten) ++ W₁)) :=
    calc (P₁ ++ x₁) ++ ((v' ++ y₁) ++ S₁) = P₁ ++ (x₁ ++ v' ++ y₁) ++ S₁ := by
          simp only [List.append_assoc]
      _ = Pfx ++ (List.replicate C.τ e).flatten ++ W₁ := hword
      _ = (L' ++ D₃) ++ (vm ++ ((E₃₀ ++ K' ++ (List.replicate C.τ e).flatten) ++ W₁)) := by
          simp only [Pfx, List.append_assoc]
      _ = (P₁ ++ x₁) ++ (vm ++ ((E₃₀ ++ K' ++ (List.replicate C.τ e).flatten) ++ W₁)) := by
          rw [hLh]
  have hcut := List.append_cancel_left hword2
  have hne : (List.replicate C.τ e).flatten ≠ [] := by
    intro h0
    have l := congrArg List.length h0
    rw [length_flatten_replicate, List.length_nil] at l
    have := Nat.mul_pos hτ1 (hC.root_primitive e he).length_pos
    omega
  obtain ⟨Bf, hBf, hS₁⟩ : ∃ Bf, Bf ≠ [] ∧ S₁ = Bf ++ W₁ := by
    rcases List.append_eq_append_iff.mp hcut with ⟨a', hvm', hS⟩ | ⟨c', hy, hG⟩
    · refine ⟨a' ++ (E₃₀ ++ K' ++ (List.replicate C.τ e).flatten), ?_, by rw [hS]; simp only [List.append_assoc]⟩
      intro h0
      apply hne
      have l := congrArg List.length h0
      simp only [List.length_append, List.length_nil] at l
      exact List.eq_nil_of_length_eq_zero (by omega)
    ·
      have hy1 : c' <+: E₃₀ ++ (K' ++ GapMid.pw e C.τ ++ W₁) := by
        refine ⟨S₁, ?_⟩
        rw [← hG]; show _ = E₃₀ ++ (K' ++ (List.replicate C.τ e).flatten ++ W₁)
        simp only [List.append_assoc]
      have hfr : C.IsFrac (vm ++ c') := by
        rw [← hy]
        exact isFrac_infix hMw.1 ⟨x₁, [], by rw [hweq]; simp [List.append_assoc]⟩
      obtain ⟨Dy, hDy, hyD⟩ := prolong_right_side hC ha hA hmax hv (by rw [hal]; omega)
        (by rw [hal]; omega) Tm hvm hy1 hfr
      rcases List.append_eq_append_iff.mp hG with ⟨a'', hc', -⟩ | ⟨c'', hE, hS⟩
      · exact (pow_not_in_side hC hSle hDy he
          (List.IsInfix.trans (⟨E₃₀ ++ K', a'', by simp [hc', List.append_assoc]⟩ :
            (List.replicate C.τ e).flatten <:+: c') hyD)).elim
      · by_cases hc'' : c'' = []
        · subst hc''
          rw [List.append_nil] at hE
          exact (pow_not_in_side hC hSle hDy he
            (List.IsInfix.trans (⟨E₃₀ ++ K', [], by simp [← hE, List.append_assoc]⟩ :
              (List.replicate C.τ e).flatten <:+: c') hyD)).elim
        · exact ⟨c'', hc'', hS⟩
  rw [hweq, hS₁] at hMw
  have hMA : C.MaxOcc P₁ (x₁ ++ v' ++ y₁) (Bf ++ W₂) := hMw.change_right hBf
  rw [hS₁] at hword
  have h7 : (P₁ ++ (x₁ ++ v' ++ y₁) ++ Bf) ++ W₁ = (Pfx ++ (List.replicate C.τ e).flatten) ++ W₁ := by
    simpa only [List.append_assoc] using hword
  have h8 : P₁ ++ (x₁ ++ v' ++ y₁) ++ Bf = Pfx ++ (List.replicate C.τ e).flatten :=
    List.append_cancel_right h7
  have hcomm : P₁ ++ (x₁ ++ v' ++ y₁) ++ (Bf ++ W₂) =
      C.can (L ++ v ++ (Q ++ (List.replicate C.τ e).flatten ++ W₂)) := by
    rw [hres₂, ← h8]; simp only [List.append_assoc]
  have hMB : C.MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident hc₀ T Tq hLh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

end BurnsideOdd.Sp12AO
