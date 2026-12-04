import BurnsideOdd.Sp12AOHat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12AZ

open RankCtx Blk Sp12AO

variable {α : Type*} {C : RankCtx α}

theorem mixed_spell (hC : C.Axioms) (hSτ : C.S = C.τ) {e W₁ Q u L b : List α}
    (he : e ∈ C.Root)
    (hA : L ++ u ++ (Q ++ (List.replicate C.τ e).flatten ++ W₁) ∈ C.Can)
    (hb : b ∈ C.Root) (hfb : FracPower b u) (h1 : (C.τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    {x K x₀ a₀ vv L₀ L'₀ D₁₀ D₂₀ D₃₀ v'₀ E₁₀ E₂₀ E₃₀ R₀ W₀ : List α}
    (hu : u = x ++ K) (hK : (C.τ + 1) * b.length ≤ K.length)
    (ha₀ : a₀ ∈ C.Root) (hvv : C.IsCompl a₀ (x₀ ++ K) vv)
    (h2₀ : (x₀ ++ K).length + (2 * C.S + C.τ + 1) * b.length ≤ C.n * b.length)
    (T₀ : C.Type2 L₀ (Q ++ (List.replicate C.τ e).flatten ++ W₀) vv L'₀ D₁₀ D₂₀ D₃₀ v'₀ E₁₀ E₂₀
      E₃₀ R₀)
    (hE₂ : E₂₀.length ≤ Q.length)
    {a v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α} (ha : a ∈ C.Root) (hv : C.IsCompl a u v)
    (T : C.Type2 L (Q ++ (List.replicate C.τ e).flatten ++ W₁) v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') :
    ∃ K' vm, Q = E₂₀ ++ K' ∧
      C.Type2 L (Q ++ (List.replicate C.τ e).flatten ++ W₁) v L' D₁ D₂ D₃ vm E₁₀ E₂₀ E₃₀
        (K' ++ GapMid.pw e C.τ ++ W₁) ∧ (C.τ + 1) * a.length ≤ vm.length := by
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
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv T
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv T
  have hvl := T.length_v
  rw [hal] at hlen hcost hcsD hcsE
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
  have hvm : (C.τ + 1) * a.length ≤ vm.length := by
    have := congrArg List.length aligned
    simp only [List.length_append] at this
    simp only [vm, List.length_append]
    rw [hal]; omega
  exact ⟨K', vm, hQ, Tm, hvm⟩

end BurnsideOdd.Sp12AZ
