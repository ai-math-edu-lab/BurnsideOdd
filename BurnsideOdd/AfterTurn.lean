import BurnsideOdd.Update

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {a L u R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem Axioms.sep_in_remainder (hC : C.Axioms) {c₀ v' ch qh qj cj : List α}
    (hc₀ : c₀ ∈ C.Root) (hv' : FracPower c₀ v')
    (hlen : ch.length + cj.length + C.S * c₀.length ≤ v'.length)
    (hvh : v' = ch ++ qh) (hvj : v' = qj ++ cj) :
    ∃ w, qh = w ++ cj ∧ FracPower c₀ w ∧ C.S * c₀.length ≤ w.length := by
  have hlh := congrArg List.length hvh
  have hlj := congrArg List.length hvj
  rw [List.length_append] at hlh hlj
  rcases List.append_eq_append_iff.mp (hvh.symm.trans hvj) with
    ⟨as, -, hqh'⟩ | ⟨bs, hch', hcj'⟩
  · have hla := congrArg List.length hqh'
    rw [List.length_append] at hla
    have iw : as <:+: v' := ⟨ch, cj, by rw [hvh, hqh']; simp [List.append_assoc]⟩
    obtain ⟨nv, hnv⟩ := hv'
    exact ⟨as, hqh', ⟨nv, iw.trans hnv⟩, by omega⟩
  · have hl1 := congrArg List.length hch'
    have hl2 := congrArg List.length hcj'
    rw [List.length_append] at hl1 hl2
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨[], ?_, ⟨0, ⟨[], [], by simp⟩⟩, by simp only [List.length_nil]; omega⟩
    rw [hcj', hbs]
    simp

theorem Axioms.after_left (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ N₂ b : List α}
    (hL : L = (P₁ ++ x ++ k) ++ N₂) (hsep : C.Sep N₂)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hyS : y ++ S₁ = N₂ ++ (u ++ R))
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1) :
    ∃ Ml, Ml ≠ [] ∧ N₂ = Ml ++ D₁ ∧ L' = (P₁ ++ x ++ k) ++ Ml ∧
      ∃ y' S' A ch qh, Ml ++ (D₃ ++ v' ++ E₃ ++ R') = y' ++ S' ∧
        C.MaxOcc P₁ (x ++ k ++ y') S' ∧
        y'.length < y.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        v' = ch ++ qh ∧ Ml ++ D₃ ++ ch = y' ++ A ∧
        ch.length < (C.τ + 1) * (winv C.inv a).length := by
  have hc₀ := hC.root_inv a ha
  have hc₀pos : 0 < (C.τ + 1) * (winv C.inv a).length :=
    Nat.mul_pos (by omega) (hC.root_primitive _ hc₀).length_pos
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  obtain ⟨Ml, hMl, hN₂, hL', y', S', hB, hMn, hlen, -, hposn⟩ :=
    hC.update_left ha hA hmax hv h1 h2 T hv' hL hsep hM hyS hb hzb hk hSle
  refine ⟨Ml, hMl, hN₂, hL', y', S', ?_⟩
  rcases hposn with ⟨B, -, hMlB⟩ | ⟨Y, hy'Y, ⟨bs, hD₃⟩ | ⟨as, ds, hYa, hv'eq, hds⟩⟩
  · exact ⟨B ++ D₃, [], v', hB, hMn, hlen, by simp, by rw [hMlB]; simp [List.append_assoc],
      by simpa using hc₀pos⟩
  · exact ⟨bs, [], v', hB, hMn, hlen, by simp,
      by rw [hy'Y, hD₃]; simp [List.append_assoc], by simpa using hc₀pos⟩
  · refine ⟨[], as, ds, hB, hMn, hlen, hv'eq, by rw [hy'Y, hYa]; simp [List.append_assoc], ?_⟩
    have hS' : S' = ds ++ (E₃ ++ R') := by
      have h0 := hB
      rw [hy'Y, hYa, hv'eq] at h0
      have h3 : (Ml ++ D₃ ++ as) ++ (ds ++ (E₃ ++ R')) = (Ml ++ D₃ ++ as) ++ S' := by
        simpa [List.append_assoc] using h0
      exact (List.append_cancel_left h3).symm
    have hMn' : C.MaxOcc P₁ ((x ++ k ++ Ml ++ D₃) ++ as) (ds ++ (E₃ ++ R')) := by
      have e : (x ++ k ++ Ml ++ D₃) ++ as = x ++ k ++ y' := by
        rw [hy'Y, hYa]
        simp [List.append_assoc]
      rw [e, ← hS']
      exact hMn
    obtain ⟨c, hc, hcf⟩ := hMn'.1
    have hvo : FracPower (winv C.inv a) (as ++ ds) := by
      rw [← hv'eq]
      exact hfv'
    have h3 := (hC.overlap_lt hMn' hds hc hcf hc₀ hvo).2
    have h4 : (C.τ + 1) * min c.length (winv C.inv a).length ≤
        (C.τ + 1) * (winv C.inv a).length := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    omega

theorem Axioms.after_right (hC : C.Axioms) (ha : a ∈ C.Root)
    (hA : L ++ u ++ R ∈ C.Can) (hmax : C.MaxOcc L u R) (hv : C.IsCompl a u v)
    (h1 : C.τ * a.length ≤ u.length) (h2 : u.length < C.n * a.length)
    (T : C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hv' : (C.τ + 1) * a.length ≤ v'.length) {P₁ x k y S₁ N₁ b : List α}
    (hR : R = N₁ ++ (k ++ y ++ S₁)) (hsep : C.Sep N₁)
    (hM : C.MaxOcc P₁ (x ++ k ++ y) S₁) (hPx : P₁ ++ x = (L ++ u) ++ N₁)
    (hb : b ∈ C.Root) (hzb : FracPower b (x ++ k ++ y))
    (hk : (C.τ + 1) * b.length ≤ k.length) (hSle : C.S ≤ C.τ + 1) :
    ∃ Mr, Mr ≠ [] ∧ N₁ = E₂ ++ Mr ∧ R' = Mr ++ (k ++ y ++ S₁) ∧
      ∃ P' x' A qj cj, (L' ++ D₃ ++ v' ++ E₃) ++ Mr = P' ++ x' ∧
        C.MaxOcc P' (x' ++ k ++ y) S₁ ∧
        x'.length < x.length + (C.S * b.length + (C.τ + 1) * b.length) ∧
        v' = qj ++ cj ∧ cj ++ E₃ ++ Mr = A ++ x' ∧
        cj.length < (C.τ + 1) * (winv C.inv a).length := by
  have hc₀ := hC.root_inv a ha
  have hc₀pos : 0 < (C.τ + 1) * (winv C.inv a).length :=
    Nat.mul_pos (by omega) (hC.root_primitive _ hc₀).length_pos
  have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
  have hv'v : v' <:+: v := ⟨D₂, E₁, T.hv.symm⟩
  have hfv' : FracPower (winv C.inv a) v' := ⟨C.n, hv'v.trans hvb.isInfix⟩
  obtain ⟨Mr, hMr, hN₁, hR', P', x', hB, hMn, hlen, -, hposn⟩ :=
    hC.update_right ha hA hmax hv h1 h2 T hv' hR hsep hM hPx hb hzb hk hSle
  refine ⟨Mr, hMr, hN₁, hR', P', x', ?_⟩
  rcases hposn with ⟨B, -, hMrB⟩ | ⟨Y, hx'Y, ⟨as, hE₃⟩ | ⟨cs, bs, hYb, hv'eq, hcs⟩⟩
  · exact ⟨E₃ ++ B, v', [], hB, hMn, hlen, by simp, by rw [hMrB]; simp [List.append_assoc],
      by simpa using hc₀pos⟩
  · exact ⟨as, v', [], hB, hMn, hlen, by simp,
      by rw [hx'Y, hE₃]; simp [List.append_assoc], by simpa using hc₀pos⟩
  · refine ⟨[], cs, bs, hB, hMn, hlen, hv'eq, by rw [hx'Y, hYb]; simp [List.append_assoc], ?_⟩
    have hP' : P' = (L' ++ D₃) ++ cs := by
      have h0 := hB
      rw [hx'Y, hYb, hv'eq] at h0
      have h3 : ((L' ++ D₃) ++ cs) ++ (bs ++ E₃ ++ Mr) = P' ++ (bs ++ E₃ ++ Mr) := by
        simpa [List.append_assoc] using h0
      exact (List.append_cancel_right h3).symm
    have hMn' : C.MaxOcc ((L' ++ D₃) ++ cs) (bs ++ (E₃ ++ Mr ++ k ++ y)) S₁ := by
      have e : bs ++ (E₃ ++ Mr ++ k ++ y) = x' ++ k ++ y := by
        rw [hx'Y, hYb]
        simp [List.append_assoc]
      rw [e, ← hP']
      exact hMn
    obtain ⟨c, hc, hcf⟩ := hMn'.1
    have hvo : FracPower (winv C.inv a) (cs ++ bs) := by
      rw [← hv'eq]
      exact hfv'
    have h3 := (hC.overlap_lt_left hMn' hcs hc hcf hc₀ hvo).2
    have h4 : (C.τ + 1) * min c.length (winv C.inv a).length ≤
        (C.τ + 1) * (winv C.inv a).length := Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
    omega

end RankCtx

end BurnsideOdd
