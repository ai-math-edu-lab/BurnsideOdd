import BurnsideOdd.Section44b

namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace TowerFull

variable {T : TowerFull m n τ δ R} {i : ℕ} {a L A₁ D₁ D₂ D₃ v₀ Y : Wd m}

theorem TurnP1.type2 (hi : (i : ℕ∞) ≤ R) (h3 : T.toTower.IH3At (i + 1))
    (hS : T.toTower.SideFree i) (hτn : τ ≤ n) (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y)
    {u Rr w : Wd m} (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (hA : L ++ u ++ Rr ∈ T.Can i)
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), Rr = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hw : u ++ w = (List.replicate n a).flatten) (h1 : τ * a.length ≤ u.length)
    (h2 : u.length + 2 * (τ * a.length) ≤ n * a.length) :
    ∃ t v' E₁ E₂ E₃ B' : Wd m, u ++ t = FreeGroup.invRev v₀ ∧
      FreeGroup.invRev t = v' ++ E₁ ∧ E₁.length < τ * a.length ∧
      T.toTower.TurnT2 i L Rr (FreeGroup.invRev w) A₁ D₁ D₂ D₃ v' E₁ E₂ E₃ B' := by
  have hlen := P.len
  have hD₂ := P.hD₂
  have hbroot := T.toTower.root_invRev h3 ha
  have hbl : (FreeGroup.invRev a).length = a.length := FreeGroup.invRev_length
  have hpre : (List.replicate τ a).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτn) ⟨w, hw⟩
      (by rw [length_flatten_replicate]; exact h1)
  have hpu : u <+: FreeGroup.invRev v₀ :=
    S44b.prefix_pow_comparable (N := n) ⟨w, hw⟩ P.inv_v₀
      (by rw [FreeGroup.invRev_length]; omega)
  obtain ⟨t, ht⟩ := hpu
  have htl : u.length + t.length = v₀.length := by
    have := congrArg List.length ht
    rw [List.length_append, FreeGroup.invRev_length] at this
    exact this
  have htne : t ≠ [] := by
    intro e
    rw [e] at htl
    simp only [List.length_nil] at htl
    omega
  have hv₀ : v₀ = FreeGroup.invRev t ++ FreeGroup.invRev u := by
    have h := congrArg FreeGroup.invRev ht
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
    exact h.symm
  have htb : FracPower (FreeGroup.invRev a) (FreeGroup.invRev t) :=
    ⟨n, ⟨D₂, FreeGroup.invRev u, by rw [← P.hv₀, hv₀, List.append_assoc]⟩⟩
  obtain ⟨A', E₁, E₂, E₃, B', triE, hRE, hPE, hc⟩ := P.caseA hi hpre hA hmR ht htne
  have htl' : (FreeGroup.invRev t).length = t.length := FreeGroup.invRev_length
  have hE : E₁.length < t.length := by
    by_contra hcon
    have hts : FreeGroup.invRev t <:+ E₁ :=
      List.suffix_of_suffix_length_le (List.suffix_append _ _)
        (by rw [hPE]; exact List.suffix_append _ _) (by omega)
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ triE).1 hbroot htb hts.isInfix
    rw [hbl] at h4
    omega
  have hEs : E₁ <:+ FreeGroup.invRev t :=
    List.suffix_of_suffix_length_le (by rw [hPE]; exact List.suffix_append _ _)
      (List.suffix_append _ _) (by omega)
  have hEshort : E₁.length < τ * a.length := by
    have h4 := Tower.Free.short T.toTower h3 (hS _ _ _ triE).1 hbroot
      (S44.frac_infix htb hEs.isInfix) (List.infix_refl _)
    rw [hbl] at h4
    exact h4
  obtain ⟨v', hv'⟩ := hEs
  have hv'l : v'.length + E₁.length = t.length := by
    have := congrArg List.length hv'
    rw [List.length_append] at this
    omega
  have hv'ne : v' ≠ [] := by
    intro e
    rw [e] at hv'l
    simp only [List.length_nil] at hv'l
    omega
  have hA'e : A' = A₁ ++ D₃ ++ v' := by
    rw [← hv', ← List.append_assoc] at hPE
    exact (List.append_cancel_right hPE).symm
  have hvD : FreeGroup.invRev w = D₂ ++ v' ++ E₁ := by
    have hb := Tower.invRev_pow_eq hw
    have h5 := P.hv₀
    rw [hb, hv₀, ← hv'] at h5
    simp only [← List.append_assoc] at h5
    exact (List.append_cancel_right h5).symm
  have hres : T.can i (L ++ FreeGroup.invRev w ++ Rr) = A' ++ E₃ ++ B' := by
    have hv : TurnCompl n a u (FreeGroup.invRev w) := by
      left
      rw [FreeGroup.invRev_invRev]
      exact hw
    exact (T.can_turn_eq hi hv).trans hc
  exact ⟨t, v', E₁, E₂, E₃, B', ht, hv'.symm, hEshort,
    ⟨P.hL, hRE, hvD, by rw [hres, hA'e], hv'ne, P.tri, triE⟩⟩

end TowerFull

end BurnsideOdd
