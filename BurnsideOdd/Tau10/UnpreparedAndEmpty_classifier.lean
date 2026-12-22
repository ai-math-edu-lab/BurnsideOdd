import BurnsideOdd.Tau10.RowAssembly_row

namespace BurnsideOdd.TenRows.UnpreparedAndEmpty

open S47 S47h P719a AnchS Sp12E

variable {m n τ δ : ℕ} {R : ℕ∞}

def ExactPiece4 (T : TowerFull m n τ δ R) (i : ℕ) (a u L Rr L' E₃ Rt : Wd m) : Prop :=
  ∃ e' D₁ D₂ D₃ E₁ E₂, T.toTower.Tri i D₁ D₂ D₃ ∧ T.toTower.Tri i E₁ E₂ E₃ ∧
    L = L' ++ e' ++ D₁ ∧
    ((e' <+: E₁ ∧ Rr = E₂ ++ Rt) ∨ ∃ x s, e' ++ D₃ = E₁ ++ x ∧ s <:+ u ∧ s ++ Rr = FreeGroup.invRev x ++ E₂ ++ Rt ∧
      s.length + n * a.length < u.length + τ * a.length ∧
      FreeGroup.reduce (L' ++ E₁ ++ (E₂ ++ Rt)) = L' ++ E₁ ++ (E₂ ++ Rt))

theorem classify_with_loss (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L u R v : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hu : u <+: (List.replicate N a).flatten) (hτu : τ * a.length ≤ u.length)
    (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', T.toTower.TurnT2 i L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧ u.length < n*a.length ∧
      ∃ v₀ Y, T.TurnP1 i a L L' D₁ D₂ D₃ v₀ Y) ∨
    (∃ L' D₁ D₃' E₃ Rt, T.toTower.TurnT3 i a u L R v L' D₁ D₃' E₃ Rt ∧ LossStageNs.RightTrace T i a u R Rt ∧
      ∀ ρ, Rt = ρ ++ R → ρ ≠ [] → ∃ D₂ D₃ v₀ Y E₁ E₂ K tail,
        T.TurnP1 i a L L' D₁ D₂ D₃ v₀ Y ∧ T.toTower.Tri i E₁ E₂ E₃ ∧
        u = FreeGroup.invRev v₀ ++ tail ∧ D₃ = D₃' ++ E₁ ++ K ∧
        tail = FreeGroup.invRev K ++ E₂ ++ ρ ∧
        FreeGroup.reduce (L' ++ D₃' ++ E₁ ++ (E₂ ++ (ρ ++ R))) =
          L' ++ D₃' ++ E₁ ++ (E₂ ++ (ρ ++ R))) ∨
    (∃ L' E₃ Rt, T.toTower.TurnT4 i a u L R v L' E₃ Rt ∧ ExactPiece4 T i a u L R L' E₃ Rt) := by
  obtain ⟨hal, hn, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  have hul : u.length ≤ N * a.length := by
    have h := hu.length_le
    rw [length_flatten_replicate] at h
    exact h
  have hτN : τ ≤ N := Nat.le_of_mul_le_mul_right (by omega) hal
  have hpre : (List.replicate τ a).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hu
      (by rw [length_flatten_replicate]; exact hτu)
  have hcanv := T.can_turn_eq hi (L := L) (Rr := R) hv
  have hmL' : ∀ (L₀ a₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → a ≠ a₀ ++ [c] := by
    intro L₀ a₀ c hL hac
    apply hmL L₀ c hL
    obtain ⟨t, ht⟩ := hu
    refine ⟨N + 1, a₀, t, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← ht, hac]
    simp only [List.append_assoc]
  obtain ⟨u₁, hu₁⟩ := hpre
  have hLw : L ++ (List.replicate τ a).flatten ++ (u₁ ++ R) ∈ T.Can i := by
    rw [← hu₁] at hA
    simpa only [List.append_assoc] using hA
  have hpre : (List.replicate τ a).flatten <+: u := ⟨u₁, hu₁⟩
  obtain ⟨A₁, D₁, D₂, D₃, v₀, Y, P⟩ := T.turnP1_exists hi h3 hS hτn ha hLw hmL'
  have hlen := P.len
  have hD₂ := P.hD₂
  rcases Nat.lt_or_ge u.length v₀.length with hlt | hge
  · have hpu : u <+: FreeGroup.invRev v₀ :=
      S44b.prefix_pow_comparable hu P.inv_v₀ (by rw [FreeGroup.invRev_length]; omega)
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
    obtain ⟨A', E₁, E₂, E₃, B', triE, hRE, hPE, hc⟩ := P.caseA hi hpre hA hmR ht htne
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have htl' : (FreeGroup.invRev t).length = t.length := FreeGroup.invRev_length
    rcases Nat.lt_or_ge E₁.length t.length with hE | hE
    · left
      have hEs : E₁ <:+ FreeGroup.invRev t :=
        List.suffix_of_suffix_length_le (by rw [hPE]; exact List.suffix_append _ _)
          (List.suffix_append _ _) (by omega)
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
      have hvD : v = D₂ ++ v' ++ E₁ := by
        rcases hv with hv | hv
        · have hb := Tower.invRev_pow_eq hv
          rw [FreeGroup.invRev_invRev] at hb
          have hv₀ : v₀ = FreeGroup.invRev t ++ FreeGroup.invRev u := by
            have h := congrArg FreeGroup.invRev ht
            rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
            exact h.symm
          have h5 := P.hv₀
          rw [hb, hv₀, ← hv'] at h5
          simp only [← List.append_assoc] at h5
          exact (List.append_cancel_right h5).symm
        · exfalso
          have := congrArg List.length hv
          rw [List.length_append, length_flatten_replicate] at this
          omega
      exact ⟨A₁, D₁, D₂, D₃, v', E₁, E₂, E₃, B',
        ⟨P.hL, hRE, hvD, by rw [hres, hA'e], hv'ne, P.tri, triE⟩, by omega, v₀, Y, P⟩
    · right
      have hts : FreeGroup.invRev t <:+ E₁ :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _)
          (by rw [hPE]; exact List.suffix_append _ _) (by omega)
      obtain ⟨e, he⟩ := hts
      have hAe : A₁ ++ D₃ = A' ++ e := by
        rw [← he, ← List.append_assoc] at hPE
        exact List.append_cancel_right hPE
      have tail : TurnTail n τ a u R B' :=
        ⟨[], List.nil_suffix, Or.inl rfl, by rw [hRE, List.nil_append]; exact List.suffix_append _ _⟩
      rcases Nat.lt_or_ge e.length D₃.length with hD | hD
      · left
        have heD : e <:+ D₃ :=
          List.suffix_of_suffix_length_le (by rw [hAe]; exact List.suffix_append _ _)
            (List.suffix_append _ _) hD.le
        obtain ⟨D₃', hD₃'⟩ := heD
        have hne : D₃' ≠ [] := by
          intro h
          rw [h, List.nil_append] at hD₃'
          rw [hD₃'] at hD
          exact lt_irrefl _ hD
        have hA'e : A' = A₁ ++ D₃' := by
          rw [← hD₃', ← List.append_assoc] at hAe
          exact (List.append_cancel_right hAe).symm
        exact ⟨A₁, D₁, D₃', E₃, B', ⟨by rw [hres, hA'e], P.hL, hne,
          ⟨D₂, D₃, e, P.tri, hD₃'.symm⟩, ⟨E₁, E₂, triE⟩, tail⟩, ⟨D₁,D₂,D₃,E₁,E₂,E₃,[],[],P.tri,triE,List.nil_suffix,by simpa using hRE,by simp⟩,
          fun ρ eq ne => by
            have len := congrArg List.length hRE
            rw [eq] at len
            simp only [List.length_append] at len
            exact (ne (List.eq_nil_of_length_eq_zero (by omega))).elim⟩
      · right
        have hDe : D₃ <:+ e :=
          List.suffix_of_suffix_length_le (List.suffix_append _ _)
            (by rw [hAe]; exact List.suffix_append _ _) hD
        obtain ⟨e', he'⟩ := hDe
        have hA1 : A₁ = A' ++ e' := by
          rw [← he', ← List.append_assoc] at hAe
          exact List.append_cancel_right hAe
        have hpreL : A' <+: L := by
          rw [P.hL, hA1, List.append_assoc]
          exact List.prefix_append _ _
        refine ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩,
          e', D₁, D₂, D₃, E₁, E₂, P.tri, triE, by rw [P.hL, hA1], Or.inl ⟨?_,hRE⟩⟩
        exact ⟨D₃ ++ FreeGroup.invRev t, by rw [← he, ← he', List.append_assoc]⟩
  · right
    have hpv : FreeGroup.invRev v₀ <+: u :=
      S44b.prefix_pow_comparable P.inv_v₀ hu (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨s, hs⟩ := hpv
    have hsl : v₀.length + s.length = u.length := by
      have := congrArg List.length hs
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    have hv0l : D₂.length + v₀.length = n * a.length := by
      have := congrArg List.length P.hv₀
      rw [List.length_append, length_flatten_replicate, FreeGroup.invRev_length] at this
      exact this
    have hsL : s.length + n * a.length < u.length + τ * a.length := by omega
    let b := s.length - (u.length - n*a.length)
    have before : s.take b <+: FreeGroup.invRev D₂ := by
      have front : FreeGroup.invRev v₀ ++ s.take b <+: u := by
        rw [← hs]
        exact (List.prefix_append_right_inj _).mpr (List.take_prefix _ _)
      have lap : (List.replicate n a).flatten = FreeGroup.invRev v₀ ++ FreeGroup.invRev D₂ := by
        have j := Tower.invRev_pow_eq P.hv₀
        rw [FreeGroup.invRev_invRev] at j
        exact j
      have len : (FreeGroup.invRev v₀ ++ s.take b).length ≤ (List.replicate n a).flatten.length := by
        rw [List.length_append,FreeGroup.invRev_length,List.length_take,length_flatten_replicate]
        dsimp [b]
        omega
      have prefLap := S44b.prefix_pow_comparable (front.trans hu)
        (List.prefix_refl (List.replicate n a).flatten) len
      rw [lap] at prefLap
      exact (List.prefix_append_right_inj _).mp prefLap
    obtain ⟨x, A', E₁, E₂, E₃, B', triE, hPE, hQE, hc, hmaxE⟩ := caseBE T hi P hpre hA hs.symm
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have tail : TurnTail n τ a u R B' :=
      ⟨s, ⟨_, hs⟩, Or.inr (by omega), ⟨FreeGroup.invRev x ++ E₂, hQE.symm⟩⟩
    have hsuf : E₁ ++ x <:+ A₁ ++ D₃ := by
      rw [hPE, List.append_assoc]
      exact List.suffix_append _ _
    rcases Nat.lt_or_ge (E₁ ++ x).length D₃.length with hD | hD
    · left
      have heD : E₁ ++ x <:+ D₃ :=
        List.suffix_of_suffix_length_le hsuf (List.suffix_append _ _) hD.le
      obtain ⟨D₃', hD₃'⟩ := heD
      have hne : D₃' ≠ [] := by
        intro h
        rw [h, List.nil_append] at hD₃'
        rw [hD₃'] at hD
        exact lt_irrefl _ hD
      have hA'e : A' = A₁ ++ D₃' := by
        have h' : (A₁ ++ D₃') ++ (E₁ ++ x) = A' ++ (E₁ ++ x) := by
          rw [List.append_assoc, hD₃', hPE, List.append_assoc]
        exact (List.append_cancel_right h').symm
      exact ⟨A₁, D₁, D₃', E₃, B', ⟨by rw [hres, hA'e], P.hL, hne,
        ⟨D₂, D₃, E₁ ++ x, P.tri, hD₃'.symm⟩, ⟨E₁, E₂, triE⟩, tail⟩, ⟨D₁,D₂,D₃,E₁,E₂,E₃,x,s,P.tri,triE,
        (List.suffix_append E₁ x).trans ⟨D₃', hD₃'⟩, hQE, before⟩, fun ρ eq _ => by
          refine ⟨D₂,D₃,v₀,Y,E₁,E₂,x,s,P,triE,hs.symm,?_,?_,?_⟩
          · simpa only [List.append_assoc] using hD₃'.symm
          · apply List.append_cancel_right (bs := R)
            simpa only [eq,List.append_assoc] using hQE
          · simpa only [eq,hA'e,List.append_assoc] using hmaxE⟩
    · right
      have hDe : D₃ <:+ E₁ ++ x :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _) hsuf hD
      obtain ⟨e', he'⟩ := hDe
      have hA1 : A₁ = A' ++ e' := by
        have h' : A₁ ++ D₃ = (A' ++ e') ++ D₃ := by
          rw [hPE, List.append_assoc, ← he', List.append_assoc]
        exact List.append_cancel_right h'
      have hpreL : A' <+: L := by
        rw [P.hL, hA1, List.append_assoc]
        exact List.prefix_append _ _
      exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩,
        e', D₁, D₂, D₃, E₁, E₂, P.tri, triE, by rw [P.hL, hA1],
        Or.inr ⟨x, s, he', ⟨_, hs⟩, hQE, hsL, hmaxE⟩⟩

end BurnsideOdd.TenRows.UnpreparedAndEmpty
