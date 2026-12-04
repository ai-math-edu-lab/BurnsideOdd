import BurnsideOdd.Section44

namespace BurnsideOdd

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace S44b

variable {α : Type*}

theorem infix_append_split {x P M : List α} (h : x <:+: P ++ M) :
    ∃ x₁ x₂, x = x₁ ++ x₂ ∧ x₁ <:+: P ∧ x₂ <:+: M := by
  obtain ⟨s, t, hst⟩ := h
  have e : s ++ (x ++ t) = P ++ M := by rw [← List.append_assoc]; exact hst
  rcases List.append_eq_append_iff.mp e with ⟨a', hP, hxt⟩ | ⟨c', hs, hM⟩
  · rcases List.append_eq_append_iff.mp hxt with ⟨a'', ha', ht⟩ | ⟨c'', hx, hM⟩
    · exact ⟨x, [], by simp, ⟨s, a'', by simp only [hP, ha', List.append_assoc]⟩,
        List.nil_infix⟩
    · exact ⟨a', c'', hx, ⟨s, [], by simp only [hP, List.append_nil]⟩,
        ⟨[], t, by simp only [hM, List.nil_append]⟩⟩
  · exact ⟨[], x, by simp, List.nil_infix, ⟨c', t, by simp only [hM, List.append_assoc]⟩⟩

theorem frac_prefix_rot {c x : List α} (hc : 0 < c.length) (h : FracPower c x) :
    ∃ j N, x <+: (List.replicate N (c.rotate j)).flatten := by
  obtain ⟨r, hr⟩ := h.letters
  refine ⟨r, x.length, prefix_pow_of_letters (by rw [List.length_rotate]; exact hc)
    (fun k hk => ?_)⟩
  rw [hr k hk, pw_rotate hc]

theorem prefix_pow_comparable {a x y : List α} {N M : ℕ}
    (hx : x <+: (List.replicate N a).flatten) (hy : y <+: (List.replicate M a).flatten)
    (hl : x.length ≤ y.length) : x <+: y := by
  have p1 : x <+: (List.replicate (N + M) a).flatten :=
    hx.trans (TowerFull.pow_prefix_le (Nat.le_add_right N M))
  have p2 : y <+: (List.replicate (N + M) a).flatten :=
    hy.trans (TowerFull.pow_prefix_le (Nat.le_add_left M N))
  exact List.prefix_of_prefix_length_le p1 p2 hl

end S44b

namespace Tower

theorem ih10_ge (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {P W Q : Wd m}
    (h1 : P ++ W ∈ T.Can i) (h2 : FreeGroup.invRev W ++ Q ∈ T.Can i) :
    ∃ x A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ P = A' ++ D₁ ++ x ∧
      Q = FreeGroup.invRev x ++ D₂ ++ B' ∧
      T.can i ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) = A' ++ D₃ ++ B' := by
  obtain ⟨A', D₁, D₂, D₃, B', X, tri, eA, eB, ered, ecan⟩ := T.ih10_exists hi h1 h2
  have hred : FreeGroup.reduce ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) =
      FreeGroup.reduce (P ++ Q) := by
    apply FreeGroup.reduce.sound
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hle : (FreeGroup.reduce (P ++ Q)).length ≤ (P ++ Q).length :=
    FreeGroup.reduce.red.length_le
  rw [← hred, ered] at hle
  have l1 := congrArg List.length eA
  have l2 := congrArg List.length eB
  simp only [List.length_append, FreeGroup.invRev_length] at hle l1 l2
  have hWX : W <:+ X :=
    List.suffix_of_suffix_length_le (List.suffix_append P W) (by rw [eA]; exact List.suffix_append _ _)
      (by omega)
  obtain ⟨x, hx⟩ := hWX
  refine ⟨x, A', D₁, D₂, D₃, B', tri, ?_, ?_, ecan⟩
  · rw [← hx, ← List.append_assoc] at eA
    exact List.append_cancel_right eA
  · rw [← hx, FreeGroup.invRev_append] at eB
    simp only [List.append_assoc] at eB
    have e2 := List.append_cancel_left eB
    simpa only [List.append_assoc] using e2

end Tower

namespace TowerFull

structure TurnP1 (T : TowerFull m n τ δ R) (i : ℕ) (a L A₁ D₁ D₂ D₃ v₀ Y : Wd m) : Prop where
  tri : T.toTower.Tri i D₁ D₂ D₃
  hL : L = A₁ ++ D₁
  hv₀ : D₂ ++ v₀ = (List.replicate n (FreeGroup.invRev a)).flatten
  hD₂ : D₂.length < τ * a.length
  hZ : A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y ∈ T.Can i
  hZ3 : ∀ u Rr : Wd m, (List.replicate τ a).flatten <+: u → L ++ u ++ Rr ∈ T.Can i →
    Y ++ u ++ Rr ∈ T.Can i ∧
    T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
      T.can i ((A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr))

theorem turnP1_exists (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L Rw : Wd m}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1))
    (hL : L ++ (List.replicate τ a).flatten ++ Rw ∈ T.Can i)
    (hmL : ∀ (L₀ a₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → a ≠ a₀ ++ [c]) :
    ∃ A₁ D₁ D₂ D₃ v₀ Y : Wd m, T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y := by
  obtain ⟨hal, hn, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  obtain ⟨b, hb⟩ : ∃ b, FreeGroup.invRev a = b := ⟨_, rfl⟩
  have hinvpow : ∀ k, FreeGroup.invRev (List.replicate k a).flatten =
      (List.replicate k b).flatten := by
    intro k
    rw [invRev_flatten_replicate, hb]
  have hbroot : (List.replicate n b).flatten ∈ T.Rel (i + 1) := by
    rw [← hb]
    exact T.toTower.root_invRev h3 ha
  have hbl : b.length = a.length := by
    rw [← hb]
    exact FreeGroup.invRev_length
  have hcb : T.toTower.cls i b = (T.toTower.cls i a)⁻¹ := by
    rw [← hb, T.toTower.cls_invRev]
  have hK : ∀ K, τ ≤ K → L ++ (List.replicate K a).flatten ++ Rw ∈ T.Can i :=
    fun K hK => T.ih11 i hi a L _ L _ hpr hcr hrel hL hL K hK
  obtain ⟨X, Y, -, -, hl, hr, hmid⟩ := T.cor37 hi h3 hS ha
  have hz1 : T.can i (L ++ (List.replicate (2 * τ) a).flatten) =
      L ++ (List.replicate τ a).flatten ++ X := by
    have h := hl L _ (2 * τ) le_rfl ⟨Rw, rfl⟩ (hK (2 * τ) (by omega))
    rw [show 2 * τ - τ = τ by omega] at h
    exact h
  have hzm : T.can i ((List.replicate (τ + n) a).flatten ++ (List.replicate (2 * τ) a).flatten) =
      Y ++ (List.replicate n a).flatten ++ (List.replicate τ a).flatten ++ X := by
    have hmem : L ++ (List.replicate (τ + n) a).flatten ++ [] ++
        (List.replicate (2 * τ) a).flatten ++ Rw ∈ T.Can i := by
      have e : L ++ (List.replicate (τ + n) a).flatten ++ [] ++
          (List.replicate (2 * τ) a).flatten ++ Rw =
          L ++ (List.replicate (τ + n + 2 * τ) a).flatten ++ Rw := by
        rw [flatten_replicate_add (τ + n) (2 * τ)]
        simp only [List.append_assoc, List.nil_append]
      rw [e]
      exact hK _ (by omega)
    have h := hmid L [] Rw (τ + n) (2 * τ) (by omega) le_rfl hmem
    rw [show τ + n - τ = n by omega, show 2 * τ - τ = τ by omega] at h
    simp only [List.append_nil] at h
    exact h
  have hz2 : T.can i (FreeGroup.invRev ((List.replicate (τ + n) a).flatten ++
      (List.replicate (2 * τ) a).flatten)) =
      FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
        ((List.replicate n b).flatten ++ FreeGroup.invRev Y) := by
    rw [T.ih7 i hi, hzm]
    simp only [FreeGroup.invRev_append, hinvpow, List.append_assoc]
  have hZ1 : L ++ ((List.replicate τ a).flatten ++ X) ∈ T.Can i := by
    have h := T.toTower.can_mem i hi (L ++ (List.replicate (2 * τ) a).flatten)
    rw [hz1, List.append_assoc] at h
    exact h
  have hZ2 : FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
      ((List.replicate n b).flatten ++ FreeGroup.invRev Y) ∈ T.Can i := by
    rw [← hz2]
    exact T.toTower.can_mem i hi _
  have hbd1 : ∀ (c : Fin m × Bool) (P₀ Q₀ : Wd m), L = P₀ ++ [c] →
      (List.replicate n b).flatten ++ FreeGroup.invRev Y = FreeGroup.invRev [c] ++ Q₀ →
      False := by
    intro c P₀ Q₀ hL' hQ
    obtain ⟨a₀, ℓ, haℓ⟩ : ∃ a₀ ℓ, a = a₀ ++ [ℓ] := by
      rcases List.eq_nil_or_concat a with h | ⟨a₀, ℓ, h⟩
      · rw [h] at hal
        simp at hal
      · exact ⟨a₀, ℓ, by rw [h, List.concat_eq_append]⟩
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hbe : (List.replicate n b).flatten =
        FreeGroup.invRev [ℓ] ++ (FreeGroup.invRev a₀ ++ (List.replicate n' b).flatten) := by
      rw [hn', List.replicate_succ, List.flatten_cons, ← hb, haℓ, FreeGroup.invRev_append,
        List.append_assoc]
    rw [hbe] at hQ
    simp only [List.append_assoc] at hQ
    have hl1 : (FreeGroup.invRev [ℓ]).length = (FreeGroup.invRev [c]).length := by
      rw [FreeGroup.invRev_length, FreeGroup.invRev_length]
      rfl
    have hc := (List.append_inj hQ hl1).1
    have hcℓ : c = ℓ := by
      have h4 := congrArg FreeGroup.invRev hc
      rw [FreeGroup.invRev_invRev, FreeGroup.invRev_invRev] at h4
      simpa using h4.symm
    subst hcℓ
    exact hmL P₀ a₀ c hL' haℓ
  obtain ⟨A1, D₁, D₂, D₃, B1, tri1, hLA, hQ, hcan1⟩ := T.toTower.ih10_step hi hZ1 hZ2 hbd1
  have hD₂short : D₂.length < τ * a.length := by
    by_contra hc
    have hp1 : (List.replicate τ b).flatten <+: D₂ ++ B1 := by
      rw [← hQ]
      exact (TowerFull.pow_prefix_le hτn).trans (List.prefix_append _ _)
    have hp2 : (List.replicate τ b).flatten <+: D₂ :=
      List.prefix_of_prefix_length_le hp1 (List.prefix_append _ _)
        (by rw [length_flatten_replicate, hbl]; omega)
    exact (hS _ _ _ tri1).2.1 b hbroot hp2.isInfix
  have hD₂pre : D₂ <+: (List.replicate n b).flatten := by
    have hp1 : (List.replicate n b).flatten <+: D₂ ++ B1 := by
      rw [← hQ]
      exact List.prefix_append _ _
    have hτn' : τ * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hτn
    exact List.prefix_of_prefix_length_le (List.prefix_append _ _) hp1
      (by rw [length_flatten_replicate, hbl]; omega)
  obtain ⟨v₀, hv₀⟩ := hD₂pre
  have hB1 : B1 = v₀ ++ FreeGroup.invRev Y := by
    rw [← hv₀] at hQ
    simp only [List.append_assoc] at hQ
    exact (List.append_cancel_left hQ).symm
  have hZ : A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y ∈ T.Can i := by
    have h := T.toTower.can_mem i hi ((L ++ ((List.replicate τ a).flatten ++ X)) ++
      (FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
        ((List.replicate n b).flatten ++ FreeGroup.invRev Y)))
    rw [hcan1, hB1] at h
    simpa only [List.append_assoc] using h
  have hZ3 : ∀ u Rr : Wd m, (List.replicate τ a).flatten <+: u → L ++ u ++ Rr ∈ T.Can i →
      Y ++ u ++ Rr ∈ T.Can i ∧
      T.can i (L ++ (List.replicate n b).flatten ++ u ++ Rr) =
        T.can i ((A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr)) := by
    intro u Rr hpre hA
    obtain ⟨u₁, rfl⟩ := hpre
    have hA' : L ++ (List.replicate τ a).flatten ++ (u₁ ++ Rr) ∈ T.Can i := by
      simpa only [List.append_assoc] using hA
    have hK' : ∀ K, τ ≤ K → L ++ (List.replicate K a).flatten ++ (u₁ ++ Rr) ∈ T.Can i :=
      fun K hK => T.ih11 i hi a L _ L _ hpr hcr hrel hA' hA' K hK
    have hz3 : T.can i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ Rr)) =
        Y ++ (List.replicate τ a).flatten ++ (u₁ ++ Rr) := by
      have h := hr (u₁ ++ Rr) _ (2 * τ) le_rfl ⟨L, by simp only [List.append_assoc]⟩
        (hK' (2 * τ) (by omega))
      rw [show 2 * τ - τ = τ by omega] at h
      exact h
    have hZ3 : Y ++ ((List.replicate τ a).flatten ++ u₁) ++ Rr ∈ T.Can i := by
      have h := T.toTower.can_mem i hi ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ Rr))
      rw [hz3] at h
      simpa only [List.append_assoc] using h
    refine ⟨hZ3, ?_⟩
    apply (T.toTower.cls_eq_iff hi).mp
    have e1 : A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y =
        T.can i ((L ++ ((List.replicate τ a).flatten ++ X)) ++
          (FreeGroup.invRev ((List.replicate τ a).flatten ++ X) ++
            ((List.replicate n b).flatten ++ FreeGroup.invRev Y))) := by
      rw [hcan1, hB1]
      simp only [List.append_assoc]
    have e2 : Y ++ ((List.replicate τ a).flatten ++ u₁) ++ Rr =
        T.can i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ Rr)) := by
      rw [hz3]
      simp only [List.append_assoc]
    have c1 : T.toTower.cls i (A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) =
        T.toTower.cls i (L ++ (List.replicate (2 * τ) a).flatten) *
          T.toTower.cls i (FreeGroup.invRev ((List.replicate (τ + n) a).flatten ++
            (List.replicate (2 * τ) a).flatten)) := by
      rw [e1, T.toTower.cls_can hi,
        T.toTower.cls_append i (L ++ ((List.replicate τ a).flatten ++ X)) _,
        ← T.toTower.cls_can hi (L ++ (List.replicate (2 * τ) a).flatten), hz1, List.append_assoc,
        ← T.toTower.cls_can hi (FreeGroup.invRev ((List.replicate (τ + n) a).flatten ++
            (List.replicate (2 * τ) a).flatten)), hz2]
    have c2 : T.toTower.cls i (Y ++ ((List.replicate τ a).flatten ++ u₁) ++ Rr) =
        T.toTower.cls i ((List.replicate (2 * τ) a).flatten ++ (u₁ ++ Rr)) := by
      rw [e2, T.toTower.cls_can hi]
    rw [T.toTower.cls_append i (A1 ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) _, c1, c2]
    simp only [T.toTower.cls_append, T.toTower.cls_invRev, T.toTower.cls_pow, hcb]
    group
  subst hb
  exact ⟨A1, D₁, D₂, D₃, v₀, Y, ⟨tri1, hLA, hv₀, hD₂short, hZ, hZ3⟩⟩

end TowerFull

namespace TowerFull

variable {T : TowerFull m n τ δ R} {i : ℕ} {a L A₁ D₁ D₂ D₃ v₀ Y : Wd m}

theorem TurnP1.inv_v₀ (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) :
    FreeGroup.invRev v₀ <+: (List.replicate n a).flatten := by
  have h := congrArg FreeGroup.invRev P.hv₀
  rw [FreeGroup.invRev_append, invRev_flatten_replicate, FreeGroup.invRev_invRev] at h
  exact ⟨_, h⟩

theorem TurnP1.len (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) :
    D₂.length + v₀.length = n * a.length := by
  have h := congrArg List.length P.hv₀
  rw [List.length_append, length_flatten_replicate, FreeGroup.invRev_length] at h
  exact h

theorem TurnP1.caseA (hi : (i : ℕ∞) ≤ R) (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) {u Rr t : Wd m}
    (hpre : (List.replicate τ a).flatten <+: u) (hA : L ++ u ++ Rr ∈ T.Can i)
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), Rr = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (ht : u ++ t = FreeGroup.invRev v₀) (htne : t ≠ []) :
    ∃ A' E₁ E₂ E₃ B' : Wd m, T.toTower.Tri i E₁ E₂ E₃ ∧ Rr = E₂ ++ B' ∧
      A₁ ++ D₃ ++ FreeGroup.invRev t = A' ++ E₁ ∧
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
        A' ++ E₃ ++ B' := by
  obtain ⟨hZ3, hcan⟩ := P.hZ3 u Rr hpre hA
  have hv₀ : v₀ = FreeGroup.invRev t ++ FreeGroup.invRev u := by
    have h := congrArg FreeGroup.invRev ht
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
    exact h.symm
  have e1 : A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y =
      (A₁ ++ D₃ ++ FreeGroup.invRev t) ++ FreeGroup.invRev (Y ++ u) := by
    rw [hv₀, FreeGroup.invRev_append]
    simp only [List.append_assoc]
  have h1 : (A₁ ++ D₃ ++ FreeGroup.invRev t) ++ FreeGroup.invRev (Y ++ u) ∈ T.Can i := by
    rw [← e1]
    exact P.hZ
  have h2 : FreeGroup.invRev (FreeGroup.invRev (Y ++ u)) ++ Rr ∈ T.Can i := by
    rw [FreeGroup.invRev_invRev]
    exact hZ3
  obtain ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, hc⟩ := T.toTower.ih10_ge hi h1 h2
  rw [FreeGroup.invRev_invRev] at hc
  have hx : x = [] := by
    by_contra hxne
    obtain ⟨x₀, c, hxc⟩ : ∃ x₀ c, x = x₀ ++ [c] := by
      rcases List.eq_nil_or_concat x with h | ⟨x₀, c, h⟩
      · exact absurd h hxne
      · exact ⟨x₀, c, by rw [h, List.concat_eq_append]⟩
    have htne' : FreeGroup.invRev t ≠ [] := by
      intro e
      apply htne
      have := congrArg List.length e
      rw [FreeGroup.invRev_length] at this
      exact List.eq_nil_of_length_eq_zero this
    obtain ⟨t₀, c', ht₀⟩ : ∃ t₀ c', FreeGroup.invRev t = t₀ ++ [c'] := by
      rcases List.eq_nil_or_concat (FreeGroup.invRev t) with h | ⟨t₀, c', h⟩
      · exact absurd h htne'
      · exact ⟨t₀, c', by rw [h, List.concat_eq_append]⟩
    rw [ht₀, hxc] at hP
    simp only [← List.append_assoc] at hP
    have hcc : c' = c := by
      have h4 := (List.append_inj' hP rfl).2
      simpa using h4
    rw [hcc] at ht₀
    obtain ⟨d, hd⟩ : ∃ d, FreeGroup.invRev [c] = [d] := ⟨(c.1, !c.2), by simp [FreeGroup.invRev]⟩
    have htd : t = [d] ++ FreeGroup.invRev t₀ := by
      have h := congrArg FreeGroup.invRev ht₀
      rw [FreeGroup.invRev_invRev, FreeGroup.invRev_append, hd] at h
      exact h
    have hp : u ++ t <+: (List.replicate n a).flatten := by
      rw [ht]
      exact P.inv_v₀
    have hp1 : u ++ [d] <+: u ++ t := ⟨FreeGroup.invRev t₀, by rw [htd, List.append_assoc]⟩
    have hfr : FracPower a (u ++ [d]) := ⟨n, (hp1.trans hp).isInfix⟩
    apply hmR (FreeGroup.invRev x₀ ++ E₂ ++ B') d _ hfr
    rw [hQ, hxc, FreeGroup.invRev_append, hd]
    simp only [List.append_assoc]
  subst hx
  refine ⟨A', E₁, E₂, E₃, B', tri, ?_, ?_, ?_⟩
  · rw [hQ]
    simp [FreeGroup.invRev]
  · rw [hP, List.append_nil]
  · rw [hcan, e1]
    exact hc

theorem TurnP1.caseB (hi : (i : ℕ∞) ≤ R) (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) {u Rr s : Wd m}
    (hpre : (List.replicate τ a).flatten <+: u) (hA : L ++ u ++ Rr ∈ T.Can i)
    (hs : u = FreeGroup.invRev v₀ ++ s) :
    ∃ x A' E₁ E₂ E₃ B' : Wd m, T.toTower.Tri i E₁ E₂ E₃ ∧ A₁ ++ D₃ = A' ++ E₁ ++ x ∧
      s ++ Rr = FreeGroup.invRev x ++ E₂ ++ B' ∧
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
        A' ++ E₃ ++ B' := by
  obtain ⟨hZ3, hcan⟩ := P.hZ3 u Rr hpre hA
  have h1 : (A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y) ∈ T.Can i := by
    simpa only [List.append_assoc] using P.hZ
  have h2 : FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr) ∈ T.Can i := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    rw [hs] at hZ3
    simpa only [List.append_assoc] using hZ3
  obtain ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, hc⟩ := T.toTower.ih10_ge hi h1 h2
  refine ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, ?_⟩
  have e : (A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr) =
      ((A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y)) ++
        (FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr)) := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, hs]
    simp only [List.append_assoc]
  rw [hcan, e]
  exact hc

end TowerFull

def TurnCompl (n : ℕ) (a u v : Wd m) : Prop :=
  u ++ FreeGroup.invRev v = (List.replicate n a).flatten ∨
    u = (List.replicate n a).flatten ++ v

def TurnTail (n τ : ℕ) (a u Rr Rt : Wd m) : Prop :=
  ∃ s, s <:+ u ∧ (s = [] ∨ s.length + n * a.length < u.length + τ * a.length) ∧ Rt <:+ s ++ Rr

namespace Tower

structure TurnT2 (T : Tower m n τ δ R) (i : ℕ) (L Rr v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : Wd m) :
    Prop where
  hL : L = L' ++ D₁
  hR : Rr = E₂ ++ R'
  hv : v = D₂ ++ v' ++ E₁
  hres : T.can i (L ++ v ++ Rr) = L' ++ D₃ ++ v' ++ E₃ ++ R'
  hne : v' ≠ []
  triD : T.Tri i D₁ D₂ D₃
  triE : T.Tri i E₁ E₂ E₃

structure TurnT3 (T : Tower m n τ δ R) (i : ℕ) (a u L Rr v L' D₁ D₃' E₃ Rt : Wd m) : Prop where
  hres : T.can i (L ++ v ++ Rr) = L' ++ D₃' ++ E₃ ++ Rt
  hL : L = L' ++ D₁
  hne : D₃' ≠ []
  triD : ∃ D₂ D₃ t, T.Tri i D₁ D₂ D₃ ∧ D₃ = D₃' ++ t
  triE : ∃ E₁ E₂, T.Tri i E₁ E₂ E₃
  tail : TurnTail n τ a u Rr Rt

structure TurnT4 (T : Tower m n τ δ R) (i : ℕ) (a u L Rr v L' E₃ Rt : Wd m) : Prop where
  hres : T.can i (L ++ v ++ Rr) = L' ++ E₃ ++ Rt
  hL : L' <+: L
  triE : ∃ E₁ E₂, T.Tri i E₁ E₂ E₃
  tail : TurnTail n τ a u Rr Rt

end Tower

namespace TowerFull

theorem can_turn_eq (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {a L u Rr v : Wd m}
    (hv : TurnCompl n a u v) :
    T.can i (L ++ v ++ Rr) =
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) := by
  apply (T.toTower.cls_eq_iff hi).mp
  simp only [T.toTower.cls_append, T.toTower.cls_pow, T.toTower.cls_invRev]
  rcases hv with hv | hv
  · have h := congrArg (T.toTower.cls i) hv
    simp only [T.toTower.cls_append, T.toTower.cls_pow, T.toTower.cls_invRev] at h
    have hv' : T.toTower.cls i v = (T.toTower.cls i a ^ n)⁻¹ * T.toTower.cls i u := by
      rw [← h]
      group
    rw [hv']
    group
  · rw [hv]
    simp only [T.toTower.cls_append, T.toTower.cls_pow]
    group

theorem lemma_4_25_i_gen (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L u R v : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hu : u <+: (List.replicate N a).flatten) (hτu : τ * a.length ≤ u.length)
    (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', T.toTower.TurnT2 i L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' D₁ D₃' E₃ Rt, T.toTower.TurnT3 i a u L R v L' D₁ D₃' E₃ Rt) ∨
    (∃ L' E₃ Rt, T.toTower.TurnT4 i a u L R v L' E₃ Rt) := by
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
  ·
    have hpu : u <+: FreeGroup.invRev v₀ :=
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
    ·
      left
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
        ⟨P.hL, hRE, hvD, by rw [hres, hA'e], hv'ne, P.tri, triE⟩⟩
    ·
      right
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
          ⟨D₂, D₃, e, P.tri, hD₃'.symm⟩, ⟨E₁, E₂, triE⟩, tail⟩⟩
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
        exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩⟩
  ·
    right
    have hpv : FreeGroup.invRev v₀ <+: u :=
      S44b.prefix_pow_comparable P.inv_v₀ hu (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨s, hs⟩ := hpv
    have hsl : v₀.length + s.length = u.length := by
      have := congrArg List.length hs
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    obtain ⟨x, A', E₁, E₂, E₃, B', triE, hPE, hQE, hc⟩ := P.caseB hi hpre hA hs.symm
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
        ⟨D₂, D₃, E₁ ++ x, P.tri, hD₃'.symm⟩, ⟨E₁, E₂, triE⟩, tail⟩⟩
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
      exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩⟩

end TowerFull

theorem TurnTail.split {a u Rr Rt : Wd m} (h : TurnTail n τ a u Rr Rt)
    (hun : u.length ≤ n * a.length) :
    Rt <:+ Rr ∨ ∃ s', s' <:+ u ∧ s'.length < τ * a.length ∧ Rt = s' ++ Rr := by
  obtain ⟨s, hsu, hs, hRt⟩ := h
  rcases le_or_gt Rt.length Rr.length with hle | hlt
  · exact Or.inl (List.suffix_of_suffix_length_le hRt (List.suffix_append s Rr) hle)
  · right
    obtain ⟨s', hs'⟩ := List.suffix_of_suffix_length_le (List.suffix_append s Rr) hRt hlt.le
    obtain ⟨p, hp⟩ := hRt
    have hps : p ++ s' = s := by
      rw [← hs', ← List.append_assoc] at hp
      exact List.append_cancel_right hp
    have hss : s' <:+ s := ⟨p, hps⟩
    refine ⟨s', hss.trans hsu, ?_, hs'.symm⟩
    have hl1 : s'.length ≤ s.length := by
      rw [← hps, List.length_append]
      omega
    rcases hs with hs | hs
    · rw [hs] at hl1
      have := congrArg List.length hs'
      rw [List.length_append] at this
      simp only [List.length_nil] at hl1
      omega
    · omega

namespace S44b

variable {α : Type*}

theorem pow_conj (P Q : List α) (N : ℕ) :
    (List.replicate (N + 1) (Q ++ P)).flatten = Q ++ (List.replicate N (P ++ Q)).flatten ++ P := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc]

theorem frac_conj {P Q y : List α} (h : FracPower (P ++ Q) y) : FracPower (Q ++ P) y := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, hN.trans ?_⟩
  rw [pow_conj]
  exact ⟨Q, P, rfl⟩

theorem frac_of_rotate {b y : List α} (k : ℕ) (h : FracPower (b.rotate k) y) : FracPower b y := by
  rw [List.rotate_eq_drop_append_take_mod] at h
  have h2 := frac_conj h
  rw [List.take_append_drop] at h2
  exact h2

end S44b

theorem fracPower_invRev {a y : Wd m} (h : FracPower a y) :
    FracPower (FreeGroup.invRev a) (FreeGroup.invRev y) := by
  have h2 := fracPower_winv TowerGlue.linv h
  rwa [TowerGlue.winv_linv, TowerGlue.winv_linv] at h2

namespace Tower

theorem tri_invRev (T : Tower m n τ δ R) {i : ℕ} (hk : ((i + δ : ℕ) : ℕ∞) ≤ R) {D₁ D₂ D₃ : Wd m}
    (h : T.Tri i D₁ D₂ D₃) :
    T.Tri i (FreeGroup.invRev D₂) (FreeGroup.invRev D₁) (FreeGroup.invRev D₃) := by
  obtain ⟨f1, f2, f3, hr⟩ := h
  refine ⟨T.freeMod_invRev hk f2, T.freeMod_invRev hk f1, T.freeMod_invRev hk f3, ?_⟩
  have hr' : FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹ ∈ T.N i := hr
  have h1 := Subgroup.Normal.conj_mem (inferInstance : (T.N i).Normal) _ hr' (FreeGroup.mk D₃)⁻¹
  have h2 := inv_mem h1
  show _ ∈ T.N i
  rw [← FreeGroup.inv_mk, ← FreeGroup.inv_mk, ← FreeGroup.inv_mk]
  have e : (FreeGroup.mk D₂)⁻¹ * (FreeGroup.mk D₁)⁻¹ * (FreeGroup.mk D₃)⁻¹⁻¹ =
      ((FreeGroup.mk D₃)⁻¹ * (FreeGroup.mk D₁ * FreeGroup.mk D₂ * (FreeGroup.mk D₃)⁻¹) *
        (FreeGroup.mk D₃)⁻¹⁻¹)⁻¹ := by
    group
  rw [e]
  exact h2

end Tower

namespace Prop41

theorem exists_cancel : ∀ (A B : Wd m), FreeGroup.IsReduced A → FreeGroup.IsReduced B →
    ∃ A' X B' : Wd m, A = A' ++ X ∧ B = FreeGroup.invRev X ++ B' ∧
      FreeGroup.reduce (A ++ B) = A' ++ B' := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    intro B _ hB
    exact ⟨[], [], B, rfl, by simp [FreeGroup.invRev], by simpa using hB.reduce_eq⟩
  | append_singleton A₀ c ih =>
    intro B hA hB
    have hA₀ : FreeGroup.IsReduced A₀ := hA.infix ⟨[], [c], by simp⟩
    rcases c with ⟨c1, c2⟩
    rcases B with _ | ⟨⟨d1, d2⟩, B₀⟩
    · exact ⟨A₀ ++ [(c1, c2)], [], [], by simp, by simp [FreeGroup.invRev],
        by simpa using hA.reduce_eq⟩
    · by_cases hcd : (d1, d2) = (c1, !c2)
      · have hB₀ : FreeGroup.IsReduced B₀ := hB.infix ⟨[(d1, d2)], [], by simp⟩
        obtain ⟨A', X₀, B', h1, h2, h3⟩ := ih B₀ hA₀ hB₀
        refine ⟨A', X₀ ++ [(c1, c2)], B', by rw [h1, List.append_assoc], ?_, ?_⟩
        · rw [h2, FreeGroup.invRev_append, hcd]
          simp [FreeGroup.invRev]
        · rw [← h3, hcd]
          have hs : FreeGroup.Red.Step (A₀ ++ (c1, c2) :: (c1, !c2) :: B₀) (A₀ ++ B₀) :=
            FreeGroup.Red.Step.not
          have e : A₀ ++ [(c1, c2)] ++ (c1, !c2) :: B₀ = A₀ ++ (c1, c2) :: (c1, !c2) :: B₀ := by
            simp
          rw [e]
          exact FreeGroup.reduce.Step.eq hs
      · refine ⟨A₀ ++ [(c1, c2)], [], (d1, d2) :: B₀, by simp, by simp [FreeGroup.invRev], ?_⟩
        apply FreeGroup.IsReduced.reduce_eq
        have h1 : FreeGroup.IsReduced ([(c1, c2)] ++ (d1, d2) :: B₀) := by
          show FreeGroup.IsReduced ((c1, c2) :: (d1, d2) :: B₀)
          rw [FreeGroup.isReduced_cons_cons]
          refine ⟨fun h => ?_, hB⟩
          simp only at h ⊢
          subst h
          cases c2 <;> cases d2 <;> simp_all
        exact FreeGroup.IsReduced.append_overlap hA h1 (by simp)

def rel0 (m : ℕ) : ℕ → Set (Wd m) := fun i => if i = 0 then {[]} else ∅

theorem mem_rel0 {i : ℕ} {w : Wd m} (h : w ∈ rel0 m i) : i = 0 ∧ w = [] := by
  unfold rel0 at h
  split_ifs at h with hi
  · exact ⟨hi, h⟩
  · exact absurd h (Set.notMem_empty _)

theorem relN_rel0 (i : ℕ) : relN (rel0 m) i = ⊥ := by
  apply le_antisymm _ bot_le
  apply Subgroup.normalClosure_le_normal
  rintro x ⟨w, ⟨j, -, hw⟩, rfl⟩
  rw [(mem_rel0 hw).2]
  exact Subgroup.mem_bot.mpr (FreeGroup.one_eq_mk).symm

theorem rk_zero {i : ℕ} (h : (i : ℕ∞) ≤ 0) : i = 0 := by
  have h' : (i : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := h
  exact Nat.le_zero.mp (ENat.natCast_le_natCast.mp h')

theorem not_succ_le_zero (i : ℕ) : ¬ (((i + 1 : ℕ) : ℕ∞) ≤ 0) := by
  intro h
  have := rk_zero h
  omega

theorem isReduced_of_mem_range {A : Wd m} (h : A ∈ Set.range (FreeGroup.reduce (α := Fin m))) :
    FreeGroup.IsReduced A := by
  obtain ⟨B, rfl⟩ := h
  exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem

theorem freeMod_nil (n τ k : ℕ) (hτ : 1 ≤ τ) : FreeMod n (rel0 m) τ k [] := by
  refine ⟨FreeGroup.IsReduced.nil, fun a ha _ hin => ?_⟩
  have h1 := hin.length_le
  rw [length_flatten_replicate, List.length_nil] at h1
  have h2 := ha.length_pos
  have : 1 * a.length ≤ τ * a.length := Nat.mul_le_mul_right _ hτ
  omega

theorem tri_nil (n τ i k : ℕ) (hτ : 1 ≤ τ) : CanTriAt n τ (rel0 m) i k [] [] [] := by
  refine ⟨freeMod_nil n τ k hτ, freeMod_nil n τ k hτ, freeMod_nil n τ k hτ, ?_⟩
  rw [← FreeGroup.one_eq_mk, mul_one, inv_one, mul_one]
  exact one_mem _

noncomputable def dec0 (n τ δ : ℕ) (i : ℕ) (A B : Wd m) : Dec10 m := by
  classical
  exact if h : ∃ d : Dec10 m, d.Holds n τ δ (rel0 m) (fun w => FreeGroup.reduce w) i A B then
    h.choose else ⟨[], [], [], [], [], []⟩

theorem dec0_holds (n τ δ : ℕ) (hτ : 1 ≤ τ) (i : ℕ) {A B : Wd m} (hA : FreeGroup.IsReduced A)
    (hB : FreeGroup.IsReduced B) :
    (dec0 n τ δ i A B).Holds n τ δ (rel0 m) (fun w => FreeGroup.reduce w) i A B := by
  classical
  have hex : ∃ d : Dec10 m, d.Holds n τ δ (rel0 m) (fun w => FreeGroup.reduce w) i A B := by
    obtain ⟨A', X, B', h1, h2, h3⟩ := exists_cancel A B hA hB
    refine ⟨⟨A', [], [], [], B', X⟩, tri_nil n τ i (i + δ) hτ, ?_, ?_, ?_, ?_⟩
    · simp only [List.append_nil]
      exact h1
    · simp only [List.append_nil]
      exact h2
    · simp only [List.append_nil, List.nil_append]
      exact h3
    · simp only [List.append_nil]
      exact h3
  unfold dec0
  split
  · next h => exact h.choose_spec
  · next h => exact absurd hex h

noncomputable def towerZero (m n τ δ : ℕ) (hτ : 1 ≤ τ) : TowerFull m n τ δ 0 where
  Rel := rel0 m
  Can := fun _ => Set.range FreeGroup.reduce
  can := fun _ => FreeGroup.reduce
  can_zero := fun _ => rfl
  can_succ := fun i hi => absurd hi (not_succ_le_zero i)
  ih1_zero := rfl
  ih1 := fun i hi => absurd hi (not_succ_le_zero i)
  ih2 := fun i hi => absurd hi (not_succ_le_zero i)
  ih3_zero := by simp [rel0]
  ih3_pow := fun i hi h1 => absurd (rk_zero hi) (by omega)
  ih3_shift := by
    intro i _ w hw k
    obtain ⟨rfl, rfl⟩ := mem_rel0 hw
    simpa using hw
  ih3_inv := by
    intro i _ w hw
    obtain ⟨rfl, rfl⟩ := mem_rel0 hw
    simpa [FreeGroup.invRev] using hw
  ih3_disj := fun i j hi hj hij => absurd ((rk_zero hi).trans (rk_zero hj).symm) hij
  ih4 := fun i hi => absurd hi (not_succ_le_zero i)
  ih6 := by
    rintro i _ A ⟨B, rfl⟩
    exact FreeGroup.reduce.idem
  ih8 := by
    intro i _ A B
    rw [relN_rel0, Subgroup.mem_bot, inv_mul_eq_one]
    exact ⟨FreeGroup.reduce.sound, FreeGroup.reduce.exact⟩
  dec := dec0 n τ δ
  ih10 := fun i _ A B hA hB =>
    dec0_holds n τ δ hτ i (isReduced_of_mem_range hA) (isReduced_of_mem_range hB)
  ih10_succ := fun i hi => absurd hi (not_succ_le_zero i)
  ih5 := by
    intro i j hj x y c h1 h2
    have := rk_zero hj
    omega
  ih7 := fun _ _ A => FreeGroup.reduce_invRev
  ih9 := by
    intro i _ A u hA hu hne hmem
    rw [relN_rel0, Subgroup.mem_bot] at hmem
    have hr : FreeGroup.IsReduced u := (isReduced_of_mem_range hA).infix hu
    have h1 : FreeGroup.reduce u = FreeGroup.reduce [] := by
      apply FreeGroup.reduce.sound
      rw [hmem, FreeGroup.one_eq_mk]
    rw [hr.reduce_eq] at h1
    exact hne (by simpa using h1)
  ih11 := by
    intro i hi A L₁ R₁ L₂ R₂ hp hcr _ h1 h2 N hN
    have hτN : 1 ≤ N := by omega
    have hAne : A ≠ [] := List.length_pos_iff.mp hp.length_pos
    have r1 := isReduced_of_mem_range h1
    have r2 := isReduced_of_mem_range h2
    obtain ⟨τ', hτ'⟩ : ∃ τ', τ = τ' + 1 := ⟨τ - 1, by omega⟩
    have hLA : FreeGroup.IsReduced (L₁ ++ A) := by
      apply r1.infix
      refine ⟨[], (List.replicate τ' A).flatten ++ R₁, ?_⟩
      rw [hτ', List.replicate_succ, List.flatten_cons]
      simp only [List.append_assoc, List.nil_append]
    have hAR : FreeGroup.IsReduced (A ++ R₂) := by
      apply r2.infix
      refine ⟨L₂ ++ (List.replicate τ' A).flatten, [], ?_⟩
      rw [hτ', flatten_replicate_succ']
      simp only [List.append_assoc, List.append_nil]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have hpow : FreeGroup.IsReduced (List.replicate (N' + 1) A).flatten :=
      S41.cycRed_pow_isReduced hcr _
    have hL : FreeGroup.IsReduced (L₁ ++ (List.replicate (N' + 1) A).flatten) := by
      rw [List.replicate_succ, List.flatten_cons, ← List.append_assoc]
      apply FreeGroup.IsReduced.append_overlap hLA _ hAne
      rw [← List.flatten_cons, ← List.replicate_succ]
      exact hpow
    have hfin : FreeGroup.IsReduced (L₁ ++ (List.replicate (N' + 1) A).flatten ++ R₂) := by
      rw [flatten_replicate_succ', ← List.append_assoc]
      apply FreeGroup.IsReduced.append_overlap _ hAR hAne
      rw [List.append_assoc, ← flatten_replicate_succ']
      exact hL
    exact ⟨_, hfin.reduce_eq⟩
  ih12 := by
    intro i _ A A₁ hA hpre
    have hr : FreeGroup.IsReduced A₁ := (isReduced_of_mem_range hA).infix hpre.isInfix
    exact ⟨A₁, [], [], tri_nil n τ i (i + δ) hτ, by rw [List.append_nil],
      by rw [List.append_nil]; exact hr.reduce_eq⟩
  ih13 := by
    intro i _ A _
    classical
    have hLr : FreeGroup.IsReduced (FreeGroup.reduce A) :=
      FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
    refine ⟨0, 1, FreeGroup.reduceCyclically.conjugator (FreeGroup.reduce A),
      FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator (FreeGroup.reduce A)),
      FreeGroup.reduceCyclically (FreeGroup.reduce A), le_of_lt Nat.one_pos, ?_, ?_⟩
    · intro M hM
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have e : FreeGroup.reduce (List.replicate (M' + 1) A).flatten =
          FreeGroup.reduce (List.replicate (M' + 1) (FreeGroup.reduce A)).flatten := by
        apply FreeGroup.reduce.sound
        rw [Tower.mk_flatten_replicate, Tower.mk_flatten_replicate, FreeGroup.reduce.self]
      show FreeGroup.reduce (List.replicate (M' + 1) A).flatten = _
      rw [e, FreeGroup.reduceCyclically.reduce_flatten_replicate_succ hLr, Nat.sub_zero]
    · refine ⟨(FreeGroup.mk (FreeGroup.reduceCyclically.conjugator (FreeGroup.reduce A)))⁻¹, ?_⟩
      rw [relN_rel0, Subgroup.mem_bot]
      have hc := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically (FreeGroup.reduce A)
      have hmk : FreeGroup.mk A = FreeGroup.mk (FreeGroup.reduceCyclically.conjugator
          (FreeGroup.reduce A)) * FreeGroup.mk (FreeGroup.reduceCyclically (FreeGroup.reduce A)) *
          (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator (FreeGroup.reduce A)))⁻¹ := by
        rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, hc, FreeGroup.reduce.self]
      rw [hmk]
      group

end Prop41

end BurnsideOdd
