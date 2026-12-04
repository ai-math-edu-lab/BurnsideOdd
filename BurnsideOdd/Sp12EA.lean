import BurnsideOdd.FinWide

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.Sp12E

open S47 S47h P719a AnchS

section IH10

variable {m n τ δ : ℕ} {R : ℕ∞}

theorem ih10_geE (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {P W Q : Wd m}
    (h1 : P ++ W ∈ T.Can i) (h2 : FreeGroup.invRev W ++ Q ∈ T.Can i) :
    ∃ x A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ P = A' ++ D₁ ++ x ∧
      Q = FreeGroup.invRev x ++ D₂ ++ B' ∧
      T.can i ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) = A' ++ D₃ ++ B' ∧
      FreeGroup.reduce (A' ++ D₁ ++ (D₂ ++ B')) = A' ++ D₁ ++ (D₂ ++ B') := by
  obtain ⟨A', D₁, D₂, D₃, B', X, tri, eA, eB, ered, ecan⟩ := T.ih10_exists hi h1 h2
  have hmax : FreeGroup.reduce (A' ++ D₁ ++ (D₂ ++ B')) = A' ++ D₁ ++ (D₂ ++ B') := by
    rw [← ered]; exact FreeGroup.reduce.idem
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
  refine ⟨x, A', D₁, D₂, D₃, B', tri, ?_, ?_, ecan, hmax⟩
  · rw [← hx, ← List.append_assoc] at eA
    exact List.append_cancel_right eA
  · rw [← hx, FreeGroup.invRev_append] at eB
    simp only [List.append_assoc] at eB
    have e2 := List.append_cancel_left eB
    simpa only [List.append_assoc] using e2

theorem caseBE (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {a L A₁ D₁ D₂ D₃ v₀ Y : Wd m}
    (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) {u Rr s : Wd m}
    (hpre : (List.replicate τ a).flatten <+: u) (hA : L ++ u ++ Rr ∈ T.Can i)
    (hs : u = FreeGroup.invRev v₀ ++ s) :
    ∃ x A' E₁ E₂ E₃ B' : Wd m, T.toTower.Tri i E₁ E₂ E₃ ∧ A₁ ++ D₃ = A' ++ E₁ ++ x ∧
      s ++ Rr = FreeGroup.invRev x ++ E₂ ++ B' ∧
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
        A' ++ E₃ ++ B' ∧
      FreeGroup.reduce (A' ++ E₁ ++ (E₂ ++ B')) = A' ++ E₁ ++ (E₂ ++ B') := by
  obtain ⟨hZ3, hcan⟩ := P.hZ3 u Rr hpre hA
  have h1 : (A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y) ∈ T.Can i := by
    simpa only [List.append_assoc] using P.hZ
  have h2 : FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr) ∈ T.Can i := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    rw [hs] at hZ3
    simpa only [List.append_assoc] using hZ3
  obtain ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, hc, hmax⟩ := ih10_geE T.toTower hi h1 h2
  refine ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, ?_, hmax⟩
  have e : (A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr) =
      ((A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y)) ++
        (FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr)) := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, hs]
    simp only [List.append_assoc]
  rw [hcan, e]
  exact hc

end IH10

section TowerE

variable {m n τ δ : ℕ} {R : ℕ∞}

def Piece4E (T : TowerFull m n τ δ R) (i : ℕ) (a u L Rr L' E₃ Rt : Wd m) : Prop :=
  ∃ e' D₁ D₂ D₃ E₁ E₂, T.toTower.Tri i D₁ D₂ D₃ ∧ T.toTower.Tri i E₁ E₂ E₃ ∧
    L = L' ++ e' ++ D₁ ∧
    (e' <+: E₁ ∨ ∃ x s, e' ++ D₃ = E₁ ++ x ∧ s <:+ u ∧ s ++ Rr = FreeGroup.invRev x ++ E₂ ++ Rt ∧
      s.length + n * a.length < u.length + τ * a.length ∧
      FreeGroup.reduce (L' ++ E₁ ++ (E₂ ++ Rt)) = L' ++ E₁ ++ (E₂ ++ Rt))

theorem piece4_of_E {T : TowerFull m n τ δ R} {i : ℕ} {a u L Rr L' E₃ Rt : Wd m}
    (h : Piece4E T i a u L Rr L' E₃ Rt) : FinWide.Piece4 T i u L Rr L' Rt := by
  obtain ⟨e', D₁, D₂, D₃, E₁, E₂, triD, triE, hL, hc⟩ := h
  refine ⟨e', D₁, D₂, D₃, E₁, E₂, E₃, triD, triE, hL, ?_⟩
  rcases hc with h | ⟨x, s, h1, h2, h3, -, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, s, h1, h2, h3⟩

theorem lemma_4_25_i_genE (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L u R v : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hu : u <+: (List.replicate N a).flatten) (hτu : τ * a.length ≤ u.length)
    (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', T.toTower.TurnT2 i L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' D₁ D₃' E₃ Rt, T.toTower.TurnT3 i a u L R v L' D₁ D₃' E₃ Rt) ∨
    (∃ L' E₃ Rt, T.toTower.TurnT4 i a u L R v L' E₃ Rt ∧ Piece4E T i a u L R L' E₃ Rt) := by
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
        ⟨P.hL, hRE, hvD, by rw [hres, hA'e], hv'ne, P.tri, triE⟩⟩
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
        refine ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩,
          e', D₁, D₂, D₃, E₁, E₂, P.tri, triE, by rw [P.hL, hA1], Or.inl ?_⟩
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
      exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩,
        e', D₁, D₂, D₃, E₁, E₂, P.tri, triE, by rw [P.hL, hA1],
        Or.inr ⟨x, s, he', ⟨_, hs⟩, hQE, hsL, hmaxE⟩⟩

end TowerE

section Gen

variable {α : Type*} {C : RankCtx α}

def Piece4C (C : RankCtx α) (a u R L' E₃ Rt p : List α) : Prop :=
  ∃ e' D₁ D₂ D₃ E₁ E₂, C.Tri D₁ D₂ D₃ ∧ C.Tri E₁ E₂ E₃ ∧ p = e' ++ D₁ ∧
    (e' <+: E₁ ∨ ∃ K s, e' ++ D₃ = E₁ ++ K ∧ s <:+ u ∧ s ++ R = winv C.inv K ++ E₂ ++ Rt ∧
      s.length + C.n * a.length < u.length + C.τ * a.length ∧
      ∀ (U W : List α) (c : α), L' ++ E₁ = U ++ [c] → E₂ ++ Rt = C.inv c :: W → False)

def PieceT (C : RankCtx α) (a u R L' Q₁ Q₂ Rt p : List α) : Prop :=
  (∃ D₂ D₃ t E₁ E₂, C.Tri p D₂ D₃ ∧ D₃ = Q₁ ++ t ∧ Q₁ ≠ [] ∧ C.Tri E₁ E₂ Q₂) ∨
  (Q₁ = [] ∧ Piece4C C a u R L' Q₂ Rt p)

def ClassifE (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → C.IsCompl a u v →
    C.τ * a.length ≤ u.length →
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' Q₁ Q₂ s R', C.can (L ++ v ++ R) = L' ++ (Q₁ ++ Q₂ ++ s) ++ R' ∧
      (∃ p, L = L' ++ p ∧ FinWide.PieceZ C a (s ≠ []) p ∧ PieceT C a u R L' Q₁ Q₂ (s ++ R') p) ∧
      R' <:+ R ∧ (∃ D, C.Side D ∧ Q₁ <:+: D) ∧
      C.Side Q₂ ∧ s <:+ u ∧ s.length < C.τ * a.length ∧ (s = [] ∨ R' = R))

def ClassifHighE (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → ComplHigh C a u v →
    ((C.n + C.τ) * a.length ≤ u.length → C.can (L ++ v ++ R) = L ++ v ++ R) ∧
    (u.length < (C.n + C.τ) * a.length →
      (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
      (∃ L' Q₁ Q₂ Rt, C.can (L ++ v ++ R) = L' ++ Q₁ ++ Q₂ ++ Rt ∧
        (∃ p, L = L' ++ p ∧ FinWide.PieceZ C a (∃ ρ, Rt = ρ ++ R ∧ ρ ≠ []) p ∧
          PieceT C a u R L' Q₁ Q₂ Rt p) ∧
        (∃ D, C.Side D ∧ Q₁ <:+: D) ∧ C.Side Q₂ ∧ TailC C a u R Rt))

end Gen

section Tower

variable {m n τ : ℕ} {R : ℕ∞}

open TowerFull

theorem junction_of_reduce {x y : Wd m} (h : FreeGroup.reduce (x ++ y) = x ++ y)
    (U W : Wd m) (c : Fin m × Bool) (hx : x = U ++ [c]) (hy : y = TowerGlue.linv c :: W) : False := by
  have e : x ++ y = U ++ (c.1, c.2) :: (c.1, !c.2) :: W := by
    rw [hx, hy]; simp [TowerGlue.linv]
  rw [e] at h
  exact FreeGroup.reduce.not h

theorem piece4C_of (T : TowerFull m n τ 0 R) {i S : ℕ} {a u L Rr L' E₃ Rt : Wd m}
    (h : Piece4E T i a u L Rr L' E₃ Rt) {p : Wd m} (hp : L = L' ++ p) :
    Piece4C (T.toTower.ctxS (i + 1) S) a u Rr L' E₃ Rt p := by
  obtain ⟨e', D₁, D₂, D₃, E₁, E₂, triD, triE, hL, hcase⟩ := h
  have hpe : p = e' ++ D₁ := by
    rw [hL, List.append_assoc] at hp
    exact (List.append_cancel_left hp).symm
  refine ⟨e', D₁, D₂, D₃, E₁, E₂, triD, triE, hpe, ?_⟩
  rcases hcase with he | ⟨x, s, hx, hsu, hsR, hsl, hred⟩
  · exact Or.inl he
  · refine Or.inr ⟨x, s, hx, hsu, ?_, hsl, ?_⟩
    · show s ++ Rr = winv TowerGlue.linv x ++ E₂ ++ Rt
      rw [TowerGlue.winv_linv]; exact hsR
    · intro U W c h1 h2
      have hred' : FreeGroup.reduce ((L' ++ E₁) ++ (E₂ ++ Rt)) = (L' ++ E₁) ++ (E₂ ++ Rt) := hred
      exact junction_of_reduce hred' U W c h1 h2

theorem classif_zeroE (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) (hτ : 1 ≤ τ) :
    ClassifE (T.toTower.ctxS r S) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  intro a ha L u R v hA hmax hv hτu
  have ha' : (List.replicate n a).flatten ∈ T.Rel (i + 1) := ha
  obtain ⟨hal, -⟩ := T.toTower.root_facts h3 ha'
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  obtain ⟨w, hw, hvw⟩ := hv
  have hu : u <+: (List.replicate n a).flatten := ⟨w, hw⟩
  have hun : u.length ≤ n * a.length := by
    have := hu.length_le
    rwa [length_flatten_replicate] at this
  have hvw' : v = FreeGroup.invRev w := hvw.trans (TowerGlue.winv_linv w)
  have hcompl : TurnCompl n a u v := by
    left
    rw [hvw', FreeGroup.invRev_invRev]
    exact hw
  have hA' : L ++ u ++ R ∈ T.Can i := hA
  have hτpos : 0 < τ * a.length := Nat.mul_pos (by omega) hal
  rcases lemma_4_25_i_genE T hi h3 hS hτn (N := n) ha' hA' hmL hmR hu hτu hcompl with
    ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h⟩ | ⟨L', D₁, D₃', E₃, Rt, h⟩ | ⟨L', E₃, Rt, h, h4⟩
  · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨h.hL, h.hR, h.hv, h.hres, h.hne, h.triD,
      h.triE⟩⟩
  · right
    obtain ⟨D₂, D₃, t, triD, hD₃⟩ := h.triD
    obtain ⟨E₁, E₂, triE⟩ := h.triE
    have sD : (T.toTower.ctxS (i + 1) S).Side D₃ := ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩
    have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
    have iD : D₃' <:+: D₃ := ⟨[], t, by rw [hD₃, List.nil_append]⟩
    have sD1 : P719a.SideBitC (T.toTower.ctxS (i + 1) S) D₁ :=
      Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩
    have pt : ∀ Rt', PieceT (T.toTower.ctxS (i + 1) S) a u R L' D₃' E₃ Rt' D₁ :=
      fun Rt' => Or.inl ⟨D₂, D₃, t, E₁, E₂, triD, hD₃, h.hne, triE⟩
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · exact ⟨L', D₃', E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc],
        ⟨D₁, h.hL, Or.inl sD1, pt _⟩, hs, ⟨D₃, sD, iD⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos, Or.inl rfl⟩
    · exact ⟨L', D₃', E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        ⟨D₁, h.hL, Or.inl sD1, pt _⟩, List.suffix_refl _, ⟨D₃, sD, iD⟩, sE, hs'u, hs'l,
        Or.inr rfl⟩
  · right
    obtain ⟨E₁, E₂, triE⟩ := h.triE
    have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · obtain ⟨p', hp', hpz⟩ := FinWide.pieceZ_of T (S := S) (c := ([] : Wd m) ≠ [])
        (piece4_of_E h4) (fun hne => absurd rfl hne)
      refine ⟨L', [], E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc],
        ⟨p', hp', hpz, Or.inr ⟨rfl, by simpa using piece4C_of T (S := S) h4 hp'⟩⟩, hs,
        ⟨E₃, sE, List.nil_infix⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos, Or.inl rfl⟩
    · obtain ⟨p', hp', hpz⟩ := FinWide.pieceZ_of T (S := S) (c := s' ≠ []) (piece4_of_E h4) (by
        intro _ x s E₂' hsu hsR x₁ hx₁
        rw [hRt] at hsR
        exact FinWide.inv_frac hu hsu hsR hx₁)
      refine ⟨L', [], E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        ⟨p', hp', hpz, Or.inr ⟨rfl, ?_⟩⟩, List.suffix_refl _, ⟨E₃, sE, List.nil_infix⟩, sE, hs'u,
        hs'l, Or.inr rfl⟩
      rw [← hRt]; exact piece4C_of T (S := S) h4 hp'

theorem classifHigh_zeroE (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) :
    ClassifHighE (T.toTower.ctxS r S) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  have hi : (i : ℕ∞) ≤ R := by simpa using hR
  have hS : T.toTower.SideFree i := T.toTower.sideFree_zero i h3
  intro a ha L u R v hA hmax hv
  have ha' : (List.replicate n a).flatten ∈ T.Rel (i + 1) := ha
  obtain ⟨hal, -⟩ := T.toTower.root_facts h3 ha'
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro L₀ c hL hf
    have h := (hmax.2 [c] [] L₀ R hL (by simp) ⟨a, ha, by simpa using hf⟩).1
    exact List.cons_ne_nil _ _ h
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro R₀ c hR hf
    have h := (hmax.2 [] [c] L R₀ (by simp) hR ⟨a, ha, by simpa using hf⟩).2
    exact List.cons_ne_nil _ _ h
  obtain ⟨N, hpre⟩ := hv.prefix
  have hul : u.length = n * a.length + v.length := hv.length
  obtain ⟨hu, N', hvN⟩ := hv
  have hA' : L ++ u ++ R ∈ T.Can i := hA
  constructor
  · intro hbig
    have hbig' : (n + τ) * a.length ≤ u.length := hbig
    have e1 : (n + τ) * a.length = n * a.length + τ * a.length := by ring
    have hvl2 : v.length ≤ N' * a.length := by
      have h := hvN.length_le
      rw [length_flatten_replicate] at h
      exact h
    have hτN : τ ≤ N' := Nat.le_of_mul_le_mul_right (by omega) hal
    have hτv : (List.replicate τ a).flatten <+: v :=
      List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hvN
        (by rw [length_flatten_replicate]; omega)
    have hu' : u = (List.replicate n a).flatten ++ v := hu
    have hA'' : L ++ ((List.replicate n a).flatten ++ v) ++ R ∈ T.Can i := by
      rw [← hu']; exact hA'
    exact (T.lemma_4_25_type1 hi h3 ha' hA'' hτv).2
  · intro _
    have hτu : τ * a.length ≤ u.length := by
      have : τ * a.length ≤ n * a.length := Nat.mul_le_mul_right _ hτn
      omega
    have hcompl : TurnCompl n a u v := Or.inr hu
    rcases lemma_4_25_i_genE T hi h3 hS hτn (N := N) ha' hA' hmL hmR hpre hτu hcompl with
      ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h⟩ | ⟨L', D₁, D₃', E₃, Rt, h⟩ | ⟨L', E₃, Rt, h, h4⟩
    · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨h.hL, h.hR, h.hv, h.hres, h.hne, h.triD,
        h.triE⟩⟩
    · right
      obtain ⟨D₂, D₃, t, triD, hD₃⟩ := h.triD
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sD : (T.toTower.ctxS (i + 1) S).Side D₃ := ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      have iD : D₃' <:+: D₃ := ⟨[], t, by rw [hD₃, List.nil_append]⟩
      exact ⟨L', D₃', E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres],
        ⟨D₁, h.hL, Or.inl (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩),
          Or.inl ⟨D₂, D₃, t, E₁, E₂, triD, hD₃, h.hne, triE⟩⟩,
        ⟨D₃, sD, iD⟩, sE, h.tail⟩
    · right
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      obtain ⟨p, hp, hpz⟩ := FinWide.pieceZ_of T (S := S) (piece4_of_E h4)
        (c := ∃ ρ, Rt = ρ ++ R ∧ ρ ≠ []) (by
          rintro ⟨ρ, hρ, -⟩ x s E₂' hsu hsR x₁ hx₁
          rw [hρ] at hsR
          exact FinWide.inv_frac hpre hsu hsR hx₁)
      refine ⟨L', [], E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp,
        ⟨p, hp, hpz, Or.inr ⟨rfl, piece4C_of T (S := S) h4 hp⟩⟩, ⟨E₃, sE, List.nil_infix⟩, sE, h.tail⟩

end Tower

end BurnsideOdd.Sp12E
