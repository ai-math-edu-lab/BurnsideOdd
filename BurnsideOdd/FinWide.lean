import BurnsideOdd.TwoWideJ

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace BurnsideOdd.FinWide

open S47 S47h P719a AnchS

section TowerZ

variable {m n τ δ : ℕ} {R : ℕ∞}

def Piece4 (T : TowerFull m n τ δ R) (i : ℕ) (u L Rr L' Rt : Wd m) : Prop :=
  ∃ e' D₁ D₂ D₃ E₁ E₂ E₃, T.toTower.Tri i D₁ D₂ D₃ ∧ T.toTower.Tri i E₁ E₂ E₃ ∧
    L = L' ++ e' ++ D₁ ∧
    (e' <+: E₁ ∨ ∃ x s, e' ++ D₃ = E₁ ++ x ∧ s <:+ u ∧ s ++ Rr = FreeGroup.invRev x ++ E₂ ++ Rt)

theorem lemma_4_25_i_genZ (T : TowerFull m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.toTower.IH3At (i + 1)) (hS : T.toTower.SideFree i) (hτn : τ ≤ n)
    {a L u R v : Wd m} {N : ℕ}
    (ha : (List.replicate n a).flatten ∈ T.Rel (i + 1)) (hA : L ++ u ++ R ∈ T.Can i)
    (hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u))
    (hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]))
    (hu : u <+: (List.replicate N a).flatten) (hτu : τ * a.length ≤ u.length)
    (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', T.toTower.TurnT2 i L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' D₁ D₃' E₃ Rt, T.toTower.TurnT3 i a u L R v L' D₁ D₃' E₃ Rt) ∨
    (∃ L' E₃ Rt, T.toTower.TurnT4 i a u L R v L' E₃ Rt ∧ Piece4 T i u L R L' Rt) := by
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
          e', D₁, D₂, D₃, E₁, E₂, E₃, P.tri, triE, by rw [P.hL, hA1], Or.inl ?_⟩
        exact ⟨D₃ ++ FreeGroup.invRev t, by rw [← he, ← he', List.append_assoc]⟩
  · right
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
      exact ⟨A', E₃, B', ⟨hres, hpreL, ⟨E₁, E₂, triE⟩, tail⟩,
        e', D₁, D₂, D₃, E₁, E₂, E₃, P.tri, triE, by rw [P.hL, hA1],
        Or.inr ⟨x, s, he', ⟨_, hs⟩, hQE⟩⟩

end TowerZ

section Gen

variable {α : Type*} {C : RankCtx α}

def PieceZ (C : RankCtx α) (a : List α) (c : Prop) (p : List α) : Prop :=
  SideBitC C p ∨ ∃ e' D₁ E₁, p = e' ++ D₁ ∧ SideBitC C D₁ ∧ C.Side E₁ ∧
    (e' <+: E₁ ∨ ∃ x₁, e' = E₁ ++ x₁ ∧ (c → FracPower (winv C.inv a) x₁))

def ClassifZ (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → C.IsCompl a u v →
    C.τ * a.length ≤ u.length →
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' Q₁ Q₂ s R', C.can (L ++ v ++ R) = L' ++ (Q₁ ++ Q₂ ++ s) ++ R' ∧
      (∃ p, L = L' ++ p ∧ PieceZ C a (s ≠ []) p) ∧ R' <:+ R ∧ (∃ D, C.Side D ∧ Q₁ <:+: D) ∧
      C.Side Q₂ ∧ s <:+ u ∧ s.length < C.τ * a.length)

def ClassifHighZ (C : RankCtx α) : Prop :=
  ∀ a ∈ C.Root, ∀ L u R v, L ++ u ++ R ∈ C.Can → C.MaxOcc L u R → ComplHigh C a u v →
    ((C.n + C.τ) * a.length ≤ u.length → C.can (L ++ v ++ R) = L ++ v ++ R) ∧
    (u.length < (C.n + C.τ) * a.length →
      (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R', C.Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
      (∃ L' Q₁ Q₂ Rt, C.can (L ++ v ++ R) = L' ++ Q₁ ++ Q₂ ++ Rt ∧
        (∃ p, L = L' ++ p ∧ PieceZ C a (∃ ρ, Rt = ρ ++ R ∧ ρ ≠ []) p) ∧
        (∃ D, C.Side D ∧ Q₁ <:+: D) ∧ C.Side Q₂ ∧ TailC C a u R Rt))

end Gen

section Tower

variable {m n τ : ℕ} {R : ℕ∞}

open TowerFull

theorem inv_frac {a u s x E₂ ρ Rr x₁ : Wd m} {N : ℕ} (hu : u <+: (List.replicate N a).flatten)
    (hsu : s <:+ u) (h : s ++ Rr = FreeGroup.invRev x ++ E₂ ++ (ρ ++ Rr)) (hx₁ : x₁ <+: x) :
    FracPower (winv TowerGlue.linv a) x₁ := by
  have hs : s = FreeGroup.invRev x ++ E₂ ++ ρ := by
    have h' : s ++ Rr = (FreeGroup.invRev x ++ E₂ ++ ρ) ++ Rr := by
      rw [h]; simp only [List.append_assoc]
    exact List.append_cancel_right h'
  have hin : FreeGroup.invRev x <:+: (List.replicate N a).flatten := by
    have p1 : FreeGroup.invRev x <+: s := ⟨E₂ ++ ρ, by rw [hs, List.append_assoc]⟩
    exact p1.isInfix.trans (hsu.isInfix.trans hu.isInfix)
  have f1 : FracPower a (FreeGroup.invRev x) := ⟨N, hin⟩
  have f2 := fracPower_invRev f1
  rw [FreeGroup.invRev_invRev] at f2
  rw [TowerGlue.winv_linv]
  exact S47.frac_sub f2 hx₁.isInfix

theorem pieceZ_of (T : TowerFull m n τ 0 R) {i S : ℕ} {u L Rr L' Rt a : Wd m} {c : Prop}
    (h : Piece4 T i u L Rr L' Rt)
    (hc : c → ∀ x s E₂, s <:+ u → s ++ Rr = FreeGroup.invRev x ++ E₂ ++ Rt →
      ∀ x₁, x₁ <+: x → FracPower (winv TowerGlue.linv a) x₁) :
    ∃ p, L = L' ++ p ∧ PieceZ (T.toTower.ctxS (i + 1) S) a c p := by
  obtain ⟨e', D₁, D₂, D₃, E₁, E₂, E₃, triD, triE, hL, hcase⟩ := h
  have sD1 : P719a.SideBitC (T.toTower.ctxS (i + 1) S) D₁ :=
    Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩
  have sE1 : (T.toTower.ctxS (i + 1) S).Side E₁ := ⟨E₁, E₂, E₃, triE, Or.inl rfl⟩
  refine ⟨e' ++ D₁, by rw [hL, List.append_assoc], Or.inr ⟨e', D₁, E₁, rfl, sD1, sE1, ?_⟩⟩
  rcases hcase with he | ⟨x, s, hx, hsu, hsR⟩
  · exact Or.inl he
  · rcases List.append_eq_append_iff.mp hx with ⟨a', hE, -⟩ | ⟨c', he, hxe⟩
    · exact Or.inl ⟨a', hE.symm⟩
    · exact Or.inr ⟨c', he, fun hcc => hc hcc x s E₂ hsu hsR c' ⟨D₃, hxe.symm⟩⟩

theorem classif_zeroZ (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) (hτ : 1 ≤ τ) :
    ClassifZ (T.toTower.ctxS r S) := by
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
  rcases lemma_4_25_i_genZ T hi h3 hS hτn (N := n) ha' hA' hmL hmR hu hτu hcompl with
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
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · exact ⟨L', D₃', E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc],
        ⟨D₁, h.hL, Or.inl sD1⟩, hs, ⟨D₃, sD, iD⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos⟩
    · exact ⟨L', D₃', E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        ⟨D₁, h.hL, Or.inl sD1⟩, List.suffix_refl _, ⟨D₃, sD, iD⟩, sE, hs'u, hs'l⟩
  · right
    obtain ⟨E₁, E₂, triE⟩ := h.triE
    have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · refine ⟨L', [], E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc],
        pieceZ_of T h4 (fun hne => absurd rfl hne), hs,
        ⟨E₃, sE, List.nil_infix⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos⟩
    · refine ⟨L', [], E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        pieceZ_of T h4 ?_, List.suffix_refl _, ⟨E₃, sE, List.nil_infix⟩, sE, hs'u, hs'l⟩
      intro _ x s E₂' hsu hsR x₁ hx₁
      rw [hRt] at hsR
      exact inv_frac hu hsu hsR hx₁

theorem classifHigh_zeroZ (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) :
    ClassifHighZ (T.toTower.ctxS r S) := by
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
    rcases lemma_4_25_i_genZ T hi h3 hS hτn (N := N) ha' hA' hmL hmR hpre hτu hcompl with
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
        ⟨D₁, h.hL, Or.inl (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩)⟩,
        ⟨D₃, sD, iD⟩, sE, h.tail⟩
    · right
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      refine ⟨L', [], E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp,
        pieceZ_of T h4 ?_, ⟨E₃, sE, List.nil_infix⟩, sE, h.tail⟩
      rintro ⟨ρ, hρ, -⟩ x s E₂' hsu hsR x₁ hx₁
      rw [hρ] at hsR
      exact inv_frac hpre hsu hsR hx₁

end Tower

section Gen2

variable {α : Type*} {C : RankCtx α}

def TurnShapeZ (C : RankCtx α) (P L₀ M w a : List α) : Prop :=
  (∃ D₁ D₃ v' E₃ b : List α, M = D₃ ++ v' ++ E₃ ∧ P = L₀ ++ D₁ ∧ C.Side D₁ ∧ C.Side D₃ ∧
      C.Side E₃ ∧ b ∈ C.Root ∧ FracPower b v' ∧ b.length = a.length ∧
      C.n * a.length < w.length + v'.length + 2 * C.τ * a.length) ∨
  (∃ p : List α, P = L₀ ++ p ∧ Short C (3 * C.τ) p ∧
      C.n * a.length < w.length + 2 * C.τ * a.length) ∨
  (∃ E₁ x₁ D₁ t₁ t₂ ρ : List α, P = L₀ ++ E₁ ++ x₁ ++ D₁ ∧ C.Side E₁ ∧ SideBitC C D₁ ∧
      M = t₁ ++ t₂ ++ ρ ∧ SideBitC C t₁ ∧ SideBitC C t₂ ∧ FracPower a ρ ∧
      (ρ ≠ [] → FracPower (winv C.inv a) x₁) ∧ C.n * a.length < w.length + 2 * C.τ * a.length)

theorem sideBit_short (hC : C.Axioms) (hτ1 : 1 ≤ C.τ) (hS : C.S ≤ C.τ) {p : List α}
    (h : SideBitC C p) : Short C C.τ p := by
  rcases h with rfl | ⟨D, hD, hpD⟩
  · intro c hc x hx _
    have := hx.length_le
    simp only [List.length_nil] at this
    have : 0 < c.length := root_pos hC hc
    have : 0 < C.τ * c.length := Nat.mul_pos (by omega) this
    omega
  · exact ((side_short hC hD).infix hpD).mono hS

theorem shapeZ_of_piece (hC : C.Axioms) (hτ1 : 1 ≤ C.τ) (hS : C.S ≤ C.τ)
    {P L₀ M w a Q₁ Q₂ ρ p : List α} {c : Prop} (hP : P = L₀ ++ p) (hpc : PieceZ C a c p)
    (hM : M = Q₁ ++ Q₂ ++ ρ) (sQ1 : SideBitC C Q₁) (sQ2 : SideBitC C Q₂) (fρ : FracPower a ρ)
    (hc : ρ ≠ [] → c) (big : C.n * a.length < w.length + 2 * C.τ * a.length) :
    TurnShapeZ C P L₀ M w a := by
  right
  rcases hpc with sp | ⟨e', D₁, E₁, rfl, sD1, sE1, he | ⟨x₁, rfl, hx⟩⟩
  · exact Or.inl ⟨p, hP, (sideBit_short hC hτ1 hS sp).mono (by omega), big⟩
  · refine Or.inl ⟨e' ++ D₁, hP, ?_, big⟩
    have s1 : Short C C.τ e' := ((side_short hC sE1).infix he.isInfix).mono hS
    exact (short_append s1 (sideBit_short hC hτ1 hS sD1)).mono (by omega)
  · exact Or.inr ⟨E₁, x₁, D₁, Q₁, Q₂, ρ, by rw [hP]; simp only [List.append_assoc], sE1, sD1, hM,
      sQ1, sQ2, fρ, fun h => hx (hc h), big⟩

theorem turn_formZ (hC : C.Axioms) (hcl : ClassifZ C) (hch : ClassifHighZ C) (hτ1 : 1 ≤ C.τ)
    (hS : C.S ≤ C.τ)
    {Y X P w S a v : List α} (t : TurnG C Y X P w S a v) {q h : ℕ}
    (hq1 : C.τ + 1 ≤ q) (hq2 : 2 * C.τ ≤ q) (hhq : h ≤ 2 * C.S + q) (hh1 : C.τ + 1 ≤ h)
    (hlo : C.n * a.length < w.length + q * a.length) (hhi : w.length < (C.n + h) * a.length)
    (hτw : C.τ * a.length ≤ w.length) :
    ∃ L₀ M R₀, X = L₀ ++ M ++ R₀ ∧ L₀ <+: P ∧ R₀ <:+ S ∧ Short C (2 * C.S + q) M ∧
      MidForm C M ∧ TurnShapeZ C P L₀ M w a := by
  have hYc : P ++ w ++ S ∈ C.Can := by rw [← t.hA]; exact t.can
  have ha := t.root
  have hap := root_pos hC ha
  have sideS : ∀ D, C.Side D → Short C C.S D := fun D hD => side_short hC hD
  have hfw : FracPower a w := compl_fracPower t.compl
  have hτq : C.τ * a.length ≤ q * a.length := Nat.mul_le_mul_right _ (by omega)
  have hSa : C.S * a.length ≤ C.τ * a.length := Nat.mul_le_mul_right _ hS
  have tpos : 0 < C.τ * a.length := Nat.mul_pos (by omega) hap
  have e2 : 2 * C.τ * a.length = C.τ * a.length + C.τ * a.length := by ring
  rcases t.compl with hv | hv
  · have hvl := hv.length
    have hb := hC.root_inv a ha
    have hbl : (winv C.inv a).length = a.length := winv_length _ _
    have hvb : v <+: (List.replicate C.n (winv C.inv a)).flatten := ⟨_, hv.append_winv⟩
    have hvf : FracPower (winv C.inv a) v := ⟨C.n, hvb.isInfix⟩
    have sv : Short C q v := short_of_frac hC hq1 hb hvf (by rw [hbl]; omega)
    by_cases small : w.length + 2 * (C.τ * a.length) ≤ C.n * a.length
    · obtain ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ :=
        hC.lemma_4_25 a ha P w S v hYc t.max hv hτw small
      have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
      have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
      have sD1 : C.Side D₁ := ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
      have sD2 : C.Side D₂ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inl rfl)⟩
      have sE1 : C.Side E₁ := ⟨E₁, E₂, E₃, T2.triE, Or.inl rfl⟩
      have lD2 : D₂.length < C.S * a.length := by
        have := CanAlt.frac_in_side hC sD2 hb (frac_sub hvf ⟨[], v' ++ E₁, by
          rw [T2.hv]; simp only [List.nil_append, List.append_assoc]⟩) (List.infix_refl _)
        rwa [hbl] at this
      have lE1 : E₁.length < C.S * a.length := by
        have := CanAlt.frac_in_side hC sE1 hb (frac_sub hvf ⟨D₂ ++ v', [], by
          rw [T2.hv]; simp only [List.append_nil]⟩) (List.infix_refl _)
        rwa [hbl] at this
      have lv : v.length = D₂.length + v'.length + E₁.length := by
        rw [T2.hv]; simp only [List.length_append]
      refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_,
        Or.inl ⟨D₁, D₃, v', E₃, winv C.inv a, rfl, T2.hL, sD1, sD, sE, hb,
          frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩, hbl, by omega⟩⟩
      · rw [t.hB, T2.hres]; simp only [List.append_assoc]
      · have s2 : Short C q v' := sv.infix ⟨D₂, E₁, T2.hv.symm⟩
        exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
      · exact ⟨D₃, [], v', E₃, winv C.inv a, by simp, Or.inl rfl,
          Or.inr ⟨D₃, sD, List.infix_refl _⟩, Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, hb,
          frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
    · have big : C.n * a.length < w.length + 2 * C.τ * a.length := by omega
      rcases hcl a ha P w S v hYc t.max hv hτw with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ |
        ⟨L', Q₁, Q₂, s, R', hres, ⟨p, hpL, hpc⟩, hR', ⟨D, hD, hQ₁⟩, hQ₂, hs, hsl⟩
      ·
        have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        have sD1 : C.Side D₁ := ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
        refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_,
          Or.inr (Or.inl ⟨D₁, T2.hL, ((side_short hC sD1).mono hS).mono (by omega), big⟩)⟩
        · rw [t.hB, T2.hres]; simp only [List.append_assoc]
        · have s2 : Short C q v' := sv.infix ⟨D₂, E₁, T2.hv.symm⟩
          exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
        · exact ⟨D₃, [], v', E₃, winv C.inv a, by simp, Or.inl rfl,
            Or.inr ⟨D₃, sD, List.infix_refl _⟩, Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, hb,
            frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
      · have hLP : L' <+: P := ⟨p, hpL.symm⟩
        refine ⟨L', Q₁ ++ Q₂ ++ s, R', by rw [t.hB, hres], hLP, hR', ?_, ?_,
          shapeZ_of_piece hC hτ1 hS hpL hpc rfl (Or.inr ⟨D, hD, hQ₁⟩)
            (Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩) (frac_sub hfw hs.isInfix) id big⟩
        · have s1 := (sideS D hD).infix hQ₁
          have s2 := sideS Q₂ hQ₂
          have s3 : Short C (C.τ + 1) s := short_of_frac hC le_rfl ha (frac_sub hfw hs.isInfix)
            (lt_of_lt_of_le hsl (Nat.mul_le_mul_right _ (Nat.le_succ _)))
          exact (short_append (short_append s1 s2) s3).mono (by omega)
        · exact ⟨Q₁, Q₂, s, [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
            Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha, frac_sub hfw hs.isInfix⟩
  · have hvh := hv
    obtain ⟨hw, N, hN⟩ := hv
    have hvf : FracPower a v := ⟨N, hN.isInfix⟩
    have hwl : w.length = C.n * a.length + v.length := by
      rw [hw, List.length_append, length_flatten_replicate]
    have big : C.n * a.length < w.length + 2 * C.τ * a.length := by omega
    obtain ⟨h1, h2⟩ := hch a ha P w S v hYc t.max hvh
    have ehh := Nat.add_mul C.n h a.length
    by_cases hge : (C.n + C.τ) * a.length ≤ w.length
    · refine ⟨P, v, S, by rw [t.hB, h1 hge], List.prefix_refl _, List.suffix_refl _, ?_, ?_,
        Or.inr (Or.inl ⟨[], by simp, ?_, big⟩)⟩
      · exact (short_of_frac hC hh1 ha hvf (by omega)).mono hhq
      · exact ⟨[], [], v, [], a, by simp, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, ha, hvf⟩
      · exact (sideBit_short hC hτ1 hS (Or.inl rfl)).mono (by omega)
    · have ehτ := Nat.add_mul C.n C.τ a.length
      have hvτ : v.length < (C.τ + 1) * a.length := by
        have := Nat.add_mul C.τ 1 a.length
        omega
      rcases h2 (Nat.lt_of_not_le hge) with ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', T2⟩ |
        ⟨L', Q₁, Q₂, Rt, hres, ⟨p, hpL, hpc⟩, ⟨D, hD, hQ₁⟩, hQ₂, hTail⟩
      ·
        have sD : C.Side D₃ := ⟨D₁, D₂, D₃, T2.triD, Or.inr (Or.inr rfl)⟩
        have sE : C.Side E₃ := ⟨E₁, E₂, E₃, T2.triE, Or.inr (Or.inr rfl)⟩
        have sD1 : C.Side D₁ := ⟨D₁, D₂, D₃, T2.triD, Or.inl rfl⟩
        refine ⟨L', D₃ ++ v' ++ E₃, R', ?_, ⟨D₁, T2.hL.symm⟩, ⟨E₂, T2.hR.symm⟩, ?_, ?_,
          Or.inr (Or.inl ⟨D₁, T2.hL, ((side_short hC sD1).mono hS).mono (by omega), big⟩)⟩
        · rw [t.hB, T2.hres]; simp only [List.append_assoc]
        · have s2 : Short C (C.τ + 1) v' :=
            (short_of_frac hC le_rfl ha hvf hvτ).infix ⟨D₂, E₁, T2.hv.symm⟩
          exact (short_append (short_append (sideS D₃ sD) s2) (sideS E₃ sE)).mono (by omega)
        · exact ⟨D₃, [], v', E₃, a, by simp, Or.inl rfl, Or.inr ⟨D₃, sD, List.infix_refl _⟩,
            Or.inl rfl, Or.inr ⟨E₃, sE, List.infix_refl _⟩, ha, frac_sub hvf ⟨D₂, E₁, T2.hv.symm⟩⟩
      · have hLP : L' <+: P := ⟨p, hpL.symm⟩
        obtain ⟨s, hs, hsor, hRt⟩ := hTail
        have s1 := (sideS D hD).infix hQ₁
        have s2 := sideS Q₂ hQ₂
        rcases suffix_append_cases hRt with hR | ⟨s₀, hs₀, hRt'⟩
        · refine ⟨L', Q₁ ++ Q₂, Rt, by rw [t.hB, hres]; simp only [List.append_assoc],
            hLP, hR, (short_append s1 s2).mono (by omega), ?_,
            shapeZ_of_piece hC hτ1 hS hpL hpc (by simp) (Or.inr ⟨D, hD, hQ₁⟩)
              (Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩) ⟨0, List.nil_infix⟩ (fun h => absurd rfl h)
              big⟩
          exact ⟨Q₁, Q₂, [], [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
            Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha, ⟨0, List.nil_infix⟩⟩
        · refine ⟨L', Q₁ ++ Q₂ ++ s₀, S, by rw [t.hB, hres, hRt']; simp [List.append_assoc],
            hLP, List.suffix_refl _, ?_, ?_,
            shapeZ_of_piece hC hτ1 hS hpL hpc rfl (Or.inr ⟨D, hD, hQ₁⟩)
              (Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩) (frac_sub hfw (hs₀.trans hs).isInfix)
              (fun h => ⟨s₀, hRt', h⟩) big⟩
          · have hsl : s₀.length < q * a.length := by
              have l0 := hs₀.length_le
              rcases hsor with rfl | hlt
              · rw [List.length_nil] at l0
                have : 1 * 1 ≤ q * a.length := Nat.mul_le_mul (by omega) hap
                omega
              · have h2q := Nat.mul_le_mul_right a.length hq2
                omega
            have s3 : Short C q s₀ :=
              short_of_frac hC hq1 ha (frac_sub hfw (hs₀.trans hs).isInfix) hsl
            exact (short_append (short_append s1 s2) s3).mono (by omega)
          · exact ⟨Q₁, Q₂, s₀, [], a, by simp, Or.inr rfl, Or.inr ⟨D, hD, hQ₁⟩,
              Or.inr ⟨Q₂, hQ₂, List.infix_refl _⟩, Or.inl rfl, ha,
              frac_sub hfw (hs₀.trans hs).isInfix⟩

end Gen2

end BurnsideOdd.FinWide
