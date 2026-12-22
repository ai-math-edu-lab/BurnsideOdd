import BurnsideOdd.Tau10.ExtendedRealization_form
import BurnsideOdd.Tau10.RowConstruction_classifier

namespace BurnsideOdd.TenRows.ExtendedRealization

open RowConstruction

open S47 S47h P719a AnchS Sp12E CLB3 TowerFull

variable {m n τ : ℕ} {R : ℕ∞}

private theorem forget_loss {T : TowerFull m n τ 0 R} {i : ℕ} {a u L S l e r : Wd m}
    (h : UnpreparedAndEmpty.ExactPiece4 T i a u L S l e r) : Piece4E T i a u L S l e r := by
  obtain ⟨ep,d₁,d₂,d₃,e₁,e₂,td,te,left,branch⟩ := h
  exact ⟨ep,d₁,d₂,d₃,e₁,e₂,td,te,left,branch.imp_left And.left⟩

theorem low_atX (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) (hτ : 1 ≤ τ) :
    LowClassX (firstAt T (r-1)) (forwardAt T (r-1)) (UnpreparedAndEmpty.ExactPiece4 T (r-1)) (T.toTower.ctxS r S) := by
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
  rcases UnpreparedAndEmpty.classify_with_loss T hi h3 hS hτn (N := n) ha' hA' hmL hmR hu hτu hcompl with
    ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h, below, fp⟩ | ⟨L', D₁, D₃', E₃, Rt, h, htr, fwd⟩ | ⟨L', E₃, Rt, h, h4⟩
  · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨h.hL, h.hR, h.hv, h.hres, h.hne, h.triD,
      h.triE⟩,fp,below⟩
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
        ⟨D₁, h.hL, Or.inl sD1, pt _,fun ne _ => (ne rfl).elim⟩, hs, ⟨D₃, sD, iD⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos, Or.inl rfl,
          (fun _ _ => rtc_of T htr), fun _ hd => (h.hne hd).elim⟩
    · exact ⟨L', D₃', E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        ⟨D₁, h.hL, Or.inl sD1, pt _,fun ne _ => fwd _ hRt ne⟩, List.suffix_refl _, ⟨D₃, sD, iD⟩, sE, hs'u, hs'l,
        Or.inr rfl, fun h0 _ => by
          have := rtc_of (S := S) T htr; rw [hRt, h0, List.nil_append] at this; exact this, fun _ hd => (h.hne hd).elim⟩
  · right
    obtain ⟨E₁, E₂, triE⟩ := h.triE
    have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · obtain ⟨p', hp', hpz⟩ := FinWide.pieceZ_of T (S := S) (c := ([] : Wd m) ≠ [])
        (piece4_of_E (forget_loss h4)) (fun hne => absurd rfl hne)
      refine ⟨L', [], E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc],
        ⟨p', hp', hpz, Or.inr ⟨rfl, by simpa using piece4C_of T (S := S) (forget_loss h4) hp'⟩,fun _ hd => (hd rfl).elim⟩, hs,
        ⟨E₃, sE, List.nil_infix⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos, Or.inl rfl,
          (fun _ h => absurd rfl h), fun _ _ => h4⟩
    · obtain ⟨p', hp', hpz⟩ := FinWide.pieceZ_of T (S := S) (c := s' ≠ []) (piece4_of_E (forget_loss h4)) (by
        intro _ x s E₂' hsu hsR x₁ hx₁
        rw [hRt] at hsR
        exact FinWide.inv_frac hu hsu hsR hx₁)
      refine ⟨L', [], E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        ⟨p', hp', hpz, Or.inr ⟨rfl, ?_⟩,fun _ hd => (hd rfl).elim⟩, List.suffix_refl _, ⟨E₃, sE, List.nil_infix⟩, sE, hs'u,
        hs'l, Or.inr rfl, (fun _ h => absurd rfl h), fun nil _ => by
          simpa [hRt,nil] using h4⟩
      rw [← hRt]; exact piece4C_of T (S := S) (forget_loss h4) hp'

theorem high_atX (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) :
    HighClassX (firstAt T (r-1)) (forwardAt T (r-1)) (UnpreparedAndEmpty.ExactPiece4 T (r-1)) (T.toTower.ctxS r S) := by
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
    rcases UnpreparedAndEmpty.classify_with_loss T hi h3 hS hτn (N := N) ha' hA' hmL hmR hpre hτu hcompl with
      ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h, below, fp⟩ | ⟨L', D₁, D₃', E₃, Rt, h, htr, fwd⟩ | ⟨L', E₃, Rt, h, h4⟩
    · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨h.hL, h.hR, h.hv, h.hres, h.hne, h.triD,
        h.triE⟩,fp,below⟩
    · right
      obtain ⟨D₂, D₃, t, triD, hD₃⟩ := h.triD
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sD : (T.toTower.ctxS (i + 1) S).Side D₃ := ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      have iD : D₃' <:+: D₃ := ⟨[], t, by rw [hD₃, List.nil_append]⟩
      exact ⟨L', D₃', E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres],
        ⟨D₁, h.hL, Or.inl (Or.inr ⟨D₁, ⟨D₁, D₂, D₃, triD, Or.inl rfl⟩, List.infix_refl _⟩),
          Or.inl ⟨D₂, D₃, t, E₁, E₂, triD, hD₃, h.hne, triE⟩,fun ρ eq ne _ => fwd ρ eq ne⟩,
        ⟨D₃, sD, iD⟩, sE, h.tail, (fun _ => rtc_of T htr), fun hd => (h.hne hd).elim⟩
    · right
      obtain ⟨E₁, E₂, triE⟩ := h.triE
      have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
      obtain ⟨p, hp, hpz⟩ := FinWide.pieceZ_of T (S := S) (piece4_of_E (forget_loss h4))
        (c := ∃ ρ, Rt = ρ ++ R ∧ ρ ≠ []) (by
          rintro ⟨ρ, hρ, -⟩ x s E₂' hsu hsR x₁ hx₁
          rw [hρ] at hsR
          exact FinWide.inv_frac hpre hsu hsR hx₁)
      refine ⟨L', [], E₃, Rt, by show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp,
        ⟨p, hp, hpz, Or.inr ⟨rfl, piece4C_of T (S := S) (forget_loss h4) hp⟩,fun _ _ _ hd => (hd rfl).elim⟩, ⟨E₃, sE, List.nil_infix⟩, sE, h.tail,
        (fun h => absurd rfl h), fun _ => h4⟩

end BurnsideOdd.TenRows.ExtendedRealization
