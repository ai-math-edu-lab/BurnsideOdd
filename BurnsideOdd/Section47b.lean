import BurnsideOdd.Section47a

namespace BurnsideOdd

open S47

variable {m n τ δ : ℕ} {R : ℕ∞}

namespace TowerFull

theorem classif_zero (T : TowerFull m n τ 0 R) (r S : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (h3 : T.toTower.IH3At r) (hτn : τ ≤ n) (hτ : 1 ≤ τ) :
    Classif (T.toTower.ctxS r S) := by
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
  rcases T.lemma_4_25_i_gen hi h3 hS hτn (N := n) ha' hA' hmL hmR hu hτu hcompl with
    ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', h⟩ | ⟨L', D₁, D₃', E₃, Rt, h⟩ | ⟨L', E₃, Rt, h⟩
  · exact Or.inl ⟨L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', ⟨h.hL, h.hR, h.hv, h.hres, h.hne, h.triD,
      h.triE⟩⟩
  · right
    obtain ⟨D₂, D₃, t, triD, hD₃⟩ := h.triD
    obtain ⟨E₁, E₂, triE⟩ := h.triE
    have sD : (T.toTower.ctxS (i + 1) S).Side D₃ := ⟨D₁, D₂, D₃, triD, Or.inr (Or.inr rfl)⟩
    have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
    have iD : D₃' <:+: D₃ := ⟨[], t, by rw [hD₃, List.nil_append]⟩
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · exact ⟨L', D₃', E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc],
        ⟨D₁, h.hL.symm⟩, hs, ⟨D₃, sD, iD⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos⟩
    · exact ⟨L', D₃', E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc],
        ⟨D₁, h.hL.symm⟩, List.suffix_refl _, ⟨D₃, sD, iD⟩, sE, hs'u, hs'l⟩
  · right
    obtain ⟨E₁, E₂, triE⟩ := h.triE
    have sE : (T.toTower.ctxS (i + 1) S).Side E₃ := ⟨E₁, E₂, E₃, triE, Or.inr (Or.inr rfl)⟩
    rcases h.tail.split hun with hs | ⟨s', hs'u, hs'l, hRt⟩
    · exact ⟨L', [], E₃, [], Rt, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres]; simp [List.append_assoc], h.hL, hs,
        ⟨E₃, sE, List.nil_infix⟩, sE, List.nil_suffix, by
          show ([] : Wd m).length < τ * a.length; simpa using hτpos⟩
    · exact ⟨L', [], E₃, s', R, by
        show T.can i (L ++ v ++ R) = _; rw [h.hres, hRt]; simp [List.append_assoc], h.hL,
        List.suffix_refl _, ⟨E₃, sE, List.nil_infix⟩, sE, hs'u, hs'l⟩

theorem s47_hyps (T : TowerFull m n τ 0 R) (r : ℕ) (hr : 1 ≤ r)
    (hR : ((r - 1 : ℕ) : ℕ∞) ≤ R) (hn : 1 ≤ n) (hτ : 2 ≤ τ) (hτn : τ ≤ n)
    (hspec : T.toTower.RelSpecAt r) :
    (T.toTower.ctxS r τ).Axioms ∧ Classif (T.toTower.ctxS r τ) ∧
      (T.toTower.ctxS r τ).S ≤ (T.toTower.ctxS r τ).τ :=
  ⟨T.ctx_axioms_zero r hr hR hn hτ hspec,
    T.classif_zero r τ hr hR (T.ih3At_of_relSpec hspec hR hn hr) hτn (by omega), le_rfl⟩

end TowerFull

end BurnsideOdd
