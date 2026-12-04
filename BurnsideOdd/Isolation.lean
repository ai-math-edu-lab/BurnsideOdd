import BurnsideOdd.Maximal

namespace BurnsideOdd

variable {α : Type*}

namespace RankCtx

variable {C : RankCtx α} {L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' : List α}

theorem isFrac_infix {w w' : List α} (h : C.IsFrac w) (hi : w' <:+: w) : C.IsFrac w' := by
  obtain ⟨a, ha, n, hn⟩ := h
  exact ⟨a, ha, n, hi.trans hn⟩

theorem MaxOcc.change_left {A₀ Q M' u₂ R₂ : List α} (h : C.MaxOcc (A₀ ++ M') u₂ R₂)
    (hM' : M' ≠ []) : C.MaxOcc (Q ++ M') u₂ R₂ := by
  refine ⟨h.1, ?_⟩
  intro x y L₀ R₀ hL hR hfr
  rcases List.append_eq_append_iff.mp hL with ⟨as, -, hM⟩ | ⟨bs, -, hx⟩
  · exact h.2 x y (A₀ ++ as) R₀ (by rw [hM, List.append_assoc]) hR hfr
  · exfalso
    have hi : M' ++ u₂ ++ y <:+: x ++ u₂ ++ y := ⟨bs, [], by simp [hx, List.append_assoc]⟩
    exact hM' (h.2 M' y A₀ R₀ rfl hR (isFrac_infix hfr hi)).1

theorem MaxOcc.change_right {A₀ Q M' u₂ P : List α} (h : C.MaxOcc P u₂ (M' ++ A₀))
    (hM' : M' ≠ []) : C.MaxOcc P u₂ (M' ++ Q) := by
  refine ⟨h.1, ?_⟩
  intro x y L₀ R₀ hL hR hfr
  rcases List.append_eq_append_iff.mp hR with ⟨as, hy, -⟩ | ⟨bs, hM, -⟩
  · exfalso
    have hi : [] ++ u₂ ++ M' <:+: x ++ u₂ ++ y := ⟨x, as, by simp [hy, List.append_assoc]⟩
    have hP : P = P ++ [] := by simp
    exact hM' (h.2 [] M' P A₀ hP rfl (isFrac_infix hfr hi)).2
  · exact h.2 x y L₀ (bs ++ A₀) hL (by rw [hM, List.append_assoc]) hfr

theorem Axioms.isolated_right (hC : C.Axioms) {M rest w b : List α}
    (T : C.Type2 L (M ++ rest) v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hb : b ∈ C.Root) (hw : FracPower b w) (hwM : w <:+: M)
    (hlen : C.S * b.length ≤ w.length) :
    ∃ M', M' ≠ [] ∧ M = E₂ ++ M' ∧ R' = M' ++ rest := by
  have hside : C.Side E₂ := ⟨E₁, E₂, E₃, T.triE, Or.inr (Or.inl rfl)⟩
  rcases List.append_eq_append_iff.mp T.hR with ⟨as, hE, -⟩ | ⟨bs, hM, hR'⟩
  · exfalso
    have hME : M <:+: E₂ := ⟨[], as, by simp [hE]⟩
    have h3 := hC.runs hside hb hw (hwM.trans hME)
    omega
  · refine ⟨bs, ?_, hM, hR'⟩
    intro hbs
    rw [hM, hbs, List.append_nil] at hwM
    have h3 := hC.runs hside hb hw hwM
    omega

theorem Axioms.isolated_left (hC : C.Axioms) {M rest w b : List α}
    (T : C.Type2 (rest ++ M) R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R')
    (hb : b ∈ C.Root) (hw : FracPower b w) (hwM : w <:+: M)
    (hlen : C.S * b.length ≤ w.length) :
    ∃ M', M' ≠ [] ∧ M = M' ++ D₁ ∧ L' = rest ++ M' := by
  have hside : C.Side D₁ := ⟨D₁, D₂, D₃, T.triD, Or.inl rfl⟩
  rcases List.append_eq_append_iff.mp T.hL with ⟨as, hL', hM⟩ | ⟨bs, -, hD⟩
  · refine ⟨as, ?_, hM, hL'⟩
    intro has
    rw [hM, has, List.nil_append] at hwM
    have h3 := hC.runs hside hb hw hwM
    omega
  · exfalso
    have hMD : M <:+: D₁ := ⟨bs, [], by simp [hD]⟩
    have h3 := hC.runs hside hb hw (hwM.trans hMD)
    omega

end RankCtx

end BurnsideOdd
