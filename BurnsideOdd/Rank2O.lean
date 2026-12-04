import BurnsideOdd.Rank2N

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace Rank2

open Low RankR Ind RankCtx S71 S71b S71c L510 Blk

variable {m n τ : ℕ}

section C712

variable (T : TowerFull m n τ 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

theorem classify (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ} (hθ : 5 * τ + 3 ≤ θ)
    {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hd : List.replicate τ d <:+: X.rotate kd)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten)
    {W₀ Pre R₀ : Wd m} (hW₀ : W₀ = Pre ++ (List.replicate 7 X).flatten ++ R₀)
    {a : ℕ} {v : Wd m} (ho : OccAt (ctxR T) θ W₀ a v) :
    (a < Pre.length ∧ a + v.length < Pre.length + 2 * X.length) ∨
      Pre.length + 5 * X.length < a := by
  have hfree : ∀ c ∈ (ctxR T).Root, ∀ w, FracPower c w → ¬ List.replicate (ctxR T).τ d <:+: w :=
    fun c hc w hw => root_no_letter T (by omega) hc hw d
  have hcom : CommonLt2 (ctxR T) θ X := commonLt2_letter (C := ctxR T) hd hfree
  have hWl := pow_len hW₀
  have hend := ho.end_le
  have hXτ : τ ≤ X.length := by
    have := hd.length_le
    simp only [List.length_replicate, List.length_rotate] at this
    exact this
  by_cases h1 : a < Pre.length
  · left
    refine ⟨h1, ?_⟩
    by_contra hc
    have := hcom _ _ _ 7 a Pre.length (Pre.length + 2 * X.length) v hW₀ ho (le_of_lt h1) le_rfl
      (by omega) (by omega) (by omega)
    omega
  · right
    by_cases h3 : Pre.length + 7 * X.length ≤ a
    · omega
    by_cases h2 : a + v.length ≤ Pre.length + 7 * X.length
    · exact (no_occ_inside T hτ hτn hθ hd hno hW₀ ho (by omega) h2).elim
    · have := hcom _ _ _ 7 a a (Pre.length + 7 * X.length) v hW₀ ho le_rfl (by omega) (by omega)
        (by omega) le_rfl
      omega

theorem gap_lblock (hτ1 : 1 ≤ τ) {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X.rotate kd) (hnd : ∃ z ∈ X, z ≠ d)
    {W₀ Pre R₀ : Wd m} (hW₀ : W₀ = Pre ++ (List.replicate 7 X).flatten ++ R₀) {s e : ℕ}
    (hs : s ≤ Pre.length + 2 * X.length) (he : Pre.length + 5 * X.length ≤ e)
    (heW : e ≤ W₀.length) : LBlock τ (win W₀ s (e - s)) := by
  have h3 : win W₀ (Pre.length + 2 * X.length) (3 * X.length) = (List.replicate 3 X).flatten :=
    pow_win hW₀ (p := 2) (w := 3) (by omega)
  have hsplit : win W₀ s (e - s) = win W₀ s (Pre.length + 2 * X.length - s) ++
      win W₀ (Pre.length + 2 * X.length) (3 * X.length) ++
      win W₀ (Pre.length + 5 * X.length) (e - (Pre.length + 5 * X.length)) := by
    rw [show e - s = (Pre.length + 2 * X.length - s) + (3 * X.length +
      (e - (Pre.length + 5 * X.length))) by omega, win_add, win_add,
      show s + (Pre.length + 2 * X.length - s) = Pre.length + 2 * X.length by omega,
      show Pre.length + 2 * X.length + 3 * X.length = Pre.length + 5 * X.length by omega]
    simp [List.append_assoc]
  rw [hsplit]
  refine lblock_of_frac hτ1 hXr hd hnd (G := win W₀ (Pre.length + 2 * X.length) (3 * X.length))
    ⟨3, by rw [h3]⟩ ?_ _ _
  rw [win_length (by have := pow_len hW₀; omega)]

include hT hcan1 in
theorem right712_letter (hodd : n % 2 = 1) (hτ : 5 ≤ τ) (hτn : 36 * τ + 14 ≤ n) {θ : ℕ}
    (hθ : 5 * τ + 3 ≤ θ) {lam mm : ℕ → ℕ} {lo hi : ℕ}
    {X : Wd m} {d : Fin m × Bool} {kd : ℕ} (hXr : CycRed X)
    (hd : List.replicate τ d <:+: X.rotate kd) (hnd : ∃ z ∈ X, z ≠ d)
    (hno : ∀ c ∈ (ctxR T).Root, ¬ CycContains X (List.replicate τ c).flatten) :
    Right712At (ctxR T) θ lam mm lo hi X 7 := by
  intro P u M R Pre H hlong hmeas hreg hpre
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hXl : 0 < X.length := by
    obtain ⟨z, hz, -⟩ := hnd
    exact List.length_pos_of_mem hz
  set W := P ++ u ++ (M ++ R) with hWdef
  have hWl7 : (List.replicate 7 X).flatten.length = 7 * X.length := length_flatten_replicate _ _
  have hPuM : (P ++ u ++ M).length = Pre.length + 7 * X.length := by
    rw [← hreg, List.length_append, hWl7]
  have eA : ∀ R₀ : Wd m, P ++ u ++ (M ++ R₀) = Pre ++ (List.replicate 7 X).flatten ++ R₀ := by
    intro R₀; rw [← List.append_assoc, hreg]
  have eB : ∀ R₀ : Wd m, P ++ u ++ (M ++ R₀) = (P ++ u ++ M) ++ R₀ := fun R₀ => by
    simp [List.append_assoc]
  have hW : W = Pre ++ (List.replicate 7 X).flatten ++ R := eA R
  refine ⟨hlong, hmeas, fun kind seq σ hc h0 => ?_⟩
  have hpos : 0 < seq.length := by have := hc.common.two; omega
  have hpt0 : pt seq 0 = P.length := pt_of_get h0
  have hnli := noLetterIso_of_cand T hT hcan1 hodd hτ hτn H hc
  have hmem : ∀ j, j < seq.length → ∃ v, OccAt (ctxR T) θ W (pt seq j) v ∧
      pt seq j < Pre.length ∧ pt seq j + v.length < Pre.length + 2 * X.length := by
    intro j
    induction j with
    | zero =>
      intro _
      have ho : OccAt (ctxR T) θ W (pt seq 0) u := ⟨P, M ++ R, hlong, hpt0.symm⟩
      refine ⟨u, ho, ?_⟩
      rcases classify T hτ hτn hθ hd hno hW ho with h | h
      · exact h
      · rw [hpt0] at h; omega
    | succ j ih =>
      intro hj
      obtain ⟨v, hov, hv1, hv2⟩ := ih (by omega)
      obtain ⟨v', hov'⟩ := OccAt.of_label hC H
        (hc.common.consecutive.subset (pt_mem (show j + 1 < seq.length by omega)))
      refine ⟨v', hov', ?_⟩
      rcases classify T hτ hτn hθ hd hno hW hov' with h | h
      · exact h
      · exfalso
        have hle : pt seq j + v.length ≤ pt seq (j + 1) := by omega
        exact hnli j hj v hov (gap_lblock (by omega) hXr hd hnd hW (by omega) (by omega)
          (by have := hov'.end_le; omega))
  refine ⟨fun i hi => ?_, fun R' H' => ?_⟩
  · obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
    have hpj : pt seq j = i := by rw [pt_eq hj, hji]
    obtain ⟨v, hov, -, hend⟩ := hmem j hj
    rw [hpj] at hov hend
    obtain ⟨P', S', hl', hP'⟩ := hov
    refine ⟨v, S', ?_, by omega⟩
    rw [← hP', hl'.prefix_eq]
    exact hl'
  ·
    have H₀ : (ctxR T).WordHyp θ ((P ++ u ++ M) ++ R) := by rw [← eB]; exact H
    have H₀' : (ctxR T).WordHyp θ ((P ++ u ++ M) ++ R') := by rw [← eB]; exact H'
    have hc₀ : (TState.ofWord (ctxR T) θ ((P ++ u ++ M) ++ R)).Cand (ctxR T) lam mm kind seq σ := by
      rw [← eB]; exact hc
    set ul := pt seq (seq.length - 1) with hul
    have hlast : seq.getLast? = some ul := by
      rw [List.getLast?_eq_getElem?]
      exact get_pt (by omega)
    have hW₀ : (P ++ u ++ M) ++ R = Pre ++ (List.replicate 7 X).flatten ++ R := by
      rw [← eB]; exact eA R
    have hW₀' : (P ++ u ++ M) ++ R' = Pre ++ (List.replicate 7 X).flatten ++ R' := by
      rw [← eB]; exact eA R'
    have hends : ∀ i ∈ seq, ∃ v, OccAt (ctxR T) θ ((P ++ u ++ M) ++ R) i v ∧
        i + v.length ≤ Pre.length + 2 * X.length := by
      intro i hi
      obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp hi
      have hpj : pt seq j = i := by rw [pt_eq hj, hji]
      obtain ⟨v, hov, -, hend⟩ := hmem j hj
      rw [hpj] at hov hend
      exact ⟨v, by rw [← eB]; exact hov, by omega⟩
    have hiso : LBlock τ (win ((P ++ u ++ M) ++ R) (Pre.length + 2 * X.length)
        ((P ++ u ++ M).length - (Pre.length + 2 * X.length))) := by
      rw [hPuM]
      exact gap_lblock (by omega) hXr hd hnd hW₀ le_rfl (by omega)
        (by have := pow_len hW₀; omega)
    have hut : ul < Pre.length := by
      obtain ⟨-, -, h, -⟩ := hmem (seq.length - 1) (by omega)
      exact h
    have hsucc : ∀ q', succOf ul (TState.ofWord (ctxR T) θ ((P ++ u ++ M) ++ R')).labels = some q' →
        ¬ InX (ctxR T) θ ((P ++ u ++ M) ++ R') (P ++ u ++ M) q' →
        ∀ v, OccAt (ctxR T) θ ((P ++ u ++ M) ++ R') ul v →
        LBlock τ (win ((P ++ u ++ M) ++ R') (ul + v.length) (q' - (ul + v.length))) := by
      intro q' hq' hqX v hv
      have hv1 : ul + v.length < Pre.length + 2 * X.length := by
        rcases classify T hτ hτn hθ hd hno hW₀' hv with h | h
        · exact h.2
        · omega
      obtain ⟨w', how'⟩ := OccAt.of_label hC H₀' (succOf_mem _ hq')
      have hend' : (P ++ u ++ M).length ≤ q' + w'.length := by
        by_contra hcon
        exact hqX (inX_of_occAt hC H₀' how' (by omega))
      have hq5 : Pre.length + 5 * X.length < q' := by
        rcases classify T hτ hτn hθ hd hno hW₀' how' with h | h
        · omega
        · exact h
      exact gap_lblock (by omega) hXr hd hnd hW₀' (by omega) (by omega)
        (by have := how'.end_le; omega)
    rw [eB]
    exact cand_transfer_letter T hT hcan1 hodd hτ hτn H₀ H₀' hc₀ hlast hends (by omega) hiso hsucc

end C712

end Rank2

end BurnsideOdd
