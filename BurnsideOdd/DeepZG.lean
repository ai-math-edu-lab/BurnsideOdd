import BurnsideOdd.DeepZF

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace GapMid

open RankCtx Ind S71 S71b S71c S71d L510 TurnProp

section DeepBase

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

set_option maxHeartbeats 800000 in
theorem lab_gap (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {N : ℕ} {w : Wd m}
    (hN : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N w)
    (hne : ∀ i, i < (turnedX T X).length → N ≠ E ((turnedX T X).getD i 0)) :
    (N < q₀ ∧ (0 < (turnedX T X).length → N < E ((turnedX T X).getD 0 0))) ∨
    ∃ j, j < (turnedX T X).length ∧ E ((turnedX T X).getD j 0) < N ∧
      (j + 1 < (turnedX T X).length → N < E ((turnedX T X).getD (j + 1) 0)) ∧
      (CanAlt.altWord X q₀ Bk j).length ≤ N ∧ N < (CanAlt.altWord X q₀ Bk (j + 1)).length := by
  classical
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have hNC : N < (RankR.canRw T (RankR.tieCR T) X).length := by
    have he := hN.end_le
    obtain ⟨aE, haE, -, hθE⟩ := hN.root
    have := (hC.root_primitive aE haE).length_pos
    have : 0 < (5 * τ + 3) * aE.length := Nat.mul_pos (by omega) this
    omega
  have hex : ∃ i, i = (turnedX T X).length ∨
      (i < (turnedX T X).length ∧ N ≤ E ((turnedX T X).getD i 0)) := ⟨_, Or.inl rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.find hex := ⟨_, rfl⟩
  have G1 : g ≤ (turnedX T X).length := by rw [hg]; exact Nat.find_min' hex (Or.inl rfl)
  have G2 : ∀ i, i < g → i < (turnedX T X).length → E ((turnedX T X).getD i 0) < N := by
    intro i hi hit
    rw [hg] at hi
    have := Nat.find_min hex hi
    push Not at this
    exact this.2 hit
  have G3 : g < (turnedX T X).length → N ≤ E ((turnedX T X).getD g 0) := by
    intro h
    have hs := Nat.find_spec hex
    rw [← hg] at hs
    rcases hs with h' | h'
    · omega
    · exact h'.2
  rcases Nat.eq_zero_or_pos g with h0 | hgp
  · left
    have hq0 : (CanAlt.altWord X q₀ Bk 0).length ≤ q₀ := by simp [CanAlt.altWord]
    rcases Nat.eq_zero_or_pos (turnedX T X).length with ht0 | ht0
    · have hCw : RankR.canRw T (RankR.tieCR T) X = CanAlt.altWord X q₀ Bk 0 := by
        rw [hA.1, ht0]
      rw [hCw] at hNC
      exact ⟨by omega, fun h => absurd h (by omega)⟩
    · have hle := G3 (by omega)
      rw [h0] at hle
      have hlt : N < E ((turnedX T X).getD 0 0) := lt_of_le_of_ne hle (hne 0 ht0)
      refine ⟨?_, fun _ => hlt⟩
      by_contra hge
      exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT ht0 hN (by omega) hlt
  · right
    have h1 := G2 (g - 1) (by omega) (by omega)
    refine ⟨g - 1, by omega, h1, fun h => ?_, ?_, ?_⟩
    · have hgl : g < (turnedX T X).length := by omega
      have := G3 hgl
      rw [show g - 1 + 1 = g by omega]
      exact lt_of_le_of_ne this (hne _ hgl)
    · by_contra hlt
      exact no_after T (by omega) (by omega) hX hA hS HT (i := g - 1) (by omega) hN h1
        (by unfold CertP.remPos; omega)
    · rw [show g - 1 + 1 = g by omega]
      rcases Nat.lt_or_ge g (turnedX T X).length with hgl | hgl
      · have hlt : N < E ((turnedX T X).getD g 0) := lt_of_le_of_ne (G3 hgl) (hne _ hgl)
        by_contra hge
        exact CorrT.lab_before_img T (by omega) (by omega) hX hA hS HT hgl hN (by omega) hlt
      · have e : g = (turnedX T X).length := by omega
        rw [e, ← hA.1]
        exact hNC

theorem blk_cut_or_uncut (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    {j : ℕ} (hj : j < (turnedX T X).length) :
    (Bk j).ℓ < ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length ∨
      (Bk j).ℓ = ((Bk j).D ++ (Bk j).v ++ (Bk j).E).length := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) (by omega) (RankR.tieCR T) hX
  obtain ⟨-, -, -, -, -, hpos, -⟩ := CorrT.blk_data T hC HR.self hX hA hj
  exact Nat.lt_or_eq_of_le hpos.1

theorem new_big_prefix (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)))
    {q₀ : ℕ} {Bk : ℕ → CanAlt.Blk (Fin m × Bool)} (hA : CertP.AltDecFull T X q₀ Bk)
    (hS : CertP.AltStage' T X q₀ Bk) (hTP : CertQ.TurnPosQ T X q₀ Bk) {E : ℕ ≃ ℕ}
    (HT : CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
      (RankR.canRw T (RankR.tieCR T) X) E (CertM.LiveT T X))
    {N : ℕ} {w : Wd m}
    (hN : OccAt (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) N w)
    (hnew : ¬ ∃ x, CertM.LiveT T X x ∧ E x = N)
    {ρ : Wd m} (hρ : ρ ∈ (RankR.ctxR T).Root) (hfρ : FracPower ρ w)
    (hbig : (9 * τ + 5) * ρ.length ≤ w.length) : N < q₀ := by
  have hlive : ∀ i, i < (turnedX T X).length → CertM.LiveT T X ((turnedX T X).getD i 0) :=
    fun i hi =>
      CertM.live_turned_tower T (by omega) (by omega) (RankR.tieCR T) hX (CertP.getD_mem hi) _
  have hne : ∀ i, i < (turnedX T X).length → N ≠ E ((turnedX T X).getD i 0) :=
    fun i hi he => hnew ⟨_, hlive i hi, he.symm⟩
  rcases lab_gap T hτ hn hX hA hS HT hN hne with h | ⟨j, hj, h1, h2, -, -⟩
  · exact h.1
  · exfalso
    rcases blk_cut_or_uncut T hτ hn hX hA hj with hcut | hunc
    · exact cut_gap_empty T hτ hn hX hA hS HT hj hcut hN h1 h2
    · obtain ⟨z, hz, -, -, -, hEz⟩ :=
        big_gap_live T hτ hn hX hA hS hTP HT hj hunc hN h1 h2 hρ hfρ hbig
      exact hnew ⟨z, hz, hEz⟩

end DeepBase

end GapMid

end BurnsideOdd
