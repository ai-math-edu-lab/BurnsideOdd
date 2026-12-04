import BurnsideOdd.CertQ
import BurnsideOdd.CorrTC

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CertM

open GapMid CertP S71c

section TowerE

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

def TransportE (X : Wd m) (E : ℕ ≃ ℕ) : Prop :=
  0 < (turnedX T X).length →
    ∀ (kind : Bool) (seq σ : List ℕ),
      (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).Cand (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq
        kind seq σ →
      seq[0]? = some ((turnedX T X).getD 0 0) →
      (2 < seq.length ∨ LiveT T X (pt seq 1)) →
      ∃ (kind' : Bool) (seq' σ' : List ℕ),
        (RankR.ctxR T).WordHyp (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X) ∧
        (TState.ofWord (RankR.ctxR T) (5 * τ + 3) (RankR.canRw T (RankR.tieCR T) X)).Cand
          (RankR.ctxR T) (RankR.thr n τ) RankR.mSeq kind' seq' σ' ∧
        ((seq.map E <+: seq' ∧ ∀ a ∈ seq, LiveT T X a) ∨
          (seq.dropLast.map E <+: seq' ∧ (∀ a ∈ seq.dropLast, LiveT T X a) ∧ 3 ≤ seq.length ∧
            ¬ LiveT T X (pt seq (seq.length - 1))))

theorem transportE_of (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {E : ℕ ≃ ℕ}
    (H : Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X) E
      (LiveT T X)) : TransportE T X E := by
  intro ht kind seq σ hc h0 hgood
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  obtain ⟨-, hlo, hhi⟩ := RankR.thr_ok (n := n) (τ := τ) hτ (by omega)
  have hlo' : ∀ p, 2 * (5 * τ + 3) + 4 * ((RankR.ctxR T).S + (RankR.ctxR T).τ + 1) ≤
      RankR.thr n τ (RankR.mSeq p) := by rw [RankR.ctxR_S, RankR.ctxR_τ]; exact hlo
  have hhi' : ∀ p, RankR.thr n τ (RankR.mSeq p) + 2 * (2 * (RankR.ctxR T).S) +
      4 * ((RankR.ctxR T).S + (RankR.ctxR T).τ + 1) + 2 * (5 * τ + 3) ≤ 2 * (RankR.ctxR T).n := by
    rw [RankR.ctxR_S, RankR.ctxR_τ, RankR.ctxR_n]; exact hhi
  have hY := HX.sysAx hC
  have hcfg := SideSys.canCfg_cfg hY (RankR.thr n τ) RankR.mSeq (RankR.tieCR T X)
  have hlen : 2 ≤ seq.length := hc.common.two
  have hlivep : ∀ p a, seq[p]? = some a → p + 1 < seq.length → LiveT T X a := by
    intro p a hp hpl
    by_cases haσ : a ∈ turnedX T X
    · exact live_turned_tower T hτ hn (RankR.tieCR T) hX haσ _
    · rcases Nat.eq_zero_or_pos p with e | e
      · subst e
        rw [h0] at hp
        cases hp
        exact absurd (getD_mem ht) haσ
      · exact live_inner hC HX hcfg.1 hcfg.2 hlo' hhi' hc e hpl hp haσ
  by_cases hl : LiveT T X (pt seq (seq.length - 1))
  · have hlive : ∀ a ∈ seq, LiveT T X a := by
      intro a ha
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp ha
      have hpl : p < seq.length := (List.getElem?_eq_some_iff.mp hp).1
      by_cases hpe : p + 1 < seq.length
      · exact hlivep p a hp hpe
      · have : p = seq.length - 1 := by omega
        subst this
        have : pt seq (seq.length - 1) = a := by simp [pt, hp]
        rw [← this]
        exact hl
    obtain ⟨kind', seq', γ, hγ, hpre⟩ := cand_transport_new hC HR H hc hlive
    exact ⟨kind', seq', γ, HR.canR, hγ, Or.inl ⟨hpre, hlive⟩⟩
  · have h3 : 2 < seq.length := by
      rcases hgood with h | h
      · exact h
      · by_contra hle
        have e : seq.length - 1 = 1 := by omega
        rw [e] at hl
        exact hl h
    have hsplit : seq = seq.dropLast ++ [pt seq (seq.length - 1)] := by
      have hne : seq ≠ [] := by
        intro e
        rw [e] at hlen
        simp at hlen
      have e1 := List.dropLast_append_getLast hne
      have e2 : seq.getLast hne = pt seq (seq.length - 1) := by
        rw [List.getLast_eq_getElem]
        simp only [pt]
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
      rw [← e2]
      exact e1.symm
    have hdl : seq.dropLast.length = seq.length - 1 := List.length_dropLast
    have key : ∀ i, i < seq.dropLast.length → seq.dropLast[i]? = seq[i]? := by
      intro i hi
      have h' : (seq.dropLast ++ [pt seq (seq.length - 1)])[i]? = seq.dropLast[i]? :=
        List.getElem?_append_left hi
      rw [← hsplit] at h'
      exact h'.symm
    have hlive : ∀ a ∈ seq.dropLast, LiveT T X a := by
      intro a ha
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp ha
      have hpl : p < seq.dropLast.length := (List.getElem?_eq_some_iff.mp hp).1
      rw [key p hpl] at hp
      exact hlivep p a hp (by omega)
    have hcσ : pt seq (seq.length - 1) ∉ turnedX T X :=
      fun h => hl (live_turned_tower T hτ hn (RankR.tieCR T) hX h _)
    have hc' := hc
    rw [hsplit] at hc'
    obtain ⟨kind', seq', γ, hγ, hpre⟩ :=
      certE_last_dead_new hC hlo' hhi' HR H hc' (by omega) hcσ hl hlive
    exact ⟨kind', seq', γ, HR.canR, hγ, Or.inr ⟨hpre, hlive, h3, hl⟩⟩

theorem transportE_final (hτ : 5 ≤ τ) (hn : 38 * τ + 18 ≤ n) :
    ∀ X : Wd m, X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ)) →
      ∃ (q₀ : ℕ) (Bk : ℕ → CanAlt.Blk (Fin m × Bool)) (E : ℕ ≃ ℕ),
        AltDecFull T X q₀ Bk ∧ AltStage' T X q₀ Bk ∧ AltProlong' T X q₀ Bk ∧
        CorrT.CorrT (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (turnedX T X).length
          (RankR.canRw T (RankR.tieCR T) X) E (LiveT T X) ∧
        Corr (RankR.ctxR T) (5 * τ + 3) X (turnedX T X) (RankR.canRw T (RankR.tieCR T) X) E
          (LiveT T X) ∧
        PosTE' T X q₀ Bk E ∧ TransportE T X E := by
  intro X hX
  obtain ⟨q₀, Bk, hA, hS, hPr⟩ := altRunExists'_holds T hτ hn X hX
  obtain ⟨E, HT⟩ := CorrT.certD_T_tower T (by omega) (by omega) hX
  have H := HT.1
  rw [List.take_length] at H
  exact ⟨q₀, Bk, E, hA, hS, hPr, HT, H,
    fun j hj hl => CorrT.posT_one T (by omega) (by omega) hX hA hS HT hj hl,
    transportE_of T (by omega) (by omega) hX H⟩

end TowerE

end CertM

end BurnsideOdd
