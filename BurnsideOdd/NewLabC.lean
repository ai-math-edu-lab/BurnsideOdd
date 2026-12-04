import BurnsideOdd.NewLabB
import BurnsideOdd.CertT

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace BurnsideOdd

namespace CorrT

open TC CertM CertP GapMid S71 S71b S71c TurnProp

section Gen

variable {α : Type*} {C : RankCtx α}

theorem liveA_of_live (hC : C.Axioms) {θ : ℕ} {X : List α} (HX : C.WordHyp θ X) {σ : List ℕ}
    (hσ : σ.Nodup) (hσX : ∀ c ∈ σ, c ∈ (TState.ofWord C θ X).labels) {x : ℕ}
    (hl : Live C θ X σ σ.length x) (hxσ : x ∉ σ)
    (hnb : ¬ ((∃ p ∈ σ, succOf p (TState.ofWord C θ X).labels = some x) ∧
      (∃ q ∈ σ, succOf x (TState.ofWord C θ X).labels = some q))) :
    LiveA C θ X σ x := by
  have hY := HX.sysAx hC
  have hnil : ∀ (z : List α) (b : ℕ), (TState.ofWord C θ X).Side C [] x z b → θ * b ≤ z.length :=
    fun z b h => side_nil_long hC HX h
  have hfull : σ ≠ [] → ∀ (z : List α) (b : ℕ), (TState.ofWord C θ X).Side C σ x z b →
      θ * b ≤ z.length := by
    intro hne z b h
    have h1 : 1 ≤ σ.length := List.length_pos_iff.mpr hne
    exact hl.2 σ.length h1 le_rfl z b (by rw [List.take_length]; exact h)
  refine ⟨hl.1, fun δ hδ hδσ z b hz => ?_⟩
  have cmp : ∀ γ : List ℕ, γ.Nodup → (∀ m ∈ γ, m ∈ (TState.ofWord C θ X).labels) → x ∉ γ →
      ((∃ m ∈ δ, succOf m (TState.ofWord C θ X).labels = some x) ↔
        (∃ m ∈ γ, succOf m (TState.ofWord C θ X).labels = some x)) →
      ((∃ m ∈ δ, succOf x (TState.ofWord C θ X).labels = some m) ↔
        (∃ m ∈ γ, succOf x (TState.ofWord C θ X).labels = some m)) →
      (∀ (z' : List α) (b' : ℕ), (TState.ofWord C θ X).Side C γ x z' b' → θ * b' ≤ z'.length) →
      θ * b ≤ z.length := by
    intro γ hγ hγX hxγ hP hQ hlong
    obtain ⟨z', b', hz'⟩ := hY.exists_side hl.1 hγ
    obtain ⟨e1, e2⟩ := hY.congr hl.1 hδ hγ (fun m hm => hσX m (hδσ m hm)) hγX
      ⟨fun h => absurd (hδσ x h) hxσ, fun h => absurd h hxγ⟩ hP hQ hz hz'
    have := hlong z' b' hz'
    rw [e1, e2]; exact this
  by_cases hP : ∃ m ∈ δ, succOf m (TState.ofWord C θ X).labels = some x
  · have hPσ : ∃ m ∈ σ, succOf m (TState.ofWord C θ X).labels = some x := by
      obtain ⟨m, hm, e⟩ := hP; exact ⟨m, hδσ m hm, e⟩
    have hQσ : ¬ ∃ q ∈ σ, succOf x (TState.ofWord C θ X).labels = some q := fun h => hnb ⟨hPσ, h⟩
    have hne : σ ≠ [] := by obtain ⟨m, hm, -⟩ := hPσ; exact List.ne_nil_of_mem hm
    exact cmp σ hσ hσX hxσ ⟨fun _ => hPσ, fun _ => hP⟩
      ⟨fun ⟨q, hq, e⟩ => absurd ⟨q, hδσ q hq, e⟩ hQσ, fun h => absurd h hQσ⟩ (hfull hne)
  · by_cases hQ : ∃ m ∈ δ, succOf x (TState.ofWord C θ X).labels = some m
    · have hQσ : ∃ m ∈ σ, succOf x (TState.ofWord C θ X).labels = some m := by
        obtain ⟨m, hm, e⟩ := hQ; exact ⟨m, hδσ m hm, e⟩
      have hPσ : ¬ ∃ p ∈ σ, succOf p (TState.ofWord C θ X).labels = some x :=
        fun h => hnb ⟨h, hQσ⟩
      have hne : σ ≠ [] := by obtain ⟨m, hm, -⟩ := hQσ; exact List.ne_nil_of_mem hm
      exact cmp σ hσ hσX hxσ ⟨fun h => absurd h hP, fun h => absurd h hPσ⟩
        ⟨fun _ => hQσ, fun _ => hQ⟩ (hfull hne)
    · exact cmp [] List.nodup_nil (by simp) (by simp)
        ⟨fun h => absurd h hP, fun ⟨m, hm, _⟩ => absurd hm (by simp)⟩
        ⟨fun h => absurd h hQ, fun ⟨m, hm, _⟩ => absurd hm (by simp)⟩ hnil

end Gen

section Tower

variable {m n τ k : ℕ} (T : TowerFull m n τ 0 (k : ℕ∞))

theorem liveAT_turned (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {c : ℕ}
    (hc : c ∈ turnedX T X) : LiveAT T X c := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  obtain ⟨-, hlo, hhi⟩ := RankR.thr_ok (n := n) (τ := τ) hτ (by omega)
  exact liveA_turned hC HX (by rw [RankR.ctxR_S, RankR.ctxR_τ]; exact hlo)
    (by rw [RankR.ctxR_S, RankR.ctxR_τ, RankR.ctxR_n]; exact hhi) (bigCompl_of_scan T hX) hc

theorem liveAT_live (hC : (RankR.ctxR T).Axioms) {X : Wd m}
    (HX : (RankR.ctxR T).WordHyp (5 * τ + 3) X) {x : ℕ} (h : LiveAT T X x) : LiveT T X x :=
  LiveA.live h ((S71c.canCfgW_sorted hC HX _ _ _).imp (fun h => Nat.ne_of_lt h)) _

theorem liveT_not_liveA (hτ : 4 ≤ τ) (hn : 36 * τ + 16 ≤ n) {X : Wd m}
    (hX : X ∈ S47.SCan (RankR.ctxR T) ((n : ℚ) - ((11 * τ + 6 : ℕ) : ℚ))) {x : ℕ}
    (hl : LiveT T X x) (hA : ¬ LiveAT T X x) :
    x ∉ turnedX T X ∧
      (∃ p ∈ turnedX T X, succOf p (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels = some x) ∧
      (∃ q ∈ turnedX T X, succOf x (TState.ofWord (RankR.ctxR T) (5 * τ + 3) X).labels = some q) := by
  have hC : (RankR.ctxR T).Axioms := (RankR.hyps T (by omega) (by omega) (by omega)).1
  have HR : CertM.RunWordHyp (RankR.ctxR T) (5 * τ + 3) (RankR.thr n τ) RankR.mSeq
      (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by omega) hn (RankR.tieCR T) hX
  have HX := HR.self
  have hxσ : x ∉ turnedX T X := fun h => hA (liveAT_turned T hτ hn hX h)
  refine ⟨hxσ, ?_⟩
  by_contra hnb
  exact hA (liveA_of_live hC HX ((S71c.canCfgW_sorted hC HX _ _ _).imp (fun h => Nat.ne_of_lt h))
    (fun c hc => mem_labels_of_canCfg hc) hl hxσ hnb)

end Tower

end CorrT

end BurnsideOdd
